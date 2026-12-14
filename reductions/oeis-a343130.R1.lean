import OMAStatements.S_oeis_a343130
import Mathlib

-- Reduction oeis-a343130.R1
-- Credit: @para1lel
/-!
Sun's first conjecture in OEIS A343130. The modular balancing question
noted by @perturbedmuffin on the problem board has an unconditional solution.
For 6 ≤ n ≤ 38, `through_38` gives explicit permutations with Lucas certificates.

For n ≥ 39, `cube_rows` pairs bases u,2u with u of 2-adic valuation 0, 2 or 4.
To make up the deficit, use 5v,7v for odd v prime to 5 with n/10 < v ≤ n/7.
The four bases 5,7,10,14 furnish two extra pairs of the latter ratio. Reversing
at most two pairs in each group corrects the residues of both scaled products.
A remaining slot can be assigned to 8. In these rows, independently permute the
positive quotients j of exponents 3j+1, 3j+2 and 3j. `cube_family` counts the
resulting distinct assignments and proves every successor of a cube root has
least prime factor greater than n.

The remaining distribution estimates are conjectural. H1 counts values with
least prime factor above the cube root. Among them every composite is a product
of two primes in the central size range, including possible squares. H2 bounds
these pairs. Both estimates count with the multiplicity of the assignments.
-/

namespace OMA.R_oeis_a343130_R1
open Finset

/-- Sift the products of three independently permuted rows up to their cube roots. -/
def H1 : Prop := ∀ (n : ℕ), 39 ≤ n → ∀ (A B C : Finset ℕ) (m : ℕ),
    A ∪ B ∪ C = Icc 3 n → Disjoint A B → Disjoint (A ∪ B) C →
    #A = (n-1)/3 → #B = (n-2)/3 → #C = n/3 →
    4 * (∏ x ∈ A, x) * (∏ x ∈ B, x)^2 = m^3 →
    let T := (univ : Finset ((↥A ≃ Fin #A) × (↥B ≃ Fin #B) × (↥C ≃ Fin #C)))
    let X := fun e : (↥A ≃ Fin #A) × (↥B ≃ Fin #B) × (↥C ≃ Fin #C) =>
      m * (∏ i : ↥A, i.val ^ ((e.1 i).val + 1)) * (∏ i : ↥B, i.val ^ ((e.2.1 i).val + 1)) *
        (∏ i : ↥C, i.val ^ ((e.2.2 i).val + 1)) + 1
    12 * #T ≤ n^2 * #{e ∈ T | X e < (X e).minFac^3}

/-- Bound the contribution from two prime factors in the central size range. -/
def H2 : Prop := ∀ (n : ℕ), 39 ≤ n → ∀ (A B C : Finset ℕ) (m : ℕ),
    A ∪ B ∪ C = Icc 3 n → Disjoint A B → Disjoint (A ∪ B) C →
    #A = (n-1)/3 → #B = (n-2)/3 → #C = n/3 →
    4 * (∏ x ∈ A, x) * (∏ x ∈ B, x)^2 = m^3 →
    let T := (univ : Finset ((↥A ≃ Fin #A) × (↥B ≃ Fin #B) × (↥C ≃ Fin #C)))
    let X := fun e : (↥A ≃ Fin #A) × (↥B ≃ Fin #B) × (↥C ≃ Fin #C) =>
      m * (∏ i : ↥A, i.val ^ ((e.1 i).val + 1)) * (∏ i : ↥B, i.val ^ ((e.2.1 i).val + 1)) *
        (∏ i : ↥C, i.val ^ ((e.2.2 i).val + 1)) + 1
    n^2 * #{e ∈ T | ∃ p ∈ (X e).primeFactors, p^2 ≤ X e ∧ X e < p^3 ∧ (X e / p).Prime} ≤ 10 * #T

theorem two_factors {x : ℕ} (hx : 1 < x) (hh : x < x.minFac^3) (h : ¬ x.Prime) :
    ∃ p ∈ x.primeFactors, p^2 ≤ x ∧ x < p^3 ∧ (x / p).Prime := by
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ x := Nat.minFac_dvd _
  have hl : p ≤ x / p := Nat.minFac_le_div (by omega) h
  have h2 := hp.two_le
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,Nat.minFac_sq_le_self (by omega) h,hh,?_⟩
  by_contra hc
  let q := (x / p).minFac
  have q2 : q.Prime := Nat.minFac_prime (by omega)
  have pq : p ≤ q := Nat.minFac_le_of_dvd q2.two_le ((Nat.minFac_dvd (x / p)).trans
    (Nat.div_dvd_of_dvd hd))
  have pq2 : p^2 ≤ x / p := (Nat.pow_le_pow_left pq 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  exact hh.not_ge (calc
    p^3 = p^2*p := pow_succ p 2
    _ ≤ x / p * p := Nat.mul_le_mul_right _ pq2
    _ = x := Nat.div_mul_cancel hd)


-- A block of odd multiples of a, with half-open index bounds.
private def odds (a l h : ℕ) := (Ico l h).image fun i => a * (2*i+1)

private theorem odds_size (a l h : ℕ) (ha : 0 < a) : #(odds a l h) = h-l := by
  unfold odds
  rw [card_image_of_injective, Nat.card_Ico]
  intro x y h
  have := Nat.eq_of_mul_eq_mul_left ha h
  omega

private def delta (n : ℕ) := if n%3 = 1 then 1 else 0
private def slot (n a : ℕ) := (n/a+1)/2
private def dyadic (n : ℕ) := insert 3 (odds 1 4 (slot n 2) ∪
    (odds 4 (delta n) (slot n 8) ∪ odds 16 0 (slot n 32)))
private def fringe (n : ℕ) := odds 1 (slot n 10) (slot n 7) \ odds 5 (slot n 50) (slot n 35)
private def oddPairs (n : ℕ) := insert 1 (insert 2 (fringe n))

private theorem dyadic_size (n : ℕ) : #(dyadic n) =
    1 + (slot n 2 - 4) + (slot n 8 - delta n) + slot n 32 := by
  have d1 : Disjoint (odds 1 4 (slot n 2))
      (odds 4 (delta n) (slot n 8) ∪ odds 16 0 (slot n 32)) := by
    rw [disjoint_union_right]; constructor <;> rw [disjoint_iff_ne] <;>
      rintro _ hx _ hy <;> obtain ⟨i,_,rfl⟩ := mem_image.mp hx <;>
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy <;> omega
  have d2 : Disjoint (odds 4 (delta n) (slot n 8)) (odds 16 0 (slot n 32)) := by
    rw [disjoint_iff_ne]; rintro _ hx _ hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    omega
  unfold dyadic
  rw [card_insert_of_notMem, card_union_of_disjoint d1, card_union_of_disjoint d2,
    odds_size _ _ _ (by decide),odds_size _ _ _ (by decide),odds_size _ _ _ (by decide)]
  · omega
  · simp only [mem_union,odds,mem_image,mem_Ico]; push Not
    refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩ <;> omega

private theorem high {n x : ℕ} (hx : x ∈ fringe n) :
    x%2 = 1 ∧ n < 10*x ∧ 7*x ≤ n ∧ x%5 ≠ 0 := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
  simp only [mem_Ico,slot] at hi
  refine ⟨by omega,by omega,by omega,?_⟩
  intro h
  apply h2
  apply mem_image.mpr
  refine ⟨i/5,?_,by omega⟩
  rw [mem_Ico]; unfold slot; omega

private theorem odd_size (n : ℕ) (hn : 39 ≤ n) : #(oddPairs n) =
    (slot n 7 - slot n 10 - (slot n 35 - slot n 50)) + 1 + 1 := by
  have sub : odds 5 (slot n 50) (slot n 35) ⊆ odds 1 (slot n 10) (slot n 7) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp only [mem_Ico,slot] at hi
    exact mem_image.mpr ⟨5*i+2,mem_Ico.mpr (by unfold slot; omega),by omega⟩
  have h2 : 2 ∉ fringe n := fun h => by have := high h; omega
  have h1 : 1 ∉ insert 2 (fringe n) := by
    intro h; have := high ((mem_insert.mp h).resolve_left (by decide)); omega
  rw [oddPairs,card_insert_of_notMem h1,card_insert_of_notMem h2,fringe,
    card_sdiff_of_subset sub,odds_size _ _ _ (by decide),odds_size _ _ _ (by decide)]

private theorem capacity (n : ℕ) (hn : 39 ≤ n) :
    #(oddPairs n) + 2 ≤ (n-2)/3 ∧ (n-2)/3 ≤ #(dyadic n) + #(oddPairs n) := by
  rw [dyadic_size,odd_size n hn]
  by_cases hn' : n < 800
  · have h : ((List.range 800).all fun x =>
        let a := 1 + (slot x 2 - 4) + (slot x 8 - delta x) + slot x 32
        let b := (slot x 7 - slot x 10 - (slot x 35 - slot x 50)) + 1 + 1
        decide (39 ≤ x → b + 2 ≤ (x-2)/3 ∧ (x-2)/3 ≤ a + b)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr hn')) hn
  have hd : delta n ≤ 1 := by unfold delta; split <;> decide
  have hl : 21*n ≤ 64*(1 + (slot n 2 - 4) + (slot n 8 - delta n) + slot n 32 + 6) := by
    unfold slot; omega
  have hm : slot n 35 ≥ slot n 50 := by unfold slot; omega
  have hh : 3*n ≤ 175*(slot n 7 - slot n 10 - (slot n 35 - slot n 50) + 1 + 1 + 1) := by
    have he := Nat.sub_add_cancel hm
    have he' : slot n 7 ≤ slot n 7 - slot n 10 - (slot n 35 - slot n 50) +
        (slot n 35 - slot n 50) + slot n 10 := by omega
    unfold slot at he he' ⊢; omega
  have hu : slot n 7 + 4 ≤ (n-2)/3 := by unfold slot; omega
  omega

private def scaled (a : ℕ) (s : Finset ℕ) := s.image (fun i => a*i)

private theorem scale_size {a : ℕ} (ha : 0 < a) (s : Finset ℕ) : #(scaled a s) = #s :=
  card_image_of_injective s fun _ _ he => Nat.eq_of_mul_eq_mul_left ha he

private theorem scale_prod {a : ℕ} (ha : 0 < a) (s : Finset ℕ) :
    (∏ x ∈ scaled a s, x) = a^#s * ∏ x ∈ s, x := by
  unfold scaled
  rw [prod_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha he),
    prod_mul_distrib,prod_const]

-- On each pair (ai,bi), either orientation contributes i³. Reversing one
-- orientation increases the exponent of a by one and decreases that of b by one.
private theorem orient {a b : ℕ} {s : Finset ℕ} (ha : 0 < a) (hb : 0 < b)
    (d : Disjoint (scaled a s) (scaled b s)) {r : ℕ} (hr : r ≤ #s) :
    ∃ A B : Finset ℕ, A ∪ B = scaled a s ∪ scaled b s ∧ Disjoint A B ∧
    #A = #s ∧ #B = #s ∧ (∏ x ∈ A, x) * (∏ x ∈ B, x)^2 =
      a^(#s+r) * b^(2*#s-r) * (∏ i ∈ s, i)^3 := by
  obtain ⟨t,ht,cr⟩ := exists_subset_card_eq hr
  let u := s \ t
  have st : u ∪ t = s := sdiff_union_of_subset ht
  have dt : Disjoint u t := disjoint_sdiff.symm
  have sep (c : ℕ) (hc : 0 < c) : Disjoint (scaled c u) (scaled c t) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,h⟩ := mem_image.mp hy
    exact disjoint_left.mp dt hi ((Nat.eq_of_mul_eq_mul_left hc h) ▸ hj)
  have un (c : ℕ) : scaled c s = scaled c u ∪ scaled c t := by
    unfold scaled; rw [← image_union,st]
  rw [un a,un b,disjoint_union_left,disjoint_union_right,disjoint_union_right] at d
  have da := d.1.2
  have db := d.2.1
  have ds := card_union_of_disjoint dt
  rw [st,cr] at ds
  refine ⟨scaled a u ∪ scaled b t,scaled a t ∪ scaled b u,?_,?_,?_,?_,?_⟩
  · rw [un a,un b]; ac_rfl
  · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨sep _ ha,d.1.1⟩,d.2.2.symm,(sep _ hb).symm⟩
  · rw [card_union_of_disjoint da,scale_size ha,scale_size hb,cr,ds]
  · rw [card_union_of_disjoint db,scale_size ha,scale_size hb,cr,add_comm,ds]
  · have pr : (∏ i ∈ s, i) = (∏ i ∈ u, i) * (∏ i ∈ t, i) := by rw [← prod_union dt,st]
    rw [prod_union da,prod_union db,scale_prod ha,scale_prod hb,scale_prod ha,scale_prod hb,
      pr,show #s+r = #u + #t*2 by omega,show 2*#s-r = #t + #u*2 by omega,
      pow_add,pow_add,pow_mul,pow_mul]
    ring

private theorem low_info {n x : ℕ} (hn : 39 ≤ n) (hx : x ∈ dyadic n) :
    3 ≤ x ∧ 2*x ≤ n ∧ x ≠ 5 ∧ x ≠ 7 ∧ x ≠ 10 ∧ x ≠ 14 ∧
    (n%3 = 1 → x ≠ 4 ∧ x ≠ 8) ∧ (x%2 = 1 ∨ x%8 = 4 ∨ x%32 = 16) := by
  simp only [dyadic,odds,mem_insert,mem_union,mem_image,mem_Ico,slot] at hx
  rcases hx with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · omega
  · omega
  · unfold delta at hi; split at hi <;> omega
  · omega

private theorem odd_info {n x : ℕ} (hn : 39 ≤ n) (hx : x ∈ oddPairs n) :
    1 ≤ x ∧ 7*x ≤ n ∧ x%5 ≠ 0 ∧ (x = 1 ∨ x = 2 ∨ (x%2 = 1 ∧ n < 10*x)) := by
  rcases mem_insert.mp hx with rfl | hx
  · omega
  rcases mem_insert.mp hx with rfl | hx
  · omega
  have := high hx; omega

private theorem pair_properties {n : ℕ} {s : Finset ℕ} (hn : 39 ≤ n) (hs : s ⊆ dyadic n) :
    let d := scaled 1 s ∪ scaled 2 s
    let o := scaled 5 (oddPairs n) ∪ scaled 7 (oddPairs n)
    Disjoint (scaled 1 s) (scaled 2 s) ∧
    Disjoint (scaled 5 (oddPairs n)) (scaled 7 (oddPairs n)) ∧ Disjoint d o ∧
    d ∪ o ⊆ Icc 3 n ∧ (n%3 = 1 → 8 ∉ d ∪ o) := by
  dsimp only
  have odd_sep (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ oddPairs n) :
      i ≠ 5*j ∧ i ≠ 7*j ∧ 2*i ≠ 5*j ∧ 2*i ≠ 7*j := by
    have := low_info hn (hs hi)
    have := odd_info hn hj
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [disjoint_left]; intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hy
    have := (low_info hn (hs hi)).2.2.2.2.2.2.2
    have := (low_info hn (hs hj)).2.2.2.2.2.2.2
    omega
  · rw [disjoint_left]; intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hy
    have := (odd_info hn hj).2.2.1; omega
  · rw [disjoint_left]; intro x hx hy
    rcases mem_union.mp hx with hx | hx <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hx <;>
      rcases mem_union.mp hy with hy | hy <;> obtain ⟨j,hj,h⟩ := mem_image.mp hy <;>
      have := odd_sep i hi j hj <;> omega
  · intro x hx
    simp only [mem_union] at hx
    rcases hx with (hx | hx) | (hx | hx) <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hx <;>
      rw [mem_Icc]
    · have := low_info hn (hs hi); omega
    · have := low_info hn (hs hi); omega
    · have := odd_info hn hi; omega
    · have := odd_info hn hi; omega
  · intro h hx
    simp only [mem_union] at hx
    rcases hx with (hx | hx) | (hx | hx) <;> obtain ⟨i,hi,he⟩ := mem_image.mp hx
    · have := low_info hn (hs hi); omega
    · have := low_info hn (hs hi); omega
    · omega
    · omega

private theorem matching (n : ℕ) (hn : 39 ≤ n) :
    ∃ (A B : Finset ℕ) (m : ℕ), A ∪ B ⊆ Icc 3 n ∧ Disjoint A B ∧
      #A = (n-2)/3 ∧ #B = (n-2)/3 ∧ (n%3 = 1 → 8 ∉ A ∪ B) ∧
      4 * (∏ x ∈ A, x) * (∏ x ∈ B, x)^2 = m^3 := by
  let v := oddPairs n
  have h1 : #v + 2 ≤ (n-2)/3 := (capacity n hn).1
  have h2 : (n-2)/3 ≤ #(dyadic n) + #v := (capacity n hn).2
  obtain ⟨u,hu,cu⟩ := exists_subset_card_eq (s := dyadic n) (n := (n-2)/3 - #v) (by omega)
  have cv : 2 ≤ #v := by rw [show v = oddPairs n from rfl,odd_size n hn]; omega
  obtain ⟨du,dv,db,sub,eight⟩ := pair_properties hn hu
  change Disjoint (scaled 5 v) (scaled 7 v) at dv
  let r := (2*#u+2)%3
  let t := 2*#v%3
  obtain ⟨A,B,ab,dab,ca,cb,p⟩ := orient (by decide) (by decide) du (r := r) (by unfold r; omega)
  obtain ⟨C,D,cd,dcd,cc,ce,q⟩ := orient (by decide) (by decide) dv (r := t) (by unfold t; omega)
  have ad : Disjoint (A ∪ B) (C ∪ D) := by rw [ab,cd]; exact db
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at ad
  have regroup : A ∪ C ∪ (B ∪ D) = (scaled 1 u ∪ scaled 2 u) ∪
      (scaled 5 (oddPairs n) ∪ scaled 7 (oddPairs n)) := by rw [← ab,← cd]; ac_rfl
  refine ⟨A ∪ C,B ∪ D,
    (2^((2*#u-r+2)/3) * (∏ x ∈ u, x)) *
    (5^((#v+t)/3) * 7^((2*#v-t)/3) * ∏ x ∈ v, x),?_,?_,?_,?_,?_,?_⟩
  · rw [regroup]; exact sub
  · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨dab,ad.1.2⟩,ad.2.1.symm,dcd⟩
  · rw [card_union_of_disjoint ad.1.1,ca,cc]; omega
  · rw [card_union_of_disjoint ad.2.2,cb,ce]; omega
  · rw [regroup]; exact eight
  · rw [prod_union ad.1.1,prod_union ad.2.2]
    have pu : 4 * ((∏ x ∈ A, x) * (∏ x ∈ B, x)^2) =
        (2^((2*#u-r+2)/3) * (∏ x ∈ u, x))^3 := by
      rw [p,one_pow,one_mul,mul_pow,← pow_mul,
        show (2*#u-r+2)/3*3 = 2*#u-r+2 by unfold r; omega,pow_add]
      ring
    have pv : (∏ x ∈ C, x) * (∏ x ∈ D, x)^2 =
        (5^((#v+t)/3) * 7^((2*#v-t)/3) * ∏ x ∈ v, x)^3 := by
      rw [q,mul_pow,mul_pow,← pow_mul,← pow_mul,
        show (#v+t)/3*3 = #v+t by unfold t; omega,
        show (2*#v-t)/3*3 = 2*#v-t by unfold t; omega]
    conv_rhs => rw [mul_pow]
    rw [← pu,← pv]; ring

-- The one unmatched residue-1 slot, when present, sits on the cube 8.
theorem cube_rows (n : ℕ) (hn : 39 ≤ n) :
    ∃ (A B : Finset ℕ) (m : ℕ), A ∪ B ⊆ Icc 3 n ∧ Disjoint A B ∧
      #A = (n-1)/3 ∧ #B = (n-2)/3 ∧
      4 * (∏ x ∈ A, x) * (∏ x ∈ B, x)^2 = m^3 := by
  obtain ⟨A,B,m,s,d,a,b,e,p⟩ := matching n hn
  by_cases h : n%3 = 1
  · obtain ⟨x,y⟩ := not_or.mp (mt mem_union.mpr (e h))
    refine ⟨insert 8 A,B,2*m,?_,?_,?_,b,?_⟩
    · rw [insert_union,insert_subset_iff]; exact ⟨mem_Icc.mpr (by omega),s⟩
    · exact disjoint_insert_left.mpr ⟨y,d⟩
    · rw [card_insert_of_notMem x,a]; omega
    · rw [prod_insert x,mul_pow,← p]; ring
  · exact ⟨A,B,m,s,d,by omega,b,p⟩

private def Goal (n : ℕ) : Prop := ∃ σ : Equiv.Perm (Fin n),
    (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, k.val = 1 → (σ k).val = 1) ∧
    ∃ p : ℕ, p.Prime ∧ ∏ k : Fin n, (k.val + 1) ^ ((σ k).val + 1) = (p - 1) ^ 3

private theorem of_map {n m : ℕ} (hn : 2 ≤ n) (f : ℕ → ℕ)
    (hf : ∀ x ∈ Icc 3 n, f x ∈ Icc 3 n)
    (hi : ∀ x ∈ Icc 3 n, ∀ y ∈ Icc 3 n, f x = f y → x = y)
    (hm : (m+1).Prime) (hp : 4 * (∏ x ∈ Icc 3 n, x ^ f x) = m ^ 3) : Goal n := by
  let t (x : ℕ) := if x < 3 then x else f x
  have ht (x : ℕ) (h : x ∈ Icc 1 n) : t x ∈ Icc 1 n := by
    unfold t
    split
    · exact h
    · have := mem_Icc.mp (hf x (mem_Icc.mpr ⟨by omega,(mem_Icc.mp h).2⟩))
      exact mem_Icc.mpr (by omega)
  let g (i : Fin n) : Fin n := ⟨t (i.val+1) - 1, by
    have := mem_Icc.mp (ht (i.val+1) (mem_Icc.mpr (by omega))); omega⟩
  have hg (i : Fin n) : (g i).val + 1 = t (i.val+1) := by
    exact Nat.sub_add_cancel (mem_Icc.mp (ht _ (mem_Icc.mpr (by omega)))).1
  have inj : Function.Injective g := by
    intro i j hij
    have h := hg i
    rw [hij,hg] at h
    have aux (a : Fin n) (ha : ¬ a.val+1 < 3) : 3 ≤ f (a.val+1) :=
      (mem_Icc.mp (hf _ (mem_Icc.mpr (by omega)))).1
    apply Fin.ext
    unfold t at h
    split_ifs at h with a b b
    · omega
    · have := aux i b; omega
    · have := aux j a; omega
    · have := hi (j.val+1) (mem_Icc.mpr (by omega)) (i.val+1) (mem_Icc.mpr (by omega)) h; omega
  refine ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩, ?_, ?_, m+1, hm, ?_⟩
  · intro i hi0; change (g i).val = 0; simp [g,t,hi0]
  · intro i hi1; change (g i).val = 1; simp [g,t,hi1]
  change ∏ i : Fin n, (i.val + 1) ^ ((g i).val+1) = (m+1-1)^3
  have hset : Icc 1 n = insert 1 (insert 2 (Icc 3 n)) := by
    ext x; simp only [mem_Icc,mem_insert]; omega
  calc
    _ = ∏ x ∈ Icc 1 n, x ^ t x := by
      refine prod_bij (fun i _ => i.val+1) (fun i _ => mem_Icc.mpr (by omega))
        (fun i _ j _ h => Fin.ext (by omega)) ?_ (fun i _ => by rw [hg])
      intro b hb
      obtain ⟨hl,hh⟩ := mem_Icc.mp hb
      exact ⟨⟨b-1,by omega⟩,mem_univ _,Nat.sub_add_cancel hl⟩
    _ = _ := by
      rw [hset,prod_insert (by simp),prod_insert (by simp),one_pow,one_mul,
        show t 2 = 2 from rfl,Nat.add_sub_cancel]
      have eq : (∏ x ∈ Icc 3 n, x ^ t x) = ∏ x ∈ Icc 3 n, x ^ f x := by
        exact prod_congr rfl fun x hx => by rw [show t x = f x from if_neg (not_lt.mpr (mem_Icc.mp hx).1)]
      rw [eq]; exact hp

-- Each class independently permutes the positive quotients 1,...,|S|.
private abbrev Row (S : Finset ℕ) := ↥S ≃ Fin #S
private abbrev Deck (A B C : Finset ℕ) := Row A × Row B × Row C

private def rankIn {S : Finset ℕ} (e : Row S) (x : ℕ) :=
  if hx : x ∈ S then (e ⟨x,hx⟩).val + 1 else 0

private def term {S : Finset ℕ} (e : Row S) := ∏ x : ↥S, x.val ^ ((e x).val + 1)

private def labels {A B C : Finset ℕ} (e : Deck A B C) (x : ℕ) :=
  if x ∈ A then 3*rankIn e.1 x + 1 else
  if x ∈ B then 3*rankIn e.2.1 x + 2 else 3*rankIn e.2.2 x

private theorem row_inj {S : Finset ℕ} (e : Row S) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (h : rankIn e x = rankIn e y) : x = y := by
  simp only [rankIn,dif_pos hx,dif_pos hy,Nat.add_right_cancel_iff] at h
  exact congrArg Subtype.val (e.injective (Fin.ext h))

private theorem row_range {S : Finset ℕ} (e : Row S) {x : ℕ} (hx : x ∈ S) :
    1 ≤ rankIn e x ∧ rankIn e x ≤ #S := by
  rw [rankIn,dif_pos hx]; omega

private theorem row_value {S : Finset ℕ} (e : Row S) (r : ℕ) :
    (∏ x ∈ S, x ^ (3*rankIn e x + r)) = term e ^ 3 * (∏ x ∈ S, x)^r := by
  have hh : (∏ x ∈ S, x ^ rankIn e x) = term e := by
    rw [← prod_attach S,term,univ_eq_attach]
    exact prod_congr rfl fun x _ => by simp only [rankIn,dif_pos x.property]
  simp_rw [pow_add,Nat.mul_comm 3 (rankIn e _),pow_mul]
  rw [prod_mul_distrib,prod_pow,prod_pow,hh]

private theorem assign {n m : ℕ} {A B C : Finset ℕ}
    (s : A ∪ B ∪ C = Icc 3 n) (d : Disjoint A B) (dc : Disjoint (A ∪ B) C)
    (a : #A = (n-1)/3) (b : #B = (n-2)/3) (c : #C = n/3)
    (p : 4 * (∏ x ∈ A, x) * (∏ x ∈ B, x)^2 = m^3) (e : Deck A B C) :
    (∀ x ∈ Icc 3 n, labels e x ∈ Icc 3 n) ∧
    (∀ x ∈ Icc 3 n, ∀ y ∈ Icc 3 n, labels e x = labels e y → x = y) ∧
    4 * (∏ x ∈ Icc 3 n, x ^ labels e x) = (m * term e.1 * term e.2.1 * term e.2.2)^3 := by
  have last (x : ℕ) (hx : x ∈ Icc 3 n) (ha : x ∉ A) (hb : x ∉ B) : x ∈ C := by
    rw [← s] at hx; simpa only [mem_union,ha,hb,false_or] using hx
  refine ⟨?_,?_,?_⟩
  · intro x hx; rw [mem_Icc]; unfold labels
    split_ifs with ha hb
    · have := row_range e.1 ha; omega
    · have := row_range e.2.1 hb; omega
    · have := row_range e.2.2 (last x hx ha hb); omega
  · intro x hx y hy h
    unfold labels at h
    by_cases xa : x ∈ A
    · rw [if_pos xa] at h
      by_cases ya : y ∈ A
      · rw [if_pos ya] at h; exact row_inj e.1 xa ya (by omega)
      · rw [if_neg ya] at h; split at h <;> omega
    rw [if_neg xa] at h
    by_cases ya : y ∈ A
    · rw [if_pos ya] at h; split at h <;> omega
    rw [if_neg ya] at h
    split_ifs at h with xb yb yb
    · exact row_inj e.2.1 xb yb (by omega)
    · omega
    · omega
    · exact row_inj e.2.2 (last x hx xa xb) (last y hy ya yb) (by omega)
  · have pa : (∏ x ∈ A, x ^ labels e x) = term e.1 ^ 3 * (∏ x ∈ A, x)^1 := by
      rw [← row_value]; exact prod_congr rfl fun x hx => by rw [labels,if_pos hx]
    have pb : (∏ x ∈ B, x ^ labels e x) = term e.2.1 ^ 3 * (∏ x ∈ B, x)^2 := by
      rw [← row_value]; exact prod_congr rfl fun x hx => by
        rw [labels,if_neg (disjoint_left.mp d.symm hx),if_pos hx]
    have pc : (∏ x ∈ C, x ^ labels e x) = term e.2.2 ^ 3 * (∏ x ∈ C, x)^0 := by
      rw [← row_value]; apply prod_congr rfl
      intro x hx
      obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr (disjoint_left.mp dc.symm hx))
      rw [labels,if_neg ha,if_neg hb,Nat.add_zero]
    rw [← s,prod_union dc,prod_union d,pa,pb,pc]
    conv_rhs => rw [mul_pow,mul_pow,mul_pow,← p]
    ring

private theorem deck_size (A B C : Finset ℕ) :
    Fintype.card (Deck A B C) = (#A).factorial * ((#B).factorial * (#C).factorial) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_equiv A.equivFin,
    Fintype.card_equiv B.equivFin,Fintype.card_equiv C.equivFin]
  simp

private theorem distinct_labels {A B C : Finset ℕ} (d : Disjoint A B) (dc : Disjoint (A ∪ B) C) :
    Function.Injective (labels (A := A) (B := B) (C := C)) := by
  intro e e' h
  apply Prod.ext
  · apply Equiv.ext; intro x
    have hx := congrFun h x.val
    simp only [labels,if_pos x.property,rankIn,dif_pos x.property] at hx
    exact Fin.ext (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      (Nat.add_right_cancel hx)))
  apply Prod.ext
  · apply Equiv.ext; intro x
    have hx := congrFun h x.val
    simp only [labels,if_neg (disjoint_left.mp d.symm x.property),if_pos x.property,
      rankIn,dif_pos x.property] at hx
    exact Fin.ext (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      (Nat.add_right_cancel hx)))
  · apply Equiv.ext; intro x
    have hx := congrFun h x.val
    obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr (disjoint_left.mp dc.symm x.property))
    simp only [labels,if_neg ha,if_neg hb,rankIn,dif_pos x.property] at hx
    exact Fin.ext (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hx))

private theorem first_sieve {n y : ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ Icc 3 n, f x ∈ Icc 3 n)
    (hy : 4 * (∏ x ∈ Icc 3 n, x ^ f x) = y^3) : 1 < y+1 ∧ n < (y+1).minFac := by
  have pos : 0 < ∏ x ∈ Icc 3 n, x ^ f x :=
    prod_pos fun x hx => pow_pos (by have := mem_Icc.mp hx; omega) _
  have h1 : 1 < y+1 := by
    by_contra! h
    rw [show y = 0 by omega] at hy; simp at hy; omega
  refine ⟨h1,?_⟩
  let p := (y+1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  by_contra! h
  have hd : p ∣ y^3 := by
    rw [← hy]
    by_cases ht : p = 2
    · exact dvd_mul_of_dvd_left (by rw [ht]; decide) _
    have hx : p ∈ Icc 3 n := mem_Icc.mpr ⟨by have := hp.two_le; omega,h⟩
    have he : f p ≠ 0 := by have := (mem_Icc.mp (hf p hx)).1; omega
    exact dvd_mul_of_dvd_right ((dvd_pow_self p he).trans (dvd_prod_of_mem (fun x => x ^ f x) hx)) _
  exact hp.not_dvd_one ((Nat.dvd_add_right (hp.dvd_of_dvd_pow hd)).mp (Nat.minFac_dvd _))

private theorem remaining {n : ℕ} (hn : 39 ≤ n) {A B : Finset ℕ} (sub : A ∪ B ⊆ Icc 3 n)
    (d : Disjoint A B) (a : #A = (n-1)/3) (b : #B = (n-2)/3) :
    #(Icc 3 n \ (A ∪ B)) = n/3 := by
  rw [card_sdiff_of_subset sub,card_union_of_disjoint d,Nat.card_Icc,a,b]
  have eq := Nat.div_add_mod n 3
  have r : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases r with r | r | r <;> omega

/-- Count assignments, allowing repeated cube roots. Each successor has no prime divisor ≤ n. -/
theorem cube_family (n : ℕ) (hn : 39 ≤ n) :
    ∃ F : Fin (((n-1)/3).factorial * (((n-2)/3).factorial * (n/3).factorial)) → ℕ → ℕ,
    Function.Injective F ∧ ∀ i, Set.BijOn (F i) ↑(Icc 3 n) ↑(Icc 3 n) ∧
      ∃ y : ℕ, 4 * (∏ x ∈ Icc 3 n, x ^ (F i x)) = y^3 ∧ n < (y+1).minFac := by
  obtain ⟨A,B,m,sub,d,a,b,p⟩ := cube_rows n hn
  let C := Icc 3 n \ (A ∪ B)
  have s : A ∪ B ∪ C = Icc 3 n := union_sdiff_of_subset sub
  have dc : Disjoint (A ∪ B) C := disjoint_sdiff
  have c : #C = n/3 := remaining hn sub d a b
  have k : Fintype.card (Deck A B C) =
      ((n-1)/3).factorial * (((n-2)/3).factorial * (n/3).factorial) :=
    (deck_size A B C).trans (by rw [a,b,c])
  let E := (Fintype.equivFinOfCardEq k).symm
  refine ⟨labels ∘ E,(distinct_labels d dc).comp E.injective,fun i => ?_⟩
  obtain ⟨hf,hi,hy⟩ := assign s d dc a b c p (E i)
  refine ⟨⟨fun x hx => hf x hx,fun x hx y hy h => hi x hx y hy h,?_⟩,
    _,hy,(first_sieve hf hy).2⟩
  exact surjOn_of_injOn_of_card_le _ (fun x hx => hf x hx) (fun x hx y hy h => hi x hx y hy h) le_rfl
private theorem prime_lift (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 39 ≤ n) : Goal n := by
  obtain ⟨A,B,m,sub,d,a,b,p⟩ := cube_rows n hn
  let C := Icc 3 n \ (A ∪ B)
  have s : A ∪ B ∪ C = Icc 3 n := union_sdiff_of_subset sub
  have dc : Disjoint (A ∪ B) C := disjoint_sdiff
  have c : #C = n/3 := remaining hn sub d a b
  let T := (univ : Finset (Deck A B C))
  let X (e : Deck A B C) := m * term e.1 * term e.2.1 * term e.2.2 + 1
  let S := T.filter fun e => X e < (X e).minFac^3
  let U := T.filter fun e => ∃ q ∈ (X e).primeFactors, q^2 ≤ X e ∧ X e < q^3 ∧ (X e / q).Prime
  have h1 : 12 * #T ≤ n^2 * #S := h₁ n hn A B C m s d dc a b c p
  have h2 : n^2 * #U ≤ 10 * #T := h₂ n hn A B C m s d dc a b c p
  have ht : 0 < #T := by
    unfold T; rw [card_univ,deck_size]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  by_contra hnogoal
  have su : S ⊆ U := by
    intro e he
    obtain ⟨hT,hX⟩ := mem_filter.mp he
    obtain ⟨hf,hi,hy⟩ := assign s d dc a b c p e
    refine mem_filter.mpr ⟨hT,two_factors (first_sieve hf hy).1 hX ?_⟩
    exact fun h => hnogoal (of_map (by omega) (labels e) hf hi h hy)
  have := Nat.mul_le_mul_left (n^2) (card_le_card su)
  omega
-- Lucas test adapted from my A175257 proof, with fuel for the longer prime predecessors.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/OeisA233549.conjecture_1.R1.H1.R1.H1.lean#L240-L261 (via LTS Wiki)
-- Use four bits per step and infer the fuel from the exponent.
private def ladder (a m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e => (prev (e/16)^16 * a^(e%16)) % m)

private def mpow (a e m : ℕ) : ℕ := ladder a m (e.log2/4+1) e

private theorem mpow_cast (a e m : ℕ) : (mpow a e m : ZMod m) = (a : ZMod m)^e := by
  have step (d n : ℕ) (hn : n < 16^d) : (ladder a m d n : ZMod m) = (a : ZMod m)^n := by
    induction d generalizing n with
    | zero => rw [show n = 0 by simpa using hn, pow_zero]; exact Nat.cast_one
    | succ d ih =>
      rw [pow_succ] at hn
      change (↑((ladder a m d (n/16)^16 * a^(n%16)) % m) : ZMod m) = _
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ (by omega),Nat.cast_pow,
        ← pow_mul, ← pow_add]
      congr 1; omega
  apply step
  rw [show (16 : ℕ) = 2^4 from rfl, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem mpow_one (a e m : ℕ) : mpow a e m % m = 1 % m ↔ (a : ZMod m)^e = 1 := by
  change mpow a e m ≡ 1 [MOD m] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, mpow_cast, Nat.cast_one]

private def orderCheck (a e m : ℕ) (fs : List ℕ) : Bool :=
  decide (0 < e) && decide (mpow a e m % m = 1 % m) && decide (fs.prod^512 % e = 0) &&
    fs.all (fun r => decide r.Prime && decide (mpow a (e/r) m % m ≠ 1 % m))

private theorem factor_in {r : ℕ} (hr : r.Prime) (fs : List ℕ)
    (h : r ∣ fs.prod) (hf : ∀ x ∈ fs, x.Prime) : r ∈ fs := by
  induction fs with
  | nil => exact (hr.not_dvd_one (by simpa using h)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at h
    rw [List.mem_cons]
    rcases hr.dvd_mul.mp h with ht | ht
    · exact Or.inl (((Nat.dvd_prime (hf x (by simp))).mp ht).resolve_left hr.ne_one)
    · exact Or.inr (ih ht fun y hy => hf y (by simp [hy]))

private theorem order_spec {a e m : ℕ} {fs : List ℕ} (h : orderCheck a e m fs = true)
    : (a : ZMod m)^e = 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ e → (a : ZMod m)^(e/r) ≠ 1 := by
  simp only [orderCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨_,ha⟩,he⟩,hs⟩ := h
  refine ⟨(mpow_one _ _ _).mp ha, fun r hr hd => ?_⟩
  have hin := factor_in hr fs (hr.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero he)))
    (fun x hx => (hs x hx).1)
  exact fun heq => (hs r hin).2 ((mpow_one _ _ _).mpr heq)


private def field (code x : ℕ) : ℕ := code / 64^x % 64

private theorem finite_row {n : ℕ} (code m g : ℕ) (fs : List ℕ)
    (h : 2 ≤ n ∧ (∀ x ∈ Icc 3 n, field code x ∈ Icc 3 n) ∧
      (∀ x ∈ Icc 3 n, ∀ y ∈ Icc 3 n, field code x = field code y → x = y) ∧
      orderCheck g m (m+1) fs = true ∧ 4 * (∏ x ∈ Icc 3 n, x ^ field code x) = m^3) : Goal n := by
  obtain ⟨hn,hf,hi,hg,hp⟩ := h
  refine of_map hn (field code) hf hi (lucas_primality (m+1) g ?_ ?_) hp
  · rw [Nat.add_sub_cancel]; exact (order_spec hg).1
  · rw [Nat.add_sub_cancel]; exact (order_spec hg).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem small (n : ℕ) (hl : 6 ≤ n) (hh : n ≤ 38) : Goal n := by
  have c6 : Goal 6 := finite_row 278201114688 8640 17 [2, 3, 5] (by decide +kernel)
  have c7 : Goal 7 := finite_row 13544248320064 453600 29 [2, 3, 5, 7] (by decide +kernel)
  have c8 : Goal 8 := finite_row 2278535029858368 216760320 13 [2, 3, 5, 7] (by decide +kernel)
  have c9 : Goal 9 := finite_row 73504967014228032 30725775360 13 [2, 3, 5, 7] (by decide +kernel)
  have c10 : Goal 10 := finite_row 10505222831201329216 225740390400000 34 [2, 3, 5, 7] (by decide +kernel)
  have c11 : Goal 11 := finite_row 675722072164955856960 400613946163200000 13 [2, 3, 5, 7, 11] (by decide +kernel)
  have c12 : Goal 12 := finite_row 15058454446806975389760 555250929382195200000 31 [2, 3, 5, 7, 11] (by decide +kernel)
  have c13 : Goal 13 := finite_row 1866231809420660007247936 280261055769231753216000000 47 [2, 3, 5, 7, 11, 13] (by decide +kernel)
  have c14 : Goal 14 := finite_row 100355464633864519358357568 374533723640665054642176000000 34 [2, 3, 5, 7, 11, 13] (by decide +kernel)
  have c15 : Goal 15 := finite_row 17525547993756706775072251968 220526547520056583834828800000000000 37 [2, 3, 5, 7, 11, 13] (by decide +kernel)
  have c16 : Goal 16 := finite_row 1038943006646888412391442227264 4043225123593167949002944949937766400000000 34 [2, 3, 5, 7, 11, 13] (by decide +kernel)
  have c17 : Goal 17 := finite_row 46920501911727607499253039767616 1163176940944407352438642396781126615040000000000 19 [2, 3, 5, 7, 11, 13, 17] (by decide +kernel)
  have c18 : Goal 18 := finite_row 5208543916098519344213108165451840 1602562608717245321269995947306523085607087898624000000 41 [2, 3, 5, 7, 11, 13, 17] (by decide +kernel)
  have c19 : Goal 19 := finite_row 126933599621888001201160776344150080 24848025918262017652045539248299187752399672442880000000000000 37 [2, 3, 5, 7, 11, 13, 17, 19] (by decide +kernel)
  have c20 : Goal 20 := finite_row 22662165802402499341217892100407566400 1599979387603062372800209477317892801024885189320376320000000000000000 23 [2, 3, 5, 7, 11, 13, 17, 19] (by decide +kernel)
  have c21 : Goal 21 := finite_row 877355782080926654278701322235125440576 4908686761810332764051892669865128929394315733172748288000000000000000000000000 59 [2, 3, 5, 7, 11, 13, 17, 19] (by decide +kernel)
  have c22 : Goal 22 := finite_row 39413130475826013956199463220336418103360 57886754440320446579912376213586289353420416206206067284831126400532480000000000000000 61 [2, 3, 5, 7, 11, 13, 17, 19] (by decide +kernel)
  have c23 : Goal 23 := finite_row 7426837163435633070856338362651035428724800 1286911691343920780659181755816427042027667773966346032011539159927408931506037421663846400000000 29 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide +kernel)
  have c24 : Goal 24 := finite_row 248526338418098738391819640179178210850250816 3788870593858766887036853121896892040974023167467605719049334300047317075006220346819870720000000000000000 53 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide +kernel)
  have c25 : Goal 25 := finite_row 5866279344592385259589733597216067755768291392 99282277335456666192226163135815440573916283795087143020769961866378944187131214673396027621376000000000000000000 47 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide +kernel)
  have c26 : Goal 26 := finite_row 933845868032814143506070491357406586775298121792 29808382696100510483274633347429052052904909039294990356660175500883154587605799529193516019220480000000000000000000000000000 47 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide +kernel)
  have c27 : Goal 27 := finite_row 89639833250245915493499432212895732212142034657344 22227623416207675781619911738819383333667855552547739712007276464300716848471326196744953915454259200000000000000000000000000000000000 59 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide +kernel)
  have c28 : Goal 28 := finite_row 1555704848790887047442977450062481382987650805538880 13392487232364945437927692677428263869866547701197961962409493437086382532520616415149708714274643966256008396800000000000000000000000000000000000 53 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide +kernel)
  have c29 : Goal 29 := finite_row 440790820834876851967871692156465635347489954244337728 1758243694453266962379079713696037133725563866707960499264650288137059811929480067897250633486899576536660762772986169137721570754560000000000000000000000000000 59 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] (by decide +kernel)
  have c30 : Goal 30 := finite_row 6353142888057433290107182808936176819125255681205870656 387457880224262274160611412573268277846240745710935375847671270058174115291689070910380561004484231454525394037459274250642904242353864704000000000000000000000000000000000000 109 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] (by decide +kernel)
  have c31 : Goal 31 := finite_row 1491555308833816628910996251837772446080305007513203646528 8076471946613769976189242143741460472728396156640301436179935274379160483032071273908271430774298973952863725524613971921804380666703221804344509726720000000000000000000000000000000000 41 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (by decide +kernel)
  have c32 : Goal 32 := finite_row 201174410644815772763726032462518248469303994178414656888896 37842182289893349601871869237311739823922401285211104139943000875443492223682135012421179577934031927946257584778938019789987999694662088259841359629569228800000000000000000000000000000000000000000000000 73 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (by decide +kernel)
  have c33 : Goal 33 := finite_row 12642981083121404553865411705994224246479131091036120122925120 9157008177824786618487575911606799198946597446881907680305006162168116646946581942297167250532350520105160901590511890148627823360532737597865624222786306225379657052517435668605096074107944960000000000000000000000000 73 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (by decide +kernel)
  have c34 : Goal 34 := finite_row 498340002403119103273579886322283329294707688438040589436985408 741200047507708583964464250688258938504651307345703488707638070716826948156162058109311700291560341835578928936103790422112220426753212350754010890758253536530864307720321296454694784204800000000000000000000000000000000000000000000 79 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (by decide +kernel)
  have c35 : Goal 35 := finite_row 28240122642388827615958094347077405394163236978544245018744070208 101138085444286324233600949000435588063287681830852822517699503868520807066254799686535364441172244174091259490857193313660750032230804104545938678329846228770805776111271169732851268373708800000000000000000000000000000000000000000000000000000000000 41 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (by decide +kernel)
  have c36 : Goal 36 := finite_row 3217555376716873350669866000882402658212671747918580679588316454976 182673158859487160157208662556962726346014442073207807639609150199225474574563937554160645064276107865666283710686895634637717286896115387150179791410972894813580073235659214295425985935079225260147281927392842528113641809510400000000000000000000000000000000000000000000 94 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (by decide +kernel)
  have c37 : Goal 37 := finite_row 184038299626055552203904764185259340252647440639825995746158078074944 9611465940364612683273271313968392141856450857404485124433731812603672395845523609832404857430189995524132936358575727921866026787246371418478769550653964550928824417866937854258082261540315649065565325649560275709974257074176000000000000000000000000000000000000000000000000000000000000 41 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] (by decide +kernel)
  have c38 : Goal 38 := finite_row 10827909278331331045201227968684295014024359692036315578329846169477184 6856005137785307989472815296168598890315631431407368940896525523408477028635763803499093835626135906180412912196690380070637855891157245506275646048039137779269929308866734995394593019506855133728947096993412212706890659100678086595473256121517473792000000000000000000000000000000000000000000000000000 59 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] (by decide +kernel)
  interval_cases n <;> assumption

theorem through_38 (n : ℕ) (hn : 5 < n) (hu : n ≤ 38) :
    ∃ σ : Equiv.Perm (Fin n), (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, k.val = 1 → (σ k).val = 1) ∧
    ∃ p : ℕ, p.Prime ∧ ∏ k : Fin n, (k.val + 1) ^ ((σ k).val + 1) = (p - 1) ^ 3 :=
  small n hn hu

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343130.main := by
  intro h₁ h₂ n hn
  rcases le_or_gt n 38 with h | h
  · exact through_38 n hn h
  · exact prime_lift h₁ h₂ n h

end OMA.R_oeis_a343130_R1
