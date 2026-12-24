import OMAReductions.R_oeis_a271365_R1

/-! Separate the square and cube from the fourth, fifth and sixth powers.
A tail with two representations works for every square-plus-cube translate.
In particular n is handled whenever n−1 is a square, a cube and either a
fourth or a fifth power. These ternary sums have density one by K. F. Roth
(1949, DOI 10.1112/jlms/s1-24.1.4) and R. C. Vaughan (1980,
DOI 10.1112/plms/s3-41.3.516). Neither asymptotic theorem is needed for
the Lean implication. The residual is an exact question about distinct
occupied square/cube pairs, even when they have the same numerical sum. -/
-- Credit: @ordinarybob
namespace OMA.R_oeis_a271365_R1_H2_R1
open OMA.S_oeis_a271365

/-- If every usable fourth/fifth/sixth-power tail is unique, find two
distinct square/cube pairs whose remainders can be represented. -/
def H1 : Prop := ∀ n : ℕ, 10000<n →
  let S (p : ℕ × ℕ) := p.1^2+p.2^3
  let T (t : ℕ × ℕ × ℕ) := t.1^4+t.2.1^5+t.2.2^6
  (∀ p, 0<p.1 → ∀ t t', S p+T t=n → S p+T t'=n → t=t') →
  ∃ p q, p≠q ∧ 0<p.1 ∧ 0<q.1 ∧ (∃ t, S p+T t=n) ∧ (∃ s, S q+T s=n)

/-- Exact multiplicity criterion. Either two square/cube pairs work, or
one pair has two distinct fourth/fifth/sixth-power tails. -/
def H2 : Prop := ∀ n : ℕ,
  let S (p : ℕ × ℕ) := p.1^2+p.2^3
  let T (t : ℕ × ℕ × ℕ) := t.1^4+t.2.1^5+t.2.2^6
  1<a n ↔ ∃ p q t s, 0<p.1 ∧ 0<q.1 ∧ S p+T t=n ∧ S q+T s=n ∧ (p≠q ∨ t≠s)

theorem classification : H2 := by
  intro n
  let W : Set (ℕ × ℕ × ℕ × ℕ × ℕ) := {w | 0<w.1 ∧
    w.1^2+w.2.1^3+w.2.2.1^4+w.2.2.2.1^5+w.2.2.2.2^6=n}
  have bound (v k : ℕ) (hk : k≠0) : v≤v^k := by
    rcases Nat.eq_zero_or_pos v with rfl|hv
    · exact Nat.zero_le _
    · exact le_self_pow₀ hv hk
  have fin : W.Finite := by
    apply (Set.finite_Iic (n,n,n,n,n)).subset
    rintro ⟨u,v,x,y,z⟩ ⟨_,he⟩
    change u^2+v^3+x^4+y^5+z^6=n at he
    change u≤n ∧ v≤n ∧ x≤n ∧ y≤n ∧ z≤n
    have h1:=bound u 2 (by decide)
    have h2:=bound v 3 (by decide)
    have h3:=bound x 4 (by decide)
    have h4:=bound y 5 (by decide)
    have h5:=bound z 6 (by decide)
    omega
  change 1<W.ncard ↔ _
  rw [Set.one_lt_ncard_iff fin]
  constructor
  · rintro ⟨⟨u,v,x,y,z⟩,⟨U,V,X,Y,Z⟩,ha,hb,hn⟩
    refine ⟨(u,v),(U,V),(x,y,z),(X,Y,Z),ha.1,hb.1,?_,?_,?_⟩
    · simpa only [add_assoc] using ha.2
    · simpa only [add_assoc] using hb.2
    · by_contra hc
      push Not at hc
      exact hn (congrArg₂ (fun (p : ℕ×ℕ) (t : ℕ×ℕ×ℕ) => (p.1,p.2,t.1,t.2.1,t.2.2)) hc.1 hc.2)
  · rintro ⟨⟨u,v⟩,⟨U,V⟩,⟨x,y,z⟩,⟨X,Y,Z⟩,hu,hU,ha,hb,hd⟩
    refine ⟨(u,v,x,y,z),(U,V,X,Y,Z),⟨hu,?_⟩,⟨hU,?_⟩,?_⟩
    · simpa only [add_assoc] using ha
    · simpa only [add_assoc] using hb
    · intro he
      rcases hd with hh|hh
      · exact hh (congrArg (fun w : ℕ×ℕ×ℕ×ℕ×ℕ => (w.1,w.2.1)) he)
      · exact hh (congrArg (fun w : ℕ×ℕ×ℕ×ℕ×ℕ => w.2.2) he)

/-- This covers every translate by a sum of two distinct twelfth powers,
including the translate by one in Vaughan's ternary problem. -/
theorem swap_four_six (u v y i j : ℕ) (hu : 0<u) (hij : i<j) :
    1<a (u^2+v^3+y^5+i^12+j^12) := by
  apply (classification _).2
  refine ⟨(u,v),(u,v),(i^3,y,j^2),(j^3,y,i^2),hu,hu,?_,?_,Or.inr ?_⟩
  · dsimp; ring
  · dsimp; ring
  intro eq
  exact (Nat.pow_lt_pow_left hij (by decide : 3≠0)).ne (congrArg Prod.fst eq)

/-- The translate by one in Roth's ternary problem also works. -/
theorem swap_five_six (u v x : ℕ) (hu : 0<u) : 1<a (u^2+v^3+x^4+1) := by
  apply (classification _).2
  refine ⟨(u,v),(u,v),(x,1,0),(x,0,1),hu,hu,?_,?_,Or.inr ?_⟩
  · dsimp; ring
  · dsimp; ring
  intro eq
  exact (by decide : (1:ℕ)≠0) (congrArg (fun t : ℕ×ℕ×ℕ => t.2.1) eq)

open scoped Classical

/-- Bound the number of exceptions by the intersection of two independent
ternary exceptional sets. Both estimates in the literature therefore apply
to this five-power question, without an independence assumption. -/
theorem exceptional_count (N : ℕ) :
    ((Finset.range (N+1)).filter (fun n => 0<n ∧ a n≤1)).card ≤
    ((Finset.range N).filter (fun m =>
      (¬∃ u v x : ℕ, 0<u ∧ u^2+v^3+x^4=m) ∧
      (¬∃ u v y : ℕ, 0<u ∧ u^2+v^3+y^5=m))).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun n : ℕ => n-1)
  · intro n hn
    obtain ⟨range,hpos,hsmall⟩ := Finset.mem_filter.mp hn
    have hn' := Finset.mem_range.mp range
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change n-1<N; omega),?_,?_⟩
    · rintro ⟨u,v,x,hu,he⟩
      change u^2+v^3+x^4=n-1 at he
      have h := swap_five_six u v x hu
      have hn : u^2+v^3+x^4+1=n := by omega
      rw [hn] at h
      omega
    · rintro ⟨u,v,y,hu,he⟩
      change u^2+v^3+y^5=n-1 at he
      have h := swap_four_six u v y 0 1 hu (by decide)
      simp only [zero_pow (by decide : 12≠0),one_pow,add_zero] at h
      have hn : u^2+v^3+y^5+1=n := by omega
      rw [hn] at h
      omega
  · intro n hn m hm eq
    have nh := (Finset.mem_filter.mp hn).2.1
    have mh := (Finset.mem_filter.mp hm).2.1
    change n-1=m-1 at eq
    omega

theorem main : H1 → H2 → OMA.R_oeis_a271365_R1.H2 := by
  intro residual count n hn
  let S (p : ℕ×ℕ) := p.1^2+p.2^3
  let T (t : ℕ×ℕ×ℕ) := t.1^4+t.2.1^5+t.2.2^6
  have hm : 1<a n := by
    apply (count n).2
    by_cases singles : ∀ p, 0<p.1 → ∀ t t', S p+T t=n → S p+T t'=n → t=t'
    · obtain ⟨p,q,ne,hp,hq,⟨t,ht⟩,⟨s,hs⟩⟩ := residual n hn singles
      exact ⟨p,q,t,s,hp,hq,ht,hs,Or.inl ne⟩
    · push Not at singles
      obtain ⟨p,hp,t,s,ht,hs,ne⟩ := singles
      exact ⟨p,p,t,s,hp,hp,ht,hs,Or.inr ne⟩
  exact ⟨by omega,fun h => by omega⟩

/-- No strengthening has been introduced on the residual indices. -/
theorem residual_necessary (whole : OMA.R_oeis_a271365_R1.H2) : H1 := by
  intro n hn S T singles
  obtain ⟨hp,he⟩:=whole n hn
  have hm : 1<a n := by
    by_contra! h
    have mem:=he (by omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  obtain ⟨p,q,t,s,hp,hq,ht,hs,hd⟩:=(classification n).1 hm
  refine ⟨p,q,?_,hp,hq,⟨t,ht⟩,⟨s,hs⟩⟩
  intro eq
  subst q
  rcases hd with hd|hd
  · exact hd rfl
  · exact hd (singles p hp t s ht hs)

end OMA.R_oeis_a271365_R1_H2_R1
