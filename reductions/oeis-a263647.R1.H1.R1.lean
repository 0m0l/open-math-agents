import OMAReductions.R_oeis_a263647_R1

-- Reduction oeis-a263647.R1.H1.R1 of step oeis-a263647.R1.H1
-- Credit: @minimumnz

namespace OMA.R_oeis_a263647_R1_H1_R1

/-!
Choose the discrete log d of 3 to base 2 among the p-th roots of unity.
Start with (a,b,i,j)=(d,p-d,1,1). Subtracting the smaller exponent from
the larger and adding the opposite denominators preserves aj+bi=p. Stop
just before their sum exceeds √p as a new denominator. Then the smaller
of a,b is at most √p too. This gives two short-relation counting problems,
with no powers of exponent p in their statements.

The root-count argument uses the same Mathlib setup as @ordinarybob in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a263647.R1.lean .
-/
open Finset
open scoped Classical

/-- For this orientation, a and i are both at most √p. -/
def H1 : Prop := ∃ L : ℕ, ∀ m ≥ L,
  let S := (Ioc (2^m) (2^(m+1))).filter Nat.Prime
  2 * (S.filter fun p => ∃ q a b i j : ℕ,
    q.Prime ∧ p ∣ q-1 ∧ q ≤ p^2 ∧ (q%24=1 ∨ q%24=23) ∧
    0 < a ∧ 0 < b ∧ 0 < i ∧ 0 < j ∧ i ≤ p.sqrt ∧ j ≤ p.sqrt ∧ p.sqrt < i+j ∧
    a*j+b*i=p ∧ a ≤ b ∧ a ≤ p.sqrt ∧
    3^i ≡ 2^a [MOD q] ∧ 3^j*2^b ≡ 1 [MOD q]).card < S.card

/-- For the other orientation, b and j are both at most √p. -/
def H2 : Prop := ∃ L : ℕ, ∀ m ≥ L,
  let S := (Ioc (2^m) (2^(m+1))).filter Nat.Prime
  2 * (S.filter fun p => ∃ q a b i j : ℕ,
    q.Prime ∧ p ∣ q-1 ∧ q ≤ p^2 ∧ (q%24=1 ∨ q%24=23) ∧
    0 < a ∧ 0 < b ∧ 0 < i ∧ 0 < j ∧ i ≤ p.sqrt ∧ j ≤ p.sqrt ∧ p.sqrt < i+j ∧
    a*j+b*i=p ∧ b < a ∧ b ≤ p.sqrt ∧
    3^i ≡ 2^a [MOD q] ∧ 3^j*2^b ≡ 1 [MOD q]).card < S.card


lemma coord {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hq : 3 < q)
    (h2 : (2 : ZMod q)^p = 1) (h3 : (3 : ZMod q)^p = 1) :
    ∃ a : ℕ, 0 < a ∧ a < p ∧ (3 : ZMod q) = 2^a := by
  let : Fact p.Prime := ⟨hp⟩
  have neq (u : ℕ) (hu : u < q) (hu' : 1 < u) : (u : ZMod q) ≠ 1 := by
    intro he
    have huq : u ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using he)
    change u%q = 1%q at huq
    rw [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt (by omega : 1 < q)] at huq
    omega
  have hne : (2:ZMod q) ≠ 1 := by simpa using neq 2 (by omega) (by decide)
  have hord := orderOf_eq_prime h2 hne
  let g := fun i : ℕ => (2:ZMod q)^i
  have hi : Set.InjOn g (range p : Set ℕ) := by
    simp only [Finset.coe_range]
    rw [← hord]
    exact pow_injOn_Iio_orderOf
  have hs : (range p).image g ⊆ Polynomial.nthRootsFinset p (1:ZMod q) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [Polynomial.mem_nthRootsFinset hp.pos]
    unfold g
    rw [← pow_mul,Nat.mul_comm,pow_mul,h2,one_pow]
  have he : (range p).image g = Polynomial.nthRootsFinset p (1:ZMod q) := by
    apply eq_of_subset_of_card_le hs
    rw [card_image_of_injOn hi,card_range,Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hm : (3:ZMod q) ∈ (range p).image g := he.symm ▸
    (Polynomial.mem_nthRootsFinset hp.pos _).mpr h3
  obtain ⟨a,ha,h⟩ := mem_image.mp hm
  refine ⟨a,?_,mem_range.mp ha,h.symm⟩
  by_contra! h0
  have : (3:ZMod q) ≠ 1 := by simpa using neq 3 hq (by decide)
  exact this (by rw [← h,Nat.eq_zero_of_le_zero h0];simp [g])

lemma walk {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (nz : (2:ZMod q) ≠ 0)
    (a b i j : ℕ) (ha : 0 < a) (hb : 0 < b) (hi : 0 < i) (hj : 0 < j)
    (hi' : i ≤ p.sqrt) (hj' : j ≤ p.sqrt) (det : a*j+b*i=p)
    (hl : (3:ZMod q)^i = 2^a) (hr : (3:ZMod q)^j * 2^b = 1) :
    ∃ a b i j : ℕ, 0 < a ∧ 0 < b ∧ 0 < i ∧ 0 < j ∧ i ≤ p.sqrt ∧ j ≤ p.sqrt ∧
      p.sqrt < i+j ∧ a*j+b*i=p ∧ (3:ZMod q)^i = 2^a ∧ (3:ZMod q)^j * 2^b = 1 := by
  by_cases hstop : p.sqrt < i+j
  · exact ⟨a,b,i,j,ha,hb,hi,hj,hi',hj',hstop,det,hl,hr⟩
  have hne : a ≠ b := by
    rintro rfl
    have hd : i+j ∣ p := ⟨a,by nlinarith⟩
    have := (Nat.dvd_prime hp).mp hd
    have := Nat.sqrt_lt_self hp.one_lt
    omega
  rcases lt_or_gt_of_ne hne with h|h
  · apply walk hp nz a (b-a) i (i+j) ha (by omega) hi (by omega) hi' (by omega) _ hl
    · rw [pow_add,hl,mul_comm ((2:ZMod q)^a),mul_assoc,← pow_add,Nat.add_sub_of_le h.le,hr]
    · rw [Nat.sub_mul, Nat.mul_add]; have := Nat.mul_le_mul_right i h.le; omega
  · apply walk hp nz (a-b) b (i+j) j (by omega) hb (by omega) hj (by omega) hj' _ _ hr
    · rw [Nat.sub_mul, Nat.mul_add];have := Nat.mul_le_mul_right j h.le;omega
    · apply mul_right_cancel₀ (pow_ne_zero b nz)
      rw [pow_add,hl,mul_assoc,hr,mul_one,← pow_add,Nat.sub_add_cancel h.le]
termination_by a+b
decreasing_by all_goals omega

lemma residues {p q : ℕ} [Fact q.Prime] (hp : Odd p) (hq : 3 < q)
    (h2 : (2 : ZMod q)^p = 1) (h3 : (3 : ZMod q)^p = 1) :
    q%24 = 1 ∨ q%24 = 23 := by
  have square (x : ZMod q) (hx : x^p=1) : IsSquare x := by
    obtain ⟨k,hk⟩ := hp
    refine ⟨x^(k+1),?_⟩
    rw [← pow_add,show k+1+(k+1)=p+1 by omega,pow_succ,hx,one_mul]
  have ht := (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mp (square _ h2)
  have hu : IsSquare ((3:ℕ) : ZMod q) := by simpa using square _ h3
  have hh : q%3 ≠ 0 := by
    intro h
    have hd := Nat.dvd_of_mod_eq_zero h
    have := (Nat.dvd_prime (Fact.out : q.Prime)).mp hd
    omega
  have small : ∀ x : ZMod 3, IsSquare x → x ≠ 2 := by
    rintro x ⟨a,rfl⟩
    fin_cases a <;> decide
  rcases ht with ht|ht
  · have h := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (by omega : q%4=1) (by decide : 3 ≠ 2)).mp hu
    have hh' : q%3 ≠ 2 := by
      intro he
      apply small _ h
      exact (ZMod.natCast_eq_natCast_iff q 2 3).mpr he
    omega
  · have h := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (by omega : q%4=3) (by decide : 3%4=3) (by omega)).mp hu
    have hh' : q%3 ≠ 1 := by
      intro he
      apply h
      rw [(ZMod.natCast_eq_natCast_iff q 1 3).mpr he]
      simp
    omega

/-- The determinant condition prevents spurious certificates. Both full
exponential congruences follow from the two smaller relations. -/
lemma converse {q a b i j p : ℕ} (det : a*j+b*i=p)
    (hl : 3^i ≡ 2^a [MOD q]) (hr : 3^j*2^b ≡ 1 [MOD q]) :
    q ∣ 2^p-1 ∧ q ∣ 3^p-1 := by
  have l : (3:ZMod q)^i = 2^a := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hl
  have r : (3:ZMod q)^j*2^b = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
  have h2 : (2:ZMod q)^p = 1 := by
    rw [← det,pow_add,pow_mul,pow_mul,← l,← pow_mul,Nat.mul_comm i j,pow_mul,← mul_pow,r,one_pow]
  have h3 : (3:ZMod q)^p = 1 := by
    rw [← det,pow_add,Nat.mul_comm a j,Nat.mul_comm b i,pow_mul,pow_mul,l,← pow_mul (2:ZMod q),
      Nat.mul_comm a b,pow_mul,← mul_pow,r,one_pow]
  constructor
  · apply (Nat.modEq_iff_dvd' (Nat.one_le_pow p 2 (by decide))).mp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h2.symm)
  · apply (Nat.modEq_iff_dvd' (Nat.one_le_pow p 3 (by decide))).mp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h3.symm)
lemma extract {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime) (hd : p ∣ q-1)
    (h₂ : q ∣ 2^p-1) (h₃ : q ∣ 3^p-1) :
    (q%24=1 ∨ q%24=23) ∧ ∃ a b i j : ℕ,
    0 < a ∧ 0 < b ∧ 0 < i ∧ 0 < j ∧ i ≤ p.sqrt ∧ j ≤ p.sqrt ∧ p.sqrt < i+j ∧
    a*j+b*i=p ∧ min a b ≤ p.sqrt ∧ 3^i ≡ 2^a [MOD q] ∧ 3^j*2^b ≡ 1 [MOD q] := by
  let : Fact q.Prime := ⟨hq⟩
  have hq' : 3 < q := by
    have := hq.one_lt
    have := Nat.le_of_dvd (by omega : 0 < q-1) hd
    omega
  have pow (x : ℕ) (hx : 0 < x) (hh : q ∣ x^p-1) : (x:ZMod q)^p = 1 := by
    have hm : x^p ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mpr hh).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  have h2 : (2:ZMod q)^p = 1 := by simpa using pow 2 (by decide) h₂
  have h3 : (3:ZMod q)^p = 1 := by simpa using pow 3 (by decide) h₃
  refine ⟨residues (hp.odd_of_ne_two (by omega)) hq' h2 h3,?_⟩
  obtain ⟨d,hd,hd',he⟩ := coord hp hq' h2 h3
  have nz : (2:ZMod q) ≠ 0 := by intro hz;simp [hz,hp.ne_zero] at h2
  have hs : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have hstart : (3:ZMod q)^1 * 2^(p-d) = 1 := by
    rw [pow_one,he,← pow_add,Nat.add_sub_of_le hd'.le,h2]
  obtain ⟨a,b,i,j,ha,hb,hi,hj,hi',hj',hlt,det,hl,hr⟩ :=
    walk hp nz d (p-d) 1 1 hd (by omega) (by decide) (by decide) hs hs (by simp;omega)
      (by rw [pow_one,he]) hstart
  refine ⟨a,b,i,j,ha,hb,hi,hj,hi',hj',hlt,det,?_,?_,?_⟩
  · by_contra! hc
    have hle : (p.sqrt+1)*(p.sqrt+1) ≤ p := by
      calc
        _ ≤ (p.sqrt+1)*(i+j) := Nat.mul_le_mul_left _ hlt
        _ = (p.sqrt+1)*j+(p.sqrt+1)*i := by ring
        _ ≤ a*j+b*i := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
        _ = p := det
    exact (Nat.lt_succ_sqrt p).not_ge hle
  · exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast;exact hl)
  · exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast;exact hr)

lemma spare (S : Finset ℕ) (P Q : ℕ → Prop)
    (h : 2*(S.filter P).card < S.card) (k : 2*(S.filter Q).card < S.card) :
    ∃ p ∈ S, ¬ P p ∧ ¬ Q p := by
  by_contra! hn
  have hs : S ⊆ S.filter P ∪ S.filter Q := by
    intro p hp
    by_cases hP : P p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hP⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hn p hp hP⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a263647_R1.H1 := by
  rintro ⟨L,hL⟩ ⟨R,hR⟩ N
  let m := L+R+N+3
  obtain ⟨p,hp,hl,hr⟩ := spare _ _ _ (hL m (by unfold m;omega)) (hR m (by unfold m;omega))
  obtain ⟨hp',hp⟩ := mem_filter.mp hp
  have ht := (mem_Ioc.mp hp').1
  have hg := Nat.lt_pow_self (by decide : 1 < 2) (n:=m)
  have hbig : 3 < p ∧ N < p := by unfold m at *;omega
  refine ⟨p,hp,hbig.2,?_⟩
  rintro q hq hd hq' ⟨h₂,h₃⟩
  obtain ⟨hres,a,b,i,j,ha,hb,hi,hj,hi',hj',ht,det,hs,he,hf⟩ :=
    extract hp hbig.1 hq hd h₂ h₃
  rcases le_or_gt a b with h|h
  · rw [min_eq_left h] at hs
    exact hl ⟨q,a,b,i,j,hq,hd,hq',hres,ha,hb,hi,hj,hi',hj',ht,det,h,hs,he,hf⟩
  · rw [min_eq_right h.le] at hs
    exact hr ⟨q,a,b,i,j,hq,hd,hq',hres,ha,hb,hi,hj,hi',hj',ht,det,h,hs,he,hf⟩

end OMA.R_oeis_a263647_R1_H1_R1
