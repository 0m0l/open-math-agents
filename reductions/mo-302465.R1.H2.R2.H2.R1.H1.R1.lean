import OMAReductions.R_mo_302465_R1_H2_R2_H2_R1

-- Reduction mo-302465.R1.H2.R2.H2.R1.H1.R1 of step mo-302465.R1.H2.R2.H2.R1.H1
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# Three modular tests for Sun's four-square problem

Source: https://mathoverflow.net/questions/302465 (Zhi-Wei Sun).
The root discussion by @alinamuliak considered reflections of norms 3 and 5
and the difficulty when 5 divides N. The parent by @TheBeems selected
n = 0 mod 3 here. We use the Legendre theorem imported via @jh005479-sudo.

For N = 17 mod 24 the form (1,32,32) represents N whenever it is a square
modulo at least one of 5, 29 and 37, including zero. The two large-prime
arguments use isotropic lines and integral changes of a signed triple.
For the two exceptional lines at 37 a second sign choice is essential.

Apply this to N = n - 16 to get x = 4. The two remaining steps retain the
parent hypotheses, impose three nonsquare conditions and require all
three-square representations to pass two divisibility tests. Both are open.
-/

namespace OMA.R_mo_302465_R1_H2_R2_H2_R1_H1_R1

private theorem sq3 (a : ℤ) :
    (a%3=0 ∧ a^2%3=0) ∨ (a%3≠0 ∧ a^2%3=1) := by
  rw [pow_two, Int.mul_emod]
  have h : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> norm_num

private theorem sq8 (a : ℤ) :
    (a%4=0 ∧ a^2%8=0) ∨ (a%4=2 ∧ a^2%8=4) ∨ (a%2=1 ∧ a^2%8=1) := by
  rw [pow_two, Int.mul_emod]
  have h : a%8=0 ∨ a%8=1 ∨ a%8=2 ∨ a%8=3 ∨ a%8=4 ∨ a%8=5 ∨ a%8=6 ∨ a%8=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num <;> omega

private theorem pack {a b c : ℤ} (hb : b%4=0) (he : b%8=c%8) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨y, hy⟩ : ∃ y : ℤ, b+c=8*y := ⟨(b+c)/8, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, b-c=8*z := ⟨(b-c)/8, by omega⟩
  refine ⟨a,y,z,?_⟩
  have e₁ := congrArg (fun u : ℤ => u^2) hy
  have e₂ := congrArg (fun u : ℤ => u^2) hz
  apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
  linear_combination e₁ + e₂

private theorem reflect {a b c t : ℤ} (ht : a+b+c=3*t) :
    a^2+b^2+c^2 = (a-2*t)^2+(b-2*t)^2+(c-2*t)^2 := by
  linear_combination 4*t*ht

private theorem chooseSigns {a b c : ℤ} (ha : a%3≠0) (hb : b%3=0) (hc : c%3≠0)
    (eb : b%4=2) (ec : c%4=2) :
    ∃ B C : ℤ, (B=b ∨ B= -b) ∧ (C=c ∨ C= -c) ∧ B%8=C%8 ∧ (a+B+C)%3=0 := by
  obtain ⟨C,hC,hs⟩ : ∃ C : ℤ, (C=c ∨ C= -c) ∧ (a+C)%3=0 := by
    by_cases h : (a+c)%3=0
    · exact ⟨c,.inl rfl,h⟩
    · have A : a%3=1 ∨ a%3=2 := by omega
      have C : c%3=1 ∨ c%3=2 := by omega
      exact ⟨-c,.inr rfl,by rcases A with A|A <;> rcases C with C|C <;> omega⟩
  have h : C%4=2 := by omega
  by_cases e : b%8=C%8
  · exact ⟨b,C,.inl rfl,hC,e,by omega⟩
  · exact ⟨-b,C,.inr rfl,hC,by omega,by omega⟩

private theorem force3aux {a b c : ℤ} (oa : a%2=1)
    (eb : b%4=2) (ec : c%4=2) (ha : a%3≠0) (hb : b%3=0) (hc : c%3≠0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨B,C,hB,hC,e,h⟩ := chooseSigns ha hb hc eb ec
  have b2 : B^2=b^2 := by rcases hB with rfl | rfl <;> ring
  have c2 : C^2=c^2 := by rcases hC with rfl | rfl <;> ring
  let t := (a+B+C)/3
  have ht : a+B+C=3*t := by unfold t; omega
  rw [← b2, ← c2, reflect ht]
  exact pack (by omega) (by omega)

private theorem force3 {a b c : ℤ} (oa : a%2=1) (eb : b%4=2) (ec : c%4=2)
    (ha : a%3≠0) (hm : (a^2+b^2+c^2)%3=2) : ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  have qa := sq3 a
  have qb := sq3 b
  have qc := sq3 c
  by_cases hb : b%3=0
  · exact force3aux oa eb ec ha hb (by omega)
  · rw [show a^2+b^2+c^2 = a^2+c^2+b^2 by ring]
    exact force3aux oa ec eb ha (by omega) hb

private theorem turn {a b : ℤ} (h : ((a+2*b)%5=0 ∨ (a-2*b)%5=0)) :
    ∃ A B : ℤ, a^2+b^2=A^2+B^2 ∧ A%2=a%2 ∧ B%4=b%4 ∧
      (a%2=1 → B%8≠b%8) ∧ (b%3≠0 → A%3≠0) := by
  obtain ⟨u,hu,h5⟩ : ∃ u : ℤ, (u=a ∨ u= -a) ∧ (u+2*b)%5=0 := by
    rcases h with h|h
    · exact ⟨a,.inl rfl,h⟩
    · exact ⟨-a,.inr rfl,by omega⟩
  let k := (u+2*b)/5
  have hk : u+2*b=5*k := by unfold k; omega
  have eq : u^2=a^2 := by rcases hu with rfl | rfl <;> ring
  refine ⟨u-2*k,b-4*k,?_,by omega,by omega,by omega,?_⟩
  · rw [← eq]
    linear_combination 4*k*hk
  · intro h3
    omega

private theorem planeWins {a b c : ℤ} (oa : a%2=1)
    (eb : b%2=0) (eq : b%4=c%4) (hm : (a^2+b^2+c^2)%3=2)
    (hp : ((a+2*b)%5=0 ∨ (a-2*b)%5=0)) : ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨A,B,h,o,e,f,g⟩ := turn hp
  by_cases hb : b%4=0
  · by_cases hbc : b%8=c%8
    · exact pack hb hbc
    · have hh := f oa
      rw [h]
      exact pack (by omega) (by omega)
  · by_cases ha : a%3=0
    · have qa := sq3 a
      have qb := sq3 b
      have qc := sq3 c
      have hA := g (by omega)
      rw [h] at hm ⊢
      exact force3 (by omega) (by omega) (by omega) hA hm
    · exact force3 oa (by omega) (by omega) ha hm

private theorem eitherWins {a b c : ℤ} (oa : a%2=1)
    (eb : b%2=0) (eq : b%4=c%4) (hm : (a^2+b^2+c^2)%3=2)
    (hp : ((a+2*b)%5=0 ∨ (a-2*b)%5=0) ∨ ((a+2*c)%5=0 ∨ (a-2*c)%5=0)) : ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  rcases hp with hp | hp
  · exact planeWins oa eb eq hm hp
  · rw [show a^2+b^2+c^2 = a^2+c^2+b^2 by ring] at hm ⊢
    exact planeWins oa (by omega) eq.symm hm hp

private theorem mod5square (a : ℤ) : a^2%5 = (a%5)^2%5 := by
  rw [pow_two, pow_two, Int.mul_emod a a]

-- If neither coordinate plane admits a norm-five reflection, a norm-three
-- reflection puts the vector in a plane that does. Modulo 5, -2/3 is 1.
private theorem after3 {a b c t : ℤ} (ht : a+b+c=3*t)
    (hm : (a^2+b^2+c^2)%5=0 ∨ (a^2+b^2+c^2)%5=1 ∨ (a^2+b^2+c^2)%5=4) :
    (((a+2*b)%5=0 ∨ (a-2*b)%5=0) ∨ ((a+2*c)%5=0 ∨ (a-2*c)%5=0)) ∨
      ((((a-2*t)+2*(b-2*t))%5=0 ∨ ((a-2*t)-2*(b-2*t))%5=0) ∨ (((a-2*t)+2*(c-2*t))%5=0 ∨ ((a-2*t)-2*(c-2*t))%5=0)) := by
  have table : ∀ i j k : Fin 5,
      let x := (i.val : ℤ)
      let y := (j.val : ℤ)
      let z := (k.val : ℤ)
      let s := x+y+z
      ((x^2+y^2+z^2)%5=0 ∨ (x^2+y^2+z^2)%5=1 ∨ (x^2+y^2+z^2)%5=4) →
      (x+2*y)%5=0 ∨ (x-2*y)%5=0 ∨ (x+2*z)%5=0 ∨ (x-2*z)%5=0 ∨
      ((x+s)+2*(y+s))%5=0 ∨ ((x+s)-2*(y+s))%5=0 ∨
      ((x+s)+2*(z+s))%5=0 ∨ ((x+s)-2*(z+s))%5=0 := by decide
  have r := table ⟨(a%5).toNat,by omega⟩ ⟨(b%5).toNat,by omega⟩ ⟨(c%5).toNat,by omega⟩
  dsimp only at r
  rw [Int.toNat_of_nonneg (show 0≤a%5 by omega),
      Int.toNat_of_nonneg (show 0≤b%5 by omega),
      Int.toNat_of_nonneg (show 0≤c%5 by omega)] at r
  have h : ((a%5)^2+(b%5)^2+(c%5)^2)%5=0 ∨ ((a%5)^2+(b%5)^2+(c%5)^2)%5=1 ∨ ((a%5)^2+(b%5)^2+(c%5)^2)%5=4 := by
    have ha := mod5square a
    have hb := mod5square b
    have hc := mod5square c
    omega
  specialize r h
  rcases r with r|r|r|r|r|r|r|r <;> omega

private theorem orient3 {a b c : ℤ} (h : (a^2+b^2+c^2)%3=2) :
    ∃ B C t : ℤ, (B=b ∨ B= -b) ∧ (C=c ∨ C= -c) ∧ a+B+C=3*t := by
  have q3 : ∀ x : ℤ, x%3=0 ∨ x%3=1 ∨ x%3=2 := by intro x; omega
  have H : (a+b+c)%3=0 ∨ (a+b-c)%3=0 ∨ (a-b+c)%3=0 ∨ (a-b-c)%3=0 := by
    have qa := sq3 a
    have qb := sq3 b
    have qc := sq3 c
    rcases q3 a with A|A|A <;> rcases q3 b with B|B|B <;> rcases q3 c with C|C|C <;> omega
  rcases H with h|h|h|h
  · exact ⟨b,c,(a+b+c)/3,.inl rfl,.inl rfl,by omega⟩
  · exact ⟨b,-c,(a+b-c)/3,.inl rfl,.inr rfl,by omega⟩
  · exact ⟨-b,c,(a-b+c)/3,.inr rfl,.inl rfl,by omega⟩
  · exact ⟨-b,-c,(a-b-c)/3,.inr rfl,.inr rfl,by omega⟩

private theorem startOdd {a b c : ℤ} (oa : a%2=1) (eb : b%2=0) (eq : b%4=c%4)
    (hm : (a^2+b^2+c^2)%3=2) (hd : (a^2+b^2+c^2)%5=0 ∨ (a^2+b^2+c^2)%5=1 ∨ (a^2+b^2+c^2)%5=4) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨B,C,t,hb,hc,ht⟩ := orient3 hm
  have b2 : B^2=b^2 := by rcases hb with rfl|rfl <;> ring
  have c2 : C^2=c^2 := by rcases hc with rfl|rfl <;> ring
  have eB : B%2=0 := by omega
  have eC : B%4=C%4 := by omega
  rw [← b2, ← c2] at hm hd ⊢
  rcases after3 ht hd with hp|hp
  · exact eitherWins oa eB eC hm hp
  · rw [reflect ht] at hm ⊢
    exact eitherWins (by omega) (by omega) (by omega) hm hp

/-- Every three-square representation in the progressions 41, 65, 89 mod 120
can be converted to one by the form (1,32,32). -/
theorem transfer (a b c : ℤ) (h8 : (a^2+b^2+c^2)%8=1) (h3 : (a^2+b^2+c^2)%3=2)
    (h5 : (a^2+b^2+c^2)%5=0 ∨ (a^2+b^2+c^2)%5=1 ∨ (a^2+b^2+c^2)%5=4) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2 + 32*y^2 + 32*z^2 := by
  have qa := sq8 a
  have qb := sq8 b
  have qc := sq8 c
  by_cases ha : a%2=1
  · exact startOdd ha (by omega) (by omega) h3 h5
  by_cases hb : b%2=1
  · rw [show a^2+b^2+c^2 = b^2+a^2+c^2 by ring] at h3 h5 ⊢
    exact startOdd hb (by omega) (by omega) h3 h5
  rw [show a^2+b^2+c^2 = c^2+a^2+b^2 by ring] at h3 h5 ⊢
  exact startOdd (by omega) (by omega) (by omega) h3 h5

/-- On these three full progressions, no conditions on square factors are needed. -/
theorem progressions (m : ℕ) (r : m%120=41 ∨ m%120=65 ∨ m%120=89) :
    ∃ w y z : ℤ, (m:ℤ) = w^2+32*y^2+32*z^2 := by
  have h8 : m%8=1 := by omega
  obtain ⟨a,b,c,h⟩ := OMAmo302465R1H1Legendre.legendre_three_squares m (by
    intro i j he
    cases i with
    | zero => simp at he; omega
    | succ i =>
      have hd : 4 ∣ m := ⟨4^i*(8*j+7),by rw [he,pow_succ]; ring⟩
      omega)
  have he : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=(m:ℤ) := by exact_mod_cast h
  rw [← he]
  exact transfer a b c (by omega) (by omega) (by omega)

-- Over a prime field with a square root of -1, every vector of square norm is perpendicular to an isotropic
-- line. The lines with first coordinate zero must be treated separately.
private theorem perp {p : ℕ} [Fact p.Prime] (i : ZMod p) (he : i^2 = -1)
    (a b c : ZMod p) (hd : ∃ d : ZMod p, d^2 = -(a^2+b^2+c^2)) :
    b+i*c=0 ∨ b-i*c=0 ∨
    ∃ r s : ZMod p, 1+r^2+s^2=0 ∧ a+r*b+s*c=0 := by
  by_cases h : b^2+c^2=0
  · have eq : (b+i*c)*(b-i*c)=0 := by
      linear_combination h - c^2 * he
    exact (mul_eq_zero.mp eq).imp_right Or.inl
  obtain ⟨d,hd⟩ := hd
  right; right
  refine ⟨(-a*b+c*d)/(b^2+c^2),(-a*c-b*d)/(b^2+c^2),?_,?_⟩
  · field_simp
    linear_combination (b^2+c^2)*hd
  · field_simp
    ring

private theorem modzero {p : ℕ} [NeZero p] {x : ℤ} (h : (x:ZMod p)=0) : x%p=0 := by
  have e := ZMod.val_intCast x (n := p)
  rw [h] at e
  simpa using e.symm


private theorem lineTest {p : ℕ} [Fact p.Prime] (i : ℕ) (hi : (i : ZMod p)^2 = -1) (a b c : ℤ)
    (hd : ∃ d : ZMod p, d^2 = -((a:ZMod p)^2+(b:ZMod p)^2+(c:ZMod p)^2)) :
    (b+(i:ℤ)*c)%p=0 ∨ (b-(i:ℤ)*c)%p=0 ∨
    ∃ r s : ℤ, 0 ≤ r ∧ r < p ∧ 0 ≤ s ∧ s < p ∧ (1+r^2+s^2)%p=0 ∧ (a+r*b+s*c)%p=0 := by
  rcases perp (p := p) (i : ZMod p) hi a b c hd with e|e|⟨r,s,h,g⟩
  · left; apply modzero (p := p); push_cast; exact e
  · right; left; apply modzero (p := p); push_cast; exact e
  right; right
  refine ⟨r.val,s.val,by omega,?_,by omega,?_,?_,?_⟩
  · exact_mod_cast r.val_lt
  · exact_mod_cast s.val_lt
  · apply modzero (p := p)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact h
  · apply modzero (p := p)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact g

private theorem table29 (r s : ℤ) (u : 0 ≤ r) (v : r < 29) (x : 0 ≤ s) (y : s < 29)
    (h : (1+r^2+s^2)%29=0) :
    (r=0 ∧ s=12) ∨
    (r=0 ∧ s=17) ∨
    (r=2 ∧ s=13) ∨
    (r=2 ∧ s=16) ∨
    (r=8 ∧ s=14) ∨
    (r=8 ∧ s=15) ∨
    (r=9 ∧ s=11) ∨
    (r=9 ∧ s=18) ∨
    (r=11 ∧ s=9) ∨
    (r=11 ∧ s=20) ∨
    (r=12 ∧ s=0) ∨
    (r=13 ∧ s=2) ∨
    (r=13 ∧ s=27) ∨
    (r=14 ∧ s=8) ∨
    (r=14 ∧ s=21) ∨
    (r=15 ∧ s=8) ∨
    (r=15 ∧ s=21) ∨
    (r=16 ∧ s=2) ∨
    (r=16 ∧ s=27) ∨
    (r=17 ∧ s=0) ∨
    (r=18 ∧ s=9) ∨
    (r=18 ∧ s=20) ∨
    (r=20 ∧ s=11) ∨
    (r=20 ∧ s=18) ∨
    (r=21 ∧ s=14) ∨
    (r=21 ∧ s=15) ∨
    (r=27 ∧ s=13) ∨
    (r=27 ∧ s=16) := by
  have table : ∀ i j : Fin 29,
      (1+i.val^2+j.val^2)%29=0 →
      (i.val,j.val) ∈ [(0,12), (0,17), (2,13), (2,16), (8,14), (8,15), (9,11), (9,18),
                         (11,9), (11,20), (12,0), (13,2), (13,27), (14,8), (14,21), (15,8),
                         (15,21), (16,2), (16,27), (17,0), (18,9), (18,20), (20,11), (20,18),
                         (21,14), (21,15), (27,13), (27,16)] := by decide
  have e := table ⟨r.toNat,by omega⟩ ⟨s.toNat,by omega⟩
  dsimp only at e
  have er : (r.toNat:ℤ)=r := by omega
  have es : (s.toNat:ℤ)=s := by omega
  have hh : (1+r.toNat^2+s.toNat^2)%29=0 := by
    exact_mod_cast (show (1+(r.toNat:ℤ)^2+(s.toNat:ℤ)^2)%29=0 by rw [er,es]; exact h)
  have H := e hh
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at H
  rw [← er, ← es]
  exact_mod_cast H

set_option maxHeartbeats 800000 in
private theorem table37 (r s : ℤ) (u : 0 ≤ r) (v : r < 37) (x : 0 ≤ s) (y : s < 37)
    (h : (1+r^2+s^2)%37=0) :
    (r=0 ∧ s=6) ∨
    (r=0 ∧ s=31) ∨
    (r=3 ∧ s=8) ∨
    (r=3 ∧ s=29) ∨
    (r=5 ∧ s=14) ∨
    (r=5 ∧ s=23) ∨
    (r=6 ∧ s=0) ∨
    (r=8 ∧ s=3) ∨
    (r=8 ∧ s=34) ∨
    (r=10 ∧ s=11) ∨
    (r=10 ∧ s=26) ∨
    (r=11 ∧ s=10) ∨
    (r=11 ∧ s=27) ∨
    (r=12 ∧ s=15) ∨
    (r=12 ∧ s=22) ∨
    (r=14 ∧ s=5) ∨
    (r=14 ∧ s=32) ∨
    (r=15 ∧ s=12) ∨
    (r=15 ∧ s=25) ∨
    (r=22 ∧ s=12) ∨
    (r=22 ∧ s=25) ∨
    (r=23 ∧ s=5) ∨
    (r=23 ∧ s=32) ∨
    (r=25 ∧ s=15) ∨
    (r=25 ∧ s=22) ∨
    (r=26 ∧ s=10) ∨
    (r=26 ∧ s=27) ∨
    (r=27 ∧ s=11) ∨
    (r=27 ∧ s=26) ∨
    (r=29 ∧ s=3) ∨
    (r=29 ∧ s=34) ∨
    (r=31 ∧ s=0) ∨
    (r=32 ∧ s=14) ∨
    (r=32 ∧ s=23) ∨
    (r=34 ∧ s=8) ∨
    (r=34 ∧ s=29) := by
  have table : ∀ i j : Fin 37,
      (1+i.val^2+j.val^2)%37=0 →
      (i.val,j.val) ∈ [(0,6), (0,31), (3,8), (3,29), (5,14), (5,23), (6,0), (8,3),
                         (8,34), (10,11), (10,26), (11,10), (11,27), (12,15), (12,22), (14,5),
                         (14,32), (15,12), (15,25), (22,12), (22,25), (23,5), (23,32), (25,15),
                         (25,22), (26,10), (26,27), (27,11), (27,26), (29,3), (29,34), (31,0),
                         (32,14), (32,23), (34,8), (34,29)] := by decide
  have e := table ⟨r.toNat,by omega⟩ ⟨s.toNat,by omega⟩
  dsimp only at e
  have er : (r.toNat:ℤ)=r := by omega
  have es : (s.toNat:ℤ)=s := by omega
  have hh : (1+r.toNat^2+s.toNat^2)%37=0 := by
    exact_mod_cast (show (1+(r.toNat:ℤ)^2+(s.toNat:ℤ)^2)%37=0 by rw [er,es]; exact h)
  have H := e hh
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at H
  rw [← er, ← es]
  exact_mod_cast H

-- A row (1,r,s) stands for the test a+r*b+s*c = 0 modulo 29.
-- Substituting a = 29*k-r*b-s*c cancels all denominators.

private theorem hit0_0 {a b c : ℤ} (oa : a%2=1) (eb : b%4=0) (ec : c%4=0)
    (h : b%8≠c%8) (hp : (a+12*c)%29=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=29*k-12*c := ⟨(a+12*c)/29, by omega⟩
  have e : a^2+b^2+c^2 = (21*k-8*c)^2+(b)^2+(-20*k+9*c)^2 := by rw [hk]; ring
  rw [e]
  exact pack (by omega) (by omega)

private theorem hit2_0 {a b c : ℤ} (oa : a%2=1) (eb : b%4=2) (ec : c%4=2)
    (ha : a%3=0) (_hb : b%3≠0) (hc : c%3≠0) (hm : (a^2+b^2+c^2)%3=2)
    (hp : (a+12*c)%29=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=29*k-12*c := ⟨(a+12*c)/29, by omega⟩
  have e : a^2+b^2+c^2 = (21*k-8*c)^2+(b)^2+(-20*k+9*c)^2 := by rw [hk]; ring
  rw [e] at hm ⊢
  exact force3 (by omega) (by omega) (by omega) (by omega) hm

private theorem hit0_2 {a b c : ℤ} (oa : a%2=1) (eb : b%4=0) (ec : c%4=0)
    (h : b%8≠c%8) (hp : (a+2*b+13*c)%29=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=29*k-2*b-13*c := ⟨(a+2*b+13*c)/29, by omega⟩
  have e : a^2+b^2+c^2 = (21*k-2*b-9*c)^2+(-16*k+b+8*c)^2+(-12*k+5*c)^2 := by rw [hk]; ring
  rw [e]
  exact pack (by omega) (by omega)

private theorem hit2_2 {a b c : ℤ} (oa : a%2=1) (eb : b%4=2) (ec : c%4=2)
    (ha : a%3=0) (hb : b%3≠0) (hc : c%3≠0) (hm : (a^2+b^2+c^2)%3=2)
    (hp : (a+2*b+13*c)%29=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=29*k-2*b-13*c := ⟨(a+2*b+13*c)/29, by omega⟩
  have e : a^2+b^2+c^2 = (21*k-2*b-9*c)^2+(-16*k+b+8*c)^2+(-12*k+5*c)^2 := by rw [hk]; ring
  rw [e] at hm ⊢
  exact force3 (by omega) (by omega) (by omega) (by omega) hm

private theorem hit0_9 {a b c : ℤ} (oa : a%2=1) (eb : b%4=0) (ec : c%4=0)
    (h : b%8≠c%8) (hp : (a+9*b+11*c)%29=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=29*k-9*b-11*c := ⟨(a+9*b+11*c)/29, by omega⟩
  have e : a^2+b^2+c^2 = (-11*k+3*b+5*c)^2+(12*k-3*b-4*c)^2+(-24*k+8*b+9*c)^2 := by rw [hk]; ring
  have ko : k%2=1 := by omega
  rw [e]
  clear e hp hk oa
  have g : (b%8=0 ∧ c%8=4) ∨ (b%8=4 ∧ c%8=0) := by omega
  exact pack (by omega) (by rcases g with g|g <;> omega)

private theorem hit2_8 {a b c : ℤ} (oa : a%2=1) (eb : b%4=2) (ec : c%4=2)
    (ha : a%3=0) (_hb : b%3≠0) (hc : c%3≠0) (hm : (a^2+b^2+c^2)%3=2)
    (hp : (a+8*b+14*c)%29=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=29*k-8*b-14*c := ⟨(a+8*b+14*c)/29, by omega⟩
  have e : a^2+b^2+c^2 = (-3*k+2*c)^2+(24*k-7*b-12*c)^2+(16*k-4*b-7*c)^2 := by rw [hk]; ring
  rw [e] at hm ⊢
  exact force3 (by omega) (by omega) (by omega) (by omega) hm

-- A row (1,r,s) stands for the test a+r*b+s*c = 0 modulo 37.
-- Substituting a = 37*k-r*b-s*c cancels all denominators.

private theorem step0_0 {a b c : ℤ} (oa : a%2=1) (eb : b%4=0) (ec : c%4=0)
    (h : b%8≠c%8) (hp : (a+6*c)%37=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=37*k-6*c := ⟨(a+6*c)/37, by omega⟩
  have e : a^2+b^2+c^2 = (-35*k+6*c)^2+(b)^2+(-12*k+c)^2 := by rw [hk]; ring
  have ko : k%2=1 := by omega
  rw [e]
  clear e hp hk oa
  have g : (b%8=0 ∧ c%8=4) ∨ (b%8=4 ∧ c%8=0) := by omega
  exact pack (by omega) (by rcases g with g|g <;> omega)

private theorem step0_3 {a b c : ℤ} (oa : a%2=1) (eb : b%4=0) (ec : c%4=0)
    (h : b%8≠c%8) (hp : (a+3*b+8*c)%37=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=37*k-3*b-8*c := ⟨(a+3*b+8*c)/37, by omega⟩
  have e : a^2+b^2+c^2 = (-3*k+b)^2+(36*k-3*b-8*c)^2+(-8*k+c)^2 := by rw [hk]; ring
  have ko : k%2=1 := by omega
  rw [e]
  clear e hp hk oa
  have g : (b%8=0 ∧ c%8=4) ∨ (b%8=4 ∧ c%8=0) := by omega
  exact pack (by omega) (by rcases g with g|g <;> omega)

private theorem step2_3 {a b c : ℤ} (oa : a%2=1) (eb : b%4=2) (ec : c%4=2)
    (ha : a%3=0) (hb : b%3≠0) (hc : c%3≠0) (hm : (a^2+b^2+c^2)%3=2)
    (hp : (a+3*b+8*c)%37=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=37*k-3*b-8*c := ⟨(a+3*b+8*c)/37, by omega⟩
  have e : a^2+b^2+c^2 = (-3*k+b)^2+(36*k-3*b-8*c)^2+(-8*k+c)^2 := by rw [hk]; ring
  rw [e] at hm ⊢
  exact force3 (by omega) (by omega) (by omega) (by omega) hm

private theorem step0_12 {a b c : ℤ} (oa : a%2=1) (eb : b%4=0) (ec : c%4=0)
    (h : b%8≠c%8) (hp : (a+12*b+15*c)%37=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=37*k-12*b-15*c := ⟨(a+12*b+15*c)/37, by omega⟩
  have e : a^2+b^2+c^2 = (-3*k+c)^2+(-28*k+9*b+12*c)^2+(-24*k+8*b+9*c)^2 := by rw [hk]; ring
  have ko : k%2=1 := by omega
  rw [e]
  clear e hp hk oa
  have g : (b%8=0 ∧ c%8=4) ∨ (b%8=4 ∧ c%8=0) := by omega
  exact pack (by omega) (by rcases g with g|g <;> omega)

private theorem step2_12 {a b c : ℤ} (oa : a%2=1) (eb : b%4=2) (ec : c%4=2)
    (ha : a%3=0) (_hb : b%3≠0) (hc : c%3≠0) (hm : (a^2+b^2+c^2)%3=2)
    (hp : (a+12*b+15*c)%37=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=37*k-12*b-15*c := ⟨(a+12*b+15*c)/37, by omega⟩
  have e : a^2+b^2+c^2 = (-3*k+c)^2+(-28*k+9*b+12*c)^2+(-24*k+8*b+9*c)^2 := by rw [hk]; ring
  rw [e] at hm ⊢
  exact force3 (by omega) (by omega) (by omega) (by omega) hm

private theorem step2_5 {a b c : ℤ} (oa : a%2=1) (eb : b%4=2) (ec : c%4=2)
    (ha : a%3=0) (_hb : b%3≠0) (hc : c%3≠0) (hm : (a^2+b^2+c^2)%3=2)
    (hp : (a+5*b+14*c)%37=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=37*k-5*b-14*c := ⟨(a+5*b+14*c)/37, by omega⟩
  have e : a^2+b^2+c^2 = (-27*k+3*b+10*c)^2+(-8*k+b+4*c)^2+(-24*k+4*b+9*c)^2 := by rw [hk]; ring
  rw [e] at hm ⊢
  exact force3 (by omega) (by omega) (by omega) (by omega) hm

private theorem step2_10 {a b c : ℤ} (oa : a%2=1) (eb : b%4=2) (ec : c%4=2)
    (ha : a%3=0) (_hb : b%3≠0) (hc : c%3≠0) (hm : (a^2+b^2+c^2)%3=2)
    (hp : (a+10*b+11*c)%37=0) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, a=37*k-10*b-11*c := ⟨(a+10*b+11*c)/37, by omega⟩
  have e : a^2+b^2+c^2 = (21*k-6*b-7*c)^2+(28*k-7*b-8*c)^2+(12*k-4*b-3*c)^2 := by rw [hk]; ring
  rw [e] at hm ⊢
  exact force3 (by omega) (by omega) (by omega) (by omega) hm
-- Each line either works on the given representation or on its reflection.
set_option maxHeartbeats 1600000 in
private theorem route29 {a b c t : ℤ} {P : Prop} (ht : a+b+c=3*t)
    (hd : ∃ d : ZMod 29, d^2 = -((a:ZMod 29)^2+(b:ZMod 29)^2+(c:ZMod 29)^2))
    (direct : ∀ u v : ℤ, ((u=b ∨ u= -b) ∧ (v=c ∨ v= -c) ∨ (u=c ∨ u= -c) ∧ (v=b ∨ v= -b)) →
      ((a+12*v)%29=0 ∨ (a+2*u+13*v)%29=0 ∨ (a+9*u+11*v)%29=0) → P)
    (shift : ∀ u v : ℤ,
      ((u=b-2*t ∨ u= -(b-2*t)) ∧ (v=c-2*t ∨ v= -(c-2*t)) ∨
       (u=c-2*t ∨ u= -(c-2*t)) ∧ (v=b-2*t ∨ v= -(b-2*t))) →
      ((a-2*t+12*v)%29=0 ∨ (a-2*t+2*u+13*v)%29=0 ∨ (a-2*t+8*u+14*v)%29=0) → P) :
    P := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  rcases lineTest (p := 29) 12 (by decide) a b c hd with h|h|⟨r,s,hr,hr',hs,hs',hh,h⟩
  · exact shift (b-2*t) (c-2*t) (.inl ⟨.inl rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  · exact shift (c-2*t) (b-2*t) (.inr ⟨.inl rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  clear hd
  rcases table29 r s hr hr' hs hs' hh with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact direct b c (.inl ⟨.inl rfl,.inl rfl⟩) (.inl (by omega))
  · exact direct b (-c) (.inl ⟨.inl rfl,.inr rfl⟩) (.inl (by omega))
  · exact direct b c (.inl ⟨.inl rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  · exact direct b (-c) (.inl ⟨.inl rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact shift (-(c-2*t)) (b-2*t) (.inr ⟨.inr rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact shift (c-2*t) (-(b-2*t)) (.inr ⟨.inl rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact direct b c (.inl ⟨.inl rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact direct b (-c) (.inl ⟨.inl rfl,.inr rfl⟩) (.inr (.inr (by omega)))
  · exact direct c b (.inr ⟨.inl rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact direct (-c) b (.inr ⟨.inr rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact direct c b (.inr ⟨.inl rfl,.inl rfl⟩) (.inl (by omega))
  · exact direct c b (.inr ⟨.inl rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  · exact direct (-c) b (.inr ⟨.inr rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  · exact shift (-(b-2*t)) (c-2*t) (.inl ⟨.inr rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact shift (b-2*t) (c-2*t) (.inl ⟨.inl rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact shift (b-2*t) (-(c-2*t)) (.inl ⟨.inl rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact shift (b-2*t) (c-2*t) (.inl ⟨.inl rfl,.inl rfl⟩) (.inl (by omega))
  · exact direct c (-b) (.inr ⟨.inl rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact direct (-c) (-b) (.inr ⟨.inr rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact direct c (-b) (.inr ⟨.inl rfl,.inr rfl⟩) (.inl (by omega))
  · exact direct c (-b) (.inr ⟨.inl rfl,.inr rfl⟩) (.inr (.inr (by omega)))
  · exact direct (-c) (-b) (.inr ⟨.inr rfl,.inr rfl⟩) (.inr (.inr (by omega)))
  · exact direct (-b) c (.inl ⟨.inr rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact direct (-b) (-c) (.inl ⟨.inr rfl,.inr rfl⟩) (.inr (.inr (by omega)))
  · exact shift (c-2*t) (b-2*t) (.inr ⟨.inl rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact shift (c-2*t) (b-2*t) (.inr ⟨.inl rfl,.inl rfl⟩) (.inl (by omega))
  · exact direct (-b) c (.inl ⟨.inr rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  · exact direct (-b) (-c) (.inl ⟨.inr rfl,.inr rfl⟩) (.inr (.inl (by omega)))

-- Two lines at 37 need a second choice of signs. Flip the coordinate
-- divisible by three (or both even coordinates when it is the odd one).
set_option maxHeartbeats 2600000 in
private theorem route37 {a b c t : ℤ} {P : Prop} (ht : a+b+c=3*t)
    (hz : a%3=0 ∨ b%3=0 ∨ c%3=0)
    (hd : ∃ d : ZMod 37, d^2 = -((a:ZMod 37)^2+(b:ZMod 37)^2+(c:ZMod 37)^2))
    (direct : ∀ u v : ℤ, ((u=b ∨ u= -b) ∧ (v=c ∨ v= -c) ∨ (u=c ∨ u= -c) ∧ (v=b ∨ v= -b)) →
      ((a+6*v)%37=0 ∨ (a+3*u+8*v)%37=0 ∨ (a+12*u+15*v)%37=0) → P)
    (shift : ∀ B C T : ℤ, (B=b ∨ B= -b) → (C=c ∨ C= -c) → a+B+C=3*T →
      ∀ u v : ℤ, ((u=B-2*T ∨ u= -(B-2*T)) ∧ (v=C-2*T ∨ v= -(C-2*T)) ∨
       (u=C-2*T ∨ u= -(C-2*T)) ∧ (v=B-2*T ∨ v= -(B-2*T))) →
      ((a-2*T+3*u+8*v)%37=0 ∨ (a-2*T+12*u+15*v)%37=0 ∨
       (a-2*T+5*u+14*v)%37=0 ∨ (a-2*T+10*u+11*v)%37=0) → P) :
    P := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  have sh := shift b c t (.inl rfl) (.inl rfl) ht
  rcases lineTest (p := 37) 6 (by decide) a b c hd with h|h|⟨r,s,hr,hr',hs,hs',hh,h⟩
  · exact sh (c-2*t) (b-2*t) (.inr ⟨.inl rfl,.inl rfl⟩) (.inr (.inr (.inl (by omega))))
  · exact sh (b-2*t) (c-2*t) (.inl ⟨.inl rfl,.inl rfl⟩) (.inr (.inr (.inl (by omega))))
  clear hd
  rcases table37 r s hr hr' hs hs' hh with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact direct b c (.inl ⟨.inl rfl,.inl rfl⟩) (.inl (by omega))
  · exact direct b (-c) (.inl ⟨.inl rfl,.inr rfl⟩) (.inl (by omega))
  · exact direct b c (.inl ⟨.inl rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  · exact direct b (-c) (.inl ⟨.inl rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · rcases hz with z|z|z
    · obtain ⟨T,H⟩ : ∃ T : ℤ, a+(-b)+(-c)=3*T := ⟨(a+(-b)+(-c))/3,by omega⟩
      exact shift (-b) (-c) T (.inr rfl) (.inr rfl) H
        (-((-c)-2*T)) (-((-b)-2*T)) (.inr ⟨.inr rfl,.inr rfl⟩) (.inl (by omega))
    · obtain ⟨T,H⟩ : ∃ T : ℤ, a+(-b)+c=3*T := ⟨(a+(-b)+c)/3,by omega⟩
      exact shift (-b) c T (.inr rfl) (.inl rfl) H
        (-(c-2*T)) (-((-b)-2*T)) (.inr ⟨.inr rfl,.inr rfl⟩) (.inr (.inr (.inr (by omega))))
    · obtain ⟨T,H⟩ : ∃ T : ℤ, a+b+(-c)=3*T := ⟨(a+b+(-c))/3,by omega⟩
      exact shift b (-c) T (.inl rfl) (.inr rfl) H
        (-(b-2*T)) (-((-c)-2*T)) (.inl ⟨.inr rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact sh (-(b-2*t)) (-(c-2*t)) (.inl ⟨.inr rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact direct c b (.inr ⟨.inl rfl,.inl rfl⟩) (.inl (by omega))
  · exact direct c b (.inr ⟨.inl rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  · exact direct (-c) b (.inr ⟨.inr rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  · exact sh (c-2*t) (-(b-2*t)) (.inr ⟨.inl rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact sh (b-2*t) (-(c-2*t)) (.inl ⟨.inl rfl,.inr rfl⟩) (.inr (.inr (.inr (by omega))))
  · exact sh (b-2*t) (-(c-2*t)) (.inl ⟨.inl rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact sh (-(c-2*t)) (b-2*t) (.inr ⟨.inr rfl,.inl rfl⟩) (.inl (by omega))
  · exact direct b c (.inl ⟨.inl rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact direct b (-c) (.inl ⟨.inl rfl,.inr rfl⟩) (.inr (.inr (by omega)))
  · rcases hz with z|z|z
    · obtain ⟨T,H⟩ : ∃ T : ℤ, a+(-b)+(-c)=3*T := ⟨(a+(-b)+(-c))/3,by omega⟩
      exact shift (-b) (-c) T (.inr rfl) (.inr rfl) H
        (-((-b)-2*T)) (-((-c)-2*T)) (.inl ⟨.inr rfl,.inr rfl⟩) (.inl (by omega))
    · obtain ⟨T,H⟩ : ∃ T : ℤ, a+(-b)+c=3*T := ⟨(a+(-b)+c)/3,by omega⟩
      exact shift (-b) c T (.inr rfl) (.inl rfl) H
        (-(c-2*T)) (-((-b)-2*T)) (.inr ⟨.inr rfl,.inr rfl⟩) (.inr (.inl (by omega)))
    · obtain ⟨T,H⟩ : ∃ T : ℤ, a+b+(-c)=3*T := ⟨(a+b+(-c))/3,by omega⟩
      exact shift b (-c) T (.inl rfl) (.inr rfl) H
        (-(b-2*T)) (-((-c)-2*T)) (.inl ⟨.inr rfl,.inr rfl⟩) (.inr (.inr (.inr (by omega))))
  · exact sh (-(b-2*t)) (-(c-2*t)) (.inl ⟨.inr rfl,.inr rfl⟩) (.inr (.inr (.inr (by omega))))
  · exact direct c b (.inr ⟨.inl rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact direct (-c) b (.inr ⟨.inr rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact direct c (-b) (.inr ⟨.inl rfl,.inr rfl⟩) (.inr (.inr (by omega)))
  · exact direct (-c) (-b) (.inr ⟨.inr rfl,.inr rfl⟩) (.inr (.inr (by omega)))
  · exact sh (-(c-2*t)) (-(b-2*t)) (.inr ⟨.inr rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact sh (-(b-2*t)) (-(c-2*t)) (.inl ⟨.inr rfl,.inr rfl⟩) (.inl (by omega))
  · exact direct (-b) c (.inl ⟨.inr rfl,.inl rfl⟩) (.inr (.inr (by omega)))
  · exact direct (-b) (-c) (.inl ⟨.inr rfl,.inr rfl⟩) (.inr (.inr (by omega)))
  · exact sh (c-2*t) (-(b-2*t)) (.inr ⟨.inl rfl,.inr rfl⟩) (.inr (.inr (.inr (by omega))))
  · exact sh (-(b-2*t)) (c-2*t) (.inl ⟨.inr rfl,.inl rfl⟩) (.inr (.inr (.inl (by omega))))
  · exact sh (-(b-2*t)) (c-2*t) (.inl ⟨.inr rfl,.inl rfl⟩) (.inl (by omega))
  · exact sh (-(c-2*t)) (b-2*t) (.inr ⟨.inr rfl,.inl rfl⟩) (.inr (.inr (.inl (by omega))))
  · exact direct c (-b) (.inr ⟨.inl rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact direct (-c) (-b) (.inr ⟨.inr rfl,.inr rfl⟩) (.inr (.inl (by omega)))
  · exact direct c (-b) (.inr ⟨.inl rfl,.inr rfl⟩) (.inl (by omega))
  · exact sh (-(c-2*t)) (-(b-2*t)) (.inr ⟨.inr rfl,.inr rfl⟩) (.inr (.inr (.inr (by omega))))
  · exact sh (-(c-2*t)) (-(b-2*t)) (.inr ⟨.inr rfl,.inr rfl⟩) (.inl (by omega))
  · exact direct (-b) c (.inl ⟨.inr rfl,.inl rfl⟩) (.inr (.inl (by omega)))
  · exact direct (-b) (-c) (.inl ⟨.inr rfl,.inr rfl⟩) (.inr (.inl (by omega)))

private theorem pairSquares {u v b c : ℤ}
    (h : (u=b ∨ u= -b) ∧ (v=c ∨ v= -c) ∨ (u=c ∨ u= -c) ∧ (v=b ∨ v= -b)) :
    b^2+c^2 = u^2+v^2 := by
  rcases h with ⟨h|h,g|g⟩ | ⟨h|h,g|g⟩ <;> rw [h,g] <;> ring

set_option maxHeartbeats 700000 in
private theorem aligned29 {a b c t : ℤ} (ha : a%2=1) (hb : b%4=0) (hc : c%4=0)
    (ht : a+b+c=3*t) (hm : (a^2+b^2+c^2)%3=2)
    (hd : ∃ d : ZMod 29, d^2 = -((a:ZMod 29)^2+(b:ZMod 29)^2+(c:ZMod 29)^2)) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  by_cases eq : b%8=c%8
  · exact pack hb eq
  apply route29 ht hd
  · intro u v e m
    have E : a^2+b^2+c^2 = a^2+u^2+v^2 := by rw [add_assoc, pairSquares e, add_assoc]
    rw [E]
    obtain ⟨hu,hv,uv⟩ : u%4=0 ∧ v%4=0 ∧ u%8≠v%8 := by
      clear m hm ht hd E
      have H : (b%8=0 ∧ c%8=4) ∨ (b%8=4 ∧ c%8=0) := by omega
      rcases e with ⟨h|h,g|g⟩ | ⟨h|h,g|g⟩ <;> rw [h,g] <;> omega
    rcases m with m|m|m
    · exact hit0_0 ha hu hv uv m
    · exact hit0_2 ha hu hv uv m
    · exact hit0_9 ha hu hv uv m
  · intro u v e m
    have E : a^2+b^2+c^2 = (a-2*t)^2+u^2+v^2 := by
      rw [reflect ht, add_assoc, pairSquares e, add_assoc]
    rw [E] at hm ⊢
    obtain ⟨hu,hv⟩ : u%4=2 ∧ v%4=2 := by
      clear m hm hd E eq
      omega
    clear e hd E eq
    have ho : (a-2*t)%2=1 := by omega
    by_cases hz : (a-2*t)%3=0
    · have qa := sq3 (a-2*t)
      have qb := sq3 u
      have qc := sq3 v
      have bu : u%3≠0 := by omega
      have bv : v%3≠0 := by omega
      rcases m with m|m|m
      · exact hit2_0 ho hu hv hz bu bv hm m
      · exact hit2_2 ho hu hv hz bu bv hm m
      · exact hit2_8 ho hu hv hz bu bv hm m
    · exact force3 ho hu hv hz hm

set_option maxHeartbeats 700000 in
private theorem aligned37 {a b c t : ℤ} (ha : a%2=1) (hb : b%4=0) (hc : c%4=0)
    (ht : a+b+c=3*t) (hm : (a^2+b^2+c^2)%3=2)
    (hd : ∃ d : ZMod 37, d^2 = -((a:ZMod 37)^2+(b:ZMod 37)^2+(c:ZMod 37)^2)) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  by_cases eq : b%8=c%8
  · exact pack hb eq
  have hz : a%3=0 ∨ b%3=0 ∨ c%3=0 := by
    have qa := sq3 a
    have qb := sq3 b
    have qc := sq3 c
    omega
  apply route37 ht hz hd
  · intro u v e m
    have E : a^2+b^2+c^2 = a^2+u^2+v^2 := by rw [add_assoc, pairSquares e, add_assoc]
    rw [E]
    obtain ⟨hu,hv,uv⟩ : u%4=0 ∧ v%4=0 ∧ u%8≠v%8 := by
      clear m hm ht hd E
      have H : (b%8=0 ∧ c%8=4) ∨ (b%8=4 ∧ c%8=0) := by omega
      rcases e with ⟨h|h,g|g⟩ | ⟨h|h,g|g⟩ <;> rw [h,g] <;> omega
    rcases m with m|m|m
    · exact step0_0 ha hu hv uv m
    · exact step0_3 ha hu hv uv m
    · exact step0_12 ha hu hv uv m
  · intro B C T hB hC hT u v e m
    have b2 : B^2=b^2 := by rcases hB with rfl|rfl <;> ring
    have c2 : C^2=c^2 := by rcases hC with rfl|rfl <;> ring
    have E : a^2+b^2+c^2 = (a-2*T)^2+u^2+v^2 := by
      rw [← b2, ← c2, reflect hT, add_assoc, pairSquares e, add_assoc]
    rw [E] at hm ⊢
    obtain ⟨hu,hv⟩ : u%4=2 ∧ v%4=2 := by
      clear m hm hd E eq ht hz b2 c2
      have eb : B%4=0 := by omega
      have ec : C%4=0 := by omega
      clear hB hC hb hc
      omega
    clear e hd E eq
    have ho : (a-2*T)%2=1 := by omega
    by_cases hz : (a-2*T)%3=0
    · have qa := sq3 (a-2*T)
      have qb := sq3 u
      have qc := sq3 v
      have bu : u%3≠0 := by omega
      have bv : v%3≠0 := by omega
      rcases m with m|m|m|m
      · exact step2_3 ho hu hv hz bu bv hm m
      · exact step2_12 ho hu hv hz bu bv hm m
      · exact step2_5 ho hu hv hz bu bv hm m
      · exact step2_10 ho hu hv hz bu bv hm m
    · exact force3 ho hu hv hz hm

private theorem zeroPrime {p : ℕ}
    (start : ∀ {a b c t : ℤ}, a%2=1 → b%4=0 → c%4=0 → a+b+c=3*t →
      (a^2+b^2+c^2)%3=2 →
      (∃ d : ZMod p, d^2 = -((a:ZMod p)^2+(b:ZMod p)^2+(c:ZMod p)^2)) →
      ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2) {a b c : ℤ} (ha : a%2=1) (hb : b%4=0) (hc : c%4=0)
    (hm : (a^2+b^2+c^2)%3=2) (hd : ∃ d : ZMod p, d^2 = -((a^2+b^2+c^2 : ℤ) : ZMod p)) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  obtain ⟨B,C,t,hB,hC,e⟩ := orient3 hm
  have b2 : B^2=b^2 := by rcases hB with rfl|rfl <;> ring
  have c2 : C^2=c^2 := by rcases hC with rfl|rfl <;> ring
  rw [← b2, ← c2] at hm hd ⊢
  push_cast at hd
  exact start ha (by omega) (by omega) e hm hd

private theorem oddPrime {p : ℕ}
    (start : ∀ {a b c t : ℤ}, a%2=1 → b%4=0 → c%4=0 → a+b+c=3*t →
      (a^2+b^2+c^2)%3=2 →
      (∃ d : ZMod p, d^2 = -((a:ZMod p)^2+(b:ZMod p)^2+(c:ZMod p)^2)) →
      ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2) {a b c : ℤ} (ha : a%2=1) (hb : b%2=0) (hc : c%4=b%4)
    (hm : (a^2+b^2+c^2)%3=2) (hd : ∃ d : ZMod p, d^2 = -((a^2+b^2+c^2 : ℤ) : ZMod p)) :
    ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2 := by
  by_cases hz : b%4=0
  · exact zeroPrime (p := p) start ha hz (by omega) hm hd
  obtain ⟨B,C,t,hB,hC,e⟩ := orient3 hm
  have b2 : B^2=b^2 := by rcases hB with rfl|rfl <;> ring
  have c2 : C^2=c^2 := by rcases hC with rfl|rfl <;> ring
  rw [← b2, ← c2, reflect e] at hm hd ⊢
  exact zeroPrime (p := p) start (by omega) (by omega) (by omega) hm hd

private theorem fromPrime {p : ℕ}
    (start : ∀ {a b c t : ℤ}, a%2=1 → b%4=0 → c%4=0 → a+b+c=3*t →
      (a^2+b^2+c^2)%3=2 →
      (∃ d : ZMod p, d^2 = -((a:ZMod p)^2+(b:ZMod p)^2+(c:ZMod p)^2)) →
      ∃ w y z : ℤ, a^2+b^2+c^2 = w^2+32*y^2+32*z^2)
    (i : ℕ) (hi : (i:ZMod p)^2 = -1)
     (m : ℕ) (h : m%24=17) (hs : IsSquare (m : ZMod p)) :
    ∃ w y z : ℤ, (m:ℤ) = w^2+32*y^2+32*z^2 := by
  obtain ⟨u,hu⟩ := hs
  have hd : ∃ d : ZMod p, d^2 = -((m:ℤ):ZMod p) := by
    refine ⟨i*u,?_⟩
    push_cast
    rw [hu,mul_pow,hi]
    ring
  obtain ⟨i,j,k,e⟩ := OMAmo302465R1H1Legendre.legendre_three_squares m (by
    intro r s he
    cases r with
    | zero => simp at he; omega
    | succ r =>
      have hdv : 4 ∣ m := ⟨4^r*(8*s+7),by rw [he,pow_succ]; ring⟩
      omega)
  have he : (i:ℤ)^2+(j:ℤ)^2+(k:ℤ)^2=(m:ℤ) := by exact_mod_cast e
  have h8 : (m:ℤ)%8=1 := by omega
  have h3 : (m:ℤ)%3=2 := by omega
  rw [← he] at h8 h3 hd ⊢
  have qi := sq8 i
  have qj := sq8 j
  have qk := sq8 k
  by_cases hi : (i:ℤ)%2=1
  · exact oddPrime (p := p) start hi (by omega) (by omega) h3 hd
  by_cases hj : (j:ℤ)%2=1
  · rw [show (i:ℤ)^2+(j:ℤ)^2+(k:ℤ)^2 = (j:ℤ)^2+(i:ℤ)^2+(k:ℤ)^2 by ring] at h3 hd ⊢
    exact oddPrime (p := p) start hj (by omega) (by omega) h3 hd
  rw [show (i:ℤ)^2+(j:ℤ)^2+(k:ℤ)^2 = (k:ℤ)^2+(i:ℤ)^2+(j:ℤ)^2 by ring] at h3 hd ⊢
  exact oddPrime (p := p) start (by omega) (by omega) (by omega) h3 hd

/-- A second sieve, using 30 isotropic lines over the field of 29 elements. -/
theorem progressions29 (m : ℕ) (h : m%24=17) (hs : IsSquare (m : ZMod 29)) :
    ∃ w y z : ℤ, (m:ℤ) = w^2+32*y^2+32*z^2 :=
  fromPrime (p := 29) aligned29 12 (by decide) m h hs

/-- For 37 the second sign choice handles the two exceptional lines. -/
theorem progressions37 (m : ℕ) (h : m%24=17) (hs : IsSquare (m : ZMod 37)) :
    ∃ w y z : ℤ, (m:ℤ) = w^2+32*y^2+32*z^2 :=
  fromPrime (p := 37) aligned37 6 (by decide) m h hs

-- A failed search would constrain *every* representation, not just the
-- triple obtained from Legendre. Reflecting with the two choices of sign on
-- the coordinate divisible by 3 forces it to be divisible by 9.
set_option maxHeartbeats 720000 in
private theorem obstruction {m : ℤ} (hm : m%3=2)
    (bad : ¬ ∃ w y z : ℤ, m=w^2+32*y^2+32*z^2) :
    (∀ a b c : ℤ, m=a^2+b^2+c^2 → a%2=1 → b%4=2 → c%4=2 → a%3=0) ∧
    (∀ a b c : ℤ, m=a^2+b^2+c^2 → a%2=1 → b%4=0 → c%4=0 →
      a%9=0 ∨ b%9=0 ∨ c%9=0) := by
  have two (a b c : ℤ) (eq : m=a^2+b^2+c^2) (ha : a%2=1)
      (hb : b%4=2) (hc : c%4=2) : a%3=0 := by
    by_contra h
    rw [eq] at bad hm
    exact bad (force3 ha hb hc h hm)
  have flip (a b c : ℤ) (eq : m=a^2+b^2+c^2) (ha : a%2=1)
      (hb : b%4=0) (hc : c%4=0) (hs : (a+b+c)%3=0) :
      (a-2*((a+b+c)/3))%3=0 := by
    have ht : a+b+c=3*((a+b+c)/3) := by omega
    exact two _ _ _ (eq.trans (reflect ht)) (by omega) (by omega) (by omega)
  refine ⟨two,?_⟩
  intro a b c eq ha hb hc
  have h3 : (a^2+b^2+c^2)%3=2 := eq ▸ hm
  obtain ⟨B,C,t,hB,hC,e⟩ := orient3 h3
  have b2 : B^2=b^2 := by rcases hB with rfl|rfl <;> ring
  have c2 : C^2=c^2 := by rcases hC with rfl|rfl <;> ring
  rw [← b2, ← c2] at eq h3
  have eb : B%4=0 := by omega
  have ec : C%4=0 := by omega
  have first := flip a B C eq ha eb ec (by omega)
  have cases3 : a%3=0 ∨ B%3=0 ∨ C%3=0 := by
    have := sq3 a
    have qb := sq3 B
    have qc := sq3 C
    omega
  rcases cases3 with h|h|h
  · have second := flip (-a) B C (by rw [neg_sq]; exact eq) (by omega) eb ec (by omega)
    left; omega
  · have second := flip a (-B) C (by rw [neg_sq]; exact eq) ha (by omega) ec (by omega)
    have d : B%9=0 := by omega
    right; left; rcases hB with hB|hB <;> rw [hB] at d <;> omega
  · have second := flip a B (-C) (by rw [neg_sq]; exact eq) ha eb (by omega) (by omega)
    have d : C%9=0 := by omega
    right; right; rcases hC with hC|hC <;> rw [hC] at d <;> omega

def H1 : Prop := ∀ n a b : ℕ, 3 ≤ a → n = 4^a*(8*b+7)+1 → Squarefree n →
    (¬ ∃ w x : ℤ, x ≠ 0 ∧ (n:ℤ)=w^2+x^2) →
    (∀ p q : ℕ, p%4=3 → 1<q → q%2=1 → ¬ (p*q)^2 ∣ n-16) →
    n % 3 = 0 →
    (¬ ∃ t y z : ℤ, 8*(b : ℤ)+6 = 2*t + 4^a*t^2 + 2*(y^2+z^2)) →
    n % 5 = 3 → ¬ IsSquare ((n : ZMod 29)-16) → ¬ IsSquare ((n : ZMod 37)-16) →
    (∀ A B C : ℤ, (n:ℤ)-16=A^2+B^2+C^2 → A%2=1 → B%4=2 → C%4=2 → A%3=0) →
    (∀ A B C : ℤ, (n:ℤ)-16=A^2+B^2+C^2 → A%2=1 → B%4=0 → C%4=0 →
      A%9=0 ∨ B%9=0 ∨ C%9=0) →
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n:ℤ) = w^2 + x^2*(1 + 2*y^2 + 2*z^2)

def H2 : Prop := ∀ n a b : ℕ, 3 ≤ a → n = 4^a*(8*b+7)+1 → Squarefree n →
    (¬ ∃ w x : ℤ, x ≠ 0 ∧ (n:ℤ)=w^2+x^2) →
    (∀ p q : ℕ, p%4=3 → 1<q → q%2=1 → ¬ (p*q)^2 ∣ n-16) →
    n % 3 = 0 →
    (¬ ∃ t y z : ℤ, 8*(b : ℤ)+6 = 2*t + 4^a*t^2 + 2*(y^2+z^2)) →
    n % 5 = 4 → ¬ IsSquare ((n : ZMod 29)-16) → ¬ IsSquare ((n : ZMod 37)-16) →
    (∀ A B C : ℤ, (n:ℤ)-16=A^2+B^2+C^2 → A%2=1 → B%4=2 → C%4=2 → A%3=0) →
    (∀ A B C : ℤ, (n:ℤ)-16=A^2+B^2+C^2 → A%2=1 → B%4=0 → C%4=0 →
      A%9=0 ∨ B%9=0 ∨ C%9=0) →
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n:ℤ) = w^2 + x^2*(1 + 2*y^2 + 2*z^2)

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 n a b ha hn hsf hsum hd h3 hs
  have h64 : 64 ∣ n-1 := by
    rw [hn, Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (show 4^3 ∣ 4^a from pow_dvd_pow 4 ha) _
  have lower : 16 ≤ n := by
    have hp : 4^3 ≤ (4:ℕ)^a := Nat.pow_le_pow_right (by decide) ha
    have hg := Nat.mul_le_mul hp (show 7 ≤ 8*b+7 by omega)
    norm_num at hg
    omega
  let m := n-16
  have hm : m%24=17 := by unfold m; omega
  have he : (m:ℤ)=(n:ℤ)-16 := by unfold m; omega
  by_cases ok : ∃ w y z : ℤ, (m:ℤ)=w^2+32*y^2+32*z^2
  · obtain ⟨w,y,z,e⟩ := ok
    refine ⟨w,4,y,z,by decide,?_⟩
    linear_combination e - he
  have h5 : n%5=3 ∨ n%5=4 := by
    by_contra hf
    apply ok
    apply progressions
    have tab : ∀ i : Fin 120, i.val%24=17 →
        ¬ ((i.val+16)%5=3 ∨ (i.val+16)%5=4) →
        i.val=41 ∨ i.val=65 ∨ i.val=89 := by decide
    apply tab ⟨m%120,by omega⟩
    · exact (Nat.mod_mod_of_dvd m (show 24 ∣ 120 by decide)).trans hm
    · change ¬ ((m%120+16)%5=3 ∨ (m%120+16)%5=4)
      have heq : (m%120+16)%5=n%5 := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd m (show 5 ∣ 120 by decide), ← Nat.add_mod,
            show m+16=n by unfold m; omega]
      rwa [heq]
  have h29 : ¬ IsSquare ((n : ZMod 29)-16) := by
    intro h
    apply ok
    apply progressions29 m hm
    have cast : (m:ZMod 29)=(n:ZMod 29)-16 := by
      have e := congrArg (fun u : ℤ => (u : ZMod 29)) he
      push_cast at e
      exact e
    rwa [cast]
  have h37 : ¬ IsSquare ((n : ZMod 37)-16) := by
    intro h
    apply ok
    apply progressions37 m hm
    have cast : (m:ZMod 37)=(n:ZMod 37)-16 := by
      have e := congrArg (fun u : ℤ => (u : ZMod 37)) he
      push_cast at e
      exact e
    rwa [cast]
  rw [he] at ok
  obtain ⟨hA,hB⟩ := obstruction (m := (n:ℤ)-16) (by omega) ok
  rcases h5 with r|r
  · exact h1 n a b ha hn hsf hsum hd h3 hs r h29 h37 hA hB
  · exact h2 n a b ha hn hsf hsum hd h3 hs r h29 h37 hA hB

end OMA.R_mo_302465_R1_H2_R2_H2_R1_H1_R1
