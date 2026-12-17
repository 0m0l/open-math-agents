import OMAReductions.R_oeis_a178253_R1_H1_R1

namespace OMA.R_oeis_a178253_R1_H1_R1_H2_R1

open Finset OMA.R_oeis_a178253_R1_H1_R1

private theorem splitWeight (c n h : ℕ) (hc : c < 2^h) :
    (Nat.digits 2 (c+2^h*n)).sum = (Nat.digits 2 c).sum + (Nat.digits 2 n).sum := by
  rw [digits_split_pow (k := h)]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ (by positivity : 0<2^h), Nat.div_eq_of_lt hc,Nat.zero_add]

private theorem shiftWeight (h n : ℕ) : (Nat.digits 2 (2^h*n)).sum = (Nat.digits 2 n).sum := by
  simpa using splitWeight 0 n h (by positivity)

private theorem sumWeight {α : Type} [DecidableEq α] (v e : α → ℕ) (w : ℕ)
    (s : Finset α) (hv : ∀ i ∈ s, v i < 2^w)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i+w ≤ e j ∨ e j+w ≤ e i)
    (hw : 0 < w) (t : ℕ) (ht : ∀ i ∈ s, t ≤ e i) :
    (Nat.digits 2 (∑ i ∈ s, v i * 2^(e i-t))).sum =
      ∑ i ∈ s, (Nat.digits 2 (v i)).sum := by
  induction s using Finset.strongInduction generalizing t with
  | H s ih =>
    by_cases hem : s.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hem]
    obtain ⟨i,hi,hm⟩ := exists_min_image s e hem
    let f := s.erase i
    have hf : f ⊆ s := erase_subset _ _
    have hn : ∀ j ∈ f, e i+w ≤ e j := by
      intro j hj
      have a := hm j (hf hj)
      have b := he i hi j (hf hj) (mem_erase.mp hj).1.symm
      omega
    let n := ∑ j ∈ f, v j * 2^(e j-(e i+w))
    have eq : ∑ j ∈ s, v j * 2^(e j-t) = 2^(e i-t) * (v i + 2^w*n) := by
      rw [← sum_erase_add s _ hi, add_comm, mul_add, mul_comm (v i)]
      apply congrArg _
      unfold n
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro j hj
      have a := hn j hj
      have b := ht i hi
      rw [show e j-t = (e i-t)+(w+(e j-(e i+w))) by omega,pow_add,pow_add]
      ring
    have hx : (Nat.digits 2 n).sum = ∑ j ∈ f, (Nat.digits 2 (v j)).sum :=
      ih f (erase_ssubset hi) (fun j hj => hv j (hf hj))
        (fun j hj k hk => he j (hf hj) k (hf hk)) (e i+w) hn
    rw [eq,shiftWeight,splitWeight _ _ _ (hv i hi),hx,add_comm]
    exact sum_erase_add _ _ hi

private theorem center (f : ℕ → ℕ) (d : ℕ) (h : ∀ i ≤ 2*d, f (2*d-i) = f i) :
    (∑ i ∈ range (2*d+1), f i)%2 = f d % 2 := by
  have e : ∑ j ∈ range d, f (d+1+j) = ∑ j ∈ range d, f j := by
    rw [←sum_range_reflect f d]
    apply sum_congr rfl
    intro j hj
    have hj := mem_range.mp hj
    rw [←h (d+1+j) (by omega), show 2*d-(d+1+j)=d-1-j by omega]
  rw [show 2*d+1=(d+1)+d by omega,sum_range_add,e,sum_range_succ]
  omega

private theorem central (W : ℕ → ℕ) (d : ℕ) :
    (∑ i ∈ range (2*(2*d)+1), ∑ j ∈ range (i+1), ∑ k ∈ range (2*(2*d)-i+1),
      W ((2*(2*d)).choose i * i.choose j * (2*(2*d)-i).choose k)) % 2 =
      W ((2*(2*d)).choose (2*d) * (2*d).choose d * (2*d).choose d) % 2 := by
  rw [center]
  · rw [show 2*(2*d)-2*d=2*d by omega,center]
    · rw [center]
      intro i hi
      rw [Nat.choose_symm hi]
    · intro i hi
      rw [Nat.choose_symm hi]
  · intro i hi
    rw [show 2*(2*d)-(2*(2*d)-i)=i by omega, Nat.choose_symm hi,sum_comm]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [mul_right_comm]

private theorem bound (i j k : ℕ) (hi : i ≤ 24) :
    (Nat.choose 24 i)*i.choose j*(24-i).choose k < 2^42 := by
  have h : ∀ i ∈ List.range 25,
      (Nat.choose 24 i)*i.choose (i/2)*(24-i).choose ((24-i)/2) < 2^42 := by decide +kernel
  apply lt_of_le_of_lt _ (h i (List.mem_range.mpr (by omega)))
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _))
    (Nat.choose_le_middle _ _)

private theorem center_odd :
    Odd (Nat.digits 2 ((Nat.choose 24 12)*(Nat.choose 12 6)*(Nat.choose 12 6))).sum :=
  odd_of_checkOdd (fuel := 3) (by decide +kernel)

private theorem expand4 (n a b c : ℕ) :
    (1 + 2^a + 2^b + 2^c)^n =
      ∑ i ∈ range (n+1), ∑ j ∈ range (i+1), ∑ k ∈ range (n-i+1),
        n.choose i * i.choose j * (n-i).choose k * 2^(j*a+(i-j)*b+k*c) := by
  rw [show 1 + 2^a + 2^b + 2^c = (2^a+2^b)+(2^c+1) by omega,add_pow]
  apply sum_congr rfl
  intro i hi
  rw [add_pow,add_pow,sum_mul,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro k hk
  simp only [Nat.cast_id,one_pow,pow_add,pow_mul']
  ring

private theorem weight4 (n a b c : ℕ)
    (hb' : ∀ i j k : ℕ, i ≤ n → n.choose i*i.choose j*(n-i).choose k < 2^42)
    (sep : ∀ x y z X Y Z : ℕ, x+y+z ≤ n → X+Y+Z ≤ n →
      (x ≠ X ∨ y ≠ Y ∨ z ≠ Z) →
      x*a+y*b+z*c+42 ≤ X*a+Y*b+Z*c ∨ X*a+Y*b+Z*c+42 ≤ x*a+y*b+z*c) :
    (Nat.digits 2 ((1+2^a+2^b+2^c)^n)).sum =
    ∑ i ∈ range (n+1), ∑ j ∈ range (i+1), ∑ k ∈ range (n-i+1),
      (Nat.digits 2 (n.choose i*i.choose j*(n-i).choose k)).sum := by
  let S := (range (n+1)).sigma (fun i => range (i+1) ×ˢ range (n-i+1))
  let C : (Σ _ : ℕ, ℕ × ℕ) → ℕ :=
    fun x => (Nat.choose n x.1)*x.1.choose x.2.1*(n-x.1).choose x.2.2
  let E : (Σ _ : ℕ, ℕ × ℕ) → ℕ :=
    fun x => x.2.1*a + (x.1-x.2.1)*b + x.2.2*c
  have hb (i) (h : i ∈ S) : C i < 2^42 :=
    hb' i.1 i.2.1 i.2.2 (by simp only [S,mem_sigma,mem_range] at h; omega)
  have hs (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : i ≠ j) :
      E i+42 ≤ E j ∨ E j+42 ≤ E i := by
    obtain ⟨p,x,z⟩ := i
    obtain ⟨q,X,Z⟩ := j
    simp only [S,mem_sigma,mem_product,mem_range] at hi hj
    apply sep x (p-x) z X (q-X) Z (by omega) (by omega)
    by_contra! h
    obtain ⟨rfl,hy,rfl⟩ := h
    have : p=q := by omega
    subst q
    exact hne rfl
  have e := sumWeight C E 42 S hb hs (by decide) 0 (by intros; exact Nat.zero_le _)
  simp only [Nat.sub_zero,S,sum_sigma,sum_product,E,C] at e
  rw [expand4,e]

private theorem regular (a b c : ℕ)
    (sep : ∀ x y z X Y Z : ℕ, x+y+z ≤ 24 → X+Y+Z ≤ 24 →
      (x ≠ X ∨ y ≠ Y ∨ z ≠ Z) →
      x*a+y*b+z*c+42 ≤ X*a+Y*b+Z*c ∨ X*a+Y*b+Z*c+42 ≤ x*a+y*b+z*c) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^24)).sum := by
  have h := central (fun n => (Nat.digits 2 n).sum) 6
  rw [show 2*6=12 by decide,show 2*12=24 by decide] at h
  rw [Nat.odd_iff,weight4 24 a b c bound sep,h]
  exact Nat.odd_iff.mp center_odd

private theorem decompose (y : ℕ) (hm : y % 16 = 1) (hs : (Nat.digits 2 y).sum = 4) :
    ∃ a b c : ℕ, 4 ≤ a ∧ a < b ∧ b < c ∧ y = 1+2^a+2^b+2^c := by
  have h1 : (Nat.digits 2 1).sum = 1 := by decide
  have hpos : 0 < y/16 := by
    by_contra!
    have hy : y = 1 := by omega
    rw [hy,h1] at hs
    omega
  have he : y = 1+2^4*(y/16) := by omega
  obtain ⟨u,w,hw,hv⟩ := exists_odd_mul_two_pow (y/16) hpos
  have he' : w = 1+2^1*(w/2) := by have := Nat.odd_iff.mp hw; omega
  rw [he,splitWeight 1 _ 4 (by decide),hv,shiftWeight,he',
    splitWeight 1 _ 1 (by decide),h1] at hs
  obtain ⟨r,d,hd,hq⟩ := OMA.R_oeis_a178253_R1.decomp_weight_two (w/2) (by omega)
  refine ⟨4+u,4+u+1+r,4+u+1+r+d,by omega,by omega,by omega,?_⟩
  rw [he,hv,he',hq]
  simp only [pow_add]
  ring

/-
OEIS A178253, weight-four bases congruent to 1 modulo 16.
The earlier reductions by @ayame-aqua supply the binary weight lemmas.

Outside finitely many strips in the three exponents, the 24th power
has odd binary weight. Each coefficient in its multinomial expansion
fits in 42 bits. Symmetry pairs all contributions in the weight sum
except the middle coefficient. The three steps concern small first
exponents, resonances between the first two, and resonances involving
the third. For a fixed pair of first exponents outside the first two
cases, H3 has only boundedly many candidate third exponents.
-/

def H1 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a < 42 → a < b → b < c →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

def H2 : Prop :=
  ∀ a b c : ℕ, 42 ≤ a → a < b → b < c →
    (∃ i j : ℕ, 0 < i ∧ i ≤ 24 ∧ 0 < j ∧ j ≤ 24 ∧ Nat.dist (i*a) (j*b) < 42) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

def H3 : Prop :=
  ∀ a b c : ℕ, 42 ≤ a → a < b → b < c →
    (∀ i j : ℕ, 0 < i → i ≤ 24 → 0 < j → j ≤ 24 → 42 ≤ Nat.dist (i*a) (j*b)) →
    (∃ i j u v k : ℕ, 0 < k ∧ i+j ≤ 24 ∧ u+v+k ≤ 24 ∧
       Nat.dist (i*a+j*b) (u*a+v*b+k*c) < 42) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

theorem main : H1 → H2 → H3 → OMA.R_oeis_a178253_R1_H1_R1.H2 := by
  intro h1 h2 h3 y hm hw
  obtain ⟨a,b,c,ha,hab,hbc,rfl⟩ := decompose y hm hw
  by_cases hsmall : a < 42
  · exact h1 a b c ha hsmall hab hbc
  have hlarge : 42 ≤ a := by omega
  by_cases hh : ∀ i j : ℕ, 0 < i → i ≤ 24 → 0 < j → j ≤ 24 → 42 ≤ Nat.dist (i*a) (j*b)
  swap
  · push Not at hh
    exact h2 a b c hlarge hab hbc hh
  by_cases hh' : ∀ i j u v k : ℕ, 0 < k → i+j ≤ 24 → u+v+k ≤ 24 →
      42 ≤ Nat.dist (i*a+j*b) (u*a+v*b+k*c)
  swap
  · push Not at hh'
    exact h3 a b c hlarge hab hbc hh hh'
  refine ⟨24,by decide,regular a b c ?_⟩
  intro x y z X Y Z hx hX hn
  rcases lt_trichotomy z Z with hl | rfl | hg
  · have h := hh' x y X Y (Z-z) (by omega) (by omega) (by omega)
    have e := Nat.mul_le_mul_right c hl.le
    simp only [Nat.dist,Nat.sub_mul] at h
    omega
  · have inc (i j k : ℕ) (hk : 42 ≤ k) (h : i < j) : i*k+42 ≤ j*k := by
      have e := Nat.mul_le_mul_right k (show i+1 ≤ j by omega)
      rw [Nat.add_mul,one_mul] at e
      omega
    have gap (i j p q : ℕ) (hj : j ≤ 24) (hp : p ≤ 24) (hi : i < p) :
        i*a+j*b+42 ≤ p*a+q*b ∨ p*a+q*b+42 ≤ i*a+j*b := by
      have h := inc i p a hlarge hi
      by_cases e : j ≤ q
      · have := Nat.mul_le_mul_right b e
        omega
      have h' := hh (p-i) (j-q) (by omega) (by omega) (by omega) (by omega)
      have e' := Nat.mul_le_mul_right b (show q ≤ j by omega)
      simp only [Nat.dist,Nat.sub_mul] at h'
      omega
    rcases lt_trichotomy x X with hl | rfl | hg
    · have := gap x y X Y (by omega) (by omega) hl
      omega
    · rcases lt_or_gt_of_ne (show y ≠ Y by omega) with hl | hg
      · have := inc y Y b (by omega) hl
        omega
      · have := inc Y y b (by omega) hg
        omega
    · have := gap X Y x y (by omega) (by omega) hg
      omega
  · have h := hh' X Y x y (z-Z) (by omega) (by omega) (by omega)
    have e := Nat.mul_le_mul_right c hg.le
    simp only [Nat.dist,Nat.sub_mul] at h
    omega

end OMA.R_oeis_a178253_R1_H1_R1_H2_R1
