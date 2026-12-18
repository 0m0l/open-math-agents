import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/297420
-- and its sources #297326, #296973 and the merged A320574 proof for 401–650.
-- The prime tree through 8061 and the exchange certificate below are for
-- 5207–5699. The row bound works for either parity.
noncomputable section
namespace OMAHalfTurnPrice

open Finset

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (n : ℕ) : Finset (Edge n) := univ.filter fun e => e.1 < e.2

def gap {n : ℕ} (i j : Fin n) : ℕ := (i.val-j.val) + (j.val-i.val)

def label {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

def colors {n : ℕ} (p : Equiv.Perm (Fin n)) := (edges n).image (label p)

theorem label_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    label p (i,j) = ((gap i j ^ 2 + gap (p i) (p j) ^ 2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ) - b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ) - a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ) - b := by unfold gap; omega
      rw [e]
  simp only [label, Nat.cast_add, Nat.cast_pow, sq]

end OMAHalfTurnPrice
end

noncomputable section
namespace H1Exceptional
def gap {n : Nat} (u v : Fin n) : Nat :=
  (u.val - v.val) + (v.val - u.val)
end H1Exceptional
end

noncomputable section
namespace H1LongRows
open H1Exceptional Finset

def colLeg {n : ℕ} (p : Fin n → Fin n) (g : ℕ) (i : Fin (n-g)) : ℕ :=
  gap (p ⟨i.val, by have := i.isLt; omega⟩)
      (p ⟨i.val+g, by have := i.isLt; omega⟩)

theorem in_row_image {n g : ℕ} (p : Fin n → Fin n) (r s : Fin n)
    (hg : gap r s = g) :
    gap (p r) (p s) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
  have sorted (u v : Fin n) (hu : u.val ≤ v.val) (h : gap u v = g) :
      gap (p u) (p v) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    have eq : u.val + g = v.val := by unfold gap at h; omega
    let i : Fin (n-g) := ⟨u.val, by have := v.isLt; omega⟩
    refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
    unfold colLeg
    congr 2
    exact Fin.ext eq
  by_cases order : r.val ≤ s.val
  · exact sorted r s order hg
  · simpa only [gap, Nat.add_comm] using
      sorted s r (by omega) (by simpa only [gap, Nat.add_comm] using hg)

/-- Each old protected length can be charged to one of the n-g actual
row pairs of gap g, even when its original witness had column gap g. -/
theorem old_capacity {n g : ℕ} (p : Fin n → Fin n) (inv : ∀ i, p (p i) = i)
    (B : Finset ℕ)
    (protectedLeg : ∀ b ∈ B, ∀ u v : Fin n,
      gap u v ^ 2 + gap (p u) (p v) ^ 2 = g^2 + b^2 →
      (gap u v = g ∧ gap (p u) (p v) = b) ∨
      (gap u v = b ∧ gap (p u) (p v) = g))
    (old : ∀ b ∈ B, ∃ u v : Fin n,
      gap u v ^ 2 + gap (p u) (p v) ^ 2 = g^2 + b^2) :
    B.card ≤ n-g := by
  classical
  have sub : B ⊆ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    intro b hb
    obtain ⟨u,v,eq⟩ := old b hb
    rcases protectedLeg b hb u v eq with ⟨h,k⟩ | ⟨h,k⟩
    · simpa only [k] using in_row_image p u v h
    · simpa only [inv, h] using in_row_image p (p u) (p v) k
  simpa using (card_le_card sub).trans card_image_le


/-- A half-turn identifies the row pair starting at i with the one
starting at n-g-1-i. This also applies to columns of the inverse board. -/
theorem halfturn_row_capacity {n g : ℕ} (p : Fin n → Fin n)
    (turn : ∀ u v : Fin n, u.val + v.val + 1 = n →
      (p u).val + (p v).val + 1 = n) :
    ((univ : Finset (Fin (n-g))).image (colLeg p g)).card ≤ (n-g+1)/2 := by
  classical
  let m := (n-g+1)/2
  let first (i : Fin m) : Fin (n-g) := ⟨i.val, by have := i.isLt; dsimp [m] at *; omega⟩
  have sub : (univ : Finset (Fin (n-g))).image (colLeg p g) ⊆
      (univ : Finset (Fin m)).image (fun i => colLeg p g (first i)) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    by_cases h : i.val < m
    · exact mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩
    · have hi := i.isLt
      let j : Fin m := ⟨n-g-1-i.val, by dsimp [m] at *; omega⟩
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      have hj : (first j).val + i.val + g + 1 = n := by dsimp [first,j]; omega
      let u : Fin n := ⟨i.val, by omega⟩
      let v : Fin n := ⟨i.val+g, by omega⟩
      let x : Fin n := ⟨(first j).val, by omega⟩
      let y : Fin n := ⟨(first j).val+g, by omega⟩
      have ux := turn u y (by dsimp [u,y]; omega)
      have vx := turn v x (by dsimp [v,x]; omega)
      change gap (p x) (p y) = gap (p u) (p v)
      unfold gap
      omega
  simpa [m] using (card_le_card sub).trans card_image_le

end H1LongRows
end

noncomputable section
namespace H2LongRows

open Finset OMAHalfTurnPrice

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have eq := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at eq
  simpa only [Fin.rev_rev] using eq.symm

private theorem turns {n : ℕ} (p : Fin n → Fin n) (h : ∀ i, p i.rev = (p i).rev)
    (i j : Fin n) (eq : i.val + j.val + 1 = n) : (p i).val + (p j).val + 1 = n := by
  have hi := i.isLt
  have same : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [same,h,Fin.val_rev]
  have := (p i).isLt
  omega

/-- Each orientation uses at most ceil((n-g)/2) old protected lengths. -/
theorem old_lengths {n g : ℕ} (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm * p * Fin.revPerm = p) (B : Finset ℕ)
    (unique : ∀ b ∈ B, ∀ i j : Fin n, i < j →
      gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 →
      (gap i j = g ∧ gap (p i) (p j) = b) ∨
      (gap i j = b ∧ gap (p i) (p j) = g)) :
    (B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p)).card ≤ 2*((n-g+1)/2) := by
  let rows (f : Fin n → Fin n) := (univ : Finset (Fin (n-g))).image (H1LongRows.colLeg f g)
  have reverse (i : Fin n) : p.symm i.rev = (p.symm i).rev := by
    apply p.injective
    rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]
  have rowbound := H1LongRows.halfturn_row_capacity (g := g) p (turns p (commutes turn))
  have colbound := H1LongRows.halfturn_row_capacity (g := g) p.symm (turns p.symm reverse)
  have sub : B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p) ⊆ rows p ∪ rows p.symm := by
    intro b hb
    obtain ⟨inB,old⟩ := mem_filter.mp hb
    obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp old
    rw [label_eq] at eq
    have e : gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 := by exact_mod_cast eq
    rcases unique b inB i j (mem_filter.mp he).2 e with ⟨x,y⟩ | ⟨x,y⟩
    · apply mem_union_left
      rw [← y]
      exact H1LongRows.in_row_image p i j x
    · apply mem_union_right
      rw [← x]
      have found := H1LongRows.in_row_image p.symm (p i) (p j) y
      change H1Exceptional.gap i j ∈ (univ : Finset (Fin (n-g))).image
        (H1LongRows.colLeg p.symm g)
      simpa only [Equiv.symm_apply_apply] using found
  have le := (card_le_card sub).trans (card_union_le _ _)
  change (rows p).card ≤ _ at rowbound
  change (rows p.symm).card ≤ _ at colbound
  omega

/-- Distinct large legs in one trial give distinct certified fresh colors.
The bound across anchors therefore sums into the exact OMA sum over swaps. -/
theorem sum_gains {G J C : Type*} [DecidableEq G] [DecidableEq J] [DecidableEq C]
    (gaps : Finset G) (trials : Finset J) (good : G → Finset J)
    (fresh : J → Finset C) (color : J → G → C)
    (allowed : ∀ g ∈ gaps, good g ⊆ trials)
    (seen : ∀ g ∈ gaps, ∀ j ∈ good g, color j g ∈ fresh j)
    (distinct : ∀ j ∈ trials, ∀ g ∈ gaps, ∀ k ∈ gaps,
      j ∈ good g → j ∈ good k → color j g = color j k → g = k) :
    (∑ g ∈ gaps, (good g).card) ≤ ∑ j ∈ trials, (fresh j).card := by
  classical
  have each (g : G) (hg : g ∈ gaps) :
      (good g).card = ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    have eq : trials.filter (fun j => j ∈ good g) = good g := by
      ext j
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hj => allowed g hg hj
    simp [eq]
  calc
    _ = ∑ g ∈ gaps, ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := sum_congr rfl each
    _ = ∑ j ∈ trials, ∑ g ∈ gaps, (if j ∈ good g then 1 else 0 : ℕ) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      apply card_le_card_of_injOn (color j)
      · intro g hg
        exact seen g (mem_filter.mp hg).1 j (mem_filter.mp hg).2
      · intro g hg k hk eq
        exact distinct j hj g (mem_filter.mp hg).1 k (mem_filter.mp hk).1
          (mem_filter.mp hg).2 (mem_filter.mp hk).2 eq


def legal {n : ℕ} (x y : Fin n) : Prop :=
  x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)

theorem legal_of_exclusions {n : ℕ} {x y : Fin n}
    (hx : x.rev ≠ x) (hy : y.rev ≠ y) (xy : x ≠ y) (apart : y ≠ x.rev) :
    legal x y := by
  refine ⟨xy,?_⟩
  rintro i (rfl | rfl)
  · exact fun h => h.elim hx (Ne.symm apart)
  · rintro (eq | eq)
    · apply apart
      simpa only [Fin.rev_rev] using congrArg Fin.rev eq
    · exact hy eq

def view {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n) : ℤ :=
  ((x : ℤ)-i)^2 + ((p y : ℤ)-p i)^2

/-- The visible value from the rook moved into row x to an unchanged anchor i
really belongs to the OMA color set of the exchanged board. -/
theorem visible {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n)
    (ix : i ≠ x) (iy : i ≠ y) : view p x y i ∈ colors (p * Equiv.swap x y) := by
  let q := p * Equiv.swap x y
  have hit : label q (x,i) = view p x y i := by
    simp [label,view,q,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ix iy]
  rcases lt_or_gt_of_ne ix with lt | gt
  · refine mem_image.mpr ⟨(i,x), mem_filter.mpr ⟨mem_univ _,lt⟩, ?_⟩
    have swap : label q (i,x) = label q (x,i) := by simp only [label]; ring
    exact swap.trans hit
  · exact mem_image.mpr ⟨(x,i), mem_filter.mpr ⟨mem_univ _,gt⟩, hit⟩

/-- Interface for long-row interval certificates. Each incidence consists of
one surviving anchor and an absent squared length. Distinctness is needed
only among the anchors counted for the same trial. The conclusion is the
average-gain hypothesis in the submitted second half-turn reduction. -/
theorem interval_trials {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
    (anchors trials : Finset (Fin n)) (good : Fin n → Finset (Fin n))
    (allowed : ∀ i ∈ anchors, good i ⊆ trials)
    (ok : ∀ y ∈ trials, legal x y)
    (survive : ∀ i ∈ anchors, ∀ y ∈ good i, i ≠ x ∧ i ≠ y ∧ view p x y i ∉ colors p)
    (separate : ∀ y ∈ trials, ∀ i ∈ anchors, ∀ j ∈ anchors,
      y ∈ good i → y ∈ good j → view p x y i = view p x y j → i = j)
    (surplus : 3*trials.card < ∑ i ∈ anchors, (good i).card) :
    ∃ z : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal z y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap z y) \ colors p).card := by
  refine ⟨x,trials,ok,surplus.trans_le ?_⟩
  apply sum_gains anchors trials good _ (fun y i => view p x y i) allowed _ separate
  intro i hi y hy
  obtain ⟨ix,iy,absent⟩ := survive i hi y hy
  exact mem_sdiff.mpr ⟨visible p x y i ix iy, absent⟩

end H2LongRows
end

noncomputable section
namespace H2PrimeLegs

private theorem split_prime {p : ℕ} (hp : Nat.Prime p) {u v : ℤ}
    (h : (p : ℤ) ∣ u*v) : (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v := by
  simpa only [Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] using h

private theorem squares_zero {x y : ℤ} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  have hx : x^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  have hy : y^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  simpa using And.intro hx hy

private theorem positive_reps {a b c d m : ℤ}
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=m) (C : c^2+d^2=m)
    (divisor : m ∣ a*d-b*c ∨ m ∣ a*d+b*c) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ad := mul_pos ha hd
  have bc := mul_pos hb hc
  have dot_le : a*d+b*c ≤ m := by nlinarith only [A,C,sq_nonneg (a-d),sq_nonneg (b-c)]
  have hm : 0< m := by omega
  rcases divisor with hu | hv
  · have zero := Int.eq_zero_of_abs_lt_dvd hu (abs_lt.mpr (by constructor <;> omega))
    have det : (a*c+b*d)^2 + (a*d-b*c)^2 = m*m := by
      calc _ = (a^2+b^2)*(c^2+d^2) := by ring
           _ = _ := by rw [A,C]
    rw [zero] at det
    have prod : (a*c+b*d-m)*(a*c+b*d+m)=0 := by nlinarith only [det]
    have dot : a*c+b*d=m := by
      rcases mul_eq_zero.mp prod with h | h
      · omega
      · have := mul_pos ha hc
        have := mul_pos hb hd
        omega
    have z := squares_zero (x := a-c) (y := b-d) (by nlinarith only [A,C,dot])
    exact Or.inl (by omega)
  · have dot : a*d+b*c=m := by
      by_contra ne
      have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (lt_of_le_of_ne dot_le ne) hv
      omega
    have z := squares_zero (x := a-d) (y := b-c) (by nlinarith only [A,C,dot])
    exact Or.inr (by omega)

private theorem product_identity {a b c d m : ℤ} (A : a^2+b^2=m) (C : c^2+d^2=m) :
    (a*d-b*c)*(a*d+b*c)=m*(d^2-b^2) := by
  calc _ = (a^2+b^2)*d^2 - b^2*(c^2+d^2) := by ring
       _ = _ := by rw [A,C]; ring

/-- A prime norm has at most one unordered pair of positive legs. -/
theorem prime {a b c d p : ℕ} (hp : Nat.Prime p)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=p) (C : c^2+d^2=p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast C
  have split := split_prime hp ⟨_,product_identity A' C'⟩
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C' split
  exact_mod_cast eq

private theorem even_factors {a b c d m : ℤ} (A : a^2+b^2=2*m) (C : c^2+d^2=2*m) :
    (a*d-b*c)%2=0 ∧ (a*d+b*c)%2=0 := by
  have square (x : ℤ) : x^2%2 = x%2 := by
    rw [pow_two,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [h]
  have eqA : (a%2+b%2)%2=0 := by
    rw [← square a,← square b,← Int.add_emod,A]; omega
  have eqC : (c%2+d%2)%2=0 := by
    rw [← square c,← square d,← Int.add_emod,C]; omega
  rw [Int.sub_emod, Int.add_emod (a*d), Int.mul_emod a, Int.mul_emod b]
  have bb : b%2 = a%2 := by omega
  have dd : d%2 = c%2 := by omega
  rw [bb, dd]
  rcases Int.emod_two_eq_zero_or_one a with aa | aa <;>
    rcases Int.emod_two_eq_zero_or_one c with cc | cc <;> simp [aa,cc]

private theorem double_divides {p : ℕ} (odd : p%2=1) {x : ℤ}
    (hx : x%2=0) (div : (p:ℤ) ∣ x) : 2*(p:ℤ) ∣ x := by
  obtain ⟨k,rfl⟩ := div
  have odd' : (p:ℤ)%2=1 := by exact_mod_cast odd
  rw [Int.mul_emod,odd',one_mul,Int.emod_emod] at hx
  obtain ⟨l,hl⟩ := Int.dvd_of_emod_eq_zero hx
  exact ⟨l,by rw [hl]; ring⟩

/-- The odd prime factor in a twice-prime norm also forces uniqueness.
The determinant and the companion sum are even, so divisibility by p
lifts to divisibility by the complete norm. -/
theorem twice_prime {a b c d p : ℕ} (hp : Nat.Prime p) (odd : p%2=1)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=2*p) (C : c^2+d^2=2*p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=2*p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=2*p := by exact_mod_cast C
  have prod := product_identity A' C'
  have split := split_prime hp (u := (a:ℤ)*d-b*c) (v := (a:ℤ)*d+b*c)
    ⟨2*((d:ℤ)^2-b^2),by rw [prod]; ring⟩
  have even := even_factors A' C'
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C'
    (split.imp (double_divides odd even.1) (double_divides odd even.2))
  exact_mod_cast eq


private theorem mod_four_cases (z : ℕ) : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega

/-- Certificate obligation for a surviving entry of the odd-divisor sieve.
Excluding odd prime factors up to sqrt(2*g^2) suffices; no primality test
on the norm itself is assumed. -/
theorem sieve {g b a c : ℕ} (oddleg : g%2=1 ∨ b%2=1) (bp : 0< b) (bg : b< g)
    (survives : ∀ q : ℕ, Nat.Prime q → q≠2 → q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (ap : 0< a) (cp : 0< c) (eq : a^2+c^2=g^2+b^2) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  let m := g^2+b^2
  have gp : 0< g := by omega
  have gm : 2 ≤ g := by omega
  have big : 4< m := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self gm, Nat.mul_self_le_mul_self bp]
  have lim : m ≤ 2*g^2 := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self bg.le]
  have primeCore (u : ℕ) (hu : 1< u) (odd : u%2=1) (dv : u∣m) (ub : u≤ m) :
      Nat.Prime u := by
    by_contra composite
    have qp := Nat.minFac_prime (by omega : u≠1)
    have qd := Nat.minFac_dvd u
    have ne : u.minFac ≠ 2 := by
      intro two
      rw [two] at qd
      have := Nat.mod_eq_zero_of_dvd qd
      omega
    exact survives u.minFac qp ne ((Nat.minFac_sq_le_self (by omega) composite).trans
      (ub.trans lim)) (dvd_trans qd dv)
  by_cases even : m%2=0
  · have residues (x : ℕ) : x^2%4=0 ∧ x%2=0 ∨ x^2%4=1 ∧ x%2=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases x with h | h | h | h <;> simp [h] <;> omega
    have g4 := residues g
    have b4 := residues b
    have m4 : m%4=2 := by
      have e : m%4=(g^2%4+b^2%4)%4 := Nat.add_mod _ _ _
      omega
    have half : m=2*(m/2) := by omega
    have odd : (m/2)%2=1 := by omega
    have hp := primeCore (m/2) (by omega) odd ⟨2,by omega⟩ (by omega)
    exact twice_prime hp odd ap cp gp bp (eq.trans half) half
  · have hp := primeCore m (by omega) (by omega) (dvd_refl _) (le_refl _)
    exact prime hp ap cp gp bp eq rfl

/-- Descend any common factor of two, since every representation of a multiple
of four must have both coordinates even. The odd-prime test is inherited. -/
theorem unique {g b a c : ℕ} (bp : 0 < b) (bg : b < g)
    (alive : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q^2 ≤ 2*g^2 → ¬ q ∣ g^2+b^2)
    (ap : 0 < a) (cp : 0 < c) (eq : a^2+c^2=g^2+b^2) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  induction g using Nat.strong_induction_on generalizing b a c with
  | h g ih =>
    by_cases h : g%2=1 ∨ b%2=1
    · exact sieve h bp bg alive ap cp eq
    let G := g/2
    let B := b/2
    have eg : g = 2*G := by unfold G; omega
    have eb : b = 2*B := by unfold B; omega
    have p4 : (a^2+c^2)%4=0 := by
      rw [eq,eg,eb]
      exact Nat.mod_eq_zero_of_dvd ⟨G^2+B^2,by ring⟩
    rw [Nat.add_mod,pow_two,pow_two,Nat.mul_mod,Nat.mul_mod c] at p4
    have ac : a=2*(a/2) ∧ c=2*(c/2) := by
      rcases mod_four_cases a with ha|ha|ha|ha <;>
        rcases mod_four_cases c with hc|hc|hc|hc <;> simp [ha,hc] at p4 <;> omega
    have newEq : (a/2)^2+(c/2)^2=G^2+B^2 := by
      rw [ac.1,ac.2,eg,eb] at eq
      nlinarith only [eq]
    have newLive : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q^2 ≤ 2*G^2 → ¬ q ∣ G^2+B^2 := by
      intro q qp qo qsq hd
      apply alive q qp qo (qsq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
      rw [eg,eb,show (2*G)^2+(2*B)^2=4*(G^2+B^2) by ring]
      exact dvd_mul_of_dvd_right hd _
    have := ih G (by omega) (b:=B) (by omega) (by omega) newLive (by omega) (by omega) newEq
    omega


end H2PrimeLegs
end

noncomputable section
namespace H2IntervalCertificate

open Finset OMAHalfTurnPrice H2LongRows

def cols {n : ℕ} (c : Fin n) (B : Finset ℕ) :=
  univ.filter (fun j : Fin n => gap j c ∈ B)

def leftCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => b ≤ c.val)).card
def rightCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => c.val+b < n)).card

private theorem after_removing (B O : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (B.filter P).card-O.card ≤ ((B\O).filter P).card := by
  have eq : (B\O).filter P = B.filter P \ O := by ext b; simp [and_assoc,and_comm]
  rw [eq]
  have a := card_sdiff_add_card_inter (B.filter P) O
  have b : ((B.filter P) ∩ O).card ≤ O.card := card_le_card inter_subset_right
  omega

theorem count_columns {n : ℕ} (c : Fin n) (B : Finset ℕ) (pos : ∀ b ∈ B, 0 < b) :
    leftCount c B + rightCount c B ≤ (cols c B).card := by
  let L := (cols c B).filter (fun j => j < c)
  let R := (cols c B).filter (fun j => c < j)
  have left : leftCount c B ≤ L.card := by
    let f (b : ℕ) : Fin n := ⟨c.val-b, by have := c.isLt; omega⟩
    apply card_le_card_of_injOn f
    · intro b hb
      obtain ⟨inB,bc⟩ := mem_filter.mp hb
      have hp := pos b inB
      have e : gap (f b) c = b := by unfold gap f; simp only; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
        (show (f b).val < c.val by dsimp [f]; omega)⟩
    · intro a ha b hb e
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      have eq := congrArg Fin.val e
      dsimp [f] at eq
      omega
  have right : rightCount c B ≤ R.card := by
    let f (b : ℕ) : Fin n := if h : c.val+b< n then ⟨c.val+b,h⟩ else c
    apply card_le_card_of_injOn f
    · intro b hb
      obtain ⟨inB,bc⟩ := mem_filter.mp hb
      have hp := pos b inB
      have e : gap (f b) c = b := by simp only [f,dif_pos bc,gap]; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
        (show c.val < (f b).val by simp only [f,dif_pos bc]; omega)⟩
    · intro a ha b hb e
      have eq := congrArg Fin.val e
      simp only [f,dif_pos (mem_filter.mp ha).2,dif_pos (mem_filter.mp hb).2] at eq
      omega
  have dis : Disjoint L R := by
    rw [disjoint_left]
    intro j l r
    exact (mem_filter.mp l).2.not_gt (mem_filter.mp r).2
  have sub : L ∪ R ⊆ cols c B := union_subset (filter_subset _ _) (filter_subset _ _)
  have u := card_le_card sub
  rw [card_union_of_disjoint dis] at u
  omega

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

abbrev Protected {n : ℕ} (g : Fin n) (B : Finset ℕ) :=
  ∀ b ∈ B, ∀ a c : ℕ, 0 < a → a < n → 0 < c → c < n →
    a^2+c^2 = g.val^2+b^2 → (a=g.val ∧ c=b) ∨ (a=b ∧ c=g.val)

/-- Every input apart from the quantified board is finite arithmetic independent
of the permutation. Hence one certificate at a size applies to all half-turn
placements of that size. -/
theorem certified {n : ℕ} [NeZero n] (hn : 3 < n)
    (G : Finset (Fin n)) (B : Fin n → Finset ℕ) (floor : Fin n → ℕ)
    (short : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g.val)
    (unique : ∀ g ∈ G, Protected g (B g))
    (lower : ∀ g ∈ G, ∀ c : Fin n, floor g ≤
      ((leftCount c (B g) - 2*((n-g.val+1)/2)) + (rightCount c (B g) - 2*((n-g.val+1)/2))) - 3)
    (surplus : 3*n < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let middle : Fin n := ⟨(n-1)/2,by omega⟩
  let bad : Finset (Fin n) := {0,(0 : Fin n).rev,middle}
  let trials := (univ : Finset (Fin n)) \ bad
  let old (g : Fin n) := (B g).filter (fun b => ((g.val^2+b^2 : ℕ) : ℤ) ∈ colors p)
  let F (g : Fin n) := B g \ old g
  let good (g : Fin n) := ((cols (p g) (F g)).image p.symm) \ bad
  have boundGap (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ev : a.val ≠ b.val := fun e => ne (Fin.ext e)
    unfold gap; omega
  have cap (g : Fin n) (hg : g ∈ G) : (old g).card ≤ 2*((n-g.val+1)/2) := by
    apply old_lengths p turn
    intro b hb i j ij e
    have u := boundGap i j ij.ne
    have v := boundGap (p i) (p j) (p.injective.ne ij.ne)
    exact unique g hg b hb _ _ u.1 u.2 v.1 v.2 e
  have legalTrials (y : Fin n) (hy : y ∈ trials) : legal 0 y := by
    have h := (mem_sdiff.mp hy).2
    simp only [bad,mem_insert,mem_singleton,not_or] at h
    apply legal_of_exclusions _ _ (Ne.symm h.1) h.2.1
    · intro eq
      have e := congrArg Fin.val eq
      simp only [Fin.val_rev,Fin.val_zero] at e; omega
    · intro eq
      apply h.2.2
      apply Fin.ext
      have e := congrArg Fin.val eq
      simp only [Fin.val_rev] at e
      have := y.isLt
      dsimp [middle]; omega
  have facts (g y : Fin n) (hy : y ∈ good g) :
      gap (p y) (p g) ∈ F g := by
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_sdiff.mp hy).1
    subst y
    simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hj).2
  have counts (g : Fin n) (hg : g ∈ G) : floor g ≤ (good g).card := by
    have L := after_removing (B g) (old g) (fun b => b ≤ (p g).val)
    have R := after_removing (B g) (old g) (fun b => (p g).val+b < n)
    change leftCount (p g) (B g) - (old g).card ≤ leftCount (p g) (F g) at L
    change rightCount (p g) (B g) - (old g).card ≤ rightCount (p g) (F g) at R
    have C := count_columns (p g) (F g) (fun b hb => (short g hg b (mem_sdiff.mp hb).1).1)
    have imageSize := card_image_of_injective (cols (p g) (F g)) p.symm.injective
    have d := card_sdiff_add_card_inter ((cols (p g) (F g)).image p.symm) bad
    have inter : (((cols (p g) (F g)).image p.symm) ∩ bad).card ≤ bad.card :=
      card_le_card inter_subset_right
    have bsize : bad.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    have f := lower g hg (p g)
    have o := cap g hg
    change floor g ≤ (((cols (p g) (F g)).image p.symm) \ bad).card
    omega
  apply interval_trials p 0 G trials good
  · intro g _ y hy
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  · exact legalTrials
  · intro g hg y hy
    obtain ⟨hb,absent⟩ := mem_sdiff.mp (facts g y hy)
    have small := short g hg _ hb
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at small
    · intro eq; subst y; simp [gap] at small
    · rw [view_zero]
      exact fun present => absent (mem_filter.mpr ⟨hb,present⟩)
  · intro y _ g hg t ht gy ty e
    have gb := (mem_sdiff.mp (facts g y gy)).1
    have tb := (mem_sdiff.mp (facts t y ty)).1
    have gs := short g hg _ gb
    have ts := short t ht _ tb
    rw [view_zero,view_zero] at e
    have eq : t.val^2 + gap (p y) (p t)^2 = g.val^2 + gap (p y) (p g)^2 := by
      exact_mod_cast e.symm
    rcases unique g hg _ gb t.val _ (by omega) t.isLt ts.1 (by have := t.isLt; omega) eq with h | h
    · exact Fin.ext h.1.symm
    · omega
  · have tc : trials.card ≤ n := (card_le_card (subset_univ trials)).trans (by simp)
    exact (Nat.mul_le_mul_left 3 tc).trans_lt (surplus.trans_le (sum_le_sum counts))


/-- A single table works across an interval. Unique representations are
checked only in the box below Y. The two prefix counts use an X-column
subinterval containing the anchor, and the budget uses the upper endpoint. -/
theorem interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
    (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
    (gsmall : ∀ g ∈ G, g < X)
    (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
    (unique : ∀ g ∈ G, ∀ b ∈ B g, ∀ a c : ℕ, 0 < a → a < Y → 0 < c → c < Y →
      a^2+c^2=g^2+b^2 → (a=g ∧ c=b) ∨ (a=b ∧ c=g))
    (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
    (surplus : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  let S := univ.filter (fun g : Fin n => g.val ∈ G)
  have total : (∑ g ∈ S, floor g.val) = ∑ g ∈ G, floor g := by
    apply sum_bij (fun g _ => g.val)
    · exact fun _ hg => (mem_filter.mp hg).2
    · exact fun _ _ _ _ eq => Fin.ext eq
    · intro b hb
      let g : Fin n := ⟨b,lt_of_lt_of_le (gsmall b hb) lo⟩
      exact ⟨g,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
    · intro _ _; rfl
  apply certified (lt_of_lt_of_le start lo) S (fun g => B g.val) (fun g => floor g.val)
      (fun g hg => legs g.val (mem_filter.mp hg).2) _ _ _ p turn
  · intro g hg b hb a c ap an cp cn eq
    exact unique g.val (mem_filter.mp hg).2 b hb a c ap (an.trans_le hi) cp (cn.trans_le hi) eq
  · intro g hg c
    let k := min c.val (X-1)
    have hx : k < X := by dsimp [k]; omega
    have L : ((B g.val).filter (fun b => b ≤ k)).card ≤ leftCount c (B g.val) := by
      apply card_le_card
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.trans (min_le_left _ _)⟩
    have R : ((B g.val).filter (fun b => b ≤ X-1-k)).card ≤ rightCount c (B g.val) := by
      apply card_le_card
      intro b hb
      obtain ⟨inB,bt⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨inB,?_⟩
      have := c.isLt
      dsimp [k] at bt; omega
    have floorBound := lower g.val (mem_filter.mp hg).2 k hx
    omega
  · rw [total]
    exact (Nat.mul_le_mul_left 3 hi).trans_lt surplus


/-- Odd-divisor sieving certifies the uniqueness premise independently of the
upper coordinate bound. The remaining interval inputs are integer counts. -/
theorem sieved_interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
    (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
    (gsmall : ∀ g ∈ G, g < X)
    (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
    (sieved : ∀ g ∈ G, ∀ b ∈ B g, ∀ q : ℕ, Nat.Prime q → q≠2 →
      q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
    (surplus : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  apply interval start lo hi G B floor gsmall legs _ lower surplus p turn
  intro g hg b hb a c ap _ cp _ eq
  obtain ⟨bp,bg⟩ := legs g hg b hb
  exact H2PrimeLegs.unique bp bg (sieved g hg b hb) ap cp eq
end H2IntervalCertificate
end
noncomputable section
namespace H2RadixCount
open Finset

/-- Place the exponents in S in separate radix lanes of s bits. -/
def pack (s : ℕ) (S : Finset ℕ) := ∑ d ∈ S, 2^(s*d)

/-- Since every radix power equals one modulo radix minus one, a bounded
finite cardinality is recovered by a single remainder. -/
theorem pack_mod (s : ℕ) (S : Finset ℕ) (base : 1<2^s) (few : S.card<2^s-1) :
    pack s S % (2^s-1)=S.card := by
  let q := 2^s-1
  have unit : Nat.ModEq q (2^s) 1 := by
    change 2^s%q=1%q
    have eq : 2^s=q+1 := by dsimp [q]; omega
    conv_lhs => rw [eq]
    simp
  have modulus (T : Finset ℕ) : Nat.ModEq q (pack s T) T.card := by
    induction T using Finset.induction_on with
    | empty => simp [pack,Nat.ModEq]
    | @insert a T ha ih =>
      rw [pack,sum_insert ha,card_insert_of_notMem ha,pow_mul, Nat.add_comm T.card]
      have one : Nat.ModEq q ((2^s)^a) 1 := by simpa using unit.pow a
      exact one.add ih
  have done : pack s S%q=S.card%q := modulus S
  exact done.trans (Nat.mod_eq_of_lt few)

private theorem pack_bounded (s : ℕ) (sp : 0< s) (k : ℕ) :
    ∀ (S : Finset ℕ), (∀ d∈S, d< k) →
    pack s S<2^(s*k) ∧
      ∀ i : ℕ, (pack s S).testBit i=true ↔ ∃ d∈S, s*d=i := by
  induction k with
  | zero =>
    intro S h
    have E : S=∅ := eq_empty_iff_forall_notMem.mpr (fun d hd => by have := h d hd; omega)
    simp [E,pack]
  | succ k ih =>
    intro S h
    have grow : s*k+1≤ s*(k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have bound := Nat.pow_le_pow_right (by decide : 0<2) grow
    by_cases has : k∈S
    · let T := S.erase k
      have small : ∀ d∈T, d< k := by
        intro d hd
        obtain ⟨ne,old⟩ := mem_erase.mp hd
        have := h d old
        omega
      obtain ⟨below,bits⟩ := ih T small
      have eq : pack s S=pack s T+2^(s*k) := by
        have e : insert k T=S := insert_erase has
        conv_lhs => rw [← e,pack,sum_insert (notMem_erase _ _),Nat.add_comm]
        rfl
      refine ⟨?_,?_⟩
      · rw [eq]
        rw [pow_succ] at bound
        omega
      · intro i
        rw [eq,← Nat.or_two_pow_eq_add_of_lt below,Nat.testBit_or,Bool.or_eq_true,
          Nat.testBit_two_pow,bits,decide_eq_true_eq]
        constructor
        · rintro (⟨d,hd,e⟩|e)
          · exact ⟨d,(mem_erase.mp hd).2,e⟩
          · exact ⟨k,has,e⟩
        · rintro ⟨d,hd,e⟩
          by_cases same : d=k
          · exact Or.inr (same ▸ e)
          · exact Or.inl ⟨d,mem_erase.mpr ⟨same,hd⟩,e⟩
    · obtain ⟨lo,bits⟩ := ih S (fun d hd => by
        have := h d hd
        have ne : d≠k := by rintro rfl; exact has hd
        omega)
      exact ⟨lo.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega)),bits⟩

theorem pack_bits (s : ℕ) (sp : 0< s) (S : Finset ℕ) (i : ℕ) :
    (pack s S).testBit i=true ↔ ∃ d∈S, s*d=i := by
  exact (pack_bounded s sp (S.sup id+1) S (fun d hd =>
    Nat.lt_succ_of_le (le_sup (f := id) hd))).2 i

/-- An arbitrary independently computed integer with exactly these
occupied bit positions has the same single-remainder cardinality. -/
theorem read_count {s m : ℕ} (sp : 0< s) (S : Finset ℕ)
    (support : ∀ i, m.testBit i=true ↔ ∃ d∈S, s*d=i) (few : S.card<2^s-1) :
    m%(2^s-1)=S.card := by
  have eq : m=pack s S := Nat.eq_of_testBit_eq (fun i => Bool.eq_iff_iff.mpr
    ((support i).trans (pack_bits s sp S i).symm))
  exact eq ▸ pack_mod s S (by omega) few

end H2RadixCount
end

noncomputable section
namespace RookSweep
open Finset H2RadixCount

/-- The repeating low-bit mask, represented as a geometric series. -/
def pattern (L : ℕ) : ℕ := ((1 <<< (16*L))-1)/65535

private theorem pattern_eq (L : ℕ) : pattern L=pack 16 (range L) := by
  have mul (k : ℕ) : pack 16 (range k)*65535=2^(16*k)-1 := by
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      have step : pack 16 (range (k+1))=pack 16 (range k)+2^(16*k) := by
        simp [pack,sum_range_succ]
      rw [step,Nat.add_mul,ih,show 16*(k+1)=16*k+16 by omega,pow_add]
      have pos : 0<2^(16*k) := Nat.two_pow_pos _
      norm_num
      omega
  rw [pattern,Nat.one_shiftLeft,←mul L,Nat.mul_div_cancel _ (by decide)]

def classWord (A L r : ℕ) := (A >>> r) &&& pattern L

theorem class_count_fiber {A L : ℕ} (S : Finset ℕ) (r : ℕ) (hr : r<16)
    (bits : ∀ i, A.testBit i=true ↔ i∈S) (bound : ∀ i∈S, i<16*L)
    (few : (S.filter fun i => i%16=r).card<65535) :
    classWord A L r%65535=(S.filter fun i => i%16=r).card := by
  let C := S.filter fun i => i%16=r
  let D := C.image (fun i => i/16)
  have card : D.card=C.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    have aa : a%16=r := (mem_filter.mp ha).2
    have bb : b%16=r := (mem_filter.mp hb).2
    change a/16=b/16 at eq
    omega
  change _=C.card
  rw [←card]
  have cap : D.card < 2^16-1 := by
    rw [card]
    exact few
  apply read_count (s := 16) (by decide) D _ cap
  intro i
  rw [classWord,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,pattern_eq,
    pack_bits 16 (by decide),bits]
  constructor
  · rintro ⟨hit,⟨j,hj,e⟩⟩
    refine ⟨(r+i)/16,mem_image.mpr ⟨r+i,mem_filter.mpr ⟨hit,by omega⟩,rfl⟩,by omega⟩
  · rintro ⟨j,hj,eq⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    obtain ⟨ins,modulus⟩ := mem_filter.mp hd
    have small := bound d ins
    have e : r+i=d := by omega
    exact ⟨e ▸ ins,⟨d/16,mem_range.mpr (by omega),eq⟩⟩

theorem class_count {A L : ℕ} (S : Finset ℕ) (r : ℕ) (hr : r<16)
    (bits : ∀ i, A.testBit i=true ↔ i∈S) (bound : ∀ i∈S, i<16*L) (few : S.card<65535) :
    classWord A L r%65535=(S.filter fun i => i%16=r).card :=
  class_count_fiber S r hr bits bound ((card_le_card (filter_subset _ _)).trans_lt few)

def prodOddTree (fuel lo hi : Nat) : Nat :=
  if lo > hi then 1
  else if lo == hi then 2 * lo + 1
  else match fuel with
    | 0 => 1
    | f + 1 =>
      let mid := (lo + hi) / 2
      prodOddTree f lo mid * prodOddTree f (mid + 1) hi

private theorem dvd_prodOddTree :
    ∀ fuel lo hi k : Nat, lo ≤ k → k ≤ hi → hi - lo < (2 : Nat) ^ fuel →
      (2 * k + 1) ∣ prodOddTree fuel lo hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi k hlo hhi hlt
    have heq : lo = hi := by omega
    subst heq
    have hk : k = lo := by omega
    subst hk
    unfold prodOddTree
    have hnotgt : ¬ (k > k) := by omega
    simp only [hnotgt, ↓reduceIte, beq_self_eq_true]; exact dvd_refl _
  | succ f ih =>
    intro lo hi k hlo hhi hlt
    unfold prodOddTree
    have hnotgt : ¬ (lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte]
    by_cases heq : lo = hi
    · subst heq
      have hk : k = lo := by omega
      subst hk
      simp only [beq_self_eq_true, ↓reduceIte]; exact dvd_refl _
    · have hneq : (lo == hi) = false := beq_false_of_ne heq
      simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      set mid := (lo + hi) / 2
      have hpow : (2 : Nat) ^ (f + 1) = 2 * (2 : Nat) ^ f := by ring
      by_cases hk : k ≤ mid
      · have h1 : mid - lo < 2 ^ f := by omega
        exact dvd_mul_of_dvd_left (ih lo mid k hlo hk h1) _
      · have h2 : hi - (mid + 1) < 2 ^ f := by omega
        exact dvd_mul_of_dvd_right (ih (mid + 1) hi k (by omega) hhi h2) _

private theorem prime_dvd_oddProd {q : Nat} (hq : Nat.Prime q) (hne2 : q ≠ 2)
    (hle : q ≤ 8061) : q ∣ prodOddTree 14 1 4030 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact False.elim (hne2 rfl)
    · exact h
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  let k := (q - 1) / 2
  have hqeq : q = 2 * k + 1 := by omega
  rw [hqeq]
  exact dvd_prodOddTree 14 1 4030 k (by omega) (by omega) (by norm_num)



private def testPrime (q : ℕ) : Bool :=
  (2 ≤ q) && (q ≤ 8061) && (Nat.gcd q (Nat.factorial (min (q-1) 90)) == 1)

private theorem testPrime_sound {q : ℕ} (h : testPrime q = true) : q.Prime := by
  simp only [testPrime,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨lo,hi⟩,cop⟩ := h
  by_contra bad
  have lb := (Nat.minFac_prime (show q≠1 by omega)).two_le
  have sq := Nat.minFac_sq_le_self (show 0<q by omega) bad
  have small : q.minFac ≤ min (q-1) 90 := by
    rw [le_min_iff]
    have less : q.minFac < q := by nlinarith
    exact ⟨by omega, by nlinarith⟩
  have divides := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) small)
  rw [cop] at divides
  have := Nat.le_of_dvd (by decide : 0 < 1) divides
  omega

inductive Book where
  | leaf (q r : ℕ)
  | fork (a b : Book)

def Book.mass : Book → ℕ
  | .leaf q _ => q ^ (8061 / (q-1))
  | .fork a b => a.mass * b.mass

def Book.audit : Book → Bool
  | .leaf q r => testPrime q && (if r == 0 then q % 4 == 3 else (r*r + 1) % q == 0)
  | .fork a b => a.audit && b.audit

def stripe (q : ℕ) : ℕ :=
  ((1 <<< (q*(5699/q+1))) - 1) / ((1 <<< q) - 1)

def strike (g q r : ℕ) : ℕ :=
  if r == 0 then if g % q == 0 then stripe q else 0 else
    let x := r*g % q
    (stripe q <<< x) ||| (stripe q <<< (q - x))

def Book.block (g : ℕ) : Book → ℕ
  | .leaf q r => strike g q r
  | .fork a b => a.block g ||| b.block g

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
def table : Book := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 3 0) (.fork (.leaf 5 2) (.leaf 7 0))) (.fork (.fork (.leaf 11 0) (.leaf 13 5)) (.fork (.leaf 17 4) (.leaf 19 0)))) (.fork (.fork (.fork (.leaf 23 0) (.leaf 29 12)) (.fork (.leaf 31 0) (.leaf 37 6))) (.fork (.fork (.leaf 41 9) (.leaf 43 0)) (.fork (.leaf 47 0) (.leaf 53 23)))))
    (.fork (.fork (.fork (.fork (.leaf 59 0) (.leaf 61 11)) (.fork (.leaf 67 0) (.leaf 71 0))) (.fork (.fork (.leaf 73 27) (.leaf 79 0)) (.fork (.leaf 83 0) (.leaf 89 34)))) (.fork (.fork (.fork (.leaf 97 22) (.leaf 101 10)) (.fork (.leaf 103 0) (.leaf 107 0))) (.fork (.fork (.leaf 109 33) (.leaf 113 15)) (.fork (.leaf 127 0) (.leaf 131 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 137 37) (.leaf 139 0)) (.fork (.leaf 149 44) (.leaf 151 0))) (.fork (.fork (.leaf 157 28) (.leaf 163 0)) (.fork (.leaf 167 0) (.leaf 173 80)))) (.fork (.fork (.fork (.leaf 179 0) (.leaf 181 19)) (.fork (.leaf 191 0) (.leaf 193 81))) (.fork (.fork (.leaf 197 14) (.leaf 199 0)) (.fork (.leaf 211 0) (.leaf 223 0)))))
    (.fork (.fork (.fork (.fork (.leaf 227 0) (.leaf 229 107)) (.fork (.leaf 233 89) (.leaf 239 0))) (.fork (.fork (.leaf 241 64) (.leaf 251 0)) (.fork (.leaf 257 16) (.leaf 263 0)))) (.fork (.fork (.fork (.leaf 269 82) (.leaf 271 0)) (.fork (.leaf 277 60) (.leaf 281 53))) (.fork (.fork (.leaf 283 0) (.leaf 293 138)) (.fork (.leaf 307 0) (.leaf 311 0)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 313 25) (.fork (.leaf 317 114) (.leaf 331 0))) (.fork (.fork (.leaf 337 148) (.leaf 347 0)) (.fork (.leaf 349 136) (.leaf 353 42)))) (.fork (.fork (.fork (.leaf 359 0) (.leaf 367 0)) (.fork (.leaf 373 104) (.leaf 379 0))) (.fork (.fork (.leaf 383 0) (.leaf 389 115)) (.fork (.leaf 397 63) (.leaf 401 20)))))
    (.fork (.fork (.fork (.fork (.leaf 409 143) (.leaf 419 0)) (.fork (.leaf 421 29) (.leaf 431 0))) (.fork (.fork (.leaf 433 179) (.leaf 439 0)) (.fork (.leaf 443 0) (.leaf 449 67)))) (.fork (.fork (.fork (.leaf 457 109) (.leaf 461 48)) (.fork (.leaf 463 0) (.leaf 467 0))) (.fork (.fork (.leaf 479 0) (.leaf 487 0)) (.fork (.leaf 491 0) (.leaf 499 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 503 0) (.leaf 509 208)) (.fork (.leaf 521 235) (.leaf 523 0))) (.fork (.fork (.leaf 541 52) (.leaf 547 0)) (.fork (.leaf 557 118) (.leaf 563 0)))) (.fork (.fork (.fork (.leaf 569 86) (.leaf 571 0)) (.fork (.leaf 577 24) (.leaf 587 0))) (.fork (.fork (.leaf 593 77) (.leaf 599 0)) (.fork (.leaf 601 125) (.leaf 607 0)))))
    (.fork (.fork (.fork (.fork (.leaf 613 35) (.leaf 617 194)) (.fork (.leaf 619 0) (.leaf 631 0))) (.fork (.fork (.leaf 641 154) (.leaf 643 0)) (.fork (.leaf 647 0) (.leaf 653 149)))) (.fork (.fork (.fork (.leaf 659 0) (.leaf 661 106)) (.fork (.leaf 673 58) (.leaf 677 26))) (.fork (.fork (.leaf 683 0) (.leaf 691 0)) (.fork (.leaf 701 135) (.leaf 709 96))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 719 0) (.fork (.leaf 727 0) (.leaf 733 353))) (.fork (.fork (.leaf 739 0) (.leaf 743 0)) (.fork (.leaf 751 0) (.leaf 757 87)))) (.fork (.fork (.fork (.leaf 761 39) (.leaf 769 62)) (.fork (.leaf 773 317) (.leaf 787 0))) (.fork (.fork (.leaf 797 215) (.leaf 809 318)) (.fork (.leaf 811 0) (.leaf 821 295)))))
    (.fork (.fork (.fork (.fork (.leaf 823 0) (.leaf 827 0)) (.fork (.leaf 829 246) (.leaf 839 0))) (.fork (.fork (.leaf 853 333) (.leaf 857 207)) (.fork (.leaf 859 0) (.leaf 863 0)))) (.fork (.fork (.fork (.leaf 877 151) (.leaf 881 387)) (.fork (.leaf 883 0) (.leaf 887 0))) (.fork (.fork (.leaf 907 0) (.leaf 911 0)) (.fork (.leaf 919 0) (.leaf 929 324))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 937 196) (.leaf 941 97)) (.fork (.leaf 947 0) (.leaf 953 442))) (.fork (.fork (.leaf 967 0) (.leaf 971 0)) (.fork (.leaf 977 252) (.leaf 983 0)))) (.fork (.fork (.fork (.leaf 991 0) (.leaf 997 161)) (.fork (.leaf 1009 469) (.leaf 1013 45))) (.fork (.fork (.leaf 1019 0) (.leaf 1021 374)) (.fork (.leaf 1031 0) (.leaf 1033 355)))))
    (.fork (.fork (.fork (.fork (.leaf 1039 0) (.leaf 1049 426)) (.fork (.leaf 1051 0) (.leaf 1061 103))) (.fork (.fork (.leaf 1063 0) (.leaf 1069 249)) (.fork (.leaf 1087 0) (.leaf 1091 0)))) (.fork (.fork (.fork (.leaf 1093 530) (.leaf 1097 341)) (.fork (.leaf 1103 0) (.leaf 1109 354))) (.fork (.fork (.leaf 1117 214) (.leaf 1123 0)) (.fork (.leaf 1129 168) (.leaf 1151 0)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 1153 140) (.leaf 1163 0)) (.fork (.leaf 1171 0) (.leaf 1181 243))) (.fork (.fork (.leaf 1187 0) (.leaf 1193 186)) (.fork (.leaf 1201 49) (.leaf 1213 495)))) (.fork (.fork (.fork (.leaf 1217 78) (.leaf 1223 0)) (.fork (.leaf 1229 597) (.leaf 1231 0))) (.fork (.fork (.leaf 1237 546) (.leaf 1249 585)) (.fork (.leaf 1259 0) (.leaf 1277 113)))))
    (.fork (.fork (.fork (.fork (.leaf 1279 0) (.leaf 1283 0)) (.fork (.leaf 1289 479) (.leaf 1291 0))) (.fork (.fork (.leaf 1297 36) (.leaf 1301 51)) (.fork (.leaf 1303 0) (.leaf 1307 0)))) (.fork (.fork (.fork (.leaf 1319 0) (.leaf 1321 257)) (.fork (.leaf 1327 0) (.leaf 1361 614))) (.fork (.fork (.leaf 1367 0) (.leaf 1373 668)) (.fork (.leaf 1381 366) (.leaf 1399 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 1409 452) (.leaf 1423 0)) (.fork (.leaf 1427 0) (.leaf 1429 620))) (.fork (.fork (.leaf 1433 542) (.leaf 1439 0)) (.fork (.leaf 1447 0) (.leaf 1451 0)))) (.fork (.fork (.fork (.leaf 1453 497) (.leaf 1459 0)) (.fork (.leaf 1471 0) (.leaf 1481 465))) (.fork (.fork (.leaf 1483 0) (.leaf 1487 0)) (.fork (.leaf 1489 225) (.leaf 1493 432)))))
    (.fork (.fork (.fork (.fork (.leaf 1499 0) (.leaf 1511 0)) (.fork (.leaf 1523 0) (.leaf 1531 0))) (.fork (.fork (.leaf 1543 0) (.leaf 1549 88)) (.fork (.leaf 1553 339) (.leaf 1559 0)))) (.fork (.fork (.fork (.leaf 1567 0) (.leaf 1571 0)) (.fork (.leaf 1579 0) (.leaf 1583 0))) (.fork (.fork (.leaf 1597 610) (.leaf 1601 40)) (.fork (.leaf 1607 0) (.leaf 1609 523)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 1613 127) (.fork (.leaf 1619 0) (.leaf 1621 166))) (.fork (.fork (.leaf 1627 0) (.leaf 1637 316)) (.fork (.leaf 1657 783) (.leaf 1663 0)))) (.fork (.fork (.fork (.leaf 1667 0) (.leaf 1669 220)) (.fork (.leaf 1693 92) (.leaf 1697 414))) (.fork (.fork (.leaf 1699 0) (.leaf 1709 390)) (.fork (.leaf 1721 473) (.leaf 1723 0)))))
    (.fork (.fork (.fork (.fork (.leaf 1733 410) (.leaf 1741 59)) (.fork (.leaf 1747 0) (.leaf 1753 713))) (.fork (.fork (.leaf 1759 0) (.leaf 1777 775)) (.fork (.leaf 1783 0) (.leaf 1787 0)))) (.fork (.fork (.fork (.leaf 1789 724) (.leaf 1801 824)) (.fork (.leaf 1811 0) (.leaf 1823 0))) (.fork (.fork (.leaf 1831 0) (.leaf 1847 0)) (.fork (.leaf 1861 61) (.leaf 1867 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 1871 0) (.leaf 1873 737)) (.fork (.leaf 1877 137) (.leaf 1879 0))) (.fork (.fork (.leaf 1889 331) (.leaf 1901 218)) (.fork (.leaf 1907 0) (.leaf 1913 712)))) (.fork (.fork (.fork (.leaf 1931 0) (.leaf 1933 598)) (.fork (.leaf 1949 589) (.leaf 1951 0))) (.fork (.fork (.leaf 1973 259) (.leaf 1979 0)) (.fork (.leaf 1987 0) (.leaf 1993 834)))))
    (.fork (.fork (.fork (.fork (.leaf 1997 412) (.leaf 1999 0)) (.fork (.leaf 2003 0) (.leaf 2011 0))) (.fork (.fork (.leaf 2017 229) (.leaf 2027 0)) (.fork (.leaf 2029 992) (.leaf 2039 0)))) (.fork (.fork (.fork (.leaf 2053 244) (.leaf 2063 0)) (.fork (.leaf 2069 164) (.leaf 2081 102))) (.fork (.fork (.leaf 2083 0) (.leaf 2087 0)) (.fork (.leaf 2089 789) (.leaf 2099 0)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 2111 0) (.fork (.leaf 2113 65) (.leaf 2129 372))) (.fork (.fork (.leaf 2131 0) (.leaf 2137 296)) (.fork (.leaf 2141 419) (.leaf 2143 0)))) (.fork (.fork (.fork (.leaf 2153 232) (.leaf 2161 147)) (.fork (.leaf 2179 0) (.leaf 2203 0))) (.fork (.fork (.leaf 2207 0) (.leaf 2213 1083)) (.fork (.leaf 2221 790) (.leaf 2237 1021)))))
    (.fork (.fork (.fork (.fork (.leaf 2239 0) (.leaf 2243 0)) (.fork (.leaf 2251 0) (.leaf 2267 0))) (.fork (.fork (.leaf 2269 982) (.leaf 2273 290)) (.fork (.leaf 2281 710) (.leaf 2287 0)))) (.fork (.fork (.fork (.leaf 2293 600) (.leaf 2297 365)) (.fork (.leaf 2309 688) (.leaf 2311 0))) (.fork (.fork (.leaf 2333 108) (.leaf 2339 0)) (.fork (.leaf 2341 153) (.leaf 2347 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 2351 0) (.leaf 2357 633)) (.fork (.leaf 2371 0) (.leaf 2377 1134))) (.fork (.fork (.leaf 2381 69) (.leaf 2383 0)) (.fork (.leaf 2389 285) (.leaf 2393 971)))) (.fork (.fork (.fork (.leaf 2399 0) (.leaf 2411 0)) (.fork (.leaf 2417 592) (.leaf 2423 0))) (.fork (.fork (.leaf 2437 398) (.leaf 2441 672)) (.fork (.leaf 2447 0) (.leaf 2459 0)))))
    (.fork (.fork (.fork (.fork (.leaf 2467 0) (.leaf 2473 567)) (.fork (.leaf 2477 915) (.leaf 2503 0))) (.fork (.fork (.leaf 2521 71) (.leaf 2531 0)) (.fork (.leaf 2539 0) (.leaf 2543 0)))) (.fork (.fork (.fork (.leaf 2549 357) (.leaf 2551 0)) (.fork (.leaf 2557 611) (.leaf 2579 0))) (.fork (.fork (.leaf 2591 0) (.leaf 2593 918)) (.fork (.leaf 2609 389) (.leaf 2617 667))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2621 472) (.fork (.leaf 2633 1224) (.leaf 2647 0))) (.fork (.fork (.leaf 2657 163) (.leaf 2659 0)) (.fork (.leaf 2663 0) (.leaf 2671 0)))) (.fork (.fork (.fork (.leaf 2677 550) (.leaf 2683 0)) (.fork (.leaf 2687 0) (.leaf 2689 1142))) (.fork (.fork (.leaf 2693 859) (.leaf 2699 0)) (.fork (.leaf 2707 0) (.leaf 2711 0)))))
    (.fork (.fork (.fork (.fork (.leaf 2713 887) (.leaf 2719 0)) (.fork (.leaf 2729 1102) (.leaf 2731 0))) (.fork (.fork (.leaf 2741 656) (.leaf 2749 640)) (.fork (.leaf 2753 794) (.leaf 2767 0)))) (.fork (.fork (.fork (.leaf 2777 190) (.leaf 2789 167)) (.fork (.leaf 2791 0) (.leaf 2797 603))) (.fork (.fork (.leaf 2801 1258) (.leaf 2803 0)) (.fork (.leaf 2819 0) (.leaf 2833 1357))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 2837 416) (.leaf 2843 0)) (.fork (.leaf 2851 0) (.leaf 2857 896))) (.fork (.fork (.leaf 2861 1202) (.leaf 2879 0)) (.fork (.leaf 2887 0) (.leaf 2897 1120)))) (.fork (.fork (.fork (.leaf 2903 0) (.leaf 2909 878)) (.fork (.leaf 2917 54) (.leaf 2927 0))) (.fork (.fork (.leaf 2939 0) (.leaf 2953 1226)) (.fork (.leaf 2957 1222) (.leaf 2963 0)))))
    (.fork (.fork (.fork (.fork (.leaf 2969 964) (.leaf 2971 0)) (.fork (.leaf 2999 0) (.leaf 3001 1353))) (.fork (.fork (.leaf 3011 0) (.leaf 3019 0)) (.fork (.leaf 3023 0) (.leaf 3037 281)))) (.fork (.fork (.fork (.leaf 3041 774) (.leaf 3049 475)) (.fork (.leaf 3061 501) (.leaf 3067 0))) (.fork (.fork (.leaf 3079 0) (.leaf 3083 0)) (.fork (.leaf 3089 393) (.leaf 3109 727)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 3119 0) (.leaf 3121 79)) (.fork (.leaf 3137 56) (.leaf 3163 0))) (.fork (.fork (.leaf 3167 0) (.leaf 3169 1325)) (.fork (.leaf 3181 282) (.leaf 3187 0)))) (.fork (.fork (.fork (.leaf 3191 0) (.leaf 3203 0)) (.fork (.leaf 3209 484) (.leaf 3217 1436))) (.fork (.fork (.leaf 3221 234) (.leaf 3229 839)) (.fork (.leaf 3251 0) (.leaf 3253 1598)))))
    (.fork (.fork (.fork (.fork (.leaf 3257 291) (.leaf 3259 0)) (.fork (.leaf 3271 0) (.leaf 3299 0))) (.fork (.fork (.leaf 3301 1212) (.leaf 3307 0)) (.fork (.leaf 3313 407) (.leaf 3319 0)))) (.fork (.fork (.fork (.leaf 3323 0) (.leaf 3329 1600)) (.fork (.leaf 3331 0) (.leaf 3343 0))) (.fork (.fork (.leaf 3347 0) (.leaf 3359 0)) (.fork (.leaf 3361 900) (.leaf 3371 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 3373 1105) (.leaf 3389 1344)) (.fork (.leaf 3391 0) (.leaf 3407 0))) (.fork (.fork (.leaf 3413 1471) (.leaf 3433 1651)) (.fork (.leaf 3449 1122) (.leaf 3457 708)))) (.fork (.fork (.fork (.leaf 3461 1453) (.leaf 3463 0)) (.fork (.leaf 3467 0) (.leaf 3469 1003))) (.fork (.fork (.leaf 3491 0) (.leaf 3499 0)) (.fork (.leaf 3511 0) (.leaf 3517 596)))))
    (.fork (.fork (.fork (.fork (.leaf 3527 0) (.leaf 3529 808)) (.fork (.leaf 3533 548) (.leaf 3539 0))) (.fork (.fork (.leaf 3541 852) (.leaf 3547 0)) (.fork (.leaf 3557 943) (.leaf 3559 0)))) (.fork (.fork (.fork (.leaf 3571 0) (.leaf 3581 364)) (.fork (.leaf 3583 0) (.leaf 3593 1153))) (.fork (.fork (.leaf 3607 0) (.leaf 3613 85)) (.fork (.leaf 3617 1234) (.leaf 3623 0))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 3631 0) (.fork (.leaf 3637 1027) (.leaf 3643 0))) (.fork (.fork (.leaf 3659 0) (.leaf 3671 0)) (.fork (.leaf 3673 994) (.leaf 3677 1309)))) (.fork (.fork (.fork (.leaf 3691 0) (.leaf 3697 1131)) (.fork (.leaf 3701 1279) (.leaf 3709 1609))) (.fork (.fork (.leaf 3719 0) (.leaf 3727 0)) (.fork (.leaf 3733 851) (.leaf 3739 0)))))
    (.fork (.fork (.fork (.fork (.leaf 3761 604) (.leaf 3767 0)) (.fork (.leaf 3769 1445) (.leaf 3779 0))) (.fork (.fork (.leaf 3793 803) (.leaf 3797 742)) (.fork (.leaf 3803 0) (.leaf 3821 376)))) (.fork (.fork (.fork (.leaf 3823 0) (.leaf 3833 361)) (.fork (.leaf 3847 0) (.leaf 3851 0))) (.fork (.fork (.leaf 3853 1305) (.leaf 3863 0)) (.fork (.leaf 3877 502) (.leaf 3881 197))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 3889 454) (.leaf 3907 0)) (.fork (.leaf 3911 0) (.leaf 3917 835))) (.fork (.fork (.leaf 3919 0) (.leaf 3923 0)) (.fork (.leaf 3929 226) (.leaf 3931 0)))) (.fork (.fork (.fork (.leaf 3943 0) (.leaf 3947 0)) (.fork (.leaf 3967 0) (.leaf 3989 481))) (.fork (.fork (.leaf 4001 899) (.leaf 4003 0)) (.fork (.leaf 4007 0) (.leaf 4013 1230)))))
    (.fork (.fork (.fork (.fork (.leaf 4019 0) (.leaf 4021 723)) (.fork (.leaf 4027 0) (.leaf 4049 884))) (.fork (.fork (.leaf 4051 0) (.leaf 4057 1857)) (.fork (.leaf 4073 549) (.leaf 4079 0)))) (.fork (.fork (.fork (.leaf 4091 0) (.leaf 4093 1059)) (.fork (.leaf 4099 0) (.leaf 4111 0))) (.fork (.fork (.leaf 4127 0) (.leaf 4129 895)) (.fork (.leaf 4133 733) (.leaf 4139 0)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 4153 1643) (.fork (.leaf 4157 1761) (.leaf 4159 0))) (.fork (.fork (.leaf 4177 457) (.leaf 4201 1154)) (.fork (.leaf 4211 0) (.leaf 4217 1911)))) (.fork (.fork (.fork (.leaf 4219 0) (.leaf 4229 2082)) (.fork (.leaf 4231 0) (.leaf 4241 1044))) (.fork (.fork (.leaf 4243 0) (.leaf 4253 561)) (.fork (.leaf 4259 0) (.leaf 4261 721)))))
    (.fork (.fork (.fork (.fork (.leaf 4271 0) (.leaf 4273 1200)) (.fork (.leaf 4283 0) (.leaf 4289 528))) (.fork (.fork (.leaf 4297 1972) (.leaf 4327 0)) (.fork (.leaf 4337 886) (.leaf 4339 0)))) (.fork (.fork (.fork (.leaf 4349 608) (.leaf 4357 66)) (.fork (.leaf 4363 0) (.leaf 4373 1904))) (.fork (.fork (.leaf 4391 0) (.leaf 4397 505)) (.fork (.leaf 4409 332) (.leaf 4421 952))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 4423 0) (.leaf 4441 2146)) (.fork (.leaf 4447 0) (.leaf 4451 0))) (.fork (.fork (.leaf 4457 1880) (.leaf 4463 0)) (.fork (.leaf 4481 276) (.leaf 4483 0)))) (.fork (.fork (.fork (.leaf 4493 2213) (.leaf 4507 0)) (.fork (.leaf 4513 95) (.leaf 4517 1474))) (.fork (.fork (.leaf 4519 0) (.leaf 4523 0)) (.fork (.leaf 4547 0) (.leaf 4549 1260)))))
    (.fork (.fork (.fork (.fork (.leaf 4561 2205) (.leaf 4567 0)) (.fork (.leaf 4583 0) (.leaf 4591 0))) (.fork (.fork (.leaf 4597 2129) (.leaf 4603 0)) (.fork (.leaf 4621 152) (.leaf 4637 2044)))) (.fork (.fork (.fork (.leaf 4639 0) (.leaf 4643 0)) (.fork (.leaf 4649 1846) (.leaf 4651 0))) (.fork (.fork (.leaf 4657 1912) (.leaf 4663 0)) (.fork (.leaf 4673 1993) (.leaf 4679 0))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 4691 0) (.fork (.leaf 4703 0) (.leaf 4721 1697))) (.fork (.fork (.leaf 4723 0) (.leaf 4729 1365)) (.fork (.leaf 4733 897) (.leaf 4751 0)))) (.fork (.fork (.fork (.leaf 4759 0) (.leaf 4783 0)) (.fork (.leaf 4787 0) (.leaf 4789 1481))) (.fork (.fork (.leaf 4793 1480) (.leaf 4799 0)) (.fork (.leaf 4801 1403) (.leaf 4813 1868)))))
    (.fork (.fork (.fork (.fork (.leaf 4817 1291) (.leaf 4831 0)) (.fork (.leaf 4861 493) (.leaf 4871 0))) (.fork (.fork (.leaf 4877 719) (.leaf 4889 730)) (.fork (.leaf 4903 0) (.leaf 4909 1613)))) (.fork (.fork (.fork (.leaf 4919 0) (.leaf 4931 0)) (.fork (.leaf 4933 1194) (.leaf 4937 849))) (.fork (.fork (.leaf 4943 0) (.leaf 4951 0)) (.fork (.leaf 4957 359) (.leaf 4967 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 4969 1076) (.leaf 4973 223)) (.fork (.leaf 4987 0) (.leaf 4993 158))) (.fork (.fork (.leaf 4999 0) (.leaf 5003 0)) (.fork (.leaf 5009 539) (.leaf 5011 0)))) (.fork (.fork (.fork (.leaf 5021 1363) (.leaf 5023 0)) (.fork (.leaf 5039 0) (.leaf 5051 0))) (.fork (.fork (.leaf 5059 0) (.leaf 5077 858)) (.fork (.leaf 5081 2412) (.leaf 5087 0)))))
    (.fork (.fork (.fork (.fork (.leaf 5099 0) (.leaf 5101 101)) (.fork (.leaf 5107 0) (.leaf 5113 2025))) (.fork (.fork (.leaf 5119 0) (.leaf 5147 0)) (.fork (.leaf 5153 227) (.leaf 5167 0)))) (.fork (.fork (.fork (.leaf 5171 0) (.leaf 5179 0)) (.fork (.leaf 5189 2446) (.leaf 5197 1969))) (.fork (.fork (.leaf 5209 2098) (.leaf 5227 0)) (.fork (.leaf 5231 0) (.leaf 5233 2253)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 5237 369) (.leaf 5261 827)) (.fork (.leaf 5273 944) (.leaf 5279 0))) (.fork (.fork (.leaf 5281 1673) (.leaf 5297 2313)) (.fork (.leaf 5303 0) (.leaf 5309 1804)))) (.fork (.fork (.fork (.leaf 5323 0) (.leaf 5333 2630)) (.fork (.leaf 5347 0) (.leaf 5351 0))) (.fork (.fork (.leaf 5381 1739) (.leaf 5387 0)) (.fork (.leaf 5393 665) (.leaf 5399 0)))))
    (.fork (.fork (.fork (.fork (.leaf 5407 0) (.leaf 5413 429)) (.fork (.leaf 5417 368) (.leaf 5419 0))) (.fork (.fork (.leaf 5431 0) (.leaf 5437 630)) (.fork (.leaf 5441 2452) (.leaf 5443 0)))) (.fork (.fork (.fork (.leaf 5449 635) (.leaf 5471 0)) (.fork (.leaf 5477 74) (.leaf 5479 0))) (.fork (.fork (.leaf 5483 0) (.leaf 5501 1115)) (.fork (.leaf 5503 0) (.leaf 5507 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 5519 0) (.leaf 5521 765)) (.fork (.leaf 5527 0) (.leaf 5531 0))) (.fork (.fork (.leaf 5557 2478) (.leaf 5563 0)) (.fork (.leaf 5569 973) (.leaf 5573 2017)))) (.fork (.fork (.fork (.leaf 5581 1437) (.leaf 5591 0)) (.fork (.leaf 5623 0) (.leaf 5639 0))) (.fork (.fork (.leaf 5641 1429) (.leaf 5647 0)) (.fork (.leaf 5651 0) (.leaf 5653 310)))))
    (.fork (.fork (.fork (.fork (.leaf 5657 1670) (.leaf 5659 0)) (.fork (.leaf 5669 1046) (.leaf 5683 0))) (.fork (.fork (.leaf 5689 2124) (.leaf 5693 1193)) (.fork (.leaf 5701 385) (.leaf 5711 0)))) (.fork (.fork (.fork (.leaf 5717 2416) (.leaf 5737 1126)) (.fork (.leaf 5741 2378) (.leaf 5743 0))) (.fork (.fork (.leaf 5749 806) (.leaf 5779 0)) (.fork (.leaf 5783 0) (.leaf 5791 0)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 5801 1145) (.fork (.leaf 5807 0) (.leaf 5813 796))) (.fork (.fork (.leaf 5821 1242) (.leaf 5827 0)) (.fork (.leaf 5839 0) (.leaf 5843 0)))) (.fork (.fork (.fork (.leaf 5849 2839) (.leaf 5851 0)) (.fork (.leaf 5857 1310) (.leaf 5861 754))) (.fork (.fork (.leaf 5867 0) (.leaf 5869 1042)) (.fork (.leaf 5879 0) (.leaf 5881 1098)))))
    (.fork (.fork (.fork (.fork (.leaf 5897 543) (.leaf 5903 0)) (.fork (.leaf 5923 0) (.leaf 5927 0))) (.fork (.fork (.leaf 5939 0) (.leaf 5953 2403)) (.fork (.leaf 5981 1317) (.leaf 5987 0)))) (.fork (.fork (.fork (.leaf 6007 0) (.leaf 6011 0)) (.fork (.leaf 6029 1801) (.leaf 6037 2652))) (.fork (.fork (.leaf 6043 0) (.leaf 6047 0)) (.fork (.leaf 6053 2832) (.leaf 6067 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 6073 2524) (.leaf 6079 0)) (.fork (.leaf 6089 455) (.leaf 6091 0))) (.fork (.fork (.leaf 6101 247) (.leaf 6113 1089)) (.fork (.leaf 6121 2583) (.leaf 6131 0)))) (.fork (.fork (.fork (.leaf 6133 865) (.leaf 6143 0)) (.fork (.leaf 6151 0) (.leaf 6163 0))) (.fork (.fork (.leaf 6173 2447) (.leaf 6197 2007)) (.fork (.leaf 6199 0) (.leaf 6203 0)))))
    (.fork (.fork (.fork (.fork (.leaf 6211 0) (.leaf 6217 2372)) (.fork (.leaf 6221 1121) (.leaf 6229 1451))) (.fork (.fork (.leaf 6247 0) (.leaf 6257 1584)) (.fork (.leaf 6263 0) (.leaf 6269 1523)))) (.fork (.fork (.fork (.leaf 6271 0) (.leaf 6277 1033)) (.fork (.leaf 6287 0) (.leaf 6299 0))) (.fork (.fork (.leaf 6301 2184) (.leaf 6311 0)) (.fork (.leaf 6317 1963) (.leaf 6323 0)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 6329 2219) (.fork (.leaf 6337 178) (.leaf 6343 0))) (.fork (.fork (.leaf 6353 1392) (.leaf 6359 0)) (.fork (.leaf 6361 1751) (.leaf 6367 0)))) (.fork (.fork (.fork (.leaf 6373 1879) (.leaf 6379 0)) (.fork (.leaf 6389 2092) (.leaf 6397 1302))) (.fork (.fork (.leaf 6421 825) (.leaf 6427 0)) (.fork (.leaf 6449 1854) (.leaf 6451 0)))))
    (.fork (.fork (.fork (.fork (.leaf 6469 2977) (.leaf 6473 1808)) (.fork (.leaf 6481 729) (.leaf 6491 0))) (.fork (.fork (.leaf 6521 2364) (.leaf 6529 2311)) (.fork (.leaf 6547 0) (.leaf 6551 0)))) (.fork (.fork (.fork (.leaf 6553 3186) (.leaf 6563 0)) (.fork (.leaf 6569 3038) (.leaf 6571 0))) (.fork (.fork (.leaf 6577 1624) (.leaf 6581 2727)) (.fork (.leaf 6599 0) (.leaf 6607 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 6619 0) (.leaf 6637 2828)) (.fork (.leaf 6653 752) (.leaf 6659 0))) (.fork (.fork (.leaf 6661 658) (.leaf 6673 2437)) (.fork (.leaf 6679 0) (.leaf 6689 2759)))) (.fork (.fork (.fork (.leaf 6691 0) (.leaf 6701 1721)) (.fork (.leaf 6703 0) (.leaf 6709 2150))) (.fork (.fork (.leaf 6719 0) (.leaf 6733 2217)) (.fork (.leaf 6737 2393) (.leaf 6761 1775)))))
    (.fork (.fork (.fork (.fork (.leaf 6763 0) (.leaf 6779 0)) (.fork (.leaf 6781 995) (.leaf 6791 0))) (.fork (.fork (.leaf 6793 709) (.leaf 6803 0)) (.fork (.leaf 6823 0) (.leaf 6827 0)))) (.fork (.fork (.fork (.leaf 6829 1596) (.leaf 6833 1307)) (.fork (.leaf 6841 1625) (.leaf 6857 1348))) (.fork (.fork (.leaf 6863 0) (.leaf 6869 998)) (.fork (.leaf 6871 0) (.leaf 6883 0))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 6899 0) (.fork (.leaf 6907 0) (.leaf 6911 0))) (.fork (.fork (.leaf 6917 263) (.leaf 6947 0)) (.fork (.leaf 6949 932) (.leaf 6959 0)))) (.fork (.fork (.fork (.leaf 6961 344) (.leaf 6967 0)) (.fork (.leaf 6971 0) (.leaf 6977 2063))) (.fork (.fork (.leaf 6983 0) (.leaf 6991 0)) (.fork (.leaf 6997 1796) (.leaf 7001 1198)))))
    (.fork (.fork (.fork (.fork (.leaf 7013 2480) (.leaf 7019 0)) (.fork (.leaf 7027 0) (.leaf 7039 0))) (.fork (.fork (.leaf 7043 0) (.leaf 7057 84)) (.fork (.leaf 7069 188) (.leaf 7079 0)))) (.fork (.fork (.fork (.leaf 7103 0) (.leaf 7109 304)) (.fork (.leaf 7121 778) (.leaf 7127 0))) (.fork (.fork (.leaf 7129 267) (.leaf 7151 0)) (.fork (.leaf 7159 0) (.leaf 7177 1965))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 7187 0) (.leaf 7193 967)) (.fork (.leaf 7207 0) (.leaf 7211 0))) (.fork (.fork (.leaf 7213 1999) (.leaf 7219 0)) (.fork (.leaf 7229 3572) (.leaf 7237 2502)))) (.fork (.fork (.fork (.leaf 7243 0) (.leaf 7247 0)) (.fork (.leaf 7253 2211) (.leaf 7283 0))) (.fork (.fork (.leaf 7297 3553) (.leaf 7307 0)) (.fork (.leaf 7309 2717) (.leaf 7321 121)))))
    (.fork (.fork (.fork (.fork (.leaf 7331 0) (.leaf 7333 2909)) (.fork (.leaf 7349 2061) (.leaf 7351 0))) (.fork (.fork (.leaf 7369 607) (.leaf 7393 2361)) (.fork (.leaf 7411 0) (.leaf 7417 2737)))) (.fork (.fork (.fork (.leaf 7433 983) (.leaf 7451 0)) (.fork (.leaf 7457 1275) (.leaf 7459 0))) (.fork (.fork (.leaf 7477 1652) (.leaf 7481 1408)) (.fork (.leaf 7487 0) (.leaf 7489 1591)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 7499 0) (.leaf 7507 0)) (.fork (.leaf 7517 3409) (.leaf 7523 0))) (.fork (.fork (.leaf 7529 2445) (.leaf 7537 1049)) (.fork (.leaf 7541 2867) (.leaf 7547 0)))) (.fork (.fork (.fork (.leaf 7549 2931) (.leaf 7559 0)) (.fork (.leaf 7561 2923) (.leaf 7573 3743))) (.fork (.fork (.leaf 7577 1540) (.leaf 7583 0)) (.fork (.leaf 7589 3270) (.leaf 7591 0)))))
    (.fork (.fork (.fork (.fork (.leaf 7603 0) (.leaf 7607 0)) (.fork (.leaf 7621 2038) (.leaf 7639 0))) (.fork (.fork (.leaf 7643 0) (.leaf 7649 2363)) (.fork (.leaf 7669 2292) (.leaf 7673 277)))) (.fork (.fork (.fork (.leaf 7681 3383) (.leaf 7687 0)) (.fork (.leaf 7691 0) (.leaf 7699 0))) (.fork (.fork (.leaf 7703 0) (.leaf 7717 2953)) (.fork (.leaf 7723 0) (.leaf 7727 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 7741 3199) (.leaf 7753 2555)) (.fork (.leaf 7757 812) (.leaf 7759 0))) (.fork (.fork (.leaf 7789 3378) (.leaf 7793 2214)) (.fork (.leaf 7817 2564) (.leaf 7823 0)))) (.fork (.fork (.fork (.leaf 7829 2037) (.leaf 7841 198)) (.fork (.leaf 7853 1759) (.leaf 7867 0))) (.fork (.fork (.leaf 7873 3590) (.leaf 7877 320)) (.fork (.leaf 7879 0) (.leaf 7883 0)))))
    (.fork (.fork (.fork (.fork (.leaf 7901 3346) (.leaf 7907 0)) (.fork (.leaf 7919 0) (.leaf 7927 0))) (.fork (.fork (.leaf 7933 2950) (.leaf 7937 1962)) (.fork (.leaf 7949 679) (.leaf 7951 0)))) (.fork (.fork (.fork (.leaf 7963 0) (.leaf 7993 2110)) (.fork (.leaf 8009 283) (.leaf 8011 0))) (.fork (.fork (.leaf 8017 1813) (.leaf 8039 0)) (.fork (.leaf 8053 370) (.leaf 8059 0)))))))))))

def clean (g : ℕ) :=
  let M := (1 <<< g) - 1
  M ^^^ (M &&& (1 ||| table.block g))

def pop (w : ℕ) := ((List.range 16).map (fun r => classWord w 357 r % 65535)).sum

def atMost (w k : ℕ) := pop (w % (1 <<< (k+1)))

def scan (g t : ℕ) : Bool :=
  let w := clean g
  (g<5699) && (List.range (g / 96 + 1)).all fun j =>
    t ≤ atMost w (48*j) + atMost w (g-1-48*j-48)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem mass_ok : table.mass % prodOddTree 14 1 4030 = 0 := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem audit_ok : table.audit = true := by decide +kernel

private theorem stripe_hit (q b : ℕ) (hq : 0 < q) (hb : b < 5699) :
    (stripe q <<< (b%q)).testBit b = true := by
  have pos : 1 < 2^q := Nat.one_lt_two_pow (by omega)
  have geom (k : ℕ) : pack q (range k)*(2^q-1) = 2^(q*k)-1 := by
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      have add : pack q (range (k+1)) = pack q (range k)+2^(q*k) := by
        simp [pack,sum_range_succ]
      rw [add, Nat.add_mul, ih, Nat.mul_succ, pow_add, Nat.mul_sub, Nat.mul_one]
      have h1 : 0 < 2^(q*k) := Nat.two_pow_pos _
      have h2 := Nat.mul_le_mul_left (2^(q*k)) pos.le
      omega
  rw [stripe,Nat.one_shiftLeft,Nat.one_shiftLeft,← geom,Nat.mul_div_cancel _ (by omega),
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,pack_bits q hq]
  exact ⟨Nat.mod_le _ _,b/q,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb.le)),
    by have := Nat.mod_add_div b q; omega⟩

private theorem inert {q g b : ℕ} (hp : Nat.Prime q) (hq : q%4=3)
    (eq : (g:ZMod q)^2 + (b:ZMod q)^2 = 0) : g%q=0 ∧ b%q=0 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have gz : (g:ZMod q)=0 := by
    by_contra ng
    have bz : (b:ZMod q)≠0 := by
      intro bz
      simp [bz,ng] at eq
    have pg := ZMod.pow_card_sub_one_eq_one ng
    have pb := ZMod.pow_card_sub_one_eq_one bz
    have e : q-1 = 2*(2*(q/4)+1) := by omega
    rw [e,pow_mul] at pg pb
    rw [eq_neg_of_add_eq_zero_left eq,neg_pow, pb, Odd.neg_one_pow (by exact ⟨q/4,rfl⟩)] at pg
    have two : ((2:ℕ):ZMod q) = 0 := by push_cast; linear_combination -pg
    have h := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp two)
    omega
  have bz : (b:ZMod q)=0 := by simpa [gz] using eq
  simpa only [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] using And.intro gz bz

private theorem strike_hit {q r g b : ℕ} (hp : Nat.Prime q) (hb : b < 5699)
    (hok : (Book.leaf q r).audit = true) (hd : q ∣ g^2+b^2) :
    (strike g q r).testBit b = true := by
  let _ : Fact q.Prime := ⟨hp⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have h := stripe_hit q b hp.pos hb
  have good := (Bool.and_eq_true (testPrime q) (if r == 0 then q % 4 == 3 else (r*r+1)%q == 0)).mp hok
  by_cases hr : r=0
  · have hq : q%4=3 := by simpa [hr] using good.2
    obtain ⟨gz,bz⟩ := inert hp hq eq
    simpa [strike,hr,gz,bz] using h
  have a : (r*r+1)%q=0 := by simpa [hr] using good.2
  have z := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_iff_mod_eq_zero.mpr a)
  push_cast at z
  have hits : ((b:ZMod q)-↑(r*g:ℕ)) * ((b:ZMod q)+↑(r*g:ℕ)) = 0 := by
    push_cast
    linear_combination eq - (g:ZMod q)^2 * z
  simp only [strike, beq_iff_eq, hr, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
  rcases mul_eq_zero.mp hits with x|x
  · have hit : b%q = r*g%q := (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp x)
    exact Or.inl (hit ▸ h)
  · have hit : q ∣ b+r*g := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add]; exact x)
    have sum := Nat.mod_eq_zero_of_dvd hit
    rw [Nat.add_mod] at sum
    have hu := Nat.mod_lt b hp.pos
    have hv := Nat.mod_lt (r*g) hp.pos
    rcases le_or_gt q (b%q + r*g%q) with hh|hh
    · rw [Nat.mod_eq_sub_mod hh,Nat.mod_eq_of_lt (by omega)] at sum
      exact Or.inr ((show b%q = q-r*g%q by omega) ▸ h)
    · rw [Nat.mod_eq_of_lt hh] at sum
      exact Or.inl ((show b%q = r*g%q by omega) ▸ h)

private theorem blocks {q g b : ℕ} (hp : Nat.Prime q) (hb : b < 5699)
    (hd : q ∣ g^2+b^2) (t : Book) (valid : t.audit = true) (div : q ∣ t.mass) :
    (t.block g).testBit b = true := by
  induction t with
  | leaf p r =>
    have eq := hp.dvd_of_dvd_pow (m:=p) (n:=8061/(p-1)) div
    have pp : Nat.Prime p := testPrime_sound (Bool.and_eq_true _ _ |>.mp valid).1
    have sq : q=p := (pp.eq_one_or_self_of_dvd q eq).resolve_left hp.ne_one
    subst p
    exact strike_hit hp hb valid hd
  | fork l r li ri =>
    rw [Book.block,Nat.testBit_or,Bool.or_eq_true]
    obtain ⟨al,ar⟩ := Bool.and_eq_true _ _ |>.mp valid
    rcases hp.dvd_mul.mp div with d|d
    · exact Or.inl (li al d)
    · exact Or.inr (ri ar d)

private def B (g : ℕ) := (range g).filter (fun b => (clean g).testBit b)

private theorem in_B {b g : ℕ} : b ∈ B g ↔ (clean g).testBit b = true := by
  rw [B,mem_filter,mem_range]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  by_contra! hs
  simp [clean,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_and,
    Nat.testBit_two_pow_sub_one,Nat.not_lt.mpr hs] at h

private theorem legs {g b : ℕ} (hb : b ∈ B g) : 0 < b ∧ b < g := by
  refine ⟨?_,mem_range.mp (mem_filter.mp hb).1⟩
  have h := in_B.mp hb
  by_contra! bad
  have bz : b=0 := by omega
  subst b
  rw [clean,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_one_zero] at h
  simp at h

private theorem survives {g b : ℕ} (hg : g < 5699) (hb : b ∈ B g)
    (q : ℕ) (hp : q.Prime) (odd : q ≠ 2) (sq : q^2 ≤ 2*g^2) : ¬ q ∣ g^2+b^2 := by
  intro hd
  have low : q ≤ 8061 := by
    nlinarith [Nat.mul_self_le_mul_self (show g ≤ 5698 by omega)]
  have ht := blocks hp ((legs hb).2.trans hg) hd table audit_ok
      (dvd_trans (prime_dvd_oddProd hp odd low) (Nat.dvd_iff_mod_eq_zero.mpr mass_ok))
  have h := in_B.mp hb
  rw [clean,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,ht] at h
  simp at h

private theorem counted {g : ℕ} (hg : g < 5699) (k : ℕ) :
    atMost (clean g) k = ((B g).filter (fun b => b ≤ k)).card := by
  let S := (B g).filter (fun b => b ≤ k)
  have sm : S.card < 65535 := by
    have h : S ⊆ range g := (filter_subset _ _).trans (filter_subset _ _)
    exact (card_le_card h).trans_lt (by rw [card_range]; omega)
  have cap : ∀ i∈S, i<16*357 := by
    intro i hi
    have := (legs (mem_filter.mp hi).1).2
    omega
  have bits : ∀ i, ((clean g) % (1 <<< (k+1))).testBit i = true ↔ i∈S := by
    intro i
    simp only [S,mem_filter,in_B,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq,Nat.lt_succ_iff,and_comm]
  have part := card_eq_sum_card_fiberwise (s := S) (t := range 16) (f := fun i => i%16)
    (by intro i _; exact mem_range.mpr (Nat.mod_lt _ (by decide)))
  change _ = S.card
  unfold atMost pop
  rw [part, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  congr 1
  apply List.map_congr_left
  exact fun r hr => class_count S r (List.mem_range.mp hr) bits cap sm

private theorem price {g t : ℕ} (ok : scan g t = true)
    {X Y k : ℕ} (gx : g < X) (xy : X ≤ Y) (kX : k < X) :
    (t+2*g - (2*Y+5)) ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3 := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨hg,rows⟩ := ok
  have bound (a d : ℕ) (short : a ≤ d) (together : g ≤ a+d) :
      t ≤ ((B g).filter (fun b => b ≤ a)).card + ((B g).filter (fun b => b ≤ d)).card := by
    let j := min a (g/2) / 48
    have hj : j < g/96+1 := by unfold j; omega
    have cut := rows j (List.mem_range.mpr hj)
    rw [counted hg, counted hg] at cut
    refine cut.trans (Nat.add_le_add (card_le_card ?_) (card_le_card ?_))
    · intro b hb
      obtain ⟨ib,bb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨ib,by dsimp [j] at bb; omega⟩
    · intro b hb
      obtain ⟨ib,bb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨ib,by dsimp [j] at bb; omega⟩
  rcases le_total k (X-1-k) with lt|gt
  · have := bound _ _ lt (by omega); omega
  · have := bound _ _ gt (by omega); omega

private theorem find?_eq_some_of_nodup {α : Type*} (l : List (Nat × α)) (hnd : (l.map Prod.fst).Nodup)
    {x : Nat × α} (hx : x ∈ l) : l.find? (fun p => p.1 == x.1) = some x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp [List.find?]
    · have hne : y.1 ≠ x.1 := by
        intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map_of_mem hmem
      have hbeq : (y.1 == x.1) = false := beq_false_of_ne hne
      simp [List.find?, hbeq, ih hnd.2 hmem]

private def gain (Y : ℕ) (r : ℕ × ℕ) := r.2 + 2*r.1 - (2*Y + 5)

private def eligible (L : List (ℕ × ℕ)) (X : ℕ) := L.filter (fun t => t.1 < X)

private def enough (L : List (ℕ × ℕ)) : Bool :=
  (List.range 42).all fun i =>
    let X := 5207 + 12*i
    let Y := min 5699 (X+11)
    3*Y < ((eligible L X).map (gain Y)).sum

private def Valid (L : List (ℕ × ℕ)) := ∀ r ∈ L, scan r.1 r.2 = true

private theorem rowList (L : List (ℕ × ℕ)) (ok : L.all (fun r => scan r.1 r.2) = true) :
    Valid L := List.all_eq_true.mp ok

private theorem join (L R : List (ℕ × ℕ)) (left : Valid L) (right : Valid R) :
    Valid (L ++ R) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (left t) (right t)

set_option maxRecDepth 65536 in
private theorem allBoards (L : List (ℕ × ℕ)) (valid : Valid L) (nd : (L.map Prod.fst).Nodup)
    (budget : enough L = true) {n : ℕ} (hn : 5207 ≤ n) (hi : n ≤ 5699)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  let _ : NeZero n := ⟨by omega⟩
  let i := (n-5207)/12
  let X := 5207 + 12*i
  let Y := min 5699 (X+11)
  have x0 : 3 < X := by dsimp [X]; omega
  have lo : X ≤ n := by dsimp [X,i]; omega
  have high : n ≤ Y := by dsimp [Y,X,i]; omega
  let R := eligible L X
  let G := (R.map Prod.fst).toFinset
  let fl := fun g => ((R.find? (fun r => r.1 == g)).map (gain Y)).getD 0
  have sub : R.Sublist L := List.filter_sublist
  have nodup : (R.map Prod.fst).Nodup := nd.sublist (sub.map _)
  have fl_eq (r : ℕ × ℕ) (hr : r ∈ R) : fl r.1 = gain Y r := by
    simp [fl,find?_eq_some_of_nodup R nodup hr]
  have has (g : ℕ) (hg : g ∈ G) :
      g < X ∧ g < 5699 ∧ ∃ t, scan g t = true ∧ fl g = gain Y (g,t) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    have ok := valid r (sub.subset hr)
    have lk : r.1 < 5699 := by
      simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ok.1
    exact ⟨of_decide_eq_true (List.mem_filter.mp hr).2,lk,r.2,ok,fl_eq r hr⟩
  have more : 3*Y < ∑ g ∈ G, fl g := by
    have limit : i ∈ List.range 42 := List.mem_range.mpr (by dsimp [i]; omega)
    have h : 3*Y < (R.map (gain Y)).sum := of_decide_eq_true (List.all_eq_true.mp budget i limit)
    dsimp only [G]
    rw [List.sum_toFinset _ nodup,List.map_map]
    have e : R.map ((fun g => fl g) ∘ Prod.fst) = R.map (gain Y) :=
      List.map_congr_left (fun r hr => fl_eq r hr)
    rw [e]
    exact h
  obtain ⟨x,s,hleg,hmore⟩ := H2IntervalCertificate.sieved_interval x0 lo high G B fl
    (fun g hg => (has g hg).1)
    (fun _ _ _ hb => legs hb) (fun g hg _ hb => survives (has g hg).2.1 hb)
    (by
      intro g hg k hk
      obtain ⟨gx,_,t,ok,he⟩ := has g hg
      rw [he]
      exact price ok gx (lo.trans high) hk) more p turn
  classical
  have hit : ∃ y ∈ s, 4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
    by_contra! fail
    have bounded := Finset.sum_le_sum (s := s) (g := fun _ => 3)
      (fun y hy => Nat.le_of_lt_succ (fail y hy))
    simp only [Finset.sum_const, smul_eq_mul] at bounded
    omega
  obtain ⟨y, hy, gain⟩ := hit
  exact ⟨x, y, (hleg y hy).1, (hleg y hy).2, gain⟩

private def allRows : List (ℕ × ℕ) := [(5105, 1076), (5120, 1161), (5125, 1115), (5135, 1194), (5140, 1184), (5150, 1122), (5155, 1107), (5165, 1085), (5168, 932), (5170, 1002), (5174, 921), (5180, 1010), (5185, 1189), (5189, 864), (5195, 1081), (5200, 1313), (5204, 894), (5230, 1101), (5245, 1157), (5270, 1173), (5300, 1205), (5330, 1286), (5360, 1209), (5380, 1190), (5395, 1210), (5420, 1210), (5440, 1325), (5470, 1196), (5480, 1233), (5510, 1187), (5525, 1385), (5540, 1212), (5560, 1246), (5570, 1240), (5590, 1290), (5620, 1269), (5630, 1193), (5650, 1224), (5660, 1239)]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem distinct_rows : (allRows.map Prod.fst).Nodup := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem enough_gain : enough allRows = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem confirmed : Valid allRows := rowList allRows (by decide +kernel)

/-- Even order is allowed as well. A legal exchange in row zero introduces at
least four distinct lengths absent from the original half-turn board. -/
theorem long_row_exchange {n : ℕ} (lo : 5207 ≤ n) (hi : n ≤ 5699)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card :=
  allBoards allRows confirmed distinct_rows enough_gain lo hi p turn

end RookSweep
end

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro n _ lo hi p hp
  exact RookSweep.long_row_exchange lo hi p hp
