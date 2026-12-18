import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
theorem sieve {g b a c : ℕ} (godd : g%2=1) (bp : 0< b) (bg : b< g)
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
  · have g4 : g^2%4=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases g with h | h | h | h <;> simp [h] <;> omega
    have b4 : b^2%4=0 ∨ b^2%4=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases b with h | h | h | h <;> simp [h]
    have m4 : m%4=2 := by
      have e : m%4=(g^2%4+b^2%4)%4 := Nat.add_mod _ _ _
      omega
    have half : m=2*(m/2) := by omega
    have odd : (m/2)%2=1 := by omega
    have hp := primeCore (m/2) (by omega) odd ⟨2,by omega⟩ (by omega)
    exact twice_prime hp odd ap cp gp bp (eq.trans half) half
  · have hp := primeCore m (by omega) (by omega) (dvd_refl _) (le_refl _)
    exact prime hp ap cp gp bp eq rfl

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
    (gsmall : ∀ g ∈ G, g < X) (odd : ∀ g ∈ G, g%2=1)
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
  exact H2PrimeLegs.sieve (odd g hg) bp bg (sieved g hg b hb) ap cp eq


/-- The conservative floor used in the 201–1,000,000 interval certificate
fits the half-turn floor even when rounding adds one old length per side. -/
theorem old_floor_le {L R mid both q excluded : ℕ}
    (oneSide : mid ≤ max L R) (twoSides : both ≤ L+R) (reserve : 4 ≤ excluded) :
    max (mid-q) (both-2*q) - (excluded+1) ≤
      ((L-2*((q+1)/2)) + (R-2*((q+1)/2))) - 3 := by
  omega

end H2IntervalCertificate
end

namespace H2RiceCert

open Finset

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
    (hle : q ≤ 8059) : q ∣ prodOddTree 13 1 4029 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact False.elim (hne2 rfl)
    · exact h
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  let k := (q - 1) / 2
  have hqeq : q = 2 * k + 1 := by omega
  rw [hqeq]
  exact dvd_prodOddTree 13 1 4029 k (by omega) (by omega) (by norm_num)

def splitWordsFuel (fuel x : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | f + 1 => if x == 0 then [] else (x &&& 0xfffffffffffffff) :: splitWordsFuel f (x >>> 60)

def decRice2Fuel (fuel cnt : Nat) (cur rem : Nat) (ws : List Nat) (prev q : Nat) (acc : List Nat) : List Nat :=
  match fuel, cnt with
  | 0, _ => acc.reverse
  | _, 0 => acc.reverse
  | f + 1, c + 1 =>
    if rem == 0 then
      match ws with
      | [] => acc.reverse
      | w :: rest => decRice2Fuel f (c + 1) w 60 rest prev q acc
    else if (cur &&& 1) == 1 then
      decRice2Fuel f (c + 1) (cur >>> 1) (rem - 1) ws prev (q + 1) acc
    else
      let cur1 := cur >>> 1
      let rem1 := rem - 1
      let (r0, cur2, rem2, ws2) :=
        if rem1 == 0 then
          match ws with | [] => (0, 0, 0, []) | w :: rest => (w &&& 1, w >>> 1, 59, rest)
        else (cur1 &&& 1, cur1 >>> 1, rem1 - 1, ws)
      let (r1, cur3, rem3, ws3) :=
        if rem2 == 0 then
          match ws2 with | [] => (0, 0, 0, []) | w :: rest => (w &&& 1, w >>> 1, 59, rest)
        else (cur2 &&& 1, cur2 >>> 1, rem2 - 1, ws2)
      let b := prev + 1 + 4 * q + r0 + 2 * r1
      decRice2Fuel f c cur3 rem3 ws3 b 0 (b :: acc)

def bsOf (cnt enc : Nat) : List Nat :=
  decRice2Fuel 20000 cnt 0 0 (splitWordsFuel 200 enc) 0 0 []

private theorem decRice2Fuel_inv :
    ∀ fuel cnt cur rem ws prev q acc,
      (∀ x ∈ acc, 0 < x ∧ x ≤ prev) →
      acc.Pairwise (· > ·) →
      (∀ x ∈ decRice2Fuel fuel cnt cur rem ws prev q acc, 0 < x) ∧
      (decRice2Fuel fuel cnt cur rem ws prev q acc).Pairwise (· < ·) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cnt cur rem ws prev q acc hmem hpw
    simp only [decRice2Fuel]
    refine ⟨fun x hx => (hmem x (List.mem_reverse.mp hx)).1, ?_⟩
    simpa [List.pairwise_reverse] using hpw
  | succ f ih =>
    intro cnt cur rem ws prev q acc hmem hpw
    cases cnt with
    | zero =>
      simp only [decRice2Fuel]
      refine ⟨fun x hx => (hmem x (List.mem_reverse.mp hx)).1, ?_⟩
      simpa [List.pairwise_reverse] using hpw
    | succ c =>
      unfold decRice2Fuel
      by_cases hrem : rem = 0
      · simp only [hrem, beq_self_eq_true, ↓reduceIte]
        cases ws with
        | nil =>
          refine ⟨fun x hx => (hmem x (List.mem_reverse.mp hx)).1, ?_⟩
          simpa [List.pairwise_reverse] using hpw
        | cons w rest =>
          exact ih (c + 1) w 60 rest prev q acc hmem hpw
      · have hremb : (rem == 0) = false := beq_false_of_ne hrem
        simp only [hremb]
        rw [if_neg Bool.false_ne_true]
        by_cases hbit : (cur &&& 1) = 1
        · simp only [hbit, beq_self_eq_true, ↓reduceIte]
          exact ih (c + 1) (cur >>> 1) (rem - 1) ws prev (q + 1) acc hmem hpw
        · have hbitb : ((cur &&& 1) == 1) = false := beq_false_of_ne hbit
          simp only [hbitb]
          rw [if_neg Bool.false_ne_true]
          set cur1 := cur >>> 1
          set rem1 := rem - 1
          set p2 := if rem1 == 0 then
              match ws with | [] => (0, 0, 0, []) | w :: rest => (w &&& 1, w >>> 1, 59, rest)
            else (cur1 &&& 1, cur1 >>> 1, rem1 - 1, ws)
          set p3 := if p2.2.2.1 == 0 then
              match p2.2.2.2 with | [] => (0, 0, 0, []) | w :: rest => (w &&& 1, w >>> 1, 59, rest)
            else (p2.2.1 &&& 1, p2.2.1 >>> 1, p2.2.2.1 - 1, p2.2.2.2)
          set b := prev + 1 + 4 * q + p2.1 + 2 * p3.1
          have hbpos : 0 < b := by omega
          have hmem' : ∀ x ∈ b :: acc, 0 < x ∧ x ≤ b := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hbpos, le_rfl⟩
            · have := hmem x hx; exact ⟨this.1, by omega⟩
          have hpw' : (b :: acc).Pairwise (· > ·) := by
            refine List.pairwise_cons.mpr ⟨?_, hpw⟩
            intro y hy; have := (hmem y hy).2; omega
          exact ih c p3.2.1 p3.2.2.1 p3.2.2.2 b 0 (b :: acc) hmem' hpw'

private theorem bsOf_pos_and_pairwise (cnt enc : Nat) :
    (∀ b ∈ bsOf cnt enc, 0 < b) ∧ (bsOf cnt enc).Pairwise (· < ·) :=
  decRice2Fuel_inv 20000 cnt 0 0 (splitWordsFuel 200 enc) 0 0 [] (by simp) (by simp)

def mulPairs : List Nat → List Nat
  | a :: b :: rest => (a * b) :: mulPairs rest
  | xs => xs

private theorem mulPairs_length (xs : List Nat) : (mulPairs xs).length ≤ (xs.length + 1) / 2 := by
  match xs with
  | [] => simp [mulPairs]
  | [_] => simp [mulPairs]
  | a :: b :: rest =>
    have ih := mulPairs_length rest
    simp only [mulPairs, List.length_cons] at *
    omega

private theorem mem_dvd_mulPairs (xs : List Nat) :
    ∀ x ∈ xs, ∃ y ∈ mulPairs xs, x ∣ y := by
  match xs with
  | [] => intro x hx; cases hx
  | [a] => intro x hx; simp at hx; subst hx; exact ⟨x, by simp [mulPairs], dvd_refl _⟩
  | a :: b :: rest =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact ⟨x * b, by simp [mulPairs], dvd_mul_right _ _⟩
    · exact ⟨a * x, by simp [mulPairs], dvd_mul_left _ _⟩
    · obtain ⟨y, hy, hxy⟩ := mem_dvd_mulPairs rest x hr
      exact ⟨y, by simp [mulPairs, hy], hxy⟩

def prodFast (fuel : Nat) (xs : List Nat) : Nat :=
  match xs with
  | [] => 1
  | [x] => x
  | _ =>
    match fuel with
    | 0 => 1
    | f + 1 => prodFast f (mulPairs xs)

private theorem mem_dvd_prodFast :
    ∀ fuel xs x, xs.length ≤ 2 ^ fuel → x ∈ xs → x ∣ prodFast fuel xs := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs x hlen hx
    have : xs.length ≤ 1 := by simpa using hlen
    match xs with
    | [] => cases hx
    | [a] => simp at hx; subst hx; simp [prodFast]
    | _ :: _ :: _ => simp at this
  | succ f ih =>
    intro xs x hlen hx
    match xs with
    | [] => cases hx
    | [a] => simp at hx; subst hx; simp [prodFast]
    | a :: b :: rest =>
      have hlen' : (mulPairs (a :: b :: rest)).length ≤ 2 ^ f := by
        have := mulPairs_length (a :: b :: rest)
        have h2 : (2 : Nat) ^ (f + 1) = 2 * (2 : Nat) ^ f := by ring
        omega
      obtain ⟨y, hy, hxy⟩ := mem_dvd_mulPairs (a :: b :: rest) x hx
      exact dvd_trans hxy (ih (mulPairs (a :: b :: rest)) y hlen' hy)

def gTerm (g b : Nat) : Nat :=
  let m := g * g + b * b
  if b % 2 == 0 then m else m / 2

def checkGWith (oddP g cnt enc : Nat) : Bool :=
  let bs := bsOf cnt enc
  let ms := bs.map (gTerm g)
  (g % 2 == 1) && (g < 5699) && (bs.length ≤ 16384) &&
    (bs.all (fun b => b < g)) && (Nat.gcd (prodFast 14 ms) oddP == 1)

def GValid (g : Nat) (bs : List Nat) : Prop :=
  g % 2 = 1 ∧ bs.Pairwise (· < ·) ∧ (∀ b ∈ bs, 0 < b ∧ b < g) ∧
    (∀ b ∈ bs, ∀ q : Nat, Nat.Prime q → q ≠ 2 → q^2 ≤ 2 * g^2 → ¬ q ∣ g^2 + b^2)

private theorem odd_sq_plus_sq_even {g b : Nat} (hg : g % 2 = 1) (hb : b % 2 ≠ 0) :
    (g * g + b * b) % 2 = 0 := by
  have hb1 : b % 2 = 1 := by omega
  have h1 : (g * g) % 2 = 1 := by simp [Nat.mul_mod, hg]
  have h2 : (b * b) % 2 = 1 := by simp [Nat.mul_mod, hb1]
  omega

private theorem gValid_of_checkGWith {g cnt enc : Nat}
    (h : checkGWith (prodOddTree 13 1 4029) g cnt enc = true) :
    GValid g (bsOf cnt enc) := by
  dsimp only [checkGWith] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hodd, hglt⟩, hlen⟩, hblt⟩, hgcd⟩ := h
  obtain ⟨hpos, hpw⟩ := bsOf_pos_and_pairwise cnt enc
  refine ⟨hodd, hpw, fun b hb => ⟨hpos b hb, hblt b hb⟩, ?_⟩
  intro b hb q hq hq2 hqle hdvd
  have hq_bound : q ≤ 8059 := by
    have : q ^ 2 < 8060 ^ 2 := by nlinarith only [hqle, hglt]
    nlinarith only [this]
  have hq_odd : q ∣ prodOddTree 13 1 4029 := prime_dvd_oddProd hq hq2 hq_bound
  have hq_sum : q ∣ g * g + b * b := by simpa [sq] using hdvd
  have hq_term : q ∣ gTerm g b := by
    unfold gTerm
    by_cases hbe : b % 2 = 0
    · simp only [hbe, beq_self_eq_true, ↓reduceIte]; exact hq_sum
    · have hbb : (b % 2 == 0) = false := beq_false_of_ne hbe
      rw [if_neg (by rw [hbb]; exact Bool.false_ne_true)]
      have hev := odd_sq_plus_sq_even hodd hbe
      have h2eq : 2 * ((g * g + b * b) / 2) = g * g + b * b := by omega
      have hqd : q ∣ 2 * ((g * g + b * b) / 2) := by rw [h2eq]; exact hq_sum
      rcases hq.dvd_mul.mp hqd with hq_two | hq_half
      · have := Nat.le_of_dvd (by omega) hq_two
        have := hq.two_le
        omega
      · exact hq_half
  have hmem_ms : gTerm g b ∈ (bsOf cnt enc).map (gTerm g) := List.mem_map_of_mem hb
  have hlen_ms : ((bsOf cnt enc).map (gTerm g)).length ≤ 2 ^ 14 := by
    simpa [List.length_map] using hlen
  have hq_prod : q ∣ prodFast 14 ((bsOf cnt enc).map (gTerm g)) :=
    dvd_trans hq_term (mem_dvd_prodFast 14 _ _ hlen_ms hmem_ms)
  have hq_gcd : q ∣ Nat.gcd (prodFast 14 ((bsOf cnt enc).map (gTerm g))) (prodOddTree 13 1 4029) :=
    Nat.dvd_gcd hq_prod hq_odd
  rw [hgcd] at hq_gcd
  exact hq.not_dvd_one hq_gcd

def buildPrefFuel (fuel h lim cur cnt : Nat) (bs : List Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc.reverse
  | f + 1 =>
    if cur > lim then acc.reverse
    else match bs with
      | [] => buildPrefFuel f h lim (cur + h) cnt [] (cnt :: acc)
      | b :: rest =>
        if b ≤ cur then buildPrefFuel f h lim cur (cnt + 1) rest acc
        else buildPrefFuel f h lim (cur + h) cnt (b :: rest) (cnt :: acc)

def countLE (k : Nat) (bs : List Nat) : Nat := (bs.filter (· ≤ k)).length

private theorem countLE_mono {k1 k2 : Nat} (h : k1 ≤ k2) (bs : List Nat) :
    countLE k1 bs ≤ countLE k2 bs := by
  induction bs with
  | nil => simp [countLE]
  | cons b rest ih =>
    simp only [countLE, List.filter_cons]
    by_cases h1 : b ≤ k1
    · have h2 : b ≤ k2 := le_trans h1 h
      rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true h2)]
      simp only [List.length_cons]
      have : (List.filter (fun x => decide (x ≤ k1)) rest).length ≤ (List.filter (fun x => decide (x ≤ k2)) rest).length := ih
      omega
    · rw [if_neg (by simp [h1])]
      by_cases h2 : b ≤ k2
      · rw [if_pos (decide_eq_true h2)]; simp only [List.length_cons]
        have : (List.filter (fun x => decide (x ≤ k1)) rest).length ≤ (List.filter (fun x => decide (x ≤ k2)) rest).length := ih
        omega
      · rw [if_neg (by simp [h2])]; exact ih

private theorem buildPrefFuel_bound :
    ∀ fuel h lim cur cnt bs acc all_bs,
      (∀ k, cur ≤ k → cnt + countLE k bs ≤ countLE k all_bs) →
      (∀ i < acc.length, acc.reverse[i]! ≤ countLE (i * h) all_bs) →
      cur = acc.length * h →
      ∀ i < (buildPrefFuel fuel h lim cur cnt bs acc).length,
        (buildPrefFuel fuel h lim cur cnt bs acc)[i]! ≤ countLE (i * h) all_bs := by
  intro fuel
  induction fuel with
  | zero =>
    intro h lim cur cnt bs acc all_bs hinv hacc hcur i hi
    simp only [buildPrefFuel, List.length_reverse] at hi ⊢
    exact hacc i hi
  | succ f ih =>
    intro h lim cur cnt bs acc all_bs hinv hacc hcur i hi
    unfold buildPrefFuel at hi ⊢
    by_cases hgt : cur > lim
    · simp only [hgt, ↓reduceIte, List.length_reverse] at hi ⊢
      exact hacc i hi
    · simp only [hgt, ↓reduceIte] at hi ⊢
      have hcnt_cur : cnt ≤ countLE cur all_bs := by
        have := hinv cur le_rfl
        omega
      have hacc_next : ∀ j < (cnt :: acc).length, (cnt :: acc).reverse[j]! ≤ countLE (j * h) all_bs := by
        intro j hj
        rw [List.reverse_cons]
        have hlen : acc.reverse.length = acc.length := List.length_reverse
        by_cases hjlt : j < acc.length
        · have h1 : (acc.reverse ++ [cnt])[j]! = acc.reverse[j]! := by
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : j < acc.reverse.length)]
          rw [h1]
          exact hacc j hjlt
        · have hjeq : j = acc.length := by simp at hj; omega
          subst hjeq
          have h2 : (acc.reverse ++ [cnt])[acc.length]! = cnt := by simp
          rw [h2, ← hcur]
          exact hcnt_cur
      cases bs with
      | nil =>
        refine ih h lim (cur + h) cnt [] (cnt :: acc) all_bs ?_ hacc_next ?_ i hi
        · intro k hk; exact hinv k (by omega)
        · simp [hcur, Nat.succ_mul]
      | cons b rest =>
        by_cases hbc : b ≤ cur
        · simp only [hbc, ↓reduceIte] at hi ⊢
          refine ih h lim cur (cnt + 1) rest acc all_bs ?_ hacc hcur i hi
          intro k hk
          have hbk : b ≤ k := le_trans hbc hk
          have hceq : countLE k (b :: rest) = countLE k rest + 1 := by
            simp [countLE, hbk]
          have := hinv k hk
          omega
        · simp only [hbc, ↓reduceIte] at hi ⊢
          refine ih h lim (cur + h) cnt (b :: rest) (cnt :: acc) all_bs ?_ hacc_next ?_ i hi
          · intro k hk; exact hinv k (by omega)
          · simp [hcur, Nat.succ_mul]

private theorem prefOf_bound (bs : List Nat) :
    ∀ i < (buildPrefFuel 2000 128 5699 0 0 bs []).length,
      (buildPrefFuel 2000 128 5699 0 0 bs [])[i]! ≤ countLE (i * 128) bs := by
  exact buildPrefFuel_bound 2000 128 5699 0 0 bs [] bs
    (fun k _ => by simp) (fun i hi => by simp at hi) (by simp)

def zipMinFloor (old2 : Nat) : List Nat → List Nat → Nat → Nat
  | a :: as, b :: bs, acc =>
    let v := ((a - old2) + (b - old2)) - 3
    zipMinFloor old2 as bs (if v < acc then v else acc)
  | _, _, acc => acc

def floorVal (pref : List Nat) (X Y g : Nat) : Nat :=
  let old2 := 2 * ((Y - g + 1) / 2)
  let M := (X - 1) / 128
  let pX := pref.take (M + 1)
  let pX2 := pX.dropLast.reverse ++ [0]
  if M + 1 ≤ pref.length then zipMinFloor old2 pX pX2 1000000000 else 0

private theorem zipMinFloor_spec :
    ∀ old2 p1 p2 acc,
      p1.length = p2.length →
      zipMinFloor old2 p1 p2 acc ≤ acc ∧
      ∀ (j : Nat) (hj1 : j < p1.length) (hj2 : j < p2.length),
        zipMinFloor old2 p1 p2 acc ≤ ((p1[j] - old2) + (p2[j] - old2)) - 3 := by
  intro old2 p1
  induction p1 with
  | nil => intro p2 acc _; exact ⟨le_rfl, fun j hj1 _ => by simp at hj1⟩
  | cons a as ih =>
    intro p2 acc hlen
    cases p2 with
    | nil => simp at hlen
    | cons b bs =>
      dsimp only [zipMinFloor]
      let v := ((a - old2) + (b - old2)) - 3
      let acc' := if v < acc then v else acc
      have hih := ih bs acc' (by simp at hlen; omega)
      have hle1 : acc' ≤ acc := by dsimp only [acc']; split_ifs <;> omega
      have hle2 : acc' ≤ v := by dsimp only [acc']; split_ifs <;> omega
      refine ⟨le_trans hih.1 hle1, ?_⟩
      intro j hj1 hj2
      rcases j with _ | j'
      · exact le_trans hih.1 hle2
      · exact hih.2 j' (by simp at hj1; omega) (by simp at hj2; omega)

private theorem floorVal_sound {bs pref : List Nat} {X Y g : Nat}
    (hX : 0 < X)
    (hpref : ∀ i < pref.length, pref[i]! ≤ countLE (i * 128) bs)
    (hplen : (X - 1) / 128 + 1 ≤ pref.length) :
    ∀ k < X, floorVal pref X Y g ≤ ((countLE k bs - 2 * ((Y - g + 1) / 2)) +
      (countLE (X - 1 - k) bs - 2 * ((Y - g + 1) / 2))) - 3 := by
  dsimp only [floorVal]
  rw [if_pos hplen]
  set old2 := 2 * ((Y - g + 1) / 2)
  set M := (X - 1) / 128
  set pX := pref.take (M + 1)
  set pX2 := pX.dropLast.reverse ++ [0]
  have hpX_len : pX.length = M + 1 := List.length_take_of_le hplen
  have hpX2_len : pX2.length = M + 1 := by simp [pX2, hpX_len]
  have hz := (zipMinFloor_spec old2 pX pX2 1000000000 (by rw [hpX_len, hpX2_len])).2
  intro k hk
  let j1 := k / 128
  let j2 := (X - 1 - k) / 128
  have hj1_le : j1 ≤ M := Nat.div_le_div_right (by omega)
  have hj1_lt : j1 < pX.length := by rw [hpX_len]; omega
  have hj1_lt2 : j1 < pX2.length := by rw [hpX2_len]; omega
  have hj12_sum : M ≤ j1 + j2 + 1 := by
    have h1 : j1 * 128 + k % 128 = k := by have := Nat.div_add_mod k 128; omega
    have h2 : j2 * 128 + (X - 1 - k) % 128 = X - 1 - k := by have := Nat.div_add_mod (X - 1 - k) 128; omega
    have hr1 : k % 128 < 128 := Nat.mod_lt k (by omega)
    have hr2 : (X - 1 - k) % 128 < 128 := Nat.mod_lt (X - 1 - k) (by omega)
    have hM : M * 128 ≤ X - 1 := Nat.div_mul_le_self (X - 1) 128
    omega
  have hp1_le : pX[j1] ≤ countLE k bs := by
    have hget : pX[j1] = pref[j1]! := by
      have hj1p : j1 < pref.length := by omega
      rw [List.getElem_take, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj1p]
      rfl
    rw [hget]
    exact le_trans (hpref j1 (by omega)) (countLE_mono (Nat.div_mul_le_self k 128) bs)
  have hp2_le : pX2[j1] ≤ countLE (X - 1 - k) bs := by
    by_cases hj1M : j1 < M
    · let idx := M - 1 - j1
      have hidx_lt : idx < M := by omega
      have hdl_len : pX.dropLast.length = M := by simp [hpX_len]
      have hrev_len : pX.dropLast.reverse.length = M := by simp [hdl_len]
      have h1 : pX2[j1] = pX.dropLast.reverse[j1] :=
        List.getElem_append_left (by omega : j1 < pX.dropLast.reverse.length)
      have h2 : pX.dropLast.reverse[j1] = pX.dropLast[idx] := by
        rw [List.getElem_reverse]; congr 1; omega
      have h3 : pX.dropLast[idx] = pX[idx] := List.getElem_dropLast (by simp [hpX_len]; omega)
      have h4 : pX[idx] = pref[idx]! := by
        have hidxp : idx < pref.length := by omega
        rw [List.getElem_take, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidxp]
        rfl
      rw [h1, h2, h3, h4]
      have hidx_le_j2 : idx ≤ j2 := by omega
      exact le_trans (hpref idx (by omega))
        (countLE_mono (le_trans (Nat.mul_le_mul_right 128 hidx_le_j2) (Nat.div_mul_le_self (X - 1 - k) 128)) bs)
    · have hj1eq : j1 = M := by omega
      have hdl_len : pX.dropLast.reverse.length = M := by simp [hpX_len]
      have hget2 : pX2[j1] = 0 := by
        rw [List.getElem_append_right (by omega)]
        simp [hdl_len, hj1eq]
      rw [hget2]; exact Nat.zero_le _
  have hbound := hz j1 hj1_lt hj1_lt2
  omega

private theorem countLE_eq_finset_card {bs : List Nat} (hpw : bs.Pairwise (· < ·)) (k : Nat) :
    ((bs.toFinset).filter (fun b => b ≤ k)).card = countLE k bs := by
  have hnd : bs.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hpw
  have hfeq : (bs.toFinset).filter (fun b => b ≤ k) = (bs.filter (· ≤ k)).toFinset := by
    ext x; simp
  rw [hfeq, List.toFinset_card_of_nodup (hnd.filter _)]
  rfl

def itemFloor (prefs : List (Nat × List Nat)) (X Y idx : Nat) : Nat :=
  match prefs[idx]? with
  | some (g, pref) => floorVal pref X Y g
  | none => 0

def checkSpecWith (prefs : List (Nat × List Nat)) (sp : Nat × Nat × List Nat) : Bool :=
  let X := sp.1
  let Y := sp.2.1
  let idxs := sp.2.2
  (3 < X) && (X ≤ Y) && (X ≤ 5699) && (idxs.Nodup) &&
  (idxs.all fun idx => match prefs[idx]? with
    | some (g, pref) => (g < X) && ((X - 1) / 128 + 1 ≤ pref.length)
    | none => false) &&
  (3 * Y < (idxs.map (itemFloor prefs X Y)).sum)

def checkBlockSpecs (active : List (Nat × Nat × Nat)) (specs : List (Nat × Nat × List Nat)) : Bool :=
  let prefs := active.map fun (g, cnt, enc) => (g, buildPrefFuel 2000 128 5699 0 0 (bsOf cnt enc) [])
  specs.all (checkSpecWith prefs)

def checkBlockSpecsNd (active : List (Nat × Nat × Nat)) (specs : List (Nat × Nat × List Nat)) : Bool :=
  ((active.map Prod.fst).Nodup) && checkBlockSpecs active specs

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

private theorem mem_of_getElem?_eq_some {α : Type*} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : x ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => simp at h; subst h; exact List.Mem.head _
    | succ j => simp at h; exact List.Mem.tail _ (ih h)

private theorem lt_length_of_getElem?_eq_some {α : Type*} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ j => simp at h ⊢; exact ih h

theorem interval_of_spec {active : List (Nat × Nat × Nat)} {sp : Nat × Nat × List Nat}
    (hndA : (active.map Prod.fst).Nodup)
    (hvalid : ∀ t ∈ active, GValid t.1 (bsOf t.2.1 t.2.2))
    (hsp : checkSpecWith (active.map fun t => (t.1, buildPrefFuel 2000 128 5699 0 0 (bsOf t.2.1 t.2.2) [])) sp = true)
    {n : ℕ} (lo : sp.1 ≤ n) (hi : n ≤ sp.2.1)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  dsimp only [checkSpecWith] at hsp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsp
  obtain ⟨⟨⟨⟨⟨h3X, hXY⟩, hXmax⟩, hndIdx⟩, hall⟩, hsurp⟩ := hsp
  have : NeZero n := ⟨by omega⟩
  let prefs := active.map fun t => (t.1, buildPrefFuel 2000 128 5699 0 0 (bsOf t.2.1 t.2.2) [])
  have hitem_ok : ∀ idx ∈ sp.2.2, ∃ t, active[idx]? = some t ∧ t.1 < sp.1 ∧
      (sp.1 - 1) / 128 + 1 ≤ (buildPrefFuel 2000 128 5699 0 0 (bsOf t.2.1 t.2.2) []).length := by
    intro idx hidx
    have h1 := hall idx hidx
    simp only [List.getElem?_map] at h1
    cases hact : active[idx]? with
    | none => simp [hact] at h1
    | some t =>
      simp only [hact, Option.map_some] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨t, rfl, h1⟩
  let gAt := fun idx : Nat => match active[idx]? with | some t => t.1 | none => 0
  let bsAt := fun idx : Nat => match active[idx]? with | some t => bsOf t.2.1 t.2.2 | none => []
  let flAt := fun idx : Nat => itemFloor prefs sp.1 sp.2.1 idx
  let itemsMat : List (Nat × List Nat × Nat) := sp.2.2.map fun idx => (gAt idx, bsAt idx, flAt idx)
  have hndMat : (itemsMat.map Prod.fst).Nodup := by
    have hmap : itemsMat.map Prod.fst = sp.2.2.map gAt := by
      simp [itemsMat, Function.comp_def]
    rw [hmap]
    refine List.Nodup.map_on ?_ hndIdx
    intro i hi j hj heq
    obtain ⟨t1, ht1, _⟩ := hitem_ok i hi
    obtain ⟨t2, ht2, _⟩ := hitem_ok j hj
    have hlt1 : i < active.length := lt_length_of_getElem?_eq_some ht1
    have hlt2 : j < active.length := lt_length_of_getElem?_eq_some ht2
    have heq1 : gAt i = (active.map Prod.fst)[i]'(by simpa using hlt1) := by
      have hg1 : active[i] = t1 := by rw [List.getElem?_eq_getElem hlt1] at ht1; exact Option.some.inj ht1
      simp [gAt, ht1, hg1, List.getElem_map]
    have heq2 : gAt j = (active.map Prod.fst)[j]'(by simpa using hlt2) := by
      have hg2 : active[j] = t2 := by rw [List.getElem?_eq_getElem hlt2] at ht2; exact Option.some.inj ht2
      simp [gAt, ht2, hg2, List.getElem_map]
    rw [heq1, heq2] at heq
    exact (List.Nodup.getElem_inj_iff hndA).mp heq
  let G : Finset ℕ := (itemsMat.map Prod.fst).toFinset
  let B : ℕ → Finset ℕ := fun g =>
    match itemsMat.find? (fun x => x.1 == g) with
    | some x => x.2.1.toFinset
    | none => ∅
  let flr : ℕ → ℕ := fun g =>
    match itemsMat.find? (fun x => x.1 == g) with
    | some x => x.2.2
    | none => 0
  have hmemMat : ∀ g ∈ G, ∃ idx ∈ sp.2.2, ∃ t, active[idx]? = some t ∧
      t.1 = g ∧ B g = (bsOf t.2.1 t.2.2).toFinset ∧
      flr g = floorVal (buildPrefFuel 2000 128 5699 0 0 (bsOf t.2.1 t.2.2) []) sp.1 sp.2.1 t.1 ∧
      t.1 < sp.1 ∧ (sp.1 - 1) / 128 + 1 ≤ (buildPrefFuel 2000 128 5699 0 0 (bsOf t.2.1 t.2.2) []).length := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    have hfind := find?_eq_some_of_nodup itemsMat hndMat hx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, ht, htlt, hplen⟩ := hitem_ok idx hidx
    refine ⟨idx, hidx, t, ht, ?_, ?_, ?_, htlt, hplen⟩
    · simp [gAt, ht]
    · simp [B, hfind, bsAt, ht]
    · simp [flr, hfind, flAt, itemFloor, prefs, ht]
  have hG_small : ∀ g ∈ G, g < sp.1 := by
    intro g hg; obtain ⟨_, _, t, _, rfl, _, _, htlt, _⟩ := hmemMat g hg; exact htlt
  have hG_odd : ∀ g ∈ G, g % 2 = 1 := by
    intro g hg; obtain ⟨_, _, t, ht, rfl, _, _, _, _⟩ := hmemMat g hg
    exact (hvalid t (mem_of_getElem?_eq_some ht)).1
  have hG_legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g := by
    intro g hg b hb
    obtain ⟨_, _, t, ht, rfl, hB, _, _, _⟩ := hmemMat g hg
    rw [hB, List.mem_toFinset] at hb
    exact (hvalid t (mem_of_getElem?_eq_some ht)).2.2.1 b hb
  have hG_sieved : ∀ g ∈ G, ∀ b ∈ B g, ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q^2 ≤ 2 * g^2 → ¬ q ∣ g^2 + b^2 := by
    intro g hg b hb q hq hq2 hqle
    obtain ⟨_, _, t, ht, rfl, hB, _, _, _⟩ := hmemMat g hg
    rw [hB, List.mem_toFinset] at hb
    exact (hvalid t (mem_of_getElem?_eq_some ht)).2.2.2 b hb q hq hq2 hqle
  have hG_lower : ∀ g ∈ G, ∀ k < sp.1, flr g ≤
      (((B g).filter (fun b => b ≤ k)).card - 2 * ((sp.2.1 - g + 1) / 2)
       + (((B g).filter (fun b => b ≤ sp.1 - 1 - k)).card - 2 * ((sp.2.1 - g + 1) / 2))) - 3 := by
    intro g hg k hk
    obtain ⟨_, _, t, ht, rfl, hB, hfl, _, hplen⟩ := hmemMat g hg
    have hpw := (hvalid t (mem_of_getElem?_eq_some ht)).2.1
    rw [hB, hfl, countLE_eq_finset_card hpw k, countLE_eq_finset_card hpw (sp.1 - 1 - k)]
    exact floorVal_sound (by omega) (prefOf_bound (bsOf t.2.1 t.2.2)) hplen k hk
  have hG_surp : 3 * sp.2.1 < ∑ g ∈ G, flr g := by
    have hsum1 : ∑ g ∈ G, flr g = (itemsMat.map (fun x => flr x.1)).sum := by
      dsimp only [G]
      rw [List.sum_toFinset flr hndMat]
      simp [List.map_map, Function.comp_def]
    have hsum2 : (itemsMat.map (fun x => flr x.1)).sum = (itemsMat.map (fun x => x.2.2)).sum := by
      congr 1
      refine List.map_congr_left ?_
      intro x hx
      dsimp only [flr]
      rw [find?_eq_some_of_nodup itemsMat hndMat hx]
    have hsum3 : (itemsMat.map (fun x => x.2.2)).sum = (sp.2.2.map (itemFloor prefs sp.1 sp.2.1)).sum := by
      simp [itemsMat, Function.comp_def, flAt]
    rw [hsum1, hsum2, hsum3]
    exact hsurp
  obtain ⟨x, s, hleg, hmore⟩ :=
    H2IntervalCertificate.sieved_interval h3X lo hi G B flr hG_small hG_odd hG_legs hG_sieved hG_lower hG_surp p turn
  classical
  have hit : ∃ y ∈ s, 4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
    by_contra! fail
    have bounded := Finset.sum_le_sum (s := s) (g := fun _ => 3)
      (fun y hy => Nat.le_of_lt_succ (fail y hy))
    simp only [Finset.sum_const, smul_eq_mul] at bounded
    omega
  obtain ⟨y, hy, gain⟩ := hit
  exact ⟨x, y, (hleg y hy).1, (hleg y hy).2, gain⟩

theorem block_sound (active : List (Nat × Nat × Nat)) (specs : List (Nat × Nat × List Nat))
    (hvalid : ∀ t ∈ active, GValid t.1 (bsOf t.2.1 t.2.2))
    (hblk : checkBlockSpecsNd active specs = true) :
    ∀ sp ∈ specs, ∀ n : ℕ, sp.1 ≤ n → n ≤ sp.2.1 → ∀ p : Equiv.Perm (Fin n),
      Fin.revPerm * p * Fin.revPerm = p →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  dsimp only [checkBlockSpecsNd, checkBlockSpecs] at hblk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hblk
  intro sp hsp n lo hi p turn
  exact interval_of_spec hblk.1 hvalid (hblk.2 sp hsp) lo hi p turn

def checkGListOdd (oddP : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | t :: rest => checkGWith oddP t.1 t.2.1 t.2.2 && checkGListOdd oddP rest

def checkGList (l : List (Nat × Nat × Nat)) : Bool :=
  let oddP := prodOddTree 13 1 4029
  checkGListOdd oddP l

private theorem gValidList_aux :
    ∀ l : List (Nat × Nat × Nat), checkGListOdd (prodOddTree 13 1 4029) l = true →
      ∀ t ∈ l, GValid t.1 (bsOf t.2.1 t.2.2) := by
  intro l
  induction l with
  | nil => intro _ t ht; cases ht
  | cons a rest ih =>
    intro h t ht
    simp only [checkGListOdd, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact gValid_of_checkGWith h.1
    · exact ih h.2 t hmem

theorem gValidList_of_checkGList (l : List (Nat × Nat × Nat)) (h : checkGList l = true) :
    ∀ t ∈ l, GValid t.1 (bsOf t.2.1 t.2.2) :=
  gValidList_aux l h

def coversRange (lo hi : Nat) : List (Nat × Nat × List Nat) → Bool
  | [] => hi < lo
  | sp :: rest => (sp.1 ≤ lo) && (if hi ≤ sp.2.1 then true else coversRange (sp.2.1 + 1) hi rest)

private theorem dispatch_specs :
    ∀ specs : List (Nat × Nat × List Nat), ∀ lo hi n : Nat,
      coversRange lo hi specs = true → lo ≤ n → n ≤ hi →
      ∃ sp ∈ specs, sp.1 ≤ n ∧ n ≤ sp.2.1 := by
  intro specs
  induction specs with
  | nil => intro lo hi n hcov hlo hhi; simp [coversRange] at hcov; omega
  | cons sp rest ih =>
    intro lo hi n hcov hlo hhi
    simp only [coversRange, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with ⟨hX, hrest⟩
    by_cases hnY : n ≤ sp.2.1
    · exact ⟨sp, List.Mem.head _, by omega, hnY⟩
    · by_cases hhiY : hi ≤ sp.2.1
      · omega
      · rw [if_neg hhiY] at hrest
        obtain ⟨sp', hmem, hlo', hhi'⟩ := ih (sp.2.1 + 1) hi n hrest (by omega) hhi
        exact ⟨sp', List.Mem.tail _ hmem, hlo', hhi'⟩

theorem block_solve (lo hi : Nat) (active : List (Nat × Nat × Nat)) (specs : List (Nat × Nat × List Nat))
    (hvalid : ∀ t ∈ active, GValid t.1 (bsOf t.2.1 t.2.2))
    (hblk : checkBlockSpecsNd active specs = true)
    (hcov : coversRange lo hi specs = true) :
    ∀ n : ℕ, lo ≤ n → n ≤ hi → ∀ p : Equiv.Perm (Fin n),
      Fin.revPerm * p * Fin.revPerm = p →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  intro n hnlo hnhi p turn
  obtain ⟨sp, hsp, hx, hy⟩ := dispatch_specs specs lo hi n hcov hnlo hnhi
  exact block_sound active specs hvalid hblk sp hsp n hx hy p turn

end H2RiceCert


namespace H2CertData
open H2RiceCert
private def e0 : Nat := 0xb5080610b1827d04a29e90982204282b665d35ab362fbc223a65c11e387a90e23e7d2e03848c43eedd4c3047b4c0146ab9d88c0decc061494b03527f01e185d5422a68c9798c44bd58061a5486e0b450a55e251521131d2a43ce73dc170a09373ce8728a8c0f1de06a901a7e3de64b0579ada215716c11dc27423a786062c65949c085251802d48d100cba12314a8f74ab184828286b9622c4544a858e80350a831c4c21e542c671d0903967144c60c2432ad846b570dc111ca028330a9bcb00cbf125fd84611dcaa08c6f5394a0fa426ba1404113aa0c26ad42008a24ab0c12a460f30d8e154af655aa409aa754119e5c1c118a7f38d00a8329828b05b030875eb418464458a523b28a3546ca0f06c96bdd82b0066130a41be147b68f0208506103476fe0ae81f2845970b141ee928a0f0611a02323066571bb2b425b88c68a648e6055e2c081a97b6022a95381923a3800b52184106839
private def e1 : Nat := 0x16ae4290b4540f09c0208cb005811ed888e580743707ac0086283d852c72e50380ad1d200578c41202b5480201ad4499824276a6e6cc903e24a95c5a8880fdc9005163164d1705011038534428213032144bc6a872eb0bbb70e5d312f80e8d101c1d114d0589501848659eda38413456a5a8e44126901126dbdc4841c84b0a3d340833095420ba1d860cc00d5a4d0474719e9939a002f80e120c41b055ae352cc4040a063660119bb7563080df019dc22d172595b0c263c4b510eda90440ed21085d97e1807121109731a8113c20b507682fe0a65c0a0c0515ab734b7e1a0528b7020c39148138164aea39508524541eae91c3bce645b0f9337553cb28045a041c041911821282e0240d4006edac7514d6a0e9340b1116a4923c01a4923324c0e88742233712415a8c1dc5c161841001229661d051b0c328984405ac7414d4a1ba41102f0d04528d5560806945011455b300e2168e42986217105e92cc0344324881c818a250c30ba4404043714211d88360a21d1d31b
private def e2 : Nat := 0x5f6c1005992c01288001cbaa6eb3a14a8258cae0e04aa486a4a35a8d1097e5a0940189196fad572242aa2eba9209561a41681a28e73031563454b53000bc82842c7047268963faa350088e074115262142b963c868ceb12e1e8306630f07b0f32810cf9e0382170113ae208807305651828825394103168c041916c24ee8601529eda41108f2288b01d06631b7b35259d14f141034a151024018b184081042d76140c461c2e84298140b274422672d178e97b09a892ea5710c8025a180a9a045b908c572d51d419ba08e271a08d26e052cc7600690cc2469008d5c2d02dec888197557b575822d0e745cd10bb030a0c8620f505005e88fc0cb301a2b214a0c27a679d1e5519a78019a190aa5007648540ee901c0b02c0d14720a299268b95c282f024ac710614b163191618314c0487460a9ad31e1115d5221864465c35b4b82845f8c5b3525de042b85b2b21c0d629b3c4b48741732d103829848ea49545274a35a1124047480f90b1aa2b4589d00113
private def e3 : Nat := 0x2417952ae1146954e0ba01cc0914047670b80728c6d05a69567305880974e894244461714f826088e518a9300d61942518c8e14aacb5d001129d0b098258ec00a0eb4961b05947870c2786a18442912831a4a0618aa350c44b7a8800193210c769206ad591e1022304e94da05696c5661a08ed04a6fd7008e285529a9b828cd7a495a1b05c7a864367fda4999a171a321018815ce1858af21ac4a553ef840c2ba6442816401a062a990d6805415e1f4493e3006ac120905318c88d16a7599d53c072f294f2724a0d30d429084c45b8847c20749d565c08b10c9e2192ea181953894d4deb84002903061a74091916d113811d606ea2e753151d000fa4474a18b62da8e5a54028ea830d98721aa4b286ac3a97021e17215ed5581b947224cca06a14ea49d19e743396cb7b038c461d0004612c2d85c50a8a1e42c11bd812621bbd00e9a4b68961341453a9c09e6a62dd8d384841c4a22a24c20ba30db080c5691504780b88a34a8444e9
private def e4 : Nat := 0x1730441292401a7172b9a6e58e2306b460a3857904060627a622b879695a1510943431328a0291ca4bb02024302827a26adc5848828c3b2f434e00c2cad0422a00f0d3045d2661e9ca032831887e7c5046bb405ae8800d1d32e936ace1ad1815846442b42811c0049816b050f949a4e9452c23242612837b0f62823284328321a24cba154d94c1a8a03097c3f1ec6111f432f7d361aac309a6581e86c42d8cb01d56c60a99c29d29672e044a2511632186d5158c949034a879a7a444b642c69dd10c48250b946540a044501a70884b6902828aa98b1516034a63500134835455ae1c950081196012744f042a3123a9b42046a9072cca203080d9110e041aca5405c884312f498ac57944986880b951cc3a9b880c11d10cb61143145c86d9d922322af855689505086158cb2143a90c06471c4892ce87430fc217f97111413848d2bb909957905c6ca0ac3194f5c1052623411921721535da611044e408b50da51c5a30843822454804505632e0a9085e0622e6a1a8d505930894056
private def e5 : Nat := 0x14e1b22ba8a3008e9808a15f8ab22406056a00620864039d221842e321310d38c1451d8608c52660bbb88219100c0b0b0a62dd8204d201a011c94740c6785094553a0b9d1116869e851402eb54f22b10308761840b401913cb9d1891ac0a932f881d1c162b1ec79b66c220de0243ee226cfc90ec4213186ac12b56a4b104f65247623703b18629146b08e8cd1514681d5008184c58a1190c0ac2e3643886c94aea8ec05603b092d5787db692c1808d1122e698a2359486808640b044224c0e8e5b0a9206425c58005a8646e20b1c12e6031c62b100dcd5052832a0c02f2d89f125c06b122121b9b42b382d710560881a1e096940a343309e7103455c0760ab8e1a0ea06b090e5085161d0a220806c82986c40c2c17f92b7185972e811a05939620801d65b92f0094506600b8f5c29d2d6170403bc503730aea29882dafd350706f198c1002e0c2bdf0dd95b01046417a216352195603094034c1532e283a4c024d02aa0b588e2de0bcc2032e4a0a42337084aa3aa8406e
private def e6 : Nat := 0xa24f4d620d3a1628c78c41502c5aa288818d506579e8cea20713d5471034f082638c97aab898ea05d0163141150b80415180e00af19811d5126ba331ab5dbe1f181d38408c6073b300c40e113fe5cba92318722312c622ac00678c2a39ead5750c42e48c03842d62806a21acf9fb5d79ae81260ca31842d472ac616b9f2ea073cf2eba735c199231c2a2c201fcf64796072e03478d56b8882305c221e460cb4401885e8a8e51c068c2202e7d3aecb15008efca22a8c11988fec21621d3e5cb90ea31030c778499bc35418011fd73e03540f2e1022011a588e2bbe1628c275e06c970be15a93a806300310b8a35d303cb9460495c033e036503cb2c91c36103423a2297a5f230018ae00c9df15457d3b00b807be01700c22e143dbc22a88ea83ffa18e58721811837a8f29b15f39470b8198eba628b02201ce184022e0a3c07f0b5c42f4e0bd70
private def e7 : Nat := 0x778cb8c2a7d4443b30083d7c8c192e22b19af94598e1ee22119be119188060388dc7500d1385ea09c91fe1cd46783be728e308c30f8d5c34e1ae022b10c0e170e022b149ee3b3fd90ecaab1dde87431159b8874081822061cd605c060f1e1034428c135c2f0a31a23e05df811593370444f00754118540e371c30340d4eb8229715d72d504c47431c96b8b0b174d7574ae308b1388a0df08ae6b15c40308e13c3401d43585eb15008df19e7060b1a29704011c4f6470328e7c27c22b6500c2e8158870d6593a040e818413c0c27e11be06138e1ab05fe08a5f01979fc0d7d8d622158c1de5c08d51a1da782c1fcc58030651a1d43b218888046a6f6558cd7813c98a30193158ab975b4e1b78d80fc50b9e33c356102b1192b8b840de31aad4778ae48c50b8b908ea06220aacdf01df94f8c040c585d191cb146cf2c222e9a8c5
private def e8 : Nat := 0xcb84412e9063b2a4c5bb064708205631c5c681c6d95ee89e96a50690616928202f2b99660db528b43d20e150568a123a3008e6a304087945c398322d811a5c98721f258b9d244cd0c5af24645270e06157679d7004ac248987e802214db25896e1ab0446f69786544b82843c648c5145a36950a5974b2001d51845806aa83934f2da42d09959daa095bca0ab2a263c05c40823dda792e7c8351ca821c451cb540322319bd4d4a287525a19750632d32b64488012c21fc0a0b100889a51108818cf508460221879413172c4441418226e9a504e63a048211d114d2082e114801a9850142bd6c6189ad830941e5e99620a5a3848a8b6600eb65d801183bc382dc2a94c085493cb67a83260a28893812d1531851b582e118651938b0ed4b2bac25170fa0494263145c8365c4a04a1833100515b10a15c22040c51035b501523138b970851fcc0660c50d10c05ec366a365202eb0d1dcc4045a286a4e4958534c3560a5d94e302306a03092cae0041a0403a69b12b302
private def e9 : Nat := 0x44a68b905340dbe896bb0c60204303b90990805562a461c26e1145a5b187d50623a54b74b2c3410a334044190d4ea6033b220088d5a2ca0c68844e0cab3993b161aae1120b51870930380438e858e1030d550d0456e0473814c822d8a6c207252b120928a272a2863da1d432e0e8812a26a880d13b2c418bc0d61a2374b289882e0205c76a006e118381ad90cec60460c2a074cd06201914cbb09e81812020504f144e0e1928ea55290944894951414cb0d5419894cb8d9ada5488d14425083102a05d1c10e8197870761984a90182af6cc0b0410ce38681afb066003118808ad8391d4133480428865ae5142c0c9db0caa33e1942d0c98944ab8308069c16946cc2e94c3cf21a360bcb57015810800862d8530454fd310816a3a050a0fdd1120c19db35611558cd398d16fab04c76194033b5891db2c2c1418ab80e8234427b26880110521092e0a5a818d9089b8d1b0ce017d4402258e104c0e212a00a90c2b8b68302a006b50c1a062501c146d0534b891f925be8a90162184335874545430a48c536207e90790
private def e10 : Nat := 0x22904614eb6461558e1f510a91481ee9483238f4b1867886d6b510c9a0afc17e243696ba4ac672310ad099962678a629cc88c9f15c60e8ac664ac4661fc170a7910a4caf911b11f45b30501534d1f8f50482d25c14d2641fa92e2e610a4a155e0bf27c047ef8b8c83e791912910a038a73061738d7ccb12294623a5cbb78f173c7d18f2a96c85304869c4c9e04474958aa82b1f271ec858e4f30c4a86619a5a33c5170bcf3545b907a3322d484f1e08a15a821eb9616d6719114301cbbe3047d3675cfd8a6e25a5c98286f50464460e1861b980cc185324258f906217932408c25a02382a4c2718993b5c07cea09049521bd85888a1c472e6cc1f063bc242750c114848a8a2d0118181ae19bd18231de21443ab8d169666598bea1c79c630c1d0c811199f64629d70638a1287933ba4bf563dd5b09288e4c191a202b49664c4b40548438a
private def e11 : Nat := 0x21cc100ef04b61006cc9c61ab9042a921c4cdf7625242188e1bab9e428a101244481f26214b51018507655183711e9f2c2c2163070484a9e70c48f82897a14204430243a31167200aa19062b961460212a0c5b289eb32fc8229040658070134a29714cf25c0e5a58ce38627336530587860a51a7b05868881138f417060b3104b5b5d1054de52d91c00e2df9795f01269c712a6d8a70100826c628aa6d052660a098e6a59c36b11192c55c10325eccad38498e184c675018102572356815843e920a08c2e201b442da286e119a2cf526209428a587af1452417884ae1f40cb84d8cc874289e0c351180820588460a8c2d5e407b7961050bd6a619be0939d842a7c63be06a1cbb13a1521c8c6abda2410ce0ab8c2e75c526b0083ea8d1caa625a26abc0588d7acb11356e852c065eb983a4b8a2c8cc88b1109184a130403d0c16816ba04020253d2934cba0033406544b4230cc4701d008039c46ae1007161786d1c020ec0eb22896506802b858e745d
private def e12 : Nat := 0x4548116176e1010318c9945028ab8410b5800e22d56c08f1890aac22b842988a4005bba6193828eb972d8c29447030212c009095a1687401c143be05712f118840e6a762752116ac6581320814fd680f82bc070088971698162013043cca1246b954aa500ee2140620415a040382f4c04a414b2c22e10074094b184cb035a56a0b6b516768fa043146235841d94b30f3230ba0ce119639698156a61151d2406474505322f0a1039c1ca046c25babb6868382b78e11131c16c581a8da32880050505ad26c0c5499a0b77957b51020c20ea417124225e2cab18171f804b03743ecaaa74230d81c37d1bc13e1b1c088922a6114a1542ab525362acc22a20791159bdac94d4944041606386094acaac084b00a49c14c61ecec58092f5ce533ac3011100c602448f38445639c5a80710ee8cb11525059aa200600e02c52a8872e11d6818cc05b18a71830027c38de1865142146736965121086661800ea62965aa4a4b8465c5448015c15149b673348a2ab199162449521ac607212121f0a
private def e13 : Nat := 0x838425101c063ee4422314e8242a948b81c9a2c6241258dcdc989490313a2bc9a623d48290993c662b46665d145c88c5f87954a6c2d1cb33e8cefe770480cad5a9b82daa99e183be46c56a8a2896223b22b825b10a5af9a0ff7a3b0901524781c8228640ffe945ea1911514a2f1853633388cd5070ad7062516874b1808cf294769470cb2317947710af81430622309ea9088532e182eb19724603882d4947225ab58fd6a5848253c8bae0f868bd0a83ad0ea08c2143443eca1976286622b6230533529307c36e90f277443b8ac701510ec25060a838791090eb5c51495c1ea41111c4171155c4292b4b58c22aa67d43aa4532e6a25eca1b5ee82a2d0911d19e121115cb1857101f3af5213aa6202b45258ca90ca94d0a91711182e60f7eccd885b5c3b1254be7d062f04b52424aa5472572c0ed1f011d12e884cdc1da869ec7c14516ccd3f36a9076c18e8a1d41e2301953e82d89
private def e14 : Nat := 0x68cb118a0c5601214d2356a22d6713208134d4c976233842eb441290d020a18311550a41c1c3b41c0c10206a3ce8d354106f482c40f48fe0126730cc0605aad6a0901116198c439685980d9109018c3401cdc12803b0dde87a4754222b834a96c888909418b0144334892e97a5bd50c11440d3884bf61c4b252206564a0cd38a19310c60b08085d126180e8a1f307452d014176215b343c0d3a2c86b81c94e8c323192d1e18ec72e7460b8a90999174ac7168a1a329a6c442531658a6b56c40210fb2d035b3a2901170ca394dc05235137a2cb4594203878e50f04633804a2a5fbd11065786c410c40310508048a8c34058807835e62088d023006c88e1a49612a8a20a9dc14c4987585050a5c821d4a8f28554c892fc01cbb51a1a5a0a50ea1b0150150963236a5d985b812b43b7ae51812b0c018032272c1104e8a945c0cc4b0c94cfa00114ab4662308887a5f2205c0042d4202f3a088104242aa6da8c08e1286d435d83096482e00d34284a1914c2080310948850d3ac81d07584753a
private def e15 : Nat := 0x6022860d7eccc9d5f9e0b5443308195c48566424046052e0cc4a4c9864d2663d982b60a153c198a41484f847ff312d6a72b781d8cc4250815256c8818ac40e4c1453b348bdea554c1293381814b4234dc5a183a30a0c4c520454f06216852cea1dcb917f188d225cac67d01c14148843217f54c254f042b504b1d8c237e10358c129f5a944454ec148421d1523b2462f7bd45aa29b9338ce50e33499c78847d34b457ca097a3952d495148654b549332613c5735148115145a5b070d265c06475a3b52c29de32e8b7aa8b8428654b675aa0a58dc858c4754522822a48ca8e897eed522d50728a40745256478516e03109716d7018e8465852b090aad43314896845478a0b9e316cd3cd6ad213b9b8b64429d687476230cb0a6d05250111df108752b8a4cb2a0a1e2e52e4ac4c815c42897044632ed903d8a2182322284425bf4328e54a697368670bd0466096a03b5ea2e7ce237c64accc95c1
private def e16 : Nat := 0xd59600229748a20033adcbb4c28a0e4e1ada0e63c6581bd742c84b8f0c33188e3ca52c818442e05b35114b615cd4a755ca2e7a2a8520295797282745de98e1ca2050106c4470c1a66965a9a632809a5c36c55da0846e3ad2b454c40b0520c3428884962510c05622c3648010d242ac63f642233058862ca4ba19e071385a96b08e414e368e090986430274777b08314c2141d2429ee2c9a8c2c0b3128954f2bb19081423011143041191724270517d022cb0118b5849842a0afd4ac2b088e069931460a5c220130450f250881c1418616c6629208abc5ccc141d20263e91920094c6b3252c8c845a8dad908e1ebe1b22215a825b80697ba51480a8217c99120857c4e3e546a68440e6a9a4516edc9110d4784410cabad491443800ed04711103b2b8110e015b027180c219a8d06e380818e780402a4125c0204534998a6a03b62d86c84c22320814fa1650534b5e2d43a8250b335e42a3d28f3aa0c21d02528a5aca4a92ad488ed3b29bcc41c07ed08a090620c27a08ca495851132a43
private def e17 : Nat := 0x10e0db858ac51127007ea830228615a19301d58a01d3095865a26a9a28782f0164ea48796c86a3c330ece18503009882d1a5908746519ee184408dbe00e00446347448429837ce4d68821805531818010016bcdc0c10fa88c0708a01c3d2e5064012e102bbe37c23561a44a146015e15d4335355714230610c452a08102c9c040a89564fcc4005c420a288d41a1ae0b07c4787c170384486916e40efda00410a9132939c38d220ae52c5680a906ac421806059bca5014ec008815b1363181731aa12a4b544b08565e9cd6320e132d831042e038184697a75d80ac1ad1388692d0d70b102516c4cb821e3054d982bc82338276b28c063172547a808bf22d0589a1a2f90a9f700c02016309a4aae8778063655a29e02a47846006e52203f7488b10d5009906068180118f10ac24dc00c0061a99a248b96d19b187d9af90f2648197180822008046e00442838a680c37885081061a4113fa3910c8d8619e32301943a23254149ca80811d1905e2d319a0b02c08e4879d8496567728cd4634d0a11c60
private def e18 : Nat := 0x11805c340b924b931dc567d64c53dc325c0e8688c62e46d822e2c70b3caa531bc1105c127448a5190c8843db11dd3529b5180992e5f4d5082cd8b0d1b6c110d29ca40e402b0058f0d08208999b290d6292922d8d05002b9aa5501a7650eca89240807b1b29c66182d111d8c14308242b19f4170d905354ea550ea7440934503610b55a02481e8ac425c8523e321e100cbc18068b9d3263b22a30617869b020486dc0d00cecb4e4012060b9761a47029a62a58a91e61130df2c320d62651370dcc0b1a80a70072c710122f45114de58682456970764801e0b08b45ad28a5a52c2a0d140462d35232ea5612017081c40e3e217ab0a4a32d1a04f03d30f28129d0a6d6cc041e2384838ab82e2a9101632e28d019808b61903d0aa18629861e506431bcca0919b44784499612c170d844036140789943176304ea90ae10709832140732c6183cce7b01b203100884962e490d94c3aa4c215761060b652a6c6041136217206765d1101464c8e3096a221520961144182cf76ae265a296bcf5c329bb5a18481016
private def e19 : Nat := 0x10e02526058860c97493128082e2b903168c948c0900322159609ea4530199a912970aa4170d0806064d504dd023e8ec36c63c050f9e41494688c416c1754608288d0010952c6105050e89e1b5b078483a28041132169bab12211b64c0e309af1040d5885960e000a9b28181185ab70952472d37140c1892a59d911c12897acb77140e0cc11dd6ad253d024a700ae5c16828008a5559bc55c8e03086180188e589c216ae2890dc6e43b0a8a856ca12129103b0d082b659e085833111b2110948901420670822308a17c07213490354944104a402218ba825843e022518cfa345e11a05752230492e0b755e5009905b58e1618e0948040b031da21135e10692a90ad43cd6094525480e0847c25489d43a82c11908a10c86880b5ca8c2497128e8082c155b640345861a521a3a4182ee69344d4c55a30130f1b536018a0485720a89258a0a51212b65431e990640186cc0f400928c6a990c40d9f0c80c4a458299ee090c056a94bcb5820a292b4744b1845ec7451446ac2d849570a0612a830c8a10287a008c823112118561040d2bc23423cf9469c6dc039d5128628a4a
private def e20 : Nat := 0x96a2c249785186392a18a0ebb2a2970c2a3b8bcc6801042801065c012864ec2620d82a8c10561f12638a8070143a20802508c01420561bd4a7816a3ac96e0905cc8a0c272a021825e188ba77e1283b5b4c10049996523488899d541a87b4245682190b04f2284a404718688fced99b84110e5019601ac7988401df208c7a4022e51182b28948875d9c0d01523619ae1a00adac2430338164c0076a053c496c9f49086210b370d5309c06648c331b0135268b47808f0030883284a0230cb0615801f12a142077a04496a230c1705cc3ec00f35c0706dc2fd142457cc743405aa45a404c56828d10bc01838c1046422db337450cec43cb48824b6eb5c4bc24889788f57e10a2b23145a55052d89192e8ab6f12b452a0b0cb2145b05811402c7b1e8c842190e145112515242a8253a1b808234d264f29c1f84af6be1b7468c4168ac138a4c41e3ad1880d8469b0ddf14c4aa0c44cb0912ce8446265a80e8c30e51a0655c450421882396de5d43c17c1282a400776c252645aa2832a20609cb88084f4a1553205e43a5
private def e21 : Nat := 0x8ea21e017ca0ce1b01cec00ec88c0b10b8d43a00c6df80c080498a3842e5806d337b0acb0081a8ed32731d8545b7ce01b01a7a800f7c089f56a05821622ac2e20743033e323168ca28e580d702300457040818ae0bd449a8e188c8c5a300b1d510ea28c223877378c23f9563440da67e7444f84e29e32e7370546a081046f849c401885c55c072cdc61626f84288c515c206315b0cd708d6a20ee342e58b91d940e8635fe47d8ac648d780ce6e09e89c5077a62306507e11c2045158a21d42eb8c0441524796b28ec30ac08222b40cc447088c01d15aa01d3873ca21fd637e14758a8b408857cab8aeeb8348c159c6c97b6e06062e02081114198c08abee283c72c7e22d42e04796583d70bc34c62055eca7e7318204918883bd51a86010bc33e19443bc62305eb5ae1510c03551897580778a28a17872efa63a3326200388a18e70228056171c33889888e1b058da5710c46a8cbab5b0851e032c0a3
private def e22 : Nat := 0x25a1a48cc56cf1a0ea1b4b9662ddc63088dc7a086455cd81628e62da0868801c474446452ea433a8b2c0614d18516d7f288c910a020512e30da92574d221a0c4470d98ad57894338aac30894c9c0a5e2c0ace428a6141418e11bec2232c6110c9ab84408b08b472a806082530288943a27041792a98ac6135a43c3324c848fb5b24a980a506424e30db82202d5050518d2c50bda2200950303952105a42bfc042a995292b128311da468bdc610e810864cd03484c01003008202cac4c708d884080901c2a1d8f6c01702c75240f86d95260e940cc770106e20c650a303e980e10860b6c8382d6c02038a696e906b1c8c5140a1022addb880615c8c20b16ab16a8c2364bd50be7d5c518d563c63c10adc108f54a41c4022b8030fe235953409948316d01e5a432642f547006a050cd104e111473c0603e91845e42d82635db6805151089c5b4c17ba21866d180e08ebc1842705446f1c0d043e09708131ecd0242d80a86110bdc03610e0bd1520301ab9c4590c89c1f6505498204012821283d5b48d11610
private def e23 : Nat := 0x1ece98a4a184ec2029ca426de1ad730807519210072842d25a85e52ca833b8a30a5050a1162878d220888644325c123b8320449328207203040c26184f8450183316c87a1280c45b8646154129286122a00054dad02271258682f09143acc5a1601b215a5ccb0701170c879f884845cb700b284a81760905148e300e5d04156b1a0644a90036f03b540b35a103011b66085544411374705d2cd3142a192629416850da214c986414be8c82d11c04b4b094c703704b62d3889a451162111d83072a53df90320614e8e9066498b5112983a848c94a48818d229a2e18650bc2258b11ca4d898e98c3d0631e306ace54954484a9320e3d00300e9e19684812663828b95ad6008d065944854f409211a6e1640c22f70e2612c020145716a265c416011918c05265503845ab0e0ba156a088e858432ed883829902a1801861233028a257485062e1a8b24b9b770367aa806a33d86b64078ac079129c062e0cc30c1902045d13a968ed43aa82905300b8628009909463a51523a43803ad92828a2d1416208da862e408c045080c22d882db4188bc27721144810bb284108
private def e24 : Nat := 0xe3b188c4d7a8d911fe200e8c049c0d03544455a8e17f81858301a970bc399304e2a3ceac34bc3f10c442316b9f796b031168104c62df8459778c039ae9716871befac5b33639e2072c01e470301ce01888116a2c36f88c2860818aaae4d76184573040a88ac66e07651a21601ce5ae1bb1d4fb78c018284761be58047f08234ef930011889311a1893270b180c0248c0c738a93cc596b81149ef07c988b586de30b5dd88e63c07351c60070b03988c60316b698163619d58c216346476d8c61c22aa235820446ab85d681031bbd87fc62b0602b8a1d82c9188073185f75d42f82888c4306faac43ad6811465f7065d2239cde3b800c4131e738d3d6068186cc0e8df42c9ac68d3247944630811aab8813e181ef56b030aeee08f1fc194462072827aa4e11454765f811fc40e89c98817540eac56815d72c28c0c08e11ee21db7cb31c01182b7c65c613893
private def e25 : Nat := 0x44040c047a58c43089011961e0bc9772935ba0c2d45b05611182e382f0c08d41f2a515274643196a90484ee0f32e13c2a3970c02580fa80ac4d538d8e25e305a01a112328ae84320508a538066c648865603ab110205a2b3507b04761bf2cf82cae0e283381024a02d0103140a4467058870565341153ce75821904492328ce92d1a40054da094e105056c335c0c2b3011b78f5054523180c9a9b14a09c12d8b716528a8b03043254e365a63a4ea0a8d037d9258ead81f291418a6c5292ba2a8e1500d45e5001847092d8964323bba55482781546460a2e0a3b19cc5348a10ad6ee188ae8c4a2ed70041700b5a092a8162522b9a55195780b630833d2b83007034a8311800d31c4040600f3a46b30791da87baef4a9058b102380103b5a0b52ac5961c2d0cfa28ac2100b9100342a751ac42ea118c0d0d24c80e10738468da0167432105c08d2317d85348878b61ca901be518061f1522c40d5103882829254d728409207694784187dc1c20c01cbae449018390be51028219dd44659b56c25cead838d809
private def e26 : Nat := 0x5c42d4ad50ae424047ec6d043c6916e9324a8b9b410fa21910ea15a55b11920737714cd20a7dc230da13a2847636e33af20cec690612930c20529a99a92aebb5a13129125ae930750541f22a9682e661282e24625373ea4c30482dda1138c24309f2469ed44b3ee615522223c914b8689717af4f4c6b1b621406ab47ee82821d5e0f2a481c050add73a92a1d696eb8ac456b844cf3225248e388292a4991e6589e1687579e1230620634e07f51dcc14d268b50c0671496a3e61f452d63af10c2505077e1d4234911bc57d2af2e9f9338eadc9112808c2822a75141f09d5be60a51c2b8659c56908c1142250e8cc054dcd16e8ae217a7e611a68c4774b82a7520e1a7c52a9280a5128a432a9b955f8b496505f5b17e4242312ad15e2d0c3088dcd22d292b10b614e8a5fab6b2970c37b3a3a20866e69335f450d24629b159980e63936c5bd19de145a83d98a20a4218bcb158afe5015e6e5811aa
private def e27 : Nat := 0x80223170151118040eb198ac45ce803b31a04602b1ac4440c5a1d15abf8d3a18e58721ede5d940e81ef011ac46be31b0fe110ba8a0eebad15001c34f2c685d1111022207644628b1b63060b88ae1b7146f93c3f08056288047055af28c59744c71982b4444f3d6061fcbb2af3b058c358afed380e02f1808b94457846787786b2ff6030072c2d6381c3c6488d4796df31d61c27c041143a1e53e55f28e91c3946a5c02380fd7549c3828e811a8b1111381aea7e5808cd8f3047d778e126b1100c5470dc7805af405eb2d74440e1510358045ab11113d0ba8462939e87110231e23873b28a2b8440e3eba11e59ae2823003a7a22176e3849ce09f3847d781a0456396ad5861de23388601961798af444c7788c9d671186cc40f0a88837d5b2930b82069c462a162384510ed35c30c0639804020cb3e5a2ba6715e110477ca04703b8e8db85ec8c605571c34d7083f05c41e3a30
private def e28 : Nat := 0x222cc116cc14260a6d6f3d11f11c37842e78075fde29312728e483770168549c25a940ea2c28522184160dc74347688e00c67a93045c12d0ea1959940ea0007b6c5f9558182a35b051e6886ff0851032753f864510908b4d051cec0e11a70a88d65ef32d682f8019b5c64ea1086e24141e3a0496129c00e0467e504fbec3235aa073835085e0611a88ed07f18c2ae0956045888b8a4a89220d5e844655c0e9151c68430483e5a7512f7c66c757f199505da68ca08aacf16b24f83c620dc125631b0596018a8c090aad617a9701e030b34ad6074914cbb85cae5e290c4256b2e2a2a425cc4b970715c0090d8ff4008cf4a498eca6960168654a41cb82a41352b2665030a2805d24d22c002581c2665110b3c2f606862e407a711bf5975347a735018f5ed398d02fcc165532cad529338580a111d8d030d4442a2e20a84328df0a384c93164cb1050c635add480415814621e29aba121b530bab03118ee9390e8ca785e847be28210
private def e29 : Nat := 0x88d30b5a906025544aa92a213c35801d0ce3161e2510955ba6dfea438918c4d4a21a153088830c245d75c33830c88aa1032823055ed80d864a31604a7090ea13c32ea9e49006e500a184125cb8310613dc2077ca4477a3e68643aa6c9982df11096020e5035db99910c888e855495d22e03a36a8232648cc0401708024396ae30c2b119aab8df05cd108510cac1456a02383328a011015201a8a2d10563210cb8a6a0cc0a9321aa018180658865430c1c54475a36c61b91332af5818282e3d16c443a1e101498821c022e99628f8f0830a18618b423144abc2334633e8c1d21b47c4b41058f62da028ca19a02a409c48c30c8b190e7b9001982c3572965ba44b8a302a8e1e501686d5eba608ad66cac021865714186615434d809fc4a22053418b04a1592833ecbb09d19713a23bc101d275c705d1731024a596692a5b30d85605d595b00c38102d105a11824aa4f5aa8a282861011065160144072a5c19acc008199454180852be93003088bcc014a0cd8440227a05b40ac44910a5541da58c3804829d02380dfb21cb70d10f9b8b8444c0b10
private def e30 : Nat := 0xbd90f0039c491d5277737de21d45fae6318d31ab6138c7c6ca015efa97881f11d38815e37c6457a8d9c2e03c33161856bae033cba638458138e2a076989bc456860802bae184f5d414be1bcf005e0bc3949cb1181a7b3a2a2e95e22b315c51de2d1020c328158f2a88e8713d46a01bf844568d3056197092b8b86115a04981ac62ab02cf88100e151811a5e8ad6180e6be035108e104f5d3ac0579c61b0d35d135c15db8a354518ca2c05cf12eab18c76bc563f613e51495c0c40f2ae51c30c34f90c7b836e21e022ba633c2f57f972cc608a1c220a1a8c7218e11852e2310ba8bbc0229e3845088d5724795460c217033cabc31151a3b886b3c6b1138222b596390f3b303d302baecc0f0a8b6031bc701c3f54f970e43ca2d0a3c0402a3f8d2f970fdb8c40315b79231ca23f100c09e080381a0546396a4c65ac58c06f9307c441a47651bb1ac570888a0cd62acf
private def e31 : Nat := 0x252c0d4105889712ca1b1130b1e1b281c06781a05a94395476b6292b28cf612594c4a244a909c0b4d152291956044fa5a9811a4c52732957008c04108f3cc030d0063568214023065852179e9204981600234500ee6514890cbe0971b908b43b23114f36c0cae449411dd5b382f0806b41300839b50353e1a34b22b452e05d568c94892963485a9130eed1410fa94ac1ca6c6283719740162208b7991474e92c46443abc86ae104c036dc95a1926288344019742cc1c0a0d1417d830600cda8fa61c019babc52b1215812411722d02011b47406124a55cc37a0203774a65480c55818d8881a032a08c8be23a8ce20e022811c3111d4169324251d3052308069700820c2a01a67c20da758018cb049590a693e83b8274a6e5107d24502940114b8660981e5d007b11d291688e510e052f11b0711103737b34cba00a91b2c54a2d2812835d94048306d22e0343e6348a5801fede108efa0e1a28c176501100aea58886233487437231110f2d9b15801db696230656a2867d1042bf5291008a08cb151181100ef84194e87c3b
private def e32 : Nat := 0x520762a6a74e0259421f2658aa9c0e4c919c08040a69b0c7765a329e05c884c7823962cdc0c633568a63807ecc10665c381046468232090851251d02c45944a70227a4b4a1a44784668e129708035abaa806041a66411f04434861b6bb611a7664c6bf0d1040ac0a42ec1ecb0975986414fa23a15a865810461940c03a453e45ed586f3363b8762094c5554b012b0c94e4a4c9e0c0562c48b4329e8920182f440945a3aa2c40ef16c550c688e91926090a1825b780bdbe1200e4a4030cd0c8401002b344b0924ac62910948e0260a2b5fe28e44cba782a0e06a0d88569417a0c1cd61b82c39848725f4013080148ecab45af4b434a6204413708222cf32212d80293c243036527ab0112410148548b73c0a121004824b3c48015c087141f189d5b030d46184e64a151cb33064468a8e423e259258636c52214464430f84218a0ae12fd1c30596b8069452a1421420a055e12b4c61dd497521038660648b6a215c14e87b88d421f85b6413d184561612d9670c04a41e8e861f6c161d0e3ca1e5168455c9065a8aa83e5139944930037
private def e33 : Nat := 0x19887464c18c539e6682a210338a1c568ff0185c088c25c8d07717be408ee21434e452e0309633c8881aaf08943a54824bb8b769710d8e23a696a68ad5b86d6a8963cd361212847657046440ef999563866a822b1188c19fc233119919328c29110877078512d0fd7240ed6cef85705e75deb1cf17e6d7101d1710ce38e5dbc24309114b3d52591d411caa214a39726d43ab5ab524425ae0c25aa6c4ac50521443c2910b14a697e9a3bdea0bfce3972644846e754e3a2282153510c81c151098928ae2054f2a3c7199848ea5c8aa4338cb2bd28a68ad1cb51c061494a3e08c56664c53cbd90bdc1cc7ad51085c2d1da82846e641ffd81a8e6e481c835d37c42b5ebf8c62988c0f11406747105a58f58c3266396108a0901af62423fb8b487d2f95c9886619606b55175516a7118b85f4b3f657723088cd5b9072460a0968668714a6297c0d67616e19f90904b501cb08477cc
private def e34 : Nat := 0x811a8e5c33c87b63a2323c06a8d91e60a5c022d311885efc56127a630351272c5c040c0343fd570ce0795f30b9c57a8d51c9631039e329e05858c5746ebe705c5a18b7c72d0cdc5173ac69d96c06f85ae17a06b3c230227c0e4307afb7c0402345446057f8ae43244472f4e63ac30a30762bfe19e2ba57a062b9e5166b1d3c2e1a33ab0c16b1d581bb1e5ce06323a5d7be297803de4d6bd31b0023a9386ca346719c22185e1035d9c24c0b81d3158832b8a0f81710328e10bd7e2f7181a11ae22857ca20ad3d414bac5118df15a0728c2011518c08b6dac7a784788c68c2b8401d472833262baac607c784288c0baae06b034093ac3860205ae8ca4e27181cc5b4e1375d95456302c61a144764be55d2e2c40c3988aed384685c3440c384408237dd8cf10b8044ebd3c0ac65802c70ddc603d23add8f23ef6510bd1502c993c2b2e1970398b51c061fc6110346f
private def e35 : Nat := 0x20a40461a032b059a0f036c74680bab1b385046620e608d14194ba95ba2b9006bae45f54d4a67090c1b1d518b5346291986c2e28609c22c5b063a04042975658b315ea99188a4e04f180dc325d80baa0818ca1013422301030884a0c1e10f4230b1c3a6a14b692223ab4a92ac1d1e52a882309bd424cea60a8846c88c50359a25257111fc018260e499964762325d008f6760d9a8b10304c41318a01836a2904f26186ab00dac25b19650ee825373142a412ae5168c2156b796222a60e62844cfc90137019109051c2051adb49965a0139835524f82c41550330a930484609c31040528b62992eb53248a0b3712c744c9ac9ac18411223a352e0876b8882864eab65a35b6e1840e2a8c498312e0a109c2bb52a8861422cb32646b0414aada12d4c344e28e0b11144461669a0618d5eee585649900804db86c08296401ad6080e0c40250482e2c408d24492a1090cc222eab105cda0a0d90d4a12a26c9e6ab1da505c064c958a0761102432e8905e8a4a172cc18d6881800c594803402a2d48c3e08460b2c6154372141be2c283d53d3401c130b5
private def e36 : Nat := 0x2b57c06011942e0d778345b202c4cbb1ec9946a30a49605085a002a3e0f910e8528b9d5101d949e022f0110d68a92ad0e4486e91a0da2b607445414854f85b90467ab50242c43840aaf06ffae2008313157275408c19491453e281618234d5a1d10285a919525c515d03a645d57e450082b020745868fee24b964504a7565120672a13a0caa2070bb23efb09902070106a228da605a68c0b189cfb96861e19e51019159d34b03218a50ea7a73790744216a8b660b103611bc43305a21e72e82914c3052471418a45bb62209168c4590622100b910815b5026fad02a356061a1c12bfa43cb9200e11f044fc8ddb094c5680a9913247505c04126631752e18ac749014504a6809725d0a8778688c1c6c4b0c00b8236242a909510d457850d7241ec6921059a950ec1704603894616c39600895020ac4682159902ba880f6742fc100781841131a0523e82b500743c3981920d2a45c025111b25011822c6629228d82c89d378559585276e825c1532b1882118960b348daa5067e82f2c7940dc2b6594326d118cd098b2
private def e37 : Nat := 0x260874238ec4664850660f7185a95c42bd73019f7b886e4421dc305317a39709d7fc16af45ba90c37c2933eca19056b9430c0463f926691738d7bee2dda110968f08501d363499b282427a8c0cc521088e96a511aa4264629a538cc5499a0c99910f946b84692b2330c1d983e4a028772c24b84f084466103d8b8c257070e33c5b5191dc301c19d2c5545a8852f67f0998a2dfabd2f7ee6a461954ca850514efd42756b8e3b3326488e3b5e86e68b9022860ca023dd5e5df5c95e8ae2dc36c530d060e4ae4151639630fb5c42608ae16e08662f47a334d1d342b1d5ec788d8f0b512e659fccaa28239bc66dd18eeb70f0472e2d6ff1aa19119c0a986d6829a6e13e54b45451458ca8c440e15ce252fd48914b032b9d0cb51c0788c98b57d2e8828222a0c0d568d7221dda848cdf80e418c304857a9b9a53c3141980f42067d261c7744be25a1d2c64918231977ca033e1de2266f9
private def e38 : Nat := 0x655d62832bd55797957a75a2702c498b65a7146c3f0e50bc66201fcb582a781d0e22308ec64e98ea4e18df0163a83e32af6713cb1a061ab180c6dead584555c449ddaebc0600e0411f9f4e583c571606b8658102310b931275b0851e46bca06398ce7c0d4ebd38857110e06cc67b23ef52fa601ce1bb881cc57841586c02c46278b1fc060444bc28e00ea88301076381035d97e01854630e0350ea08cd63de5d0a3a170f71491d547565800c40b0546a88d186138fc4588c1679bd08f29bff019e97186c2a2d415039620dbd5cb7f78c461d8e110d70d7384030c26c620a8b40182b42f0c237c047763ca4c151cb944587222307c46aac68ae7bc62a31911c217c1620c88ea9bfc498873e0396acb1a11888ac0c4504f1941f1730388023a8563158ac41198d40ac57dbac006070171df2c9d96f1c3bc1865ab4f024888ea2bc202f653c4441850e2b6f11047e58a25c0c44603a2328a2b
private def e39 : Nat := 0x9af1d487def3c8ae9cf003a92adc1e03146f1ba6229f5a82d822e682049069fb8170da49cd44aa50e9e1588ac8bd8d30088154a0c951bee95c05abc2a19ae51a1512112f00ddec8931812b683131011c046e86e0fc3a5786328205a4b99c4992314188c4124349806dc0a59c50644c979750d0613d3d0069a11387e200a44cda140b187d1d24ec89ac802343b6e3bccb50128ce02421730e8a43a1a3b665610e961a13a80d570933c24771503d2af01c03f104947870cb081a5370530669c87e861b902398936593cb864610901d43a89d0cb18013e2175b11956b27808210c032c21d0ee5834bb289d0c1427acb028c6a8705e074b55254570029730a8566a90d4c897d4e05d70d0cb21765b68002848c0bd940c3aaacc1635953f19e5482d14210a51452516621823190850ae7829d474e94334701a67516c58798a8fe90510c1a93a216860f5442068ee4f0031ff5e1c2ac1814280d9c850ae9acd4aabb98070da918c42c24e1d4163d0a269876442581b8a180a8a
private def e40 : Nat := 0x135560700f7110516307b892552182d658d14414d4104a1506c6bca105ab447ba20877a3e8074c0628a14d1cbbcf630039211143c9792d18c2363b9233f0e8add475a520b82928ce939dea6065c0b10f0111578465055424054c301218460316ad40bd448239a3270486880c219100c41bdc12e169448388082510a112e2208a2ab2a38a72918a7465968a114a2c7ae34cac905ba440a942c44444953498cd5283392e6922a0595481702404099ab0d536c81e9508a933566a43861853a5c8850f86c2ace2954ad8219900d40e0c2264a92b9ca35841b1085038a4517c07a2f85aa12d5511b86184466ca388503d053811642b501ef28088d408362434615819aa74a0056bb1b188505ae586589940900361046e2683d094fb00c315920a1c69c9ca25454c00ac689af2cc216c0d688ea95892ad47996788c2ac6a875246006a092214b019508e80e8bc3ab5c181da280d7520404b083782a221b628306b689442442af1b7b0030983848de11b3c92c077c43504d288ac420d40b4f08b8450a98321d511aa044a21828b1cd26bbbdfd260b415966
private def e41 : Nat := 0x5b3dc25852c60802e0649030e4185489af6e14c4d807860201a028f3d9a325078014ae1065cb11c234480a58c422aa08a5a80c0cef430c3c189c105128864ba0a8165d5145a817cdf86c47c032a0e09660181b8a0c0376d71869421449450c2439740023e5e97003a1a2d0040a880a4b40cc4c52b176543106d8f0f6380d341658287490fb5990862030584be0ca18452a5056fc3e01da4201646828546b711d80d2611196b86cf89408331e50207081f0cc9829700d3a92a202044871d38b58250cd81aacbc8464ea91905a9d59880782850f222830c2c304a0810b1144332288cba0acc588146082c2c59704683846716e086301436e702842d721d211901d0614aa7287d147050a40a9681005e6171e10b09880c88c0ab4040070d4b93b21ba4c53263412c776c82981b5498701232cb1c15b061381e813d5ab06002e440f412e69170d2821d1080742b08444cc060a303c0c38a45061060909da3ba35aaa30834b00d1020a5c517476a95750b220408ed328e1c04f33525b2284b465a1a905a90a15c17ac01c74422b4243e21ac30ba4aa06651041630a11e431b0e4a8090d0
private def e42 : Nat := 0x1a3e00c017884cc9e5505f88c27f00b5c68020a496015f128b08f8382c4120944278823554c807dcbd90a638869b0128750c910b1d8191148498b1941474a801032054cb42ea0a9148ea00abd415a2301e9847019ba8678d3728d71186c9908294a38a0cd19143734c42b1061c1613e05a6ec4afb7540465e70b12c62a522935c14ba4c50ea2c0c210a181455c40294d5b6543ab023098846e7af1dcaa62a42cd512cb7e0ad2a4304a751e16c2d84b8842b615804975165c3ce99b805770c297021432881046429444e2188d1b490a6e56036a75d10158c459b86931f5f0620104dcbddc394348204005281e4cd453a030c0283862a8287caf442516ae288e819d8502c03b499b6d2a1d3c909613474617d28820a7c00544628876460fc83264adf481141622d0d50720a64c13067100dd94ab75605e9100830232332e43c844c16a9f3704808e30e74ad88208a1e03774fc10c0be0d6261f2adefb115030c91c010768af9c350491415868b57a3d0b01da04153d86260a9d486a410a1317b81d0074d11d14408e9831e4
private def e43 : Nat := 0x4c4601cb94748235cb5452701be0c0804900142b5d234544c8e8196b01aad2e9971155531186b51c81e2156104be952229d8ec400f2c00a0b0c7c11845d2080972515ae0804618f82f076a8668a1f415100305bb9046036da5851ae9c14832a698c1582124b1c0c088d548440588153828cc128840811821856a5fa0a3441502f2114115a21743b42842a874d181c50e88106843c0609c2c4cb8643929b0e981a63d5c20403a2435ac085141d8ca042887928081ca23246a2c081c08c47a59766046909430710417569d51455d388d1119605163510c91001c9001da926d9de5b2aee03182a68371b0912c318013b89348b642c045011ac84608282032997058a90811aee14e430545b2de8a14bd8800821892ca50cab7186afaa0290a8c87f88419189213384430b04f5c4011b4293f520e550888c206cc613608045460290c2a90ac6ce8d5960962b0b28a5d224282190496b060380b06a70238c2e3b284110264b33149a405708d871c189560f812310c2a041a00e8c0053444546846228d20c50095269c45c6581a16d52d1d86d20922104a4182cc155485232d475db1c12ca2c902e0ac0c52
private def e44 : Nat := 0x2018ed182391c16aa42f952365334595a0944ab4491d9301bae78acda986213c6d0ea8067440cf07ae88ac0e12e018d84f218e9f2ca19058c20b42c41b20b710b1ba6a8d21846e08a998b0273c58768a4cb9d05ce8ed19557da1358b59648fbc07b3580520b34a2d658c3d898753a84aad0072c8e966230c2448a53cf408a0e25860b270e5e8a66a46b802055342a20366a244c4024282a66c323a6a503ce29767100a119808ad10c14588e8d8660035752f564785d86500608e422b234dc06b520a50b26619ac43486615c30ef845c2c3b2c2b3781030c02080a96612c3553050a46a22f680dd41c4be4a8072b1d900d522aa30c51b6ea0ca8848cc2317ca2c302bd6ad864cecc4932e7d89b7408b4916922db631b09c803484c719615c3bc4902ede71f48883a0c1aed88205280e00c2d5c2502ea8637223aa5062e286d63c13992b1801c8ad01962c05f1055c1380c811372c6a9310a18a6280840e9a4166eb26398e92708b4d1d9c4b8298046c10c1124211d018c9634119a49a760e28a7106523208972408
private def e45 : Nat := 0x1604a8d49008060530ad590af0523decb0619bc63a957d0cb28570e0508c100f88400e0440b0ae0623085cdc63488412096ea883464582970520ceb126928a5e15ea1264e8834e02541a45c28f25642b742c0a90c05b0600c401ce6412107bad8ae511eac7060f01ee651b09400c1023ddc994823c96e8869018a085649610bcb3c9048a0e01c15634801f524f40030a29a97103518b02826b759e0286415a2a2e512962190bc32019348428806b6ad529378c17808815101378da8944210f2a07560328ec088001c024d16423322c60b1c0d30a4443082f680c42980d0a3225a8a41449f2816218157040744970d8612520e03aac8951013fc64c4e2c30832407c6d1a4031268a20282ec3f422b1001d2519458a72a322327c800cdf0e1b5b1462b02951b786203a3b8208c1ec84518ca0d9e90be9480c412299f957506703667146b88537052138180a2d2f1d04446420a94225c40c291328a06a8b872ced614100589e50ddc02260870699adcb341c1595c1503d8794b206b08588318640b090eb03196f035c23a80499056f28811fc110d805a090a11e40e1d90de
private def e46 : Nat := 0x43a9075751a78ad0e5a08c3100b82425572e98cabc2c462a608e02a0e20b19e601628163842f8488a034ec8452de4ad4aa034660024550e0031650ec03c2aa21cb93da3962f2a52401b66230a649d6360a927000bc210ad40704b0a2dde900be417a68a5256b3686597624aa60213a0e3cff111a180604f2e2a380230d4634cd8cea6e2022b3c2450f179d607105c6059ccd11678cc422b2256c6792058201cd180d8cd95f6e2ba01a100fb22844088a8bc3ca2dd4c2afc296645204f58659a47b9549043aa48c17517264137cb465ef7475414808180d75a07a41ad01c59d0f29142b0842d5149516c0b2232e9542a2e504a5914b31112045106f02662e299a31cb5168d92cc87093f5538f00ca865a36cc8163441103020530ad3b452a1a6a201e9c06c90d12d516516e1c639400727488af9dc9751b13a4b98100e1f34ae2c231828198313290638722d9852212ef8aa5148994550805c105182200c6a104c632446ca28c30394282d8a0d705192542e132a5f0ac09a6d00282824b9b192052030d6829808409f505230e7409c644
private def e47 : Nat := 0x112ef40ecdb492b5f414e2141a6bc474125c88b38dc88a4088e00251405052d805e0254288fa24062835093a2d1d704fcf4fe03d986716b61b203da4516d6b034c65d26cb2ed5c4845a081185266253da0946f11e40a43d359a502105aa698d82a41000a45e5b14853098a4dd610deac748400e51cb66649e59c5c901537a324330c10239812fa1215181146180e98aa03e2dd062300ca032d006b8c0ca641438175a583903ef08c05cf181710b6510c4384213180b40467b4848658b8f212c54d42908b10d555b1b61d21333772084f9705304749a8b161ad140772fd970a42836000c2022059223384b2311cb696742630464148b120af07195dc03cc99201b8b7cd14520ed82522c3888012d945858e83a487d5ed08ab8a048d2145cf3b8a9432c5896293168881f46aa2926365a6a981f89a65410d7581abc2348899aa20f50612097311d8ee0d644f426f1404aa2e5d1dc0a60b2572ae20133cc42752ad84bf44270c08a240694a2089d17011107caa4251014aba622bc20af78181581ad0a0a2c302c918403a00ea2206498866593206521c
private def e48 : Nat := 0x95438082e3074465ab20f3204d4c030aaa6a5b9a903b6d88025057a1bcb930051ca35d12e2543f0122266103051f01f84c5aa44494970ec057e2c1018a10bfb14020da6c2bda5180d6118b5d30800fb8c60720d40323b0d890db01a8588744148af7cb2b831865c44b12b9160cb0d47210387f9ae922c4f64b14040d0e1880f55868e4039203430c518546e11dea6a56384d5245409091ddb1b401b1231f18ae878480814ef08e8942a0297d182e068102d0ee5cc101a700e5110d4a6ca004185b42cd4b7980ad84094cfa00e103c206610518e9cad0c487506fcb64619101a931c5128cbb73a0348c61b0d91a271252495b55e41d4c4a34a90cbd5458363867154ba40bc308ce20e296c4028c2dcb811a0a1ad603ce1c4f004a939c550229084a728670b18c02200c258cc3445a227008325e7975921548294230d10b1859892a154b1d84823bdd5544872c4f6c24705a0a2bee04505ae1ca8a597595c4861406230b81a23198744c243c2321a4b7664a1905488d856018ac508ea71040405214b885ac8c2aa0474714c216ccc007291d8901c3418b190
private def e49 : Nat := 0x4230c10a88a88d55806d0a0774d03105c4811240225e1ac83a913045b05d0860c24ab0003914e808a4201c22e50460160129749c4a02a2c38500c36a0a0c122412e9a92ca41210084967816101a8829825988170145c4c8414458a20c8c6a3940338270194a3e024852b30ca21d6c1c0660a50242d840a456506757288c3088ec11da26408321932eb08d3642c5100d85541370881fe7a0ca20c4b28882041245a6a0e11922003b03088084c2504a42be25846e9084141a266608450951600707980d8625c06a905b219828ec91884e12320a2504450902350f2128b9ee2e0269d1800844282085adf0663c2871a60292704a0191142063019681c3d4144b1d6040cf865802033866c00700a8925af2c880806a88d3a23580c12e8875a896a1159b76c3049440c094c2e2103a4d80a2a444809e904222a42f44a305654a06180a5145bc5a536b52e116002b1208661412822b6880a18a2432c92d04879046106432a0a4f6dda5432800d165a40449b08348c6c1425803957540a9a0036044b10571956283100234d28ac26219b42416c204808c40a11980c9418a8fb421682aa390e170c14404515b2d02dc4a04908a2c615a43e0800a2433d50015125cd21008d25f82d28165c23260580720d5b128b3120b42c9822c94a8
private def e50 : Nat := 0x1144257dfb2105a0c1ac10382ad4964af45c38d52e00743ad500f8864f288a8ee0857c620204c14df5946ca266147768c6dd4b33212d910c98c36b4e0580b5380320a890e131c22902b1704844eb4597119710102ba200b1ca008293aa5443270836a5031d2440094195632980e9a08fbd2e510e1c5aa443378b081132ce05c20f1a2d2e2ce4530402afa0440111d18c8e349dc05e396f084ed7c9c9a38231b444e9a118964726292b5c61490e014c92305ad480fc0292f7b28151c101114b994d29a421053223c2960c05d5a406246642b80b8b014cbb61bd81174d157b1d962588d505411c0632180e21b4a3e7004034311d016128aacd35200ec4840af1c368d521debc646c04aac30304ad1c521430c1a5756c369aa2f00260cc535aa2f36192f5461e6d085018a9e89bc16055e025b4991449d50019b714600f219703225b2a92a57009a3a02030b08f28d449a4a860dd5a90407a0220460492ed5bb82eb15942608e087eb4fa40c648c260f0a4c1b0c1802e44c1a7deadd10038ae40630060aebf04b08d7706071210b517a4ac25c284180b160503d39af2
private def e51 : Nat := 0x265a54e5da7102921fd95568469adbb917c0039262dc2261e79280ed04b1da1188d2865a34497419186193b88c195e1a5c13c1944f4422d6707a5b7337298e301c668c401e489539604ca2159fde9ab980da254a5640cc0250dc4001e785e6a8806b50a463955e05cf932c8e099b885280308577d6a68568765a777b410918b0b5c007bd0b832b0602f9db501102620a50c417870a4741611073658301965d5a7117103f58acb3e350aa02200adce217a89131e0229171a3bc17c27144876222daa49312a00e8a01a06ecd300646910302e0da3d865373db29fc50ae4c004846d2a1f2c18181ea9813384308651850382b3d015eccc200e81a5acc9180c09b2320ae815ee78b167c1d48cdbe15d1034317408d40eb006175095783d18508e1863101118ec4aa8b705f5266d0c54580c6d432644856408ed28210a98560fc3020128298d0b019a757b1410a296d1453844f35058368c471bc6dc5e2c63c58e180b77317c9d72ca3e6584207013e06c888955e151249d161482d16c17f057202a2035a0b7c02
private def e52 : Nat := 0xc00daa2d4413836e09600ae11829c058978b0c96ea36e3a2810f0b80c2e8b742310006408cad53113432f9854e14c9054ad865176c810380438c291a32c004ad52eb0663a973d4b1e581f714658743863242903327642b9306a01036a8f1cb8a954a60a806ae9d031d28cb85b5140141403d10c00d26d31d45210a0920f4a30c06b942279839b31040c2444c0a017140c031808d3a91184c0e0593580adc9cc29041f088b64b887405f60a78a8ea456c195a8c061334a6e914aa95840a0fc2b8b2d7b7151291321dd42aa059928e8049b5941bf0368b800c9ae5d282a255a44a4993212e9b5ca30b50282c4670537b36e449664208e9b1f98c6c30456976808207cdae252683c232b8e862e282b4aab17058a16a4aa95109558d38182a293a9b10d7c9d6f02210304d48844578d11e2e5b65152110a7c09119d594829044708180c9ac5499502dab05ae8c3a6356ca6ec04192032957945c142de5185c096eca08b98d962608120b34042e6a60de182ddb10d254491a30024250e9c2e32c91600a850a8ea1cb054c3e906be0a2291d41d2914467cb8663521f260ced
private def e53 : Nat := 0x1961a8d284a9b11b90224480ea8a65808d088a98ad3516c4901f2d46710548a250378ee0f08d3a21e46028466b10eca32c2abc2f2d92d4887652b8a73962e8242206236cb122b8e03142cc14943a50670106bbec88e654c70003806b91067044011846b653638247459d1860aa40c80b829223d5003012af6c20314356858a21c02700d984b42d5005212c25228d48018096161e9141aae124230835a50186a2da571a00c69c4b9545c291824b966d5e8d32846d0a429a6cf4f2522cd7a2ae976143d1856513f3c04012851c45450a75510961719116b16482c8316204954ac2921b2d103a8d49f181c01f2e83aecb12808a0603205629a5e801b92c744e9a130961162740d40b8403ac354824844cd456669394045480e4438202e2361b84bd2a8201d34099962ef11936044081e7173a2280e68e6b4054980258ceda38c945b16cb4e2c4070f2d5253c24a5174c0979227d5c0c04481c10e1254943268474809f544b8f885e4c3771289571b46615a7600740b6b28ea8aa2cd43250f04381694115a0351a88760e949280e8b1c018a16358aca126a9446ec007fae532c0258429088545
private def e54 : Nat := 0x367ce62bd46c81df96466e9d7a29088dc2b3a8b0e02a5103515190a0103979d45664376cd2380206718041e38aecaa1058ad6b0625c141dece922ac8c835678c10fa40e5f22b20440d44aac7051cb47a086349a202f11705e18081c5508c1908cf8b619d478e22c35c5e2d9d019b823582cf03880a03902c120a58196e514f00c00ed681fcab0854e52f50098cc804589630d68ac3651adc171410da9193b458a8b5b329c70b74814460e42a3134d03268a1d5d9ab881a868151436d7928940d90c470b1314008c5462b4511bc5fec84500e5328b693c852a020b0d25c82e60b8850313210bd7293d78e920aae1cc8cc087c1c23bc604191ea048546dac54c05a15f0491096a12ab28e05a0a5dc5d54f209769446c53023167506a8ae3211f7029014509c5d342f003216b4d25c0fc0ca8800c0462672b804721c0d14322a2c0a8853544459f8bcd4bbdceb6219c01148aa84321161162103a6a1030aba6f00443e0b4916ceb4518561e9a44b2a68ac54223a7e682a92e1908af928888ee407110c5944bc452882e62d5107e1720
private def e55 : Nat := 0x45da9a0506260efa800da0bd45710c098282a7da51d94ef05cb1d9561e67d9145b977ca12d9a30387431043e5480c0117544b5897124b5841654b23897cab6fad872bd0e04d8d0b552121b99660201a0b11400c4906a55b1050a9041bc21623f70c516f1028f5a5714420901185698e17478a5318195580b8902314228a4c50a60c3ebb441444620803491b9c30a28c832a979caac0456a68141000383c202b5c0d415da84e211c3424b05c77c62422550f9546451088ae60103b4dae92608c2b2c02ba2f77085130a0b913a150ae8946c3e1ca6594881a88cbcfeb0522f20d68ae58508c0f440c297861932c0ca88c33d020a920103cb021f17122505144caa193cca201503c1664067d846ee55a8b7088d3571a931a30920f62506220c26f412515c5045ca2d4409251d8007a1807716d6a132108c86041b34911a2c5600d0e178c348bc18406247402b1c3e0a68ab152069cdf361750e317ab80aca8028f5272e1116c198238251b05197413ac5c14deed01f046c86102a213ab5752ee032b82abad92551808058d270384a990716ea9c9015142fc881d0cc1619bd2
private def e56 : Nat := 0x8af706301c8a570aa9921215e3236a4191f22e452f446421f26930ea8a633e4e862d73076a90848793af08494768a10bcf49e08edf0cf084323a286c64ea190a6dd6396754433ab51015bb7c216c69c6d52444ee0affa5057e02a2e54c772bf7b236a1d7a4326084629dd6bc125c4a8756b1d2291bdee23b9b4230c1785650c057947ea4b23b317e4e96b647118b64573b2ab7f2868286fc191f8fed14ba21090d062f68621838c4f874bdf2c29a485335149822b14b5b0623225264e87464ad73b2b1840cfb416a5e8ff089e52ccae21585125c12f94a3944701ae458e4c9a2e6f70119c6ab8ae12286418d26712a623d43c4a7a7de50111ae2d633352b3c621a08a8b43052e1b7726932efc3148bcd0ae48a5ea6a44cd3814a29c56306243f2324454d45f4230899223c7986d0e8a0b7cc1208629ffa2856a08eee40c67d42262438a884f32b286885652e198c74b187d48aa53885e5433ec762524c991821514f442b963a030978a
private def e57 : Nat := 0x104e65c827820874d1eca4883e08221250310bc2b0573012ed050440248d398b6bc28accae885982c43651e143548c4840a10847808d518d3c9081b4f0e3878961403da38a4e194119c2e255eb52aa0c215e8a0606b46532224a34b825192830091d119524451d9220498a00b32223a2b0d54828c3bb15e96a28018a057198c68ef98ef119470a94aa20a2300e42105a95170ead183083278b28e1d0224ad50850973b2b182558687440948b041419e1b08af8278b50f34670d258a183089195d8f2905bb35c32e971af71202e25531138ef8451810ea2588c9d1ef01202e4e21298469316b3a2f8a09f2940164f0f42b1586a24dc07304b5d2310609085084081218b838940ecab4d0191d10bf8222a24a8700d86586a2ca374405615c2214c38446849731b0cc72062c23373820503861c8c50560a03a248eabb10422a4cb4c445e250067cb045354d81ac878116490cf440b34704ad832d60b9d4c4476c0f64cb09d7158255598351d51048a6046094840269216482a3c86803b318c290c202e5f22603199a182a4701c3023d6e228d954a328d1115d2a992742223c9ae5980198
private def e58 : Nat := 0xbcee0a3586f622422247ab4718931df885c0d8092056a6b0c5bfdeb69aac29bb4963144d18ae2a44a0055211ce0215db301100d158adea94d90040a0bad6c3098996334a488eb9543964fe0c3d188b5202fd8f00224a5a0952831a28273674bf45b6e03fd009a0a3511aec2262accab0385f82358f1ed88c48bd458312193a6240d0a655caaa72c66be589e802b13e22203b15851d0a22b9bca128254f05c48e1178a453226e2261435200215cc604674610a4221c23c86d1f04065f57d41312754a51e18f00d2f472aa8f4464693cb2890c3ae345dc9c143a84c26234b8921a09e82000e81efacb46cea2e0b8653c5175ac356b51b21e6c8749805790daab80070c5eee20852df9e518f9b8249eb1ca6039aa2fa9720dd7c355287671586dec69169298af08c182c45d0548d1eb82296ec2c1e7d28b416292e4f1c379831489882b6c5cc8484231690852a06106161e5af624873c20126b08b04a78008853cb29a47d14a7ae06621f7972444a445e18b194050ee8aa231c14a055098cf53081ac32a49885

private def g0 : List (Nat × Nat × Nat) := [(4895,741,e0),(4915,836,e1),(4925,815,e2),(4945,790,e3)]
private theorem v0 : ∀ t ∈ g0, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g0 (by decide +kernel)
private def g1 : List (Nat × Nat × Nat) := [(4955,852,e4),(4975,834,e5),(4979,670,e6),(4981,653,e7)]
private theorem v1 : ∀ t ∈ g1, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g1 (by decide +kernel)
private def g2 : List (Nat × Nat × Nat) := [(4985,828,e8),(5015,890,e9),(5017,666,e10),(5035,804,e11)]
private theorem v2 : ∀ t ∈ g2, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g2 (by decide +kernel)
private def g3 : List (Nat × Nat × Nat) := [(5045,840,e12),(5057,722,e13),(5065,848,e14),(5083,735,e15)]
private theorem v3 : ∀ t ∈ g3, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g3 (by decide +kernel)
private def g4 : List (Nat × Nat × Nat) := [(5095,846,e16),(5105,852,e17),(5125,872,e18),(5135,943,e19)]
private theorem v4 : ∀ t ∈ g4, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g4 (by decide +kernel)
private def g5 : List (Nat × Nat × Nat) := [(5155,875,e20),(5161,730,e21),(5165,859,e22),(5185,934,e23)]
private theorem v5 : ∀ t ∈ g5, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g5 (by decide +kernel)
private def g6 : List (Nat × Nat × Nat) := [(5191,671,e24),(5195,860,e25),(5213,730,e26),(5219,694,e27)]
private theorem v6 : ∀ t ∈ g6, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g6 (by decide +kernel)
private def g7 : List (Nat × Nat × Nat) := [(5225,764,e28),(5245,911,e29),(5249,680,e30),(5255,880,e31)]
private theorem v7 : ∀ t ∈ g7, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g7 (by decide +kernel)
private def g8 : List (Nat × Nat × Nat) := [(5275,892,e32),(5287,689,e33),(5291,673,e34),(5305,906,e35)]
private theorem v8 : ∀ t ∈ g8, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g8 (by decide +kernel)
private def g9 : List (Nat × Nat × Nat) := [(5315,866,e36),(5317,704,e37),(5321,701,e38),(5335,808,e39)]
private theorem v9 : ∀ t ∈ g9, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g9 (by decide +kernel)
private def g10 : List (Nat × Nat × Nat) := [(5345,903,e40),(5365,939,e41),(5375,868,e42),(5395,953,e43)]
private theorem v10 : ∀ t ∈ g10, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g10 (by decide +kernel)
private def g11 : List (Nat × Nat × Nat) := [(5405,861,e44),(5435,916,e45),(5455,879,e46),(5485,895,e47)]
private theorem v11 : ∀ t ∈ g11, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g11 (by decide +kernel)
private def g12 : List (Nat × Nat × Nat) := [(5515,896,e48),(5525,1102,e49),(5545,907,e50),(5555,836,e51)]
private theorem v12 : ∀ t ∈ g12, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g12 (by decide +kernel)
private def g13 : List (Nat × Nat × Nat) := [(5575,914,e52),(5585,933,e53),(5605,857,e54),(5615,910,e55)]
private theorem v13 : ∀ t ∈ g13, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g13 (by decide +kernel)
private def g14 : List (Nat × Nat × Nat) := [(5627,749,e56),(5645,921,e57),(5665,829,e58)]
private theorem v14 : ∀ t ∈ g14, GValid t.1 (bsOf t.2.1 t.2.2) := gValidList_of_checkGList g14 (by decide +kernel)

private def a0 : List (Nat × Nat × Nat) := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9
private def s0 : List (Nat × Nat × List Nat) := [(5207,5234,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]),(5235,5262,[1,2,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]),(5263,5290,[4,5,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]),(5291,5318,[5,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]),(5319,5346,[9,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,35,36,37])]
private theorem b0 : ∀ n : ℕ, 5207 ≤ n → n ≤ 5346 → ∀ p : Equiv.Perm (Fin n),
    Fin.revPerm * p * Fin.revPerm = p →
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card :=
  block_solve 5207 5346 a0 s0 (fun t ht => by simp only [a0, List.mem_append, or_assoc] at ht; rcases ht with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 <;> first | exact v0 t h0 | exact v1 t h1 | exact v2 t h2 | exact v3 t h3 | exact v4 t h4 | exact v5 t h5 | exact v6 t h6 | exact v7 t h7 | exact v8 t h8 | exact v9 t h9) (by decide +kernel) (by decide +kernel)
private def a1 : List (Nat × Nat × Nat) := g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11
private def s1 : List (Nat × Nat × List Nat) := [(5347,5374,[2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28]),(5375,5402,[2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29]),(5403,5431,[4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31]),(5432,5460,[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32]),(5461,5489,[4,5,6,7,8,10,11,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34])]
private theorem b1 : ∀ n : ℕ, 5347 ≤ n → n ≤ 5489 → ∀ p : Equiv.Perm (Fin n),
    Fin.revPerm * p * Fin.revPerm = p →
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card :=
  block_solve 5347 5489 a1 s1 (fun t ht => by simp only [a1, List.mem_append, or_assoc] at ht; rcases ht with h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 <;> first | exact v3 t h3 | exact v4 t h4 | exact v5 t h5 | exact v6 t h6 | exact v7 t h7 | exact v8 t h8 | exact v9 t h9 | exact v10 t h10 | exact v11 t h11) (by decide +kernel) (by decide +kernel)
private def a2 : List (Nat × Nat × Nat) := g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13
private def s2 : List (Nat × Nat × List Nat) := [(5490,5518,[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35]),(5519,5547,[2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36]),(5548,5576,[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38]),(5577,5605,[2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40]),(5606,5635,[2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42])]
private theorem b2 : ∀ n : ℕ, 5490 ≤ n → n ≤ 5635 → ∀ p : Equiv.Perm (Fin n),
    Fin.revPerm * p * Fin.revPerm = p →
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card :=
  block_solve 5490 5635 a2 s2 (fun t ht => by simp only [a2, List.mem_append, or_assoc] at ht; rcases ht with h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 <;> first | exact v3 t h3 | exact v4 t h4 | exact v5 t h5 | exact v6 t h6 | exact v7 t h7 | exact v8 t h8 | exact v9 t h9 | exact v10 t h10 | exact v11 t h11 | exact v12 t h12 | exact v13 t h13) (by decide +kernel) (by decide +kernel)
private def a3 : List (Nat × Nat × Nat) := g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14
private def s3 : List (Nat × Nat × List Nat) := [(5636,5665,[2,4,5,6,7,8,10,11,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]),(5666,5695,[4,5,6,7,8,10,11,13,14,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46]),(5696,5699,[4,5,6,7,8,10,11,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46])]
private theorem b3 : ∀ n : ℕ, 5636 ≤ n → n ≤ 5699 → ∀ p : Equiv.Perm (Fin n),
    Fin.revPerm * p * Fin.revPerm = p →
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card :=
  block_solve 5636 5699 a3 s3 (fun t ht => by simp only [a3, List.mem_append, or_assoc] at ht; rcases ht with h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 <;> first | exact v3 t h3 | exact v4 t h4 | exact v5 t h5 | exact v6 t h6 | exact v7 t h7 | exact v8 t h8 | exact v9 t h9 | exact v10 t h10 | exact v11 t h11 | exact v12 t h12 | exact v13 t h13 | exact v14 t h14) (by decide +kernel) (by decide +kernel)
end H2CertData

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n _ lo hi σ turn
  by_cases h_5489 : n ≤ 5489
  {
    by_cases h_5346 : n ≤ 5346
    {
      exact H2CertData.b0 n (by omega) (by omega) σ turn
    }
    exact H2CertData.b1 n (by omega) (by omega) σ turn
  }
  by_cases h_5635 : n ≤ 5635
  {
    exact H2CertData.b2 n (by omega) (by omega) σ turn
  }
  exact H2CertData.b3 n (by omega) (by omega) σ turn
