import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/- The long-row trial, uniqueness and interval lemmas are adapted from
@mathceo (A320574, the 401 to 650 branch) and @tanaeem-moosa (PR 296973).
The geometric series count is from the former, the odd product tree and
lookup lemma from the latter. We use the protected lengths in both parities.

The new sieve constructs all short-leg sets directly. For every odd prime
up to 18131 its prime leaf certifies either a square root r of minus one,
or that the prime is three modulo four. The latter divides a sum of two
squares only if it divides both legs. A product divisibility check proves
that no prime was omitted. Translates of geometric progressions mark all
forbidden short legs for each long leg g. The complementary bits thus give
lengths with unique representations up to interchanging the coordinates.

At 128-site spacings, certify a lower bound t on the sum of counts available
on the two sides of every column, even after rounding both prefixes down.
Then t+2g-2Y-5 is a usable gain for this leg at all sizes g < n ≤ Y.
The 310 reusable bounds suffice on the 198 successive board intervals. -/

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
    (hle : q ≤ 18131) : q ∣ prodOddTree 14 1 9065 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact False.elim (hne2 rfl)
    · exact h
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  let k := (q - 1) / 2
  have hqeq : q = 2 * k + 1 := by omega
  rw [hqeq]
  exact dvd_prodOddTree 14 1 9065 k (by omega) (by omega) (by norm_num)



private def testPrime (q : ℕ) : Bool :=
  (2 ≤ q) && (q ≤ 18131) && (Nat.gcd q (Nat.factorial (min (q-1) 135)) == 1)

private theorem testPrime_sound {q : ℕ} (h : testPrime q = true) : q.Prime := by
  simp only [testPrime,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨lo,hi⟩,cop⟩ := h
  by_contra bad
  have lb := (Nat.minFac_prime (show q≠1 by omega)).two_le
  have sq := Nat.minFac_sq_le_self (show 0<q by omega) bad
  have small : q.minFac ≤ min (q-1) 135 := by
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
  | .leaf q _ => q ^ (18131 / (q-1))
  | .fork a b => a.mass * b.mass

def Book.audit : Book → Bool
  | .leaf q r => testPrime q && (if r == 0 then q % 4 == 3 else (r*r + 1) % q == 0)
  | .fork a b => a.audit && b.audit

def stripe (q : ℕ) : ℕ :=
  ((1 <<< (q*(12820/q+1))) - 1) / ((1 <<< q) - 1)

def strike (g q r : ℕ) : ℕ :=
  if r == 0 then if g % q == 0 then stripe q else 0 else
    let x := r*g % q
    (stripe q <<< x) ||| (stripe q <<< (q - x))

def Book.block (g : ℕ) : Book → ℕ
  | .leaf q r => strike g q r
  | .fork a b => a.block g ||| b.block g

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
def table : Book := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 3 0) (.leaf 5 2)) (.fork (.leaf 7 0) (.leaf 11 0))) (.fork (.fork (.leaf 13 5) (.leaf 17 4)) (.fork (.leaf 19 0) (.leaf 23 0)))) (.fork (.fork (.fork (.leaf 29 12) (.leaf 31 0)) (.fork (.leaf 37 6) (.leaf 41 9))) (.fork (.fork (.leaf 43 0) (.leaf 47 0)) (.fork (.leaf 53 23) (.leaf 59 0)))))
    (.fork (.fork (.fork (.fork (.leaf 61 11) (.leaf 67 0)) (.fork (.leaf 71 0) (.leaf 73 27))) (.fork (.fork (.leaf 79 0) (.leaf 83 0)) (.fork (.leaf 89 34) (.leaf 97 22)))) (.fork (.fork (.fork (.leaf 101 10) (.leaf 103 0)) (.fork (.leaf 107 0) (.leaf 109 33))) (.fork (.fork (.leaf 113 15) (.leaf 127 0)) (.fork (.leaf 131 0) (.leaf 137 37))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 139 0) (.leaf 149 44)) (.fork (.leaf 151 0) (.leaf 157 28))) (.fork (.fork (.leaf 163 0) (.leaf 167 0)) (.fork (.leaf 173 80) (.leaf 179 0)))) (.fork (.fork (.fork (.leaf 181 19) (.leaf 191 0)) (.fork (.leaf 193 81) (.leaf 197 14))) (.fork (.fork (.leaf 199 0) (.leaf 211 0)) (.fork (.leaf 223 0) (.leaf 227 0)))))
    (.fork (.fork (.fork (.fork (.leaf 229 107) (.leaf 233 89)) (.fork (.leaf 239 0) (.leaf 241 64))) (.fork (.fork (.leaf 251 0) (.leaf 257 16)) (.fork (.leaf 263 0) (.leaf 269 82))))
    (.fork (.fork (.fork (.leaf 271 0) (.leaf 277 60)) (.fork (.leaf 281 53) (.leaf 283 0))) (.fork (.fork (.leaf 293 138) (.leaf 307 0)) (.fork (.leaf 311 0) (.leaf 313 25)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 317 114) (.leaf 331 0)) (.fork (.leaf 337 148) (.leaf 347 0))) (.fork (.fork (.leaf 349 136) (.leaf 353 42)) (.fork (.leaf 359 0) (.leaf 367 0))))
    (.fork (.fork (.fork (.leaf 373 104) (.leaf 379 0)) (.fork (.leaf 383 0) (.leaf 389 115))) (.fork (.fork (.leaf 397 63) (.leaf 401 20)) (.fork (.leaf 409 143) (.leaf 419 0)))))
    (.fork (.fork (.fork (.fork (.leaf 421 29) (.leaf 431 0)) (.fork (.leaf 433 179) (.leaf 439 0))) (.fork (.fork (.leaf 443 0) (.leaf 449 67)) (.fork (.leaf 457 109) (.leaf 461 48))))
    (.fork (.fork (.fork (.leaf 463 0) (.leaf 467 0)) (.fork (.leaf 479 0) (.leaf 487 0))) (.fork (.fork (.leaf 491 0) (.leaf 499 0)) (.fork (.leaf 503 0) (.leaf 509 208))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 521 235) (.leaf 523 0)) (.fork (.leaf 541 52) (.leaf 547 0))) (.fork (.fork (.leaf 557 118) (.leaf 563 0)) (.fork (.leaf 569 86) (.leaf 571 0))))
    (.fork (.fork (.fork (.leaf 577 24) (.leaf 587 0)) (.fork (.leaf 593 77) (.leaf 599 0))) (.fork (.fork (.leaf 601 125) (.leaf 607 0)) (.fork (.leaf 613 35) (.leaf 617 194)))))
    (.fork (.fork (.fork (.fork (.leaf 619 0) (.leaf 631 0)) (.fork (.leaf 641 154) (.leaf 643 0))) (.fork (.fork (.leaf 647 0) (.leaf 653 149)) (.fork (.leaf 659 0) (.leaf 661 106))))
    (.fork (.fork (.fork (.leaf 673 58) (.leaf 677 26)) (.fork (.leaf 683 0) (.leaf 691 0))) (.fork (.fork (.leaf 701 135) (.leaf 709 96)) (.fork (.leaf 719 0) (.fork (.leaf 727 0) (.leaf 733 353)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 739 0) (.leaf 743 0)) (.fork (.leaf 751 0) (.leaf 757 87))) (.fork (.fork (.leaf 761 39) (.leaf 769 62)) (.fork (.leaf 773 317) (.leaf 787 0))))
    (.fork (.fork (.fork (.leaf 797 215) (.leaf 809 318)) (.fork (.leaf 811 0) (.leaf 821 295))) (.fork (.fork (.leaf 823 0) (.leaf 827 0)) (.fork (.leaf 829 246) (.leaf 839 0)))))
    (.fork (.fork (.fork (.fork (.leaf 853 333) (.leaf 857 207)) (.fork (.leaf 859 0) (.leaf 863 0))) (.fork (.fork (.leaf 877 151) (.leaf 881 387)) (.fork (.leaf 883 0) (.leaf 887 0))))
    (.fork (.fork (.fork (.leaf 907 0) (.leaf 911 0)) (.fork (.leaf 919 0) (.leaf 929 324))) (.fork (.fork (.leaf 937 196) (.leaf 941 97)) (.fork (.leaf 947 0) (.leaf 953 442))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 967 0) (.leaf 971 0)) (.fork (.leaf 977 252) (.leaf 983 0))) (.fork (.fork (.leaf 991 0) (.leaf 997 161)) (.fork (.leaf 1009 469) (.leaf 1013 45))))
    (.fork (.fork (.fork (.leaf 1019 0) (.leaf 1021 374)) (.fork (.leaf 1031 0) (.leaf 1033 355))) (.fork (.fork (.leaf 1039 0) (.leaf 1049 426)) (.fork (.leaf 1051 0) (.leaf 1061 103)))))
    (.fork (.fork (.fork (.fork (.leaf 1063 0) (.leaf 1069 249)) (.fork (.leaf 1087 0) (.leaf 1091 0))) (.fork (.fork (.leaf 1093 530) (.leaf 1097 341)) (.fork (.leaf 1103 0) (.leaf 1109 354))))
    (.fork (.fork (.fork (.leaf 1117 214) (.leaf 1123 0)) (.fork (.leaf 1129 168) (.leaf 1151 0))) (.fork (.fork (.leaf 1153 140) (.leaf 1163 0)) (.fork (.leaf 1171 0) (.fork (.leaf 1181 243) (.leaf 1187 0))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 1193 186) (.leaf 1201 49)) (.fork (.leaf 1213 495) (.leaf 1217 78))) (.fork (.fork (.leaf 1223 0) (.leaf 1229 597)) (.fork (.leaf 1231 0) (.leaf 1237 546))))
    (.fork (.fork (.fork (.leaf 1249 585) (.leaf 1259 0)) (.fork (.leaf 1277 113) (.leaf 1279 0))) (.fork (.fork (.leaf 1283 0) (.leaf 1289 479)) (.fork (.leaf 1291 0) (.leaf 1297 36)))))
    (.fork (.fork (.fork (.fork (.leaf 1301 51) (.leaf 1303 0)) (.fork (.leaf 1307 0) (.leaf 1319 0))) (.fork (.fork (.leaf 1321 257) (.leaf 1327 0)) (.fork (.leaf 1361 614) (.leaf 1367 0))))
    (.fork (.fork (.fork (.leaf 1373 668) (.leaf 1381 366)) (.fork (.leaf 1399 0) (.leaf 1409 452))) (.fork (.fork (.leaf 1423 0) (.leaf 1427 0)) (.fork (.leaf 1429 620) (.leaf 1433 542))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 1439 0) (.leaf 1447 0)) (.fork (.leaf 1451 0) (.leaf 1453 497))) (.fork (.fork (.leaf 1459 0) (.leaf 1471 0)) (.fork (.leaf 1481 465) (.leaf 1483 0))))
    (.fork (.fork (.fork (.leaf 1487 0) (.leaf 1489 225)) (.fork (.leaf 1493 432) (.leaf 1499 0))) (.fork (.fork (.leaf 1511 0) (.leaf 1523 0)) (.fork (.leaf 1531 0) (.leaf 1543 0)))))
    (.fork (.fork (.fork (.fork (.leaf 1549 88) (.leaf 1553 339)) (.fork (.leaf 1559 0) (.leaf 1567 0))) (.fork (.fork (.leaf 1571 0) (.leaf 1579 0)) (.fork (.leaf 1583 0) (.leaf 1597 610))))
    (.fork (.fork (.fork (.leaf 1601 40) (.leaf 1607 0)) (.fork (.leaf 1609 523) (.leaf 1613 127))) (.fork (.fork (.leaf 1619 0) (.leaf 1621 166)) (.fork (.leaf 1627 0) (.fork (.leaf 1637 316) (.leaf 1657 783))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 1663 0) (.leaf 1667 0)) (.fork (.leaf 1669 220) (.leaf 1693 92))) (.fork (.fork (.leaf 1697 414) (.leaf 1699 0)) (.fork (.leaf 1709 390) (.leaf 1721 473))))
    (.fork (.fork (.fork (.leaf 1723 0) (.leaf 1733 410)) (.fork (.leaf 1741 59) (.leaf 1747 0))) (.fork (.fork (.leaf 1753 713) (.leaf 1759 0)) (.fork (.leaf 1777 775) (.leaf 1783 0)))))
    (.fork (.fork (.fork (.fork (.leaf 1787 0) (.leaf 1789 724)) (.fork (.leaf 1801 824) (.leaf 1811 0))) (.fork (.fork (.leaf 1823 0) (.leaf 1831 0)) (.fork (.leaf 1847 0) (.leaf 1861 61))))
    (.fork (.fork (.fork (.leaf 1867 0) (.leaf 1871 0)) (.fork (.leaf 1873 737) (.leaf 1877 137))) (.fork (.fork (.leaf 1879 0) (.leaf 1889 331)) (.fork (.leaf 1901 218) (.leaf 1907 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 1913 712) (.leaf 1931 0)) (.fork (.leaf 1933 598) (.leaf 1949 589))) (.fork (.fork (.leaf 1951 0) (.leaf 1973 259)) (.fork (.leaf 1979 0) (.leaf 1987 0))))
    (.fork (.fork (.fork (.leaf 1993 834) (.leaf 1997 412)) (.fork (.leaf 1999 0) (.leaf 2003 0))) (.fork (.fork (.leaf 2011 0) (.leaf 2017 229)) (.fork (.leaf 2027 0) (.leaf 2029 992)))))
    (.fork (.fork (.fork (.fork (.leaf 2039 0) (.leaf 2053 244)) (.fork (.leaf 2063 0) (.leaf 2069 164))) (.fork (.fork (.leaf 2081 102) (.leaf 2083 0)) (.fork (.leaf 2087 0) (.leaf 2089 789))))
    (.fork (.fork (.fork (.leaf 2099 0) (.leaf 2111 0)) (.fork (.leaf 2113 65) (.leaf 2129 372))) (.fork (.fork (.leaf 2131 0) (.leaf 2137 296)) (.fork (.leaf 2141 419) (.fork (.leaf 2143 0) (.leaf 2153 232))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2161 147) (.leaf 2179 0)) (.fork (.leaf 2203 0) (.leaf 2207 0))) (.fork (.fork (.leaf 2213 1083) (.leaf 2221 790)) (.fork (.leaf 2237 1021) (.leaf 2239 0))))
    (.fork (.fork (.fork (.leaf 2243 0) (.leaf 2251 0)) (.fork (.leaf 2267 0) (.leaf 2269 982))) (.fork (.fork (.leaf 2273 290) (.leaf 2281 710)) (.fork (.leaf 2287 0) (.leaf 2293 600)))))
    (.fork (.fork (.fork (.fork (.leaf 2297 365) (.leaf 2309 688)) (.fork (.leaf 2311 0) (.leaf 2333 108))) (.fork (.fork (.leaf 2339 0) (.leaf 2341 153)) (.fork (.leaf 2347 0) (.leaf 2351 0))))
    (.fork (.fork (.fork (.leaf 2357 633) (.leaf 2371 0)) (.fork (.leaf 2377 1134) (.leaf 2381 69))) (.fork (.fork (.leaf 2383 0) (.leaf 2389 285)) (.fork (.leaf 2393 971) (.leaf 2399 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 2411 0) (.leaf 2417 592)) (.fork (.leaf 2423 0) (.leaf 2437 398))) (.fork (.fork (.leaf 2441 672) (.leaf 2447 0)) (.fork (.leaf 2459 0) (.leaf 2467 0))))
    (.fork (.fork (.fork (.leaf 2473 567) (.leaf 2477 915)) (.fork (.leaf 2503 0) (.leaf 2521 71))) (.fork (.fork (.leaf 2531 0) (.leaf 2539 0)) (.fork (.leaf 2543 0) (.leaf 2549 357)))))
    (.fork (.fork (.fork (.fork (.leaf 2551 0) (.leaf 2557 611)) (.fork (.leaf 2579 0) (.leaf 2591 0))) (.fork (.fork (.leaf 2593 918) (.leaf 2609 389)) (.fork (.leaf 2617 667) (.leaf 2621 472))))
    (.fork (.fork (.fork (.leaf 2633 1224) (.leaf 2647 0)) (.fork (.leaf 2657 163) (.leaf 2659 0))) (.fork (.fork (.leaf 2663 0) (.leaf 2671 0)) (.fork (.leaf 2677 550) (.fork (.leaf 2683 0) (.leaf 2687 0)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2689 1142) (.leaf 2693 859)) (.fork (.leaf 2699 0) (.leaf 2707 0))) (.fork (.fork (.leaf 2711 0) (.leaf 2713 887)) (.fork (.leaf 2719 0) (.leaf 2729 1102))))
    (.fork (.fork (.fork (.leaf 2731 0) (.leaf 2741 656)) (.fork (.leaf 2749 640) (.leaf 2753 794))) (.fork (.fork (.leaf 2767 0) (.leaf 2777 190)) (.fork (.leaf 2789 167) (.leaf 2791 0)))))
    (.fork (.fork (.fork (.fork (.leaf 2797 603) (.leaf 2801 1258)) (.fork (.leaf 2803 0) (.leaf 2819 0))) (.fork (.fork (.leaf 2833 1357) (.leaf 2837 416)) (.fork (.leaf 2843 0) (.leaf 2851 0))))
    (.fork (.fork (.fork (.leaf 2857 896) (.leaf 2861 1202)) (.fork (.leaf 2879 0) (.leaf 2887 0))) (.fork (.fork (.leaf 2897 1120) (.leaf 2903 0)) (.fork (.leaf 2909 878) (.leaf 2917 54))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 2927 0) (.leaf 2939 0)) (.fork (.leaf 2953 1226) (.leaf 2957 1222))) (.fork (.fork (.leaf 2963 0) (.leaf 2969 964)) (.fork (.leaf 2971 0) (.leaf 2999 0))))
    (.fork (.fork (.fork (.leaf 3001 1353) (.leaf 3011 0)) (.fork (.leaf 3019 0) (.leaf 3023 0))) (.fork (.fork (.leaf 3037 281) (.leaf 3041 774)) (.fork (.leaf 3049 475) (.leaf 3061 501)))))
    (.fork (.fork (.fork (.fork (.leaf 3067 0) (.leaf 3079 0)) (.fork (.leaf 3083 0) (.leaf 3089 393))) (.fork (.fork (.leaf 3109 727) (.leaf 3119 0)) (.fork (.leaf 3121 79) (.leaf 3137 56))))
    (.fork (.fork (.fork (.leaf 3163 0) (.leaf 3167 0)) (.fork (.leaf 3169 1325) (.leaf 3181 282))) (.fork (.fork (.leaf 3187 0) (.leaf 3191 0)) (.fork (.leaf 3203 0) (.fork (.leaf 3209 484) (.leaf 3217 1436))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 3221 234) (.leaf 3229 839)) (.fork (.leaf 3251 0) (.leaf 3253 1598))) (.fork (.fork (.leaf 3257 291) (.leaf 3259 0)) (.fork (.leaf 3271 0) (.leaf 3299 0))))
    (.fork (.fork (.fork (.leaf 3301 1212) (.leaf 3307 0)) (.fork (.leaf 3313 407) (.leaf 3319 0))) (.fork (.fork (.leaf 3323 0) (.leaf 3329 1600)) (.fork (.leaf 3331 0) (.leaf 3343 0)))))
    (.fork (.fork (.fork (.fork (.leaf 3347 0) (.leaf 3359 0)) (.fork (.leaf 3361 900) (.leaf 3371 0))) (.fork (.fork (.leaf 3373 1105) (.leaf 3389 1344)) (.fork (.leaf 3391 0) (.leaf 3407 0))))
    (.fork (.fork (.fork (.leaf 3413 1471) (.leaf 3433 1651)) (.fork (.leaf 3449 1122) (.leaf 3457 708))) (.fork (.fork (.leaf 3461 1453) (.leaf 3463 0)) (.fork (.leaf 3467 0) (.leaf 3469 1003))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 3491 0) (.leaf 3499 0)) (.fork (.leaf 3511 0) (.leaf 3517 596))) (.fork (.fork (.leaf 3527 0) (.leaf 3529 808)) (.fork (.leaf 3533 548) (.leaf 3539 0))))
    (.fork (.fork (.fork (.leaf 3541 852) (.leaf 3547 0)) (.fork (.leaf 3557 943) (.leaf 3559 0))) (.fork (.fork (.leaf 3571 0) (.leaf 3581 364)) (.fork (.leaf 3583 0) (.leaf 3593 1153)))))
    (.fork (.fork (.fork (.fork (.leaf 3607 0) (.leaf 3613 85)) (.fork (.leaf 3617 1234) (.leaf 3623 0))) (.fork (.fork (.leaf 3631 0) (.leaf 3637 1027)) (.fork (.leaf 3643 0) (.leaf 3659 0))))
    (.fork (.fork (.fork (.leaf 3671 0) (.leaf 3673 994)) (.fork (.leaf 3677 1309) (.leaf 3691 0))) (.fork (.fork (.leaf 3697 1131) (.leaf 3701 1279)) (.fork (.leaf 3709 1609) (.fork (.leaf 3719 0) (.leaf 3727 0)))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 3733 851) (.leaf 3739 0)) (.fork (.leaf 3761 604) (.leaf 3767 0))) (.fork (.fork (.leaf 3769 1445) (.leaf 3779 0)) (.fork (.leaf 3793 803) (.leaf 3797 742))))
    (.fork (.fork (.fork (.leaf 3803 0) (.leaf 3821 376)) (.fork (.leaf 3823 0) (.leaf 3833 361))) (.fork (.fork (.leaf 3847 0) (.leaf 3851 0)) (.fork (.leaf 3853 1305) (.leaf 3863 0)))))
    (.fork (.fork (.fork (.fork (.leaf 3877 502) (.leaf 3881 197)) (.fork (.leaf 3889 454) (.leaf 3907 0))) (.fork (.fork (.leaf 3911 0) (.leaf 3917 835)) (.fork (.leaf 3919 0) (.leaf 3923 0))))
    (.fork (.fork (.fork (.leaf 3929 226) (.leaf 3931 0)) (.fork (.leaf 3943 0) (.leaf 3947 0))) (.fork (.fork (.leaf 3967 0) (.leaf 3989 481)) (.fork (.leaf 4001 899) (.leaf 4003 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 4007 0) (.leaf 4013 1230)) (.fork (.leaf 4019 0) (.leaf 4021 723))) (.fork (.fork (.leaf 4027 0) (.leaf 4049 884)) (.fork (.leaf 4051 0) (.leaf 4057 1857))))
    (.fork (.fork (.fork (.leaf 4073 549) (.leaf 4079 0)) (.fork (.leaf 4091 0) (.leaf 4093 1059))) (.fork (.fork (.leaf 4099 0) (.leaf 4111 0)) (.fork (.leaf 4127 0) (.leaf 4129 895)))))
    (.fork (.fork (.fork (.fork (.leaf 4133 733) (.leaf 4139 0)) (.fork (.leaf 4153 1643) (.leaf 4157 1761))) (.fork (.fork (.leaf 4159 0) (.leaf 4177 457)) (.fork (.leaf 4201 1154) (.leaf 4211 0))))
    (.fork (.fork (.fork (.leaf 4217 1911) (.leaf 4219 0)) (.fork (.leaf 4229 2082) (.leaf 4231 0))) (.fork (.fork (.leaf 4241 1044) (.leaf 4243 0)) (.fork (.leaf 4253 561) (.leaf 4259 0)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 4261 721) (.leaf 4271 0)) (.fork (.leaf 4273 1200) (.leaf 4283 0))) (.fork (.fork (.leaf 4289 528) (.leaf 4297 1972)) (.fork (.leaf 4327 0) (.leaf 4337 886))))
    (.fork (.fork (.fork (.leaf 4339 0) (.leaf 4349 608)) (.fork (.leaf 4357 66) (.leaf 4363 0))) (.fork (.fork (.leaf 4373 1904) (.leaf 4391 0)) (.fork (.leaf 4397 505) (.leaf 4409 332)))))
    (.fork (.fork (.fork (.fork (.leaf 4421 952) (.leaf 4423 0)) (.fork (.leaf 4441 2146) (.leaf 4447 0))) (.fork (.fork (.leaf 4451 0) (.leaf 4457 1880)) (.fork (.leaf 4463 0) (.leaf 4481 276))))
    (.fork (.fork (.fork (.leaf 4483 0) (.leaf 4493 2213)) (.fork (.leaf 4507 0) (.leaf 4513 95))) (.fork (.fork (.leaf 4517 1474) (.leaf 4519 0)) (.fork (.leaf 4523 0) (.leaf 4547 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 4549 1260) (.leaf 4561 2205)) (.fork (.leaf 4567 0) (.leaf 4583 0))) (.fork (.fork (.leaf 4591 0) (.leaf 4597 2129)) (.fork (.leaf 4603 0) (.leaf 4621 152))))
    (.fork (.fork (.fork (.leaf 4637 2044) (.leaf 4639 0)) (.fork (.leaf 4643 0) (.leaf 4649 1846))) (.fork (.fork (.leaf 4651 0) (.leaf 4657 1912)) (.fork (.leaf 4663 0) (.leaf 4673 1993)))))
    (.fork (.fork (.fork (.fork (.leaf 4679 0) (.leaf 4691 0)) (.fork (.leaf 4703 0) (.leaf 4721 1697))) (.fork (.fork (.leaf 4723 0) (.leaf 4729 1365)) (.fork (.leaf 4733 897) (.leaf 4751 0))))
    (.fork (.fork (.fork (.leaf 4759 0) (.leaf 4783 0)) (.fork (.leaf 4787 0) (.leaf 4789 1481))) (.fork (.fork (.leaf 4793 1480) (.leaf 4799 0)) (.fork (.leaf 4801 1403) (.fork (.leaf 4813 1868) (.leaf 4817 1291)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 4831 0) (.leaf 4861 493)) (.fork (.leaf 4871 0) (.leaf 4877 719))) (.fork (.fork (.leaf 4889 730) (.leaf 4903 0)) (.fork (.leaf 4909 1613) (.leaf 4919 0))))
    (.fork (.fork (.fork (.leaf 4931 0) (.leaf 4933 1194)) (.fork (.leaf 4937 849) (.leaf 4943 0))) (.fork (.fork (.leaf 4951 0) (.leaf 4957 359)) (.fork (.leaf 4967 0) (.leaf 4969 1076)))))
    (.fork (.fork (.fork (.fork (.leaf 4973 223) (.leaf 4987 0)) (.fork (.leaf 4993 158) (.leaf 4999 0))) (.fork (.fork (.leaf 5003 0) (.leaf 5009 539)) (.fork (.leaf 5011 0) (.leaf 5021 1363))))
    (.fork (.fork (.fork (.leaf 5023 0) (.leaf 5039 0)) (.fork (.leaf 5051 0) (.leaf 5059 0))) (.fork (.fork (.leaf 5077 858) (.leaf 5081 2412)) (.fork (.leaf 5087 0) (.leaf 5099 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 5101 101) (.leaf 5107 0)) (.fork (.leaf 5113 2025) (.leaf 5119 0))) (.fork (.fork (.leaf 5147 0) (.leaf 5153 227)) (.fork (.leaf 5167 0) (.leaf 5171 0))))
    (.fork (.fork (.fork (.leaf 5179 0) (.leaf 5189 2446)) (.fork (.leaf 5197 1969) (.leaf 5209 2098))) (.fork (.fork (.leaf 5227 0) (.leaf 5231 0)) (.fork (.leaf 5233 2253) (.leaf 5237 369)))))
    (.fork (.fork (.fork (.fork (.leaf 5261 827) (.leaf 5273 944)) (.fork (.leaf 5279 0) (.leaf 5281 1673))) (.fork (.fork (.leaf 5297 2313) (.leaf 5303 0)) (.fork (.leaf 5309 1804) (.leaf 5323 0))))
    (.fork (.fork (.fork (.leaf 5333 2630) (.leaf 5347 0)) (.fork (.leaf 5351 0) (.leaf 5381 1739))) (.fork (.fork (.leaf 5387 0) (.leaf 5393 665)) (.fork (.leaf 5399 0) (.fork (.leaf 5407 0) (.leaf 5413 429))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 5417 368) (.leaf 5419 0)) (.fork (.leaf 5431 0) (.leaf 5437 630))) (.fork (.fork (.leaf 5441 2452) (.leaf 5443 0)) (.fork (.leaf 5449 635) (.leaf 5471 0))))
    (.fork (.fork (.fork (.leaf 5477 74) (.leaf 5479 0)) (.fork (.leaf 5483 0) (.leaf 5501 1115))) (.fork (.fork (.leaf 5503 0) (.leaf 5507 0)) (.fork (.leaf 5519 0) (.leaf 5521 765)))))
    (.fork (.fork (.fork (.fork (.leaf 5527 0) (.leaf 5531 0)) (.fork (.leaf 5557 2478) (.leaf 5563 0))) (.fork (.fork (.leaf 5569 973) (.leaf 5573 2017)) (.fork (.leaf 5581 1437) (.leaf 5591 0))))
    (.fork (.fork (.fork (.leaf 5623 0) (.leaf 5639 0)) (.fork (.leaf 5641 1429) (.leaf 5647 0))) (.fork (.fork (.leaf 5651 0) (.leaf 5653 310)) (.fork (.leaf 5657 1670) (.leaf 5659 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 5669 1046) (.leaf 5683 0)) (.fork (.leaf 5689 2124) (.leaf 5693 1193))) (.fork (.fork (.leaf 5701 385) (.leaf 5711 0)) (.fork (.leaf 5717 2416) (.leaf 5737 1126))))
    (.fork (.fork (.fork (.leaf 5741 2378) (.leaf 5743 0)) (.fork (.leaf 5749 806) (.leaf 5779 0))) (.fork (.fork (.leaf 5783 0) (.leaf 5791 0)) (.fork (.leaf 5801 1145) (.leaf 5807 0)))))
    (.fork (.fork (.fork (.fork (.leaf 5813 796) (.leaf 5821 1242)) (.fork (.leaf 5827 0) (.leaf 5839 0))) (.fork (.fork (.leaf 5843 0) (.leaf 5849 2839)) (.fork (.leaf 5851 0) (.leaf 5857 1310))))
    (.fork (.fork (.fork (.leaf 5861 754) (.leaf 5867 0)) (.fork (.leaf 5869 1042) (.leaf 5879 0))) (.fork (.fork (.leaf 5881 1098) (.leaf 5897 543)) (.fork (.leaf 5903 0) (.fork (.leaf 5923 0) (.leaf 5927 0))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 5939 0) (.leaf 5953 2403)) (.fork (.leaf 5981 1317) (.leaf 5987 0))) (.fork (.fork (.leaf 6007 0) (.leaf 6011 0)) (.fork (.leaf 6029 1801) (.leaf 6037 2652))))
    (.fork (.fork (.fork (.leaf 6043 0) (.leaf 6047 0)) (.fork (.leaf 6053 2832) (.leaf 6067 0))) (.fork (.fork (.leaf 6073 2524) (.leaf 6079 0)) (.fork (.leaf 6089 455) (.leaf 6091 0)))))
    (.fork (.fork (.fork (.fork (.leaf 6101 247) (.leaf 6113 1089)) (.fork (.leaf 6121 2583) (.leaf 6131 0))) (.fork (.fork (.leaf 6133 865) (.leaf 6143 0)) (.fork (.leaf 6151 0) (.leaf 6163 0))))
    (.fork (.fork (.fork (.leaf 6173 2447) (.leaf 6197 2007)) (.fork (.leaf 6199 0) (.leaf 6203 0))) (.fork (.fork (.leaf 6211 0) (.leaf 6217 2372)) (.fork (.leaf 6221 1121) (.leaf 6229 1451))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 6247 0) (.leaf 6257 1584)) (.fork (.leaf 6263 0) (.leaf 6269 1523))) (.fork (.fork (.leaf 6271 0) (.leaf 6277 1033)) (.fork (.leaf 6287 0) (.leaf 6299 0))))
    (.fork (.fork (.fork (.leaf 6301 2184) (.leaf 6311 0)) (.fork (.leaf 6317 1963) (.leaf 6323 0))) (.fork (.fork (.leaf 6329 2219) (.leaf 6337 178)) (.fork (.leaf 6343 0) (.leaf 6353 1392)))))
    (.fork (.fork (.fork (.fork (.leaf 6359 0) (.leaf 6361 1751)) (.fork (.leaf 6367 0) (.leaf 6373 1879))) (.fork (.fork (.leaf 6379 0) (.leaf 6389 2092)) (.fork (.leaf 6397 1302) (.leaf 6421 825))))
    (.fork (.fork (.fork (.leaf 6427 0) (.leaf 6449 1854)) (.fork (.leaf 6451 0) (.leaf 6469 2977))) (.fork (.fork (.leaf 6473 1808) (.leaf 6481 729)) (.fork (.leaf 6491 0) (.fork (.leaf 6521 2364) (.leaf 6529 2311))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 6547 0) (.leaf 6551 0)) (.fork (.leaf 6553 3186) (.leaf 6563 0))) (.fork (.fork (.leaf 6569 3038) (.leaf 6571 0)) (.fork (.leaf 6577 1624) (.leaf 6581 2727))))
    (.fork (.fork (.fork (.leaf 6599 0) (.leaf 6607 0)) (.fork (.leaf 6619 0) (.leaf 6637 2828))) (.fork (.fork (.leaf 6653 752) (.leaf 6659 0)) (.fork (.leaf 6661 658) (.leaf 6673 2437)))))
    (.fork (.fork (.fork (.fork (.leaf 6679 0) (.leaf 6689 2759)) (.fork (.leaf 6691 0) (.leaf 6701 1721))) (.fork (.fork (.leaf 6703 0) (.leaf 6709 2150)) (.fork (.leaf 6719 0) (.leaf 6733 2217))))
    (.fork (.fork (.fork (.leaf 6737 2393) (.leaf 6761 1775)) (.fork (.leaf 6763 0) (.leaf 6779 0))) (.fork (.fork (.leaf 6781 995) (.leaf 6791 0)) (.fork (.leaf 6793 709) (.leaf 6803 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 6823 0) (.leaf 6827 0)) (.fork (.leaf 6829 1596) (.leaf 6833 1307))) (.fork (.fork (.leaf 6841 1625) (.leaf 6857 1348)) (.fork (.leaf 6863 0) (.leaf 6869 998))))
    (.fork (.fork (.fork (.leaf 6871 0) (.leaf 6883 0)) (.fork (.leaf 6899 0) (.leaf 6907 0))) (.fork (.fork (.leaf 6911 0) (.leaf 6917 263)) (.fork (.leaf 6947 0) (.leaf 6949 932)))))
    (.fork (.fork (.fork (.fork (.leaf 6959 0) (.leaf 6961 344)) (.fork (.leaf 6967 0) (.leaf 6971 0))) (.fork (.fork (.leaf 6977 2063) (.leaf 6983 0)) (.fork (.leaf 6991 0) (.leaf 6997 1796))))
    (.fork (.fork (.fork (.leaf 7001 1198) (.leaf 7013 2480)) (.fork (.leaf 7019 0) (.leaf 7027 0))) (.fork (.fork (.leaf 7039 0) (.leaf 7043 0)) (.fork (.leaf 7057 84) (.fork (.leaf 7069 188) (.leaf 7079 0)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 7103 0) (.leaf 7109 304)) (.fork (.leaf 7121 778) (.leaf 7127 0))) (.fork (.fork (.leaf 7129 267) (.leaf 7151 0)) (.fork (.leaf 7159 0) (.leaf 7177 1965))))
    (.fork (.fork (.fork (.leaf 7187 0) (.leaf 7193 967)) (.fork (.leaf 7207 0) (.leaf 7211 0))) (.fork (.fork (.leaf 7213 1999) (.leaf 7219 0)) (.fork (.leaf 7229 3572) (.leaf 7237 2502)))))
    (.fork (.fork (.fork (.fork (.leaf 7243 0) (.leaf 7247 0)) (.fork (.leaf 7253 2211) (.leaf 7283 0))) (.fork (.fork (.leaf 7297 3553) (.leaf 7307 0)) (.fork (.leaf 7309 2717) (.leaf 7321 121))))
    (.fork (.fork (.fork (.leaf 7331 0) (.leaf 7333 2909)) (.fork (.leaf 7349 2061) (.leaf 7351 0))) (.fork (.fork (.leaf 7369 607) (.leaf 7393 2361)) (.fork (.leaf 7411 0) (.leaf 7417 2737))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 7433 983) (.leaf 7451 0)) (.fork (.leaf 7457 1275) (.leaf 7459 0))) (.fork (.fork (.leaf 7477 1652) (.leaf 7481 1408)) (.fork (.leaf 7487 0) (.leaf 7489 1591))))
    (.fork (.fork (.fork (.leaf 7499 0) (.leaf 7507 0)) (.fork (.leaf 7517 3409) (.leaf 7523 0))) (.fork (.fork (.leaf 7529 2445) (.leaf 7537 1049)) (.fork (.leaf 7541 2867) (.leaf 7547 0)))))
    (.fork (.fork (.fork (.fork (.leaf 7549 2931) (.leaf 7559 0)) (.fork (.leaf 7561 2923) (.leaf 7573 3743))) (.fork (.fork (.leaf 7577 1540) (.leaf 7583 0)) (.fork (.leaf 7589 3270) (.leaf 7591 0))))
    (.fork (.fork (.fork (.leaf 7603 0) (.leaf 7607 0)) (.fork (.leaf 7621 2038) (.leaf 7639 0))) (.fork (.fork (.leaf 7643 0) (.leaf 7649 2363)) (.fork (.leaf 7669 2292) (.fork (.leaf 7673 277) (.leaf 7681 3383))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 7687 0) (.leaf 7691 0)) (.fork (.leaf 7699 0) (.leaf 7703 0))) (.fork (.fork (.leaf 7717 2953) (.leaf 7723 0)) (.fork (.leaf 7727 0) (.leaf 7741 3199))))
    (.fork (.fork (.fork (.leaf 7753 2555) (.leaf 7757 812)) (.fork (.leaf 7759 0) (.leaf 7789 3378))) (.fork (.fork (.leaf 7793 2214) (.leaf 7817 2564)) (.fork (.leaf 7823 0) (.leaf 7829 2037)))))
    (.fork (.fork (.fork (.fork (.leaf 7841 198) (.leaf 7853 1759)) (.fork (.leaf 7867 0) (.leaf 7873 3590))) (.fork (.fork (.leaf 7877 320) (.leaf 7879 0)) (.fork (.leaf 7883 0) (.leaf 7901 3346))))
    (.fork (.fork (.fork (.leaf 7907 0) (.leaf 7919 0)) (.fork (.leaf 7927 0) (.leaf 7933 2950))) (.fork (.fork (.leaf 7937 1962) (.leaf 7949 679)) (.fork (.leaf 7951 0) (.leaf 7963 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 7993 2110) (.leaf 8009 283)) (.fork (.leaf 8011 0) (.leaf 8017 1813))) (.fork (.fork (.leaf 8039 0) (.leaf 8053 370)) (.fork (.leaf 8059 0) (.leaf 8069 2732))))
    (.fork (.fork (.fork (.leaf 8081 3940) (.leaf 8087 0)) (.fork (.leaf 8089 2293) (.leaf 8093 3060))) (.fork (.fork (.leaf 8101 90) (.leaf 8111 0)) (.fork (.leaf 8117 1733) (.leaf 8123 0)))))
    (.fork (.fork (.fork (.fork (.leaf 8147 0) (.leaf 8161 202)) (.fork (.leaf 8167 0) (.leaf 8171 0))) (.fork (.fork (.leaf 8179 0) (.leaf 8191 0)) (.fork (.leaf 8209 1939) (.leaf 8219 0))))
    (.fork (.fork (.fork (.leaf 8221 3745) (.leaf 8231 0)) (.fork (.leaf 8233 856) (.leaf 8237 287))) (.fork (.fork (.leaf 8243 0) (.leaf 8263 0)) (.fork (.leaf 8269 643) (.fork (.leaf 8273 2162) (.leaf 8287 0))))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 8291 0) (.leaf 8293 531)) (.fork (.leaf 8297 2097) (.leaf 8311 0))) (.fork (.fork (.leaf 8317 1371) (.leaf 8329 1443)) (.fork (.leaf 8353 2688) (.leaf 8363 0))))
    (.fork (.fork (.fork (.leaf 8369 666) (.leaf 8377 330)) (.fork (.leaf 8387 0) (.leaf 8389 3449))) (.fork (.fork (.leaf 8419 0) (.leaf 8423 0)) (.fork (.leaf 8429 2190) (.leaf 8431 0)))))
    (.fork (.fork (.fork (.fork (.leaf 8443 0) (.leaf 8447 0)) (.fork (.leaf 8461 1786) (.leaf 8467 0))) (.fork (.fork (.leaf 8501 4020) (.leaf 8513 1203)) (.fork (.leaf 8521 2606) (.leaf 8527 0))))
    (.fork (.fork (.fork (.leaf 8537 1595) (.leaf 8539 0)) (.fork (.leaf 8543 0) (.leaf 8563 0))) (.fork (.fork (.leaf 8573 2195) (.leaf 8581 131)) (.fork (.leaf 8597 2318) (.leaf 8599 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 8609 1830) (.leaf 8623 0)) (.fork (.leaf 8627 0) (.leaf 8629 4123))) (.fork (.fork (.leaf 8641 1583) (.leaf 8647 0)) (.fork (.leaf 8663 0) (.leaf 8669 3876))))
    (.fork (.fork (.fork (.leaf 8677 3963) (.leaf 8681 3911)) (.fork (.leaf 8689 4061) (.leaf 8693 4048))) (.fork (.fork (.leaf 8699 0) (.leaf 8707 0)) (.fork (.leaf 8713 3279) (.leaf 8719 0)))))
    (.fork (.fork (.fork (.fork (.leaf 8731 0) (.leaf 8737 4264)) (.fork (.leaf 8741 3320) (.leaf 8747 0))) (.fork (.fork (.leaf 8753 2569) (.leaf 8761 468)) (.fork (.leaf 8779 0) (.leaf 8783 0))))
    (.fork (.fork (.fork (.leaf 8803 0) (.leaf 8807 0)) (.fork (.leaf 8819 0) (.leaf 8821 297))) (.fork (.fork (.leaf 8831 0) (.leaf 8837 94)) (.fork (.leaf 8839 0) (.leaf 8849 2994)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 8861 1791) (.leaf 8863 0)) (.fork (.leaf 8867 0) (.leaf 8887 0))) (.fork (.fork (.leaf 8893 2851) (.leaf 8923 0)) (.fork (.leaf 8929 3424) (.leaf 8933 762))))
    (.fork (.fork (.fork (.leaf 8941 3080) (.leaf 8951 0)) (.fork (.leaf 8963 0) (.leaf 8969 510))) (.fork (.fork (.leaf 8971 0) (.leaf 8999 0)) (.fork (.leaf 9001 1237) (.leaf 9007 0)))))
    (.fork (.fork (.fork (.fork (.leaf 9011 0) (.leaf 9013 1658)) (.fork (.leaf 9029 4467) (.leaf 9041 2284))) (.fork (.fork (.leaf 9043 0) (.leaf 9049 1362)) (.fork (.leaf 9059 0) (.leaf 9067 0))))
    (.fork (.fork (.fork (.leaf 9091 0) (.leaf 9103 0)) (.fork (.leaf 9109 1986) (.leaf 9127 0))) (.fork (.fork (.leaf 9133 3732) (.leaf 9137 1286)) (.fork (.leaf 9151 0) (.leaf 9157 2203))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 9161 3125) (.leaf 9173 2514)) (.fork (.leaf 9181 303) (.leaf 9187 0))) (.fork (.fork (.leaf 9199 0) (.leaf 9203 0)) (.fork (.leaf 9209 346) (.leaf 9221 3300))))
    (.fork (.fork (.fork (.leaf 9227 0) (.leaf 9239 0)) (.fork (.leaf 9241 1829) (.leaf 9257 1097))) (.fork (.fork (.leaf 9277 888) (.leaf 9281 586)) (.fork (.leaf 9283 0) (.leaf 9293 482)))))
    (.fork (.fork (.fork (.fork (.leaf 9311 0) (.leaf 9319 0)) (.fork (.leaf 9323 0) (.leaf 9337 3404))) (.fork (.fork (.leaf 9341 2638) (.leaf 9343 0)) (.fork (.leaf 9349 3641) (.leaf 9371 0))))
    (.fork (.fork (.fork (.leaf 9377 2848) (.leaf 9391 0)) (.fork (.leaf 9397 1852) (.leaf 9403 0))) (.fork (.fork (.leaf 9413 4658) (.leaf 9419 0)) (.fork (.leaf 9421 2301) (.fork (.leaf 9431 0) (.leaf 9433 1014)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 9437 830) (.leaf 9439 0)) (.fork (.leaf 9461 1510) (.leaf 9463 0))) (.fork (.fork (.leaf 9467 0) (.leaf 9473 1172)) (.fork (.leaf 9479 0) (.leaf 9491 0))))
    (.fork (.fork (.fork (.leaf 9497 624) (.leaf 9511 0)) (.fork (.leaf 9521 2140) (.leaf 9533 1977))) (.fork (.fork (.leaf 9539 0) (.leaf 9547 0)) (.fork (.leaf 9551 0) (.leaf 9587 0)))))
    (.fork (.fork (.fork (.fork (.leaf 9601 404) (.leaf 9613 3237)) (.fork (.leaf 9619 0) (.leaf 9623 0))) (.fork (.fork (.leaf 9629 3832) (.leaf 9631 0)) (.fork (.leaf 9643 0) (.leaf 9649 845))))
    (.fork (.fork (.fork (.leaf 9661 139) (.leaf 9677 1338)) (.fork (.leaf 9679 0) (.leaf 9689 2212))) (.fork (.fork (.leaf 9697 1557) (.leaf 9719 0)) (.fork (.leaf 9721 4406) (.leaf 9733 2709))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 9739 0) (.leaf 9743 0)) (.fork (.leaf 9749 356) (.leaf 9767 0))) (.fork (.fork (.leaf 9769 4774) (.leaf 9781 1195)) (.fork (.leaf 9787 0) (.leaf 9791 0))))
    (.fork (.fork (.fork (.leaf 9803 0) (.leaf 9811 0)) (.fork (.leaf 9817 2479) (.leaf 9829 1304))) (.fork (.fork (.leaf 9833 534) (.leaf 9839 0)) (.fork (.leaf 9851 0) (.leaf 9857 222)))))
    (.fork (.fork (.fork (.fork (.leaf 9859 0) (.leaf 9871 0)) (.fork (.leaf 9883 0) (.leaf 9887 0))) (.fork (.fork (.leaf 9901 1000) (.leaf 9907 0)) (.fork (.leaf 9923 0) (.leaf 9929 2102))))
    (.fork (.fork (.fork (.leaf 9931 0) (.leaf 9941 141)) (.fork (.leaf 9949 2543) (.leaf 9967 0))) (.fork (.fork (.leaf 9973 2798) (.leaf 10007 0)) (.fork (.leaf 10009 3303) (.fork (.leaf 10037 3271) (.leaf 10039 0))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 10061 4602) (.leaf 10067 0)) (.fork (.leaf 10069 4630) (.leaf 10079 0))) (.fork (.fork (.leaf 10091 0) (.leaf 10093 2388)) (.fork (.leaf 10099 0) (.leaf 10103 0))))
    (.fork (.fork (.fork (.leaf 10111 0) (.leaf 10133 1758)) (.fork (.leaf 10139 0) (.leaf 10141 1313))) (.fork (.fork (.leaf 10151 0) (.leaf 10159 0)) (.fork (.leaf 10163 0) (.leaf 10169 2339)))))
    (.fork (.fork (.fork (.fork (.leaf 10177 3286) (.leaf 10181 1500)) (.fork (.leaf 10193 4729) (.leaf 10211 0))) (.fork (.fork (.leaf 10223 0) (.leaf 10243 0)) (.fork (.leaf 10247 0) (.leaf 10253 1236))))
    (.fork (.fork (.fork (.leaf 10259 0) (.leaf 10267 0)) (.fork (.leaf 10271 0) (.leaf 10273 591))) (.fork (.fork (.leaf 10289 4836) (.leaf 10301 1020)) (.fork (.leaf 10303 0) (.leaf 10313 1681))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 10321 3151) (.leaf 10331 0)) (.fork (.leaf 10333 3058) (.leaf 10337 2747))) (.fork (.fork (.leaf 10343 0) (.leaf 10357 4517)) (.fork (.leaf 10369 4278) (.leaf 10391 0))))
    (.fork (.fork (.fork (.leaf 10399 0) (.leaf 10427 0)) (.fork (.leaf 10429 4192) (.leaf 10433 323))) (.fork (.fork (.leaf 10453 2972) (.leaf 10457 1967)) (.fork (.leaf 10459 0) (.leaf 10463 0)))))
    (.fork (.fork (.fork (.fork (.leaf 10477 2011) (.leaf 10487 0)) (.fork (.leaf 10499 0) (.leaf 10501 1284))) (.fork (.fork (.leaf 10513 145) (.leaf 10529 1369)) (.fork (.leaf 10531 0) (.leaf 10559 0))))
    (.fork (.fork (.fork (.leaf 10567 0) (.leaf 10589 2740)) (.fork (.leaf 10597 804) (.leaf 10601 525))) (.fork (.fork (.leaf 10607 0) (.leaf 10613 5255)) (.fork (.leaf 10627 0) (.fork (.leaf 10631 0) (.leaf 10639 0))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 10651 0) (.leaf 10657 2499)) (.fork (.leaf 10663 0) (.leaf 10667 0))) (.fork (.fork (.leaf 10687 0) (.leaf 10691 0)) (.fork (.leaf 10709 3223) (.leaf 10711 0))))
    (.fork (.fork (.fork (.leaf 10723 0) (.leaf 10729 3970)) (.fork (.leaf 10733 518) (.leaf 10739 0))) (.fork (.fork (.leaf 10753 4489) (.leaf 10771 0)) (.fork (.leaf 10781 2370) (.leaf 10789 4883)))))
    (.fork (.fork (.fork (.fork (.leaf 10799 0) (.leaf 10831 0)) (.fork (.leaf 10837 3410) (.leaf 10847 0))) (.fork (.fork (.leaf 10853 2573) (.leaf 10859 0)) (.fork (.leaf 10861 2657) (.leaf 10867 0))))
    (.fork (.fork (.fork (.leaf 10883 0) (.leaf 10889 5037)) (.fork (.leaf 10891 0) (.leaf 10903 0))) (.fork (.fork (.leaf 10909 2060) (.leaf 10937 1998)) (.fork (.leaf 10939 0) (.leaf 10949 3873))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 10957 3542) (.leaf 10973 5039)) (.fork (.leaf 10979 0) (.leaf 10987 0))) (.fork (.fork (.leaf 10993 2123) (.leaf 11003 0)) (.fork (.leaf 11027 0) (.leaf 11047 0))))
    (.fork (.fork (.fork (.leaf 11057 3355) (.leaf 11059 0)) (.fork (.leaf 11069 4819) (.leaf 11071 0))) (.fork (.fork (.leaf 11083 0) (.leaf 11087 0)) (.fork (.leaf 11093 1508) (.leaf 11113 4475)))))
    (.fork (.fork (.fork (.fork (.leaf 11117 4008) (.leaf 11119 0)) (.fork (.leaf 11131 0) (.leaf 11149 1559))) (.fork (.fork (.leaf 11159 0) (.leaf 11161 4045)) (.fork (.leaf 11171 0) (.leaf 11173 3456))))
    (.fork (.fork (.fork (.leaf 11177 1182) (.leaf 11197 3938)) (.fork (.leaf 11213 1505) (.leaf 11239 0))) (.fork (.fork (.leaf 11243 0) (.leaf 11251 0)) (.fork (.leaf 11257 541) (.fork (.leaf 11261 2231) (.leaf 11273 4043))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 11279 0) (.leaf 11287 0)) (.fork (.leaf 11299 0) (.leaf 11311 0))) (.fork (.fork (.leaf 11317 5018) (.leaf 11321 532)) (.fork (.leaf 11329 238) (.leaf 11351 0))))
    (.fork (.fork (.fork (.leaf 11353 4150) (.leaf 11369 3070)) (.fork (.leaf 11383 0) (.leaf 11393 1217))) (.fork (.fork (.leaf 11399 0) (.leaf 11411 0)) (.fork (.leaf 11423 0) (.leaf 11437 4259)))))
    (.fork (.fork (.fork (.fork (.leaf 11443 0) (.leaf 11447 0)) (.fork (.leaf 11467 0) (.leaf 11471 0))) (.fork (.fork (.leaf 11483 0) (.leaf 11489 625)) (.fork (.leaf 11491 0) (.leaf 11497 1594))))
    (.fork (.fork (.fork (.leaf 11503 0) (.leaf 11519 0)) (.fork (.leaf 11527 0) (.leaf 11549 3454))) (.fork (.fork (.leaf 11551 0) (.leaf 11579 0)) (.fork (.leaf 11587 0) (.leaf 11593 975))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 11597 4267) (.leaf 11617 5688)) (.fork (.leaf 11621 5541) (.leaf 11633 3275))) (.fork (.fork (.leaf 11657 4820) (.leaf 11677 551)) (.fork (.leaf 11681 4556) (.leaf 11689 4654))))
    (.fork (.fork (.fork (.leaf 11699 0) (.leaf 11701 446)) (.fork (.leaf 11717 2374) (.leaf 11719 0))) (.fork (.fork (.leaf 11731 0) (.leaf 11743 0)) (.fork (.leaf 11777 5322) (.leaf 11779 0)))))
    (.fork (.fork (.fork (.fork (.leaf 11783 0) (.leaf 11789 4546)) (.fork (.leaf 11801 5608) (.leaf 11807 0))) (.fork (.fork (.leaf 11813 3014) (.leaf 11821 4071)) (.fork (.leaf 11827 0) (.leaf 11831 0))))
    (.fork (.fork (.fork (.leaf 11833 2739) (.leaf 11839 0)) (.fork (.leaf 11863 0) (.leaf 11867 0))) (.fork (.fork (.leaf 11887 0) (.leaf 11897 2947)) (.fork (.leaf 11903 0) (.fork (.leaf 11909 4051) (.leaf 11923 0)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 11927 0) (.leaf 11933 3792)) (.fork (.leaf 11939 0) (.leaf 11941 5530))) (.fork (.fork (.leaf 11953 2103) (.leaf 11959 0)) (.fork (.leaf 11969 3129) (.leaf 11971 0))))
    (.fork (.fork (.fork (.leaf 11981 1209) (.leaf 11987 0)) (.fork (.leaf 12007 0) (.leaf 12011 0))) (.fork (.fork (.leaf 12037 3417) (.leaf 12041 347)) (.fork (.leaf 12043 0) (.leaf 12049 2639)))))
    (.fork (.fork (.fork (.fork (.leaf 12071 0) (.leaf 12073 2181)) (.fork (.leaf 12097 1873) (.leaf 12101 110))) (.fork (.fork (.leaf 12107 0) (.leaf 12109 4073)) (.fork (.leaf 12113 3496) (.leaf 12119 0))))
    (.fork (.fork (.fork (.leaf 12143 0) (.leaf 12149 5191)) (.fork (.leaf 12157 706) (.leaf 12161 4993))) (.fork (.fork (.leaf 12163 0) (.leaf 12197 4718)) (.fork (.leaf 12203 0) (.leaf 12211 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 12227 0) (.leaf 12239 0)) (.fork (.leaf 12241 892) (.leaf 12251 0))) (.fork (.fork (.leaf 12253 2282) (.leaf 12263 0)) (.fork (.leaf 12269 1896) (.leaf 12277 4277))))
    (.fork (.fork (.fork (.leaf 12281 5521) (.leaf 12289 1479)) (.fork (.leaf 12301 248) (.leaf 12323 0))) (.fork (.fork (.leaf 12329 4162) (.leaf 12343 0)) (.fork (.leaf 12347 0) (.leaf 12373 3243)))))
    (.fork (.fork (.fork (.fork (.leaf 12377 3673) (.leaf 12379 0)) (.fork (.leaf 12391 0) (.leaf 12401 6076))) (.fork (.fork (.leaf 12409 1897) (.leaf 12413 4686)) (.fork (.leaf 12421 1231) (.leaf 12433 2567))))
    (.fork (.fork (.fork (.leaf 12437 3327) (.leaf 12451 0)) (.fork (.leaf 12457 5714) (.leaf 12473 1166))) (.fork (.fork (.leaf 12479 0) (.leaf 12487 0)) (.fork (.leaf 12491 0) (.fork (.leaf 12497 3965) (.leaf 12503 0))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 12511 0) (.leaf 12517 902)) (.fork (.leaf 12527 0) (.leaf 12539 0))) (.fork (.fork (.leaf 12541 2394) (.leaf 12547 0)) (.fork (.leaf 12553 4147) (.leaf 12569 5050))))
    (.fork (.fork (.fork (.leaf 12577 793) (.leaf 12583 0)) (.fork (.leaf 12589 6014) (.leaf 12601 6175))) (.fork (.fork (.leaf 12611 0) (.leaf 12613 1608)) (.fork (.leaf 12619 0) (.leaf 12637 5554)))))
    (.fork (.fork (.fork (.fork (.leaf 12641 159) (.leaf 12647 0)) (.fork (.leaf 12653 5093) (.leaf 12659 0))) (.fork (.fork (.leaf 12671 0) (.leaf 12689 2344)) (.fork (.leaf 12697 1720) (.leaf 12703 0))))
    (.fork (.fork (.fork (.leaf 12713 4881) (.leaf 12721 5730)) (.fork (.leaf 12739 0) (.leaf 12743 0))) (.fork (.fork (.leaf 12757 2287) (.leaf 12763 0)) (.fork (.leaf 12781 4690) (.leaf 12791 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 12799 0) (.leaf 12809 2177)) (.fork (.leaf 12821 2016) (.leaf 12823 0))) (.fork (.fork (.leaf 12829 6181) (.leaf 12841 4568)) (.fork (.leaf 12853 5639) (.leaf 12889 4416))))
    (.fork (.fork (.fork (.leaf 12893 3735) (.leaf 12899 0)) (.fork (.leaf 12907 0) (.leaf 12911 0))) (.fork (.fork (.leaf 12917 3778) (.leaf 12919 0)) (.fork (.leaf 12923 0) (.leaf 12941 2235)))))
    (.fork (.fork (.fork (.fork (.leaf 12953 1548) (.leaf 12959 0)) (.fork (.leaf 12967 0) (.leaf 12973 5157))) (.fork (.fork (.leaf 12979 0) (.leaf 12983 0)) (.fork (.leaf 13001 2907) (.leaf 13003 0))))
    (.fork (.fork (.fork (.leaf 13007 0) (.leaf 13009 2817)) (.fork (.leaf 13033 4224) (.leaf 13037 1914))) (.fork (.fork (.leaf 13043 0) (.leaf 13049 976)) (.fork (.leaf 13063 0) (.fork (.leaf 13093 5098) (.leaf 13099 0)))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 13103 0) (.leaf 13109 4455)) (.fork (.leaf 13121 6354) (.leaf 13127 0))) (.fork (.fork (.leaf 13147 0) (.leaf 13151 0)) (.fork (.leaf 13159 0) (.leaf 13163 0))))
    (.fork (.fork (.fork (.leaf 13171 0) (.leaf 13177 363)) (.fork (.leaf 13183 0) (.leaf 13187 0))) (.fork (.fork (.leaf 13217 2160) (.leaf 13219 0)) (.fork (.leaf 13229 6557) (.leaf 13241 3339)))))
    (.fork (.fork (.fork (.fork (.leaf 13249 928) (.leaf 13259 0)) (.fork (.leaf 13267 0) (.leaf 13291 0))) (.fork (.fork (.leaf 13297 2692) (.leaf 13309 1878)) (.fork (.leaf 13313 258) (.leaf 13327 0))))
    (.fork (.fork (.fork (.leaf 13331 0) (.leaf 13337 1189)) (.fork (.leaf 13339 0) (.leaf 13367 0))) (.fork (.fork (.leaf 13381 5070) (.leaf 13397 904)) (.fork (.leaf 13399 0) (.leaf 13411 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 13417 6579) (.leaf 13421 4785)) (.fork (.leaf 13441 4341) (.leaf 13451 0))) (.fork (.fork (.leaf 13457 116) (.leaf 13463 0)) (.fork (.leaf 13469 367) (.leaf 13477 5949))))
    (.fork (.fork (.fork (.leaf 13487 0) (.leaf 13499 0)) (.fork (.leaf 13513 626) (.leaf 13523 0))) (.fork (.fork (.leaf 13537 1517) (.leaf 13553 480)) (.fork (.leaf 13567 0) (.leaf 13577 2458)))))
    (.fork (.fork (.fork (.fork (.leaf 13591 0) (.leaf 13597 2169)) (.fork (.leaf 13613 165) (.leaf 13619 0))) (.fork (.fork (.leaf 13627 0) (.leaf 13633 2069)) (.fork (.leaf 13649 1005) (.leaf 13669 5927))))
    (.fork (.fork (.fork (.leaf 13679 0) (.leaf 13681 3656)) (.fork (.leaf 13687 0) (.leaf 13691 0))) (.fork (.fork (.leaf 13693 6788) (.leaf 13697 6309)) (.fork (.leaf 13709 5603) (.fork (.leaf 13711 0) (.leaf 13721 5625))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 13723 0) (.leaf 13729 262)) (.fork (.leaf 13751 0) (.leaf 13757 2418))) (.fork (.fork (.leaf 13759 0) (.leaf 13763 0)) (.fork (.leaf 13781 6389) (.leaf 13789 4125))))
    (.fork (.fork (.fork (.leaf 13799 0) (.leaf 13807 0)) (.fork (.leaf 13829 424) (.leaf 13831 0))) (.fork (.fork (.leaf 13841 2263) (.leaf 13859 0)) (.fork (.leaf 13873 2954) (.leaf 13877 6644)))))
    (.fork (.fork (.fork (.fork (.leaf 13879 0) (.leaf 13883 0)) (.fork (.leaf 13901 3747) (.leaf 13903 0))) (.fork (.fork (.leaf 13907 0) (.leaf 13913 373)) (.fork (.leaf 13921 3135) (.leaf 13931 0))))
    (.fork (.fork (.fork (.leaf 13933 4605) (.leaf 13963 0)) (.fork (.leaf 13967 0) (.leaf 13997 5779))) (.fork (.fork (.leaf 13999 0) (.leaf 14009 4507)) (.fork (.leaf 14011 0) (.leaf 14029 1092))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 14033 1446) (.leaf 14051 0)) (.fork (.leaf 14057 926) (.leaf 14071 0))) (.fork (.fork (.leaf 14081 6191) (.leaf 14083 0)) (.fork (.leaf 14087 0) (.leaf 14107 0))))
    (.fork (.fork (.fork (.leaf 14143 0) (.leaf 14149 6595)) (.fork (.leaf 14153 4629) (.leaf 14159 0))) (.fork (.fork (.leaf 14173 1938) (.leaf 14177 3574)) (.fork (.leaf 14197 2386) (.leaf 14207 0)))))
    (.fork (.fork (.fork (.fork (.leaf 14221 1622) (.leaf 14243 0)) (.fork (.leaf 14249 2230) (.leaf 14251 0))) (.fork (.fork (.leaf 14281 169) (.leaf 14293 5751)) (.fork (.leaf 14303 0) (.leaf 14321 1610))))
    (.fork (.fork (.fork (.leaf 14323 0) (.leaf 14327 0)) (.fork (.leaf 14341 6534) (.leaf 14347 0))) (.fork (.fork (.leaf 14369 6104) (.leaf 14387 0)) (.fork (.leaf 14389 5208) (.fork (.leaf 14401 120) (.leaf 14407 0)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 14411 0) (.leaf 14419 0)) (.fork (.leaf 14423 0) (.leaf 14431 0))) (.fork (.fork (.leaf 14437 5333) (.leaf 14447 0)) (.fork (.leaf 14449 2047) (.leaf 14461 770))))
    (.fork (.fork (.fork (.leaf 14479 0) (.leaf 14489 434)) (.fork (.leaf 14503 0) (.leaf 14519 0))) (.fork (.fork (.leaf 14533 4501) (.leaf 14537 4053)) (.fork (.leaf 14543 0) (.leaf 14549 4069)))))
    (.fork (.fork (.fork (.fork (.leaf 14551 0) (.leaf 14557 3748)) (.fork (.leaf 14561 734) (.leaf 14563 0))) (.fork (.fork (.leaf 14591 0) (.leaf 14593 4663)) (.fork (.leaf 14621 171) (.leaf 14627 0))))
    (.fork (.fork (.fork (.leaf 14629 1577) (.leaf 14633 5819)) (.fork (.leaf 14639 0) (.leaf 14653 4346))) (.fork (.fork (.leaf 14657 3634) (.leaf 14669 383)) (.fork (.leaf 14683 0) (.leaf 14699 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 14713 1383) (.leaf 14717 1249)) (.fork (.leaf 14723 0) (.leaf 14731 0))) (.fork (.fork (.leaf 14737 619) (.leaf 14741 1462)) (.fork (.leaf 14747 0) (.leaf 14753 4083))))
    (.fork (.fork (.fork (.leaf 14759 0) (.leaf 14767 0)) (.fork (.leaf 14771 0) (.leaf 14779 0))) (.fork (.fork (.leaf 14783 0) (.leaf 14797 272)) (.fork (.leaf 14813 3322) (.leaf 14821 2670)))))
    (.fork (.fork (.fork (.fork (.leaf 14827 0) (.leaf 14831 0)) (.fork (.leaf 14843 0) (.leaf 14851 0))) (.fork (.fork (.leaf 14867 0) (.leaf 14869 3116)) (.fork (.leaf 14879 0) (.leaf 14887 0))))
    (.fork (.fork (.fork (.leaf 14891 0) (.leaf 14897 6525)) (.fork (.leaf 14923 0) (.leaf 14929 5847))) (.fork (.fork (.leaf 14939 0) (.leaf 14947 0)) (.fork (.leaf 14951 0) (.fork (.leaf 14957 4657) (.leaf 14969 4932))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 14983 0) (.leaf 15013 3181)) (.fork (.leaf 15017 5097) (.leaf 15031 0))) (.fork (.fork (.leaf 15053 5799) (.leaf 15061 506)) (.fork (.leaf 15073 5336) (.leaf 15077 4009))))
    (.fork (.fork (.fork (.leaf 15083 0) (.leaf 15091 0)) (.fork (.leaf 15101 1943) (.leaf 15107 0))) (.fork (.fork (.leaf 15121 5905) (.leaf 15131 0)) (.fork (.leaf 15137 2218) (.leaf 15139 0)))))
    (.fork (.fork (.fork (.fork (.leaf 15149 3466) (.leaf 15161 4482)) (.fork (.leaf 15173 5348) (.leaf 15187 0))) (.fork (.fork (.leaf 15193 5682) (.leaf 15199 0)) (.fork (.leaf 15217 629) (.leaf 15227 0))))
    (.fork (.fork (.fork (.leaf 15233 7394) (.leaf 15241 3683)) (.fork (.leaf 15259 0) (.leaf 15263 0))) (.fork (.fork (.leaf 15269 7026) (.leaf 15271 0)) (.fork (.leaf 15277 618) (.leaf 15287 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 15289 4966) (.leaf 15299 0)) (.fork (.leaf 15307 0) (.leaf 15313 175))) (.fork (.fork (.leaf 15319 0) (.leaf 15329 5671)) (.fork (.leaf 15331 0) (.leaf 15349 3768))))
    (.fork (.fork (.fork (.leaf 15359 0) (.leaf 15361 3968)) (.fork (.leaf 15373 2811) (.leaf 15377 124))) (.fork (.fork (.leaf 15383 0) (.leaf 15391 0)) (.fork (.leaf 15401 3105) (.leaf 15413 6696)))))
    (.fork (.fork (.fork (.fork (.leaf 15427 0) (.leaf 15439 0)) (.fork (.leaf 15443 0) (.leaf 15451 0))) (.fork (.fork (.leaf 15461 4521) (.leaf 15467 0)) (.fork (.leaf 15473 6846) (.leaf 15493 7348))))
    (.fork (.fork (.fork (.leaf 15497 5624) (.leaf 15511 0)) (.fork (.leaf 15527 0) (.leaf 15541 514))) (.fork (.fork (.leaf 15551 0) (.leaf 15559 0)) (.fork (.leaf 15569 7645) (.fork (.leaf 15581 5808) (.leaf 15583 0))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 15601 4152) (.leaf 15607 0)) (.fork (.leaf 15619 0) (.leaf 15629 7752))) (.fork (.fork (.leaf 15641 3879) (.leaf 15643 0)) (.fork (.leaf 15647 0) (.leaf 15649 2533))))
    (.fork (.fork (.fork (.leaf 15661 2631) (.leaf 15667 0)) (.fork (.leaf 15671 0) (.leaf 15679 0))) (.fork (.fork (.leaf 15683 0) (.leaf 15727 0)) (.fork (.leaf 15731 0) (.leaf 15733 1079)))))
    (.fork (.fork (.fork (.fork (.leaf 15737 1650) (.leaf 15739 0)) (.fork (.leaf 15749 3648) (.leaf 15761 397))) (.fork (.fork (.leaf 15767 0) (.leaf 15773 1470)) (.fork (.leaf 15787 0) (.leaf 15791 0))))
    (.fork (.fork (.fork (.leaf 15797 4178) (.leaf 15803 0)) (.fork (.leaf 15809 6520) (.leaf 15817 7526))) (.fork (.fork (.leaf 15823 0) (.leaf 15859 0)) (.fork (.leaf 15877 126) (.leaf 15881 4955))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 15887 0) (.leaf 15889 735)) (.fork (.leaf 15901 3155) (.leaf 15907 0))) (.fork (.fork (.leaf 15913 2846) (.leaf 15919 0)) (.fork (.leaf 15923 0) (.leaf 15937 4873))))
    (.fork (.fork (.fork (.leaf 15959 0) (.leaf 15971 0)) (.fork (.leaf 15973 4844) (.leaf 15991 0))) (.fork (.fork (.leaf 16001 645) (.leaf 16007 0)) (.fork (.leaf 16033 6449) (.leaf 16057 3461)))))
    (.fork (.fork (.fork (.fork (.leaf 16061 3589) (.leaf 16063 0)) (.fork (.leaf 16067 0) (.leaf 16069 1022))) (.fork (.fork (.leaf 16073 1653) (.leaf 16087 0)) (.fork (.leaf 16091 0) (.leaf 16097 6222))))
    (.fork (.fork (.fork (.leaf 16103 0) (.leaf 16111 0)) (.fork (.leaf 16127 0) (.leaf 16139 0))) (.fork (.fork (.leaf 16141 6877) (.leaf 16183 0)) (.fork (.leaf 16187 0) (.fork (.leaf 16189 969) (.leaf 16193 2040))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 16217 6147) (.leaf 16223 0)) (.fork (.leaf 16229 4856) (.leaf 16231 0))) (.fork (.fork (.leaf 16249 7177) (.leaf 16253 4396)) (.fork (.leaf 16267 0) (.leaf 16273 6791))))
    (.fork (.fork (.fork (.leaf 16301 3130) (.leaf 16319 0)) (.fork (.leaf 16333 7847) (.leaf 16339 0))) (.fork (.fork (.leaf 16349 3972) (.leaf 16361 5549)) (.fork (.leaf 16363 0) (.leaf 16369 4636)))))
    (.fork (.fork (.fork (.fork (.leaf 16381 181) (.leaf 16411 0)) (.fork (.leaf 16417 3846) (.leaf 16421 3629))) (.fork (.fork (.leaf 16427 0) (.leaf 16433 7061)) (.fork (.leaf 16447 0) (.leaf 16451 0))))
    (.fork (.fork (.fork (.leaf 16453 907) (.leaf 16477 4191)) (.fork (.leaf 16481 2699) (.leaf 16487 0))) (.fork (.fork (.leaf 16493 2187) (.leaf 16519 0)) (.fork (.leaf 16529 2473) (.leaf 16547 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 16553 7630) (.leaf 16561 3477)) (.fork (.leaf 16567 0) (.leaf 16573 7411))) (.fork (.fork (.leaf 16603 0) (.leaf 16607 0)) (.fork (.leaf 16619 0) (.leaf 16631 0))))
    (.fork (.fork (.fork (.leaf 16633 8084) (.leaf 16649 5727)) (.fork (.leaf 16651 0) (.leaf 16657 4132))) (.fork (.fork (.leaf 16661 7000) (.leaf 16673 1954)) (.fork (.leaf 16691 0) (.leaf 16693 5349)))))
    (.fork (.fork (.fork (.fork (.leaf 16699 0) (.leaf 16703 0)) (.fork (.leaf 16729 5440) (.leaf 16741 1687))) (.fork (.fork (.leaf 16747 0) (.leaf 16759 0)) (.fork (.leaf 16763 0) (.leaf 16787 0))))
    (.fork (.fork (.fork (.leaf 16811 0) (.leaf 16823 0)) (.fork (.leaf 16829 2575) (.leaf 16831 0))) (.fork (.fork (.leaf 16843 0) (.leaf 16871 0)) (.fork (.leaf 16879 0) (.fork (.leaf 16883 0) (.leaf 16889 7937)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 16901 130) (.leaf 16903 0)) (.fork (.leaf 16921 7987) (.leaf 16927 0))) (.fork (.fork (.leaf 16931 0) (.leaf 16937 8323)) (.fork (.leaf 16943 0) (.leaf 16963 0))))
    (.fork (.fork (.fork (.leaf 16979 0) (.leaf 16981 3788)) (.fork (.leaf 16987 0) (.leaf 16993 5821))) (.fork (.fork (.leaf 17011 0) (.leaf 17021 7725)) (.fork (.leaf 17027 0) (.leaf 17029 7375)))))
    (.fork (.fork (.fork (.fork (.leaf 17033 761) (.leaf 17041 7662)) (.fork (.leaf 17047 0) (.leaf 17053 292))) (.fork (.fork (.leaf 17077 1579) (.leaf 17093 1821)) (.fork (.leaf 17099 0) (.leaf 17107 0))))
    (.fork (.fork (.fork (.leaf 17117 5644) (.leaf 17123 0)) (.fork (.leaf 17137 7318) (.leaf 17159 0))) (.fork (.fork (.leaf 17167 0) (.leaf 17183 0)) (.fork (.leaf 17189 3041) (.leaf 17191 0))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 17203 0) (.leaf 17207 0)) (.fork (.leaf 17209 6167) (.leaf 17231 0))) (.fork (.fork (.leaf 17239 0) (.leaf 17257 1026)) (.fork (.leaf 17291 0) (.leaf 17293 7291))))
    (.fork (.fork (.fork (.leaf 17299 0) (.leaf 17317 671)) (.fork (.leaf 17321 1355) (.leaf 17327 0))) (.fork (.fork (.leaf 17333 8245) (.leaf 17341 4135)) (.fork (.leaf 17351 0) (.leaf 17359 0)))))
    (.fork (.fork (.fork (.fork (.leaf 17377 1503) (.leaf 17383 0)) (.fork (.leaf 17387 0) (.leaf 17389 417))) (.fork (.fork (.leaf 17393 769) (.leaf 17401 1544)) (.fork (.leaf 17417 5451) (.leaf 17419 0))))
    (.fork (.fork (.fork (.leaf 17431 0) (.leaf 17443 0)) (.fork (.leaf 17449 7006) (.leaf 17467 0))) (.fork (.fork (.leaf 17471 0) (.leaf 17477 8408)) (.fork (.leaf 17483 0) (.fork (.leaf 17489 5892) (.leaf 17491 0))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 17497 3462) (.leaf 17509 2528)) (.fork (.leaf 17519 0) (.leaf 17539 0))) (.fork (.fork (.leaf 17551 0) (.leaf 17569 4040)) (.fork (.leaf 17573 1384) (.leaf 17579 0))))
    (.fork (.fork (.fork (.leaf 17581 8256) (.leaf 17597 4705)) (.fork (.leaf 17599 0) (.leaf 17609 1513))) (.fork (.fork (.leaf 17623 0) (.leaf 17627 0)) (.fork (.leaf 17657 5345) (.leaf 17659 0)))))
    (.fork (.fork (.fork (.fork (.leaf 17669 3283) (.leaf 17681 3810)) (.fork (.leaf 17683 0) (.leaf 17707 0))) (.fork (.fork (.leaf 17713 4160) (.leaf 17729 7538)) (.fork (.leaf 17737 8124) (.leaf 17747 0))))
    (.fork (.fork (.fork (.leaf 17749 5410) (.leaf 17761 298)) (.fork (.leaf 17783 0) (.leaf 17789 5350))) (.fork (.fork (.leaf 17791 0) (.leaf 17807 0)) (.fork (.leaf 17827 0) (.leaf 17837 681))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf 17839 0) (.leaf 17851 0)) (.fork (.leaf 17863 0) (.leaf 17881 8791))) (.fork (.fork (.leaf 17891 0) (.leaf 17903 0)) (.fork (.leaf 17909 7487) (.leaf 17911 0))))
    (.fork (.fork (.fork (.leaf 17921 1612) (.leaf 17923 0)) (.fork (.leaf 17929 1865) (.leaf 17939 0))) (.fork (.fork (.leaf 17957 134) (.leaf 17959 0)) (.fork (.leaf 17971 0) (.leaf 17977 2465)))))
    (.fork (.fork (.fork (.fork (.leaf 17981 3623) (.leaf 17987 0)) (.fork (.leaf 17989 8718) (.leaf 18013 5011))) (.fork (.fork (.leaf 18041 1909) (.leaf 18043 0)) (.fork (.leaf 18047 0) (.leaf 18049 5059))))
    (.fork (.fork (.fork (.leaf 18059 0) (.leaf 18061 6618)) (.fork (.leaf 18077 8229) (.leaf 18089 2720))) (.fork (.fork (.leaf 18097 3097) (.leaf 18119 0)) (.fork (.leaf 18121 8910) (.fork (.leaf 18127 0) (.leaf 18131 0)))))))))))))

def clean (g : ℕ) :=
  let M := (1 <<< g) - 1
  M ^^^ (M &&& (1 ||| table.block g))

def pop (w : ℕ) := ((List.range 16).map (fun r => classWord w 802 r % 65535)).sum

def atMost (w k : ℕ) := pop (w % (1 <<< (k+1)))

def scan (g t : ℕ) : Bool :=
  let w := clean g
  (g<12820) && (g%2 == 1) && (List.range (g / 256 + 1)).all fun j =>
    t ≤ atMost w (128*j) + atMost w (g-1-128*j-128)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem mass_ok : table.mass % prodOddTree 14 1 9065 = 0 := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem audit_ok : table.audit = true := by decide +kernel

private theorem stripe_hit (q b : ℕ) (hq : 0 < q) (hb : b < 12820) :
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

private theorem strike_hit {q r g b : ℕ} (hp : Nat.Prime q) (hb : b < 12820)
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

private theorem blocks {q g b : ℕ} (hp : Nat.Prime q) (hb : b < 12820)
    (hd : q ∣ g^2+b^2) (t : Book) (valid : t.audit = true) (div : q ∣ t.mass) :
    (t.block g).testBit b = true := by
  induction t with
  | leaf p r =>
    have eq := hp.dvd_of_dvd_pow (m:=p) (n:=18131/(p-1)) div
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

private theorem survives {g b : ℕ} (hg : g < 12820) (hb : b ∈ B g)
    (q : ℕ) (hp : q.Prime) (odd : q ≠ 2) (sq : q^2 ≤ 2*g^2) : ¬ q ∣ g^2+b^2 := by
  intro hd
  have low : q ≤ 18131 := by
    nlinarith [Nat.mul_self_le_mul_self (show g ≤ 12819 by omega)]
  have ht := blocks hp ((legs hb).2.trans hg) hd table audit_ok
      (dvd_trans (prime_dvd_oddProd hp odd low) (Nat.dvd_iff_mod_eq_zero.mpr mass_ok))
  have h := in_B.mp hb
  rw [clean,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,ht] at h
  simp at h

private theorem counted {g : ℕ} (hg : g < 12820) (k : ℕ) :
    atMost (clean g) k = ((B g).filter (fun b => b ≤ k)).card := by
  let S := (B g).filter (fun b => b ≤ k)
  have sm : S.card < 65535 := by
    have h : S ⊆ range g := (filter_subset _ _).trans (filter_subset _ _)
    exact (card_le_card h).trans_lt (by rw [card_range]; omega)
  have cap : ∀ i∈S, i<16*802 := by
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
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨hg,odd⟩,rows⟩ := ok
  have bound (a d : ℕ) (short : a ≤ d) (together : g ≤ a+d) :
      t ≤ ((B g).filter (fun b => b ≤ a)).card + ((B g).filter (fun b => b ≤ d)).card := by
    let j := min a (g/2) / 128
    have hj : j < g/256+1 := by unfold j; omega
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
  (List.range 198).all fun i =>
    let X := 5700 + 36*i
    let Y := min 12820 (X+35)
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
    (budget : enough L = true) {n : ℕ} (hn : 5700 ≤ n) (hi : n ≤ 12820)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  let _ : NeZero n := ⟨by omega⟩
  let i := (n-5700)/36
  let X := 5700 + 36*i
  let Y := min 12820 (X+35)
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
      g < X ∧ g < 12820 ∧ g%2=1 ∧ ∃ t, scan g t = true ∧ fl g = gain Y (g,t) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    have ok := valid r (sub.subset hr)
    have lk : r.1 < 12820 ∧ r.1 % 2 = 1 := by
      simp only [scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      exact ok.1
    exact ⟨of_decide_eq_true (List.mem_filter.mp hr).2,lk.1,lk.2,r.2,ok,fl_eq r hr⟩
  have more : 3*Y < ∑ g ∈ G, fl g := by
    have limit : i ∈ List.range 198 := List.mem_range.mpr (by dsimp [i]; omega)
    have h : 3*Y < (R.map (gain Y)).sum := of_decide_eq_true (List.all_eq_true.mp budget i limit)
    dsimp only [G]
    rw [List.sum_toFinset _ nodup,List.map_map]
    have e : R.map ((fun g => fl g) ∘ Prod.fst) = R.map (gain Y) :=
      List.map_congr_left (fun r hr => fl_eq r hr)
    rw [e]
    exact h
  obtain ⟨x,s,hleg,hmore⟩ := H2IntervalCertificate.sieved_interval x0 lo high G B fl
    (fun g hg => (has g hg).1) (fun g hg => (has g hg).2.2.1)
    (fun _ _ _ hb => legs hb) (fun g hg _ hb => survives (has g hg).2.1 hb)
    (by
      intro g hg k hk
      obtain ⟨gx,_,_,t,ok,he⟩ := has g hg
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

private def rows0 : List (ℕ × ℕ) := [(5695,1232),(5675,1200),(5645,1153),(5525,1364),(5615,1150),(5665,1031),(5585,1162),(5605,1087),(5575,1146),(5699,894),(5693,888),(5689,892),(5671,891),(5683,863),(5681,864),(5635,955),(5545,1123),(5659,890),(5669,869),(5655,897)]
private def rows1 : List (ℕ × ℕ) := [(5627,946),(5735,1185),(5725,1174),(5765,1232),(5785,1332),(5795,1126),(5825,1211),(5815,1194),(5855,1207),(5875,1155),(5905,1231),(5915,1147),(5945,1312),(5935,1259),(5965,1219),(5975,1187),(6005,1212),(5995,1140),(6019,1026),(6035,1348)]
private def rows2 : List (ℕ × ℕ) := [(6025,1232),(6085,1269),(6095,1245),(6065,1201),(6115,1248),(6125,1076),(6155,1272),(6145,1287),(6175,1311),(6185,1270),(6205,1362),(6235,1259),(6275,1302),(6245,1269),(6305,1428),(6295,1308),(6335,1105),(6325,1086),(6355,1303),(6365,1242)]
private def rows3 : List (ℕ × ℕ) := [(6415,1343),(6395,1309),(6455,1325),(6425,1356),(6485,1292),(6445,1307),(6515,1341),(6505,1353),(6535,1322),(6545,1097),(6565,1478),(6595,1366),(6625,1399),(6635,1339),(6665,1275),(6605,1389),(6695,1446),(6655,1220),(6715,1431),(6725,1342)]
private def rows4 : List (ℕ × ℕ) := [(6775,1367),(6745,1268),(6815,1419),(6805,1409),(6845,1403),(6835,1352),(6865,1377),(6875,1245),(6905,1414),(6895,1248),(6955,1523),(6995,1439),(6925,1421),(7015,1426),(7025,1400),(7055,1495),(7045,1458),(7085,1577),(7075,1436),(7135,1439)]
private def rows5 : List (ℕ × ℕ) := [(7115,1414),(7165,1431),(7195,1435),(7205,1337),(7225,1585),(7235,1483),(7265,1493),(7255,1504),(7295,1486),(7345,1609),(7355,1471),(7375,1438),(7325,1472),(7415,1486),(7405,1470),(7445,1498),(7475,1595),(7495,1501),(7465,1521),(7535,1380)]
private def rows6 : List (ℕ × ℕ) := [(7565,1624),(7585,1567),(7555,1570),(7625,1548),(7615,1530),(7675,1527),(7655,1541),(7715,1564),(7745,1525),(7735,1527),(7765,1566),(7775,1521),(7795,1530),(7855,1573),(7835,1582),(7895,1594),(7865,1579),(7925,1576),(7955,1588),(7915,1584)]
private def rows7 : List (ℕ × ℕ) := [(7985,1601),(7975,1509),(8035,1597),(8075,1654),(8065,1621),(8105,1611),(8125,1796),(8135,1608),(8165,1550),(8177,1492),(8215,1623),(8245,1797),(8255,1763),(8285,1639),(8315,1679),(8275,1633),(8345,1692),(8375,1655),(8395,1605),(8425,1661)]
private def rows8 : List (ℕ × ℕ) := [(8405,1680),(8465,1695),(8495,1690),(8485,1704),(8515,1891),(8555,1737),(8545,1677),(8585,1820),(8605,1729),(8615,1691),(8675,1734),(8705,1762),(8695,1761),(8755,1797),(8795,1771),(8825,1757),(8815,1759),(8845,1832),(8875,1764),(8885,1731)]
private def rows9 : List (ℕ × ℕ) := [(8905,1937),(8975,1724),(8935,1769),(9005,1743),(9035,1888),(9025,1728),(9055,1821),(9095,1878),(9115,1805),(9155,1846),(9175,1828),(9215,1753),(9125,1853),(9235,1842),(9265,1967),(9295,1855),(9325,1847),(9365,1837),(9395,1863),(9385,1832)]
private def rows10 : List (ℕ × ℕ) := [(9425,2108),(9475,1897),(9505,1847),(9445,1878),(9535,1873),(9575,1900),(9605,2036),(9565,1882),(9655,1941),(9685,2114),(9715,1970),(9725,1906),(9745,1976),(9775,1951),(9815,2074),(9805,2010),(9865,1954),(9895,1920),(9925,1987),(9935,1907)]
private def rows11 : List (ℕ × ℕ) := [(9965,1954),(10015,1940),(10055,1984),(10075,2103),(10085,1982),(10105,1925),(10145,2003),(10195,1992),(10205,2200),(10225,2040),(10265,2013),(10295,2040),(10315,2028),(10375,1990),(10345,2001),(10415,2033),(10445,2048),(10475,2017),(10495,2106),(10435,2022)]
private def rows12 : List (ℕ × ℕ) := [(10555,2082),(10595,2211),(10625,2166),(10655,2082),(10645,2089),(10685,2031),(10705,2111),(10775,2110),(10795,2211),(10805,2086),(10825,2098),(10855,2312),(10915,2103),(10865,2194),(10985,2326),(11015,2115),(10975,2155),(11045,2132),(11075,2138),(11135,2303)]
private def rows13 : List (ℕ × ℕ) := [(11125,2190),(11195,2201),(11185,2160),(11225,2168),(11245,2385),(11285,2306),(11335,2225),(11365,2182),(11405,2250),(11395,2192),(11455,2292),(11485,2243),(11525,2190),(11545,2264),(11575,2223),(11635,2424),(11645,2410),(11705,2256),(11695,2238),(11735,2243)]
private def rows14 : List (ℕ × ℕ) := [(11765,2516),(11815,2408),(11855,2325),(11885,2226),(11915,2299),(11945,2297),(11995,2332),(12025,2629),(12035,2411),(12095,2385),(12125,2355),(12155,2474),(12185,2378),(12205,2320),(12235,2370),(12275,2303),(12295,2336),(12325,2639),(12395,2414),(12415,2617)]
private def rows15 : List (ℕ × ℕ) := [(12455,2392),(12475,2414),(12505,2506),(12545,2626),(12605,2392),(12625,2428),(12665,2569),(12715,2439),(12755,2435),(12785,2447)]

private def allRows := ((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ rows7))) ++ (((rows8 ++ rows9) ++ (rows10 ++ rows11)) ++ ((rows12 ++ rows13) ++ (rows14 ++ rows15))))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem distinct_rows : (allRows.map Prod.fst).Nodup := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem enough_gain : enough allRows = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem confirmed : Valid allRows :=
  (join _ _
    (join _ _
    (join _ _
    (join _ _
    (rowList rows0 (by decide +kernel))
    (rowList rows1 (by decide +kernel)))
    (join _ _
    (rowList rows2 (by decide +kernel))
    (rowList rows3 (by decide +kernel))))
    (join _ _
    (join _ _
    (rowList rows4 (by decide +kernel))
    (rowList rows5 (by decide +kernel)))
    (join _ _
    (rowList rows6 (by decide +kernel))
    (rowList rows7 (by decide +kernel)))))
    (join _ _
    (join _ _
    (join _ _
    (rowList rows8 (by decide +kernel))
    (rowList rows9 (by decide +kernel)))
    (join _ _
    (rowList rows10 (by decide +kernel))
    (rowList rows11 (by decide +kernel))))
    (join _ _
    (join _ _
    (rowList rows12 (by decide +kernel))
    (rowList rows13 (by decide +kernel)))
    (join _ _
    (rowList rows14 (by decide +kernel))
    (rowList rows15 (by decide +kernel))))))

/-- Even order is allowed as well. A legal exchange in row zero introduces at
least four distinct lengths absent from the original half-turn board. -/
theorem long_row_exchange {n : ℕ} (lo : 5700 ≤ n) (hi : n ≤ 12820)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (OMAHalfTurnPrice.colors (p * Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card :=
  allBoards allRows confirmed distinct_rows enough_gain lo hi p turn

end RookSweep
end

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro n _ lo hi p hp
  exact RookSweep.long_row_exchange lo hi p hp
