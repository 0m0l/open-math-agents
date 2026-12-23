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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @mathceo
noncomputable section
/- Finite incidence argument for the half-turn problem.
   Geometry is an explicit input: this file does not assert the four-gain conjecture. -/
namespace H2Counting

open Finset

variable {X A C : Type*} [LinearOrder A] [DecidableEq C]

def pairs (a : Finset A) := (a ×ˢ a).filter (fun p => p.1 < p.2)

def ties (a : Finset A) (f : A → C) :=
  (pairs a).filter (fun p => f p.1 = f p.2)

theorem distinct_plus_ties (a : Finset A) (f : A → C) :
    a.card ≤ (a.image f).card + (ties a f).card := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert x a hx ih =>
    have mono : ties a f ⊆ ties (insert x a) f := by
      intro p h
      simp only [ties, pairs, mem_filter, mem_product, mem_insert] at *
      exact ⟨⟨⟨Or.inr h.1.1.1, Or.inr h.1.1.2⟩, h.1.2⟩, h.2⟩
    rw [card_insert_of_notMem hx, image_insert]
    by_cases ex : f x ∈ a.image f
    · rw [insert_eq_of_mem ex]
      obtain ⟨y, hy, eq⟩ := mem_image.mp ex
      have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
      have strict : ties a f ⊂ ties (insert x a) f := by
        refine ⟨mono, ?_⟩
        intro sub
        rcases lt_or_gt_of_ne hxy with lt | gt
        · have h := sub (show (x,y) ∈ ties (insert x a) f by simp [ties, pairs, lt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
        · have h := sub (show (y,x) ∈ ties (insert x a) f by simp [ties, pairs, gt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      have := card_lt_card strict
      omega
    · rw [card_insert_of_notMem ex]
      have := card_le_card mono
      omega

private theorem count_by_columns {Y : Type*} (s : Finset X) (t : Finset Y)
    (p : X → Y → Prop) [DecidableRel' : ∀ x y, Decidable (p x y)]
    (b : ℕ) (cap : ∀ y ∈ t, (s.filter (fun x => p x y)).card ≤ b) :
    ∑ x ∈ s, (t.filter (p x)).card ≤ t.card * b := by
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, if p x y then 1 else 0 := by simp
    _ = ∑ y ∈ t, (s.filter (fun x => p x y)).card := by rw [sum_comm]; simp
    _ ≤ ∑ _y ∈ t, b := sum_le_sum cap
    _ = _ := by simp

/-- At a candidate cell x, f x gives the color of each anchor.
    A fixed anchor sees any one old color at most B times. A fixed pair
    of anchors ties at most L times. The budget forces four fresh colors. -/
theorem exists_four (s : Finset X) (a : Finset A) (old : Finset C)
    (f : X → A → C) (B L : ℕ)
    (circle : ∀ i ∈ a, ∀ c ∈ old, (s.filter (fun x => f x i = c)).card ≤ B)
    (line : ∀ p ∈ pairs a, (s.filter (fun x => f x p.1 = f x p.2)).card ≤ L)
    (budget : 3 * s.card + a.card * (old.card * B) + a.card.choose 2 * L < a.card * s.card) :
    ∃ x ∈ s, 4 ≤ (a.image (f x) \ old).card := by
  have oldCap (i : A) (hi : i ∈ a) :
      (s.filter (fun x => f x i ∈ old)).card ≤ old.card * B := by
    rw [← sum_card_fiberwise_eq_card_filter s old (fun x => f x i)]
    exact (sum_le_sum (circle i hi)).trans (by simp)
  have totalOld := count_by_columns s a (fun x i => f x i ∈ old) (old.card * B) oldCap
  have totalTies : ∑ x ∈ s, (ties a (f x)).card ≤ a.card.choose 2 * L := by
    have h := count_by_columns s (pairs a) (fun x p => f x p.1 = f x p.2) L line
    rw [show (pairs a).card = a.card.choose 2 from card_product_filter_lt] at h
    exact h
  by_contra! bad
  have one (x : X) (hx : x ∈ s) :
      a.card ≤ 3 + (a.filter (fun i => f x i ∈ old)).card + (ties a (f x)).card := by
    have hsub : a.image (f x) ∩ old ⊆ (a.filter (fun i => f x i ∈ old)).image (f x) := by
      intro c hc
      obtain ⟨hmem, hold⟩ := mem_inter.mp hc
      obtain ⟨i, hi, eq⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, eq.symm ▸ hold⟩, eq⟩
    have hm := (card_le_card hsub).trans card_image_le
    have he := card_sdiff_add_card_inter (a.image (f x)) old
    have hd := distinct_plus_ties a (f x)
    have hb := bad x hx
    omega
  have tot := sum_le_sum one
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    Nat.mul_comm s.card a.card, Nat.mul_comm s.card 3] at tot
  omega

end H2Counting
end

noncomputable section
namespace H2Bridge

open Finset H2Counting

def colors {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

def view {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (i : Fin n) : ℤ :=
  ((p.1 : ℤ) - i)^2 + ((σ p.2 : ℤ) - σ i)^2

/-- Two different anchors can tie at most once in each candidate row. -/
theorem bisector_unique {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y z i j : Fin n}
    (hne : i ≠ j) (h : view σ (x,y) i = view σ (x,y) j)
    (h' : view σ (x,z) i = view σ (x,z) j) : y = z := by
  dsimp only [view] at h h'
  have eq : ((σ y : ℤ) - σ z) * ((σ i : ℤ) - σ j) = 0 := by
    nlinarith only [h, h']
  rcases mul_eq_zero.mp eq with e | e
  · apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)
  · apply False.elim
    apply hne
    apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)

theorem bisector_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Finset (Fin n × Fin n)) {i j : Fin n} (hne : i ≠ j) :
    (s.filter (fun p => view σ p i = view σ p j)).card ≤ (s.image Prod.fst).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact mem_image_of_mem _ (mem_filter.mp hp).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hq he
    change x = x' at he
    subst x'
    exact Prod.ext rfl (bisector_unique σ hne (mem_filter.mp hp).2 (mem_filter.mp hq).2)

/-- The hypotheses still to be instantiated by the geometry. A cell (x,σ y)
    is encoded by (x,y). Only old colors seen from the candidate cells matter. -/
def certificate {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (s : Finset (Fin n × Fin n)) (a : Finset (Fin n)) (old : Finset ℤ) (B L : ℕ),
    (∀ p ∈ s, p.1 ≠ p.2 ∧
      (∀ i : Fin n, (i = p.1 ∨ i = p.2) → ¬ (i.rev = p.1 ∨ i.rev = p.2))) ∧
    (∀ p ∈ s, ∀ i ∈ a, i ≠ p.1 ∧ i ≠ p.2) ∧
    (∀ p ∈ s, ∀ i ∈ a, view σ p i ∈ colors σ → view σ p i ∈ old) ∧
    (∀ i ∈ a, ∀ c ∈ old, (s.filter (fun p => view σ p i = c)).card ≤ B) ∧
    (s.image Prod.fst).card ≤ L ∧
    3 * s.card + a.card * (old.card * B) + a.card.choose 2 * L < a.card * s.card

theorem visible {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y i : Fin n)
    (hx : i ≠ x) (hy : i ≠ y) :
    view σ (x,y) i ∈ colors (σ * Equiv.swap x y) := by
  have e : (σ * Equiv.swap x y) i = σ i := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
  have ex : (σ * Equiv.swap x y) x = σ y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  apply mem_image.mpr
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨(i,x), by simp [h], ?_⟩
    dsimp only [view]
    rw [e, ex]
    ring
  · refine ⟨(x,i), by simp [h], ?_⟩
    dsimp only [view]
    rw [ex, e]

theorem certified_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : certificate σ) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨s, a, old, B, L, good, fixed, cover, circle, line, budget⟩ := h
  have tiesCap (ij : Fin n × Fin n) (hij : ij ∈ pairs a) :
      (s.filter (fun p => view σ p ij.1 = view σ p ij.2)).card ≤ L :=
    (bisector_bound σ s (mem_filter.mp hij).2.ne).trans line
  obtain ⟨⟨x,y⟩, hv, gain⟩ := exists_four s a old (view σ) B L circle tiesCap budget
  refine ⟨x, y, (good _ hv).1, (good _ hv).2, gain.trans (card_le_card ?_)⟩
  intro c hc
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  obtain ⟨hx, hy⟩ := fixed _ hv i hi
  exact mem_sdiff.mpr ⟨visible σ x y i hx hy, fun hold => hn (cover _ hv i hi hold)⟩

/-- This is an implication, not an unconditional proof of the target. -/
theorem to_submitted_step
    (geometry : ∀ n : ℕ, 6 ≤ n → ∀ σ : Equiv.Perm (Fin n),
      Fin.revPerm * σ * Fin.revPerm = σ → certificate σ) :
    OMA.R_oeis_a320574_R1_H2_R1.H2 := by
  intro n hn σ hσ
  exact certified_swap σ (geometry n hn σ hσ)

end H2Bridge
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
namespace OMAHalfTurnPrice

open Finset OMA.S_oeis_a320574

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (n : ℕ) : Finset (Edge n) := univ.filter fun e => e.1 < e.2

def gap {n : ℕ} (i j : Fin n) : ℕ := (i.val-j.val) + (j.val-i.val)

def label {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

def colors {n : ℕ} (p : Equiv.Perm (Fin n)) := (edges n).image (label p)

/-- The extra copy of an antipodal edge pays for its singleton half-turn orbit. -/
def rowFee {n : ℕ} (w : ℕ → ℕ) (e : Edge n) : ℕ :=
  if e.1.val + e.2.val + 1 = n then 2 * w (gap e.1 e.2) else w (gap e.1 e.2)

def rowBudget (n : ℕ) (w : ℕ → ℕ) := ∑ e : Edge n, rowFee w e

private def cost {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) (e : Edge n) :=
  rowFee w e + rowFee w (p e.1, p e.2)

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have a := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at a
  simpa only [Fin.rev_rev] using a.symm

private theorem opposite {n : ℕ} (i j : Fin n) :
    i.val + j.val + 1 = n ↔ j = i.rev := by
  rw [Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  omega

private theorem gap_rev {n : ℕ} (i j : Fin n) : gap j.rev i.rev = gap i j := by
  unfold gap
  rw [Fin.val_rev, Fin.val_rev]
  have := i.isLt
  have := j.isLt
  omega

private theorem fee_swap {n : ℕ} (w : ℕ → ℕ) (i j : Fin n) :
    rowFee w (j,i) = rowFee w (i,j) := by simp [rowFee, gap, Nat.add_comm]

private theorem fee_rev {n : ℕ} (w : ℕ → ℕ) (i j : Fin n) :
    rowFee w (j.rev,i.rev) = rowFee w (i,j) := by
  simp only [rowFee, gap_rev, opposite, Fin.rev_rev]
  by_cases h : j = i.rev <;> simp [h, eq_comm]

private theorem label_rev {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i j : Fin n) :
    label p (j.rev,i.rev) = label p (i,j) := by
  have rev (a : Fin n) : ((a.rev : ℕ) : ℤ) = (n : ℤ) - 1 - a := by
    have := a.isLt
    rw [Fin.val_rev]
    omega
  simp only [label, commutes h, rev]
  ring

private theorem oriented_budget {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) :
    (∑ e ∈ edges n, cost p w e) ≤ rowBudget n w := by
  let E := edges n
  let R := E.image Prod.swap
  have dis : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro e he hr
    obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp he).2.not_gt (mem_filter.mp h).2
  have same : (∑ e ∈ R, cost p w e) = ∑ e ∈ E, cost p w e := by
    rw [show R = E.image Prod.swap from rfl, sum_image (fun _ _ _ _ eq => Prod.swap_injective eq)]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    simp only [cost, Prod.swap, fee_swap w j i, fee_swap w (p j) (p i)]
  have le : (∑ e ∈ E ∪ R, cost p w e) ≤ ∑ e : Edge n, cost p w e :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_union dis, same] at le
  have perm := (p.prodCongr p).sum_comp (rowFee w)
  change (∑ e : Edge n, rowFee w (p e.1,p e.2)) = rowBudget n w at perm
  simp only [cost, sum_add_distrib, perm] at le
  change (∑ e ∈ E, (rowFee w e + rowFee w (p e.1,p e.2))) ≤ rowBudget n w
  rw [sum_add_distrib]
  change _ ≤ (∑ e : Edge n, rowFee w e) + rowBudget n w at le
  unfold rowBudget at *
  omega

/-- Sum of the prices of distinct distances in the actual OMA board.
The kernel checks the budget uniformly in the board size and all weights. -/
theorem price_bound {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin.revPerm * p * Fin.revPerm = p) (w : ℕ → ℕ) (price : ℤ → ℕ)
    (valid : ∀ i j : Fin n, i < j →
      price (label p (i,j)) ≤ w (gap i j) + w (gap (p i) (p j))) :
    2 * (∑ d ∈ colors p, price d) ≤ rowBudget n w := by
  have paid (d : ℤ) (hd : d ∈ colors p) :
      2 * price d ≤ ∑ e ∈ (edges n).filter (fun e => label p e = d), cost p w e := by
    obtain ⟨⟨i,j⟩, he, rfl⟩ := mem_image.mp hd
    have ij : i < j := (mem_filter.mp he).2
    let S := (edges n).filter (fun e => label p e = label p (i,j))
    have mem : (i,j) ∈ S := mem_filter.mpr ⟨he,rfl⟩
    have lower := valid i j ij
    by_cases anti : j = i.rev
    · change 2 * price (label p (i,j)) ≤ ∑ e ∈ S, cost p w e
      have c : cost p w (i,j) = 2*w (gap i j) + 2*w (gap (p i) (p j)) := by
        simp only [cost,rowFee,opposite,anti,commutes h,if_true]
      exact (by omega : 2 * price (label p (i,j)) ≤ cost p w (i,j)) |>.trans
        (single_le_sum (f := cost p w) (fun a _ => Nat.zero_le _) mem)
    · have mirror : (j.rev,i.rev) ∈ S := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,Fin.rev_lt_rev.mpr ij⟩,label_rev h i j⟩
      have ne : (i,j) ≠ (j.rev,i.rev) := fun eq => anti (congrArg Prod.snd eq)
      have sub : {(i,j),(j.rev,i.rev)} ⊆ S := by
        intro e he'
        rcases mem_insert.mp he' with rfl | tail
        · exact mem
        · simp only [mem_singleton] at tail
          exact tail ▸ mirror
      have two := sum_le_sum_of_subset (f := cost p w) sub
      rw [sum_insert (by simpa using ne), sum_singleton] at two
      have mc : cost p w (j.rev,i.rev) = cost p w (i,j) := by
        simp only [cost,commutes h,fee_rev]
      rw [mc] at two
      have pn : p j ≠ (p i).rev := fun eq => anti (p.injective (eq.trans (commutes h i).symm))
      have c : cost p w (i,j) = w (gap i j) + w (gap (p i) (p j)) := by
        simp only [cost,rowFee,opposite,anti,pn,if_false]
      rw [c] at two
      change 2 * price (label p (i,j)) ≤ ∑ e ∈ S, cost p w e
      omega
  have bound := sum_le_sum paid
  rw [sum_fiberwise_of_maps_to (s := edges n) (t := colors p)
    (fun e he => mem_image_of_mem (label p) he) (cost p w)] at bound
  simpa only [two_mul, sum_add_distrib] using bound.trans (oriented_budget p w)

theorem label_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    label p (i,j) = ((gap i j ^ 2 + gap (p i) (p j) ^ 2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ) - b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ) - a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ) - b := by unfold gap; omega
      rw [e]
  simp only [label, Nat.cast_add, Nat.cast_pow, sq]

/-- A finite certificate consists of a penalty on length labels. Every pair of
gaps must pay the threshold from its two weights and its label penalty. Only
the sum of the penalties enters the board-independent upper bound. -/
theorem certificate_bound {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin.revPerm * p * Fin.revPerm = p) (w : ℕ → ℕ)
    (T : ℕ) (penalty : ℤ → ℕ) (bins : Finset ℤ)
    (supported : ∀ d, d ∉ bins → penalty d = 0)
    (valid : ∀ a b : Fin n, 0 < a.val → 0 < b.val →
      T ≤ w a.val + w b.val + penalty ((a.val^2+b.val^2 : ℕ) : ℤ)) :
    2 * (numD n p * T) ≤ rowBudget n w + 2 * ∑ d ∈ bins, penalty d := by
  let price (d : ℤ) := T - penalty d
  have positive (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ve : a.val ≠ b.val := fun eq => ne (Fin.ext eq)
    unfold gap
    omega
  have bound := price_bound p h w price (by
    intro i j ij
    have x := positive i j ij.ne
    have y := positive (p i) (p j) (p.injective.ne ij.ne)
    have cap := valid ⟨_,x.2⟩ ⟨_,y.2⟩ x.1 y.1
    dsimp only at cap
    simp only [price,label_eq]
    omega)
  let ds := colors p
  have cap : ds.card * T ≤ (∑ d ∈ ds, price d) + ∑ d ∈ ds, penalty d := by
    rw [← sum_add_distrib]
    have each (d : ℤ) (_ : d ∈ ds) : T ≤ price d + penalty d := by dsimp [price]; omega
    simpa only [sum_const,smul_eq_mul] using sum_le_sum each
  have ext : (∑ d ∈ ds, penalty d) ≤ ∑ d ∈ bins, penalty d := by
    calc
      _ = ∑ d ∈ ds ∩ bins, penalty d := by
        symm
        exact sum_subset inter_subset_left (by
          intro d hd hn
          exact supported d (fun hb => hn (mem_inter.mpr ⟨hd,hb⟩)))
      _ ≤ _ := sum_le_sum_of_subset inter_subset_right
  change 2 * (ds.card * T) ≤ _
  change 2 * (∑ d ∈ ds, price d) ≤ _ at bound
  omega


end OMAHalfTurnPrice
end

noncomputable section
namespace H1Exceptional

def gap {n : Nat} (u v : Fin n) : Nat :=
  (u.val - v.val) + (v.val - u.val)

def Fits (N a j c L S : Nat) : Prop :=
  L + a + c = N ∧ S + j + c = N

theorem recover {N a j c L S : Nat} (h : Fits N a j c L S) :
    j = a + L - S ∧ c = N - L - a := by
  obtain ⟨hl, hs⟩ := h
  constructor <;> omega

theorem orient {N a j c : Nat} (p : Fin (N+1) → Fin (N+1))
    (hp : ∀ i, p (p i) = i) (aj : a < j)
    (r s : Fin (N+1)) (mr : p r ≠ r) (ms : p s ≠ s)
    (old : Fits N a j c (gap r s) (gap (p r) (p s)) ∨
           Fits N a j c (gap (p r) (p s)) (gap r s)) :
    ∃ u v : Fin (N+1), p u ≠ u ∧ p v ≠ v ∧ u.val < v.val ∧
      u.val + (N - v.val) = a + c ∧
      Fits N a j c (gap u v) (gap (p u) (p v)) := by
  obtain ⟨u, v, mu, mv, h⟩ : ∃ u v, p u ≠ u ∧ p v ≠ v ∧
      Fits N a j c (gap u v) (gap (p u) (p v)) := by
    rcases old with h | h
    · exact ⟨r, s, mr, ms, h⟩
    · exact ⟨p r, p s, by simpa only [hp] using Ne.symm mr,
        by simpa only [hp] using Ne.symm ms, by simpa only [hp] using h⟩
  have hl := h.1
  have hs := h.2
  have pos : 0 < gap u v := by omega
  unfold gap at pos hl
  have bu := u.isLt
  have bv := v.isLt
  by_cases z : u.val < v.val
  · exact ⟨u, v, mu, mv, z, by omega, h⟩
  · exact ⟨v, u, mv, mu, by omega, by omega,
      by simpa only [gap, Nat.add_comm] using h⟩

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

noncomputable section
namespace H2BatchSieve

/-- The balanced product of the odd numbers in one dyadic interval. -/
def oddTree : Nat → Nat → Nat
  | 0, start => 2*start+1
  | k+1, start => oddTree k start * oddTree k (start+2^k)

/-- Product of the norms at the set bits of a block. -/
def norms (g : Nat) : Nat → Nat → Nat → Nat
  | 0, start, mask => if mask%2=1 then g^2+start^2 else 1
  | k+1, start, mask =>
    if mask=0 then 1 else
    norms g k start (mask % (2^(2^k))) * norms g k (start+2^k) (mask >>> (2^k))

end H2BatchSieve

namespace H2RemainderSieve

/-- Each node stores the product of its leaves. Its width determines
the offset of the right child's output bits. -/
inductive Tree where
  | empty
  | leaf (value : Nat)
  | branch (width product : Nat) (left right : Tree)

def Tree.product : Tree → Nat
  | .empty => 1
  | .leaf v => v
  | .branch _ p _ _ => p

def block (g : Nat) : Nat → Nat → Tree
  | 0, start => if 0 < start ∧ start < g then .leaf (g^2+start^2) else .empty
  | k+1, start =>
    if g ≤ start then .empty else
    let left := block g k start
    let right := block g k (start+2^k)
    .branch (2^k) (left.product*right.product) left right

def Tree.mark : Tree → Nat → Nat
  | .empty, _ => 0
  | .leaf v, r => if v.Coprime r then 1 else 0
  | .branch w _ l t, r =>
    ((l.mark (r%l.product)) % 2^w) ||| ((t.mark (r%t.product)) <<< w)

def mask (g k : Nat) := (block g k 0).mark (H2BatchSieve.oddTree k 0)

end H2RemainderSieve
end

noncomputable section
namespace H2BatchSieve

theorem odd_dvd (k start i : ℕ) (h : i<2^k) : 2*(start+i)+1 ∣ oddTree k start := by
  induction k generalizing start i with
  | zero =>
    have z : i=0 := by simpa using h
    simp [z,oddTree]
  | succ k ih =>
    rw [pow_succ] at h
    rw [oddTree]
    by_cases left : i<2^k
    · exact dvd_mul_of_dvd_left (ih start i left) _
    · have e := ih (start+2^k) (i-2^k) (by omega)
      rw [show start+2^k+(i-2^k)=start+i by omega] at e
      exact dvd_mul_of_dvd_right e _

private theorem norm_dvd (g k start mask i : ℕ) (hi : i<2^k) (hit : mask.testBit i) :
    g^2+(start+i)^2 ∣ norms g k start mask := by
  induction k generalizing start mask i with
  | zero =>
    have z : i=0 := by simpa using hi
    subst i
    simp only [Nat.testBit_zero,decide_eq_true_eq] at hit
    simp [norms,hit]
  | succ k ih =>
    have nonzero : mask≠0 := by intro e; simp [e] at hit
    rw [norms,if_neg nonzero]
    rw [pow_succ] at hi
    by_cases left : i<2^k
    · apply dvd_mul_of_dvd_left
      exact ih _ _ _ left (by simpa [Nat.testBit_mod_two_pow,left] using hit)
    · have right : (mask >>> 2^k).testBit (i-2^k) := by
        rw [Nat.testBit_shiftRight,show 2^k+(i-2^k)=i by omega]
        exact hit
      have e := ih (start+2^k) _ (i-2^k) (by omega) right
      rw [show start+2^k+(i-2^k)=start+i by omega] at e
      exact dvd_mul_of_dvd_right e _

theorem prime_in_tree {g k q : ℕ} (gp : 0< g) (size : g<2^k)
    (qp : q.Prime) (odd : q≠2) (bound : q^2 ≤ 2*g^2) : q ∣ oddTree k 0 := by
  have qlt : q<2*g := by
    by_contra! no
    have e := Nat.pow_le_pow_left no 2
    nlinarith only [e,bound,Nat.mul_pos gp gp]
  have oddval := qp.odd_of_ne_two odd
  obtain ⟨j,ej⟩ := oddval
  have range : j<2^k := by omega
  have e := odd_dvd k 0 j range
  simpa [ej] using e

/-- One coprimality check verifies every selected leg against every odd
prime that the interval proof must exclude. -/
theorem survives {g k mask b : ℕ} (gp : 0< g) (size : g<2^k) (bg : b< g)
    (hit : mask.testBit b) (test : (norms g k 0 mask).Coprime (oddTree k 0)) :
    ∀ q : ℕ, Nat.Prime q → q≠2 → q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2 := by
  intro q qp odd bound divisor
  have den := prime_in_tree gp size qp odd bound
  have num : q ∣ norms g k 0 mask :=
    dvd_trans divisor (by simpa using norm_dvd g k 0 mask b (bg.trans size) hit)
  have one := Nat.dvd_gcd num den
  rw [test.gcd_eq_one] at one
  exact qp.not_dvd_one one


theorem leg_coprime {g k b mask D : ℕ} (index : b<2^k) (hit : mask.testBit b)
    (whole : (norms g k 0 mask).Coprime D) : (g^2+b^2).Coprime D := by
  have factor : g^2+b^2 ∣ norms g k 0 mask := by simpa using norm_dvd g k 0 mask b index hit
  have left := Nat.gcd_dvd_left (g^2+b^2) D
  have right := Nat.gcd_dvd_right (g^2+b^2) D
  have d := Nat.dvd_gcd (dvd_trans left factor) right
  rw [whole.gcd_eq_one] at d
  exact Nat.dvd_one.mp d

/-- A modular inverse is a checkable witness that none of the selected norms
has an odd prime divisor below the sieve limit. -/
theorem coprime_of_inverse {P D u : ℕ} (check : ((D%P)*u)%P=1) : P.Coprime D := by
  have left := Nat.gcd_dvd_left P D
  have right := Nat.gcd_dvd_right P D
  have residue := (Nat.dvd_mod_iff left).mpr right
  have unit := (Nat.dvd_mod_iff left).mpr (dvd_mul_of_dvd_left residue u)
  rw [check] at unit
  exact Nat.dvd_one.mp unit

end H2BatchSieve
end

noncomputable section
namespace H2RemainderSieve

private theorem norm_dvd (g k start i : ℕ) (hi : i<2^k) (pos : 0< start+i)
    (valid : start+i< g) : g^2+(start+i)^2 ∣ (block g k start).product := by
  induction k generalizing start i with
  | zero =>
    have hz : i=0 := by simpa using hi
    subst i
    simp only [Nat.add_zero] at *
    simp [block,pos,valid,Tree.product]
  | succ k ih =>
    have lt : ¬g ≤ start := by omega
    simp only [block,if_neg lt,Tree.product]
    rw [pow_succ] at hi
    by_cases h : i<2^k
    · exact dvd_mul_of_dvd_left (ih _ _ h pos valid) _
    · have e : start+2^k+(i-2^k)=start+i := by omega
      exact dvd_mul_of_dvd_right (e ▸ ih (start+2^k) (i-2^k) (by omega)
        (by rwa [e]) (by rwa [e])) _

theorem clean (g k start i r : ℕ) (hi : i<2^k)
    (hit : ((block g k start).mark r).testBit i) :
    0< start+i ∧ start+i< g ∧ (g^2+(start+i)^2).Coprime r := by
  induction k generalizing start i r with
  | zero =>
    have hz : i=0 := by simpa using hi
    subst i
    simp only [Nat.add_zero]
    by_cases live : 0< start ∧ start< g
    · by_cases cop : (g^2+start^2).Coprime r
      · exact ⟨live.1,live.2,cop⟩
      · simp [block,live,Tree.mark,cop] at hit
    · simp [block,live,Tree.mark] at hit
  | succ k ih =>
    by_cases past : g ≤ start
    · simp [block,past,Tree.mark] at hit
    simp only [block,if_neg past,Tree.mark,Nat.testBit_or,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft] at hit
    rw [pow_succ] at hi
    have lift (a m : ℕ) (d : a ∣ m) (cop : a.Coprime (r%m)) : a.Coprime r := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      have dg := Nat.gcd_dvd_left a r
      have dr := Nat.gcd_dvd_right a r
      have dm := dvd_trans dg d
      have rem := (Nat.dvd_mod_iff dm).mpr dr
      have one := Nat.dvd_gcd dg rem
      rw [cop.gcd_eq_one] at one
      exact Nat.dvd_one.mp one
    by_cases h : i<2^k
    · have lhit : ((block g k start).mark (r%(block g k start).product)).testBit i := by
        simpa [h,Nat.not_le.mpr h] using hit
      obtain ⟨a,b,c⟩ := ih start i _ h lhit
      exact ⟨a,b,lift _ _ (norm_dvd _ _ _ _ h a b) c⟩
    · have rhit : ((block g k (start+2^k)).mark
          (r%(block g k (start+2^k)).product)).testBit (i-2^k) := by
        simpa [h,Nat.le_of_not_gt h] using hit
      have bound : i-2^k<2^k := by omega
      obtain ⟨a,b,c⟩ := ih (start+2^k) (i-2^k) _ bound rhit
      have d := lift _ _ (norm_dvd g k _ _ bound a b) c
      simpa only [show start+2^k+(i-2^k)=start+i by omega] using And.intro a (And.intro b d)

theorem mark_of_coprime (g k start i r : ℕ) (hi : i<2^k)
    (pos : 0< start+i) (val : start+i< g) (cop : (g^2+(start+i)^2).Coprime r) :
    ((block g k start).mark r).testBit i := by
  induction k generalizing start i r with
  | zero =>
    have zero : i=0 := by simpa using hi
    subst i
    simp only [Nat.add_zero] at *
    simp only [block,if_pos (And.intro pos val),Tree.mark,if_pos cop] <;> decide
  | succ k ih =>
    have before : ¬g ≤ start := by omega
    simp only [block,if_neg before,Tree.mark,Nat.testBit_or,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft]
    have reduce {a m : ℕ} (div : a∣m) (co : a.Coprime r) : a.Coprime (r%m) := by
      have left := Nat.gcd_dvd_left a (r%m)
      have right := Nat.gcd_dvd_right a (r%m)
      have d := (Nat.dvd_mod_iff (dvd_trans left div)).mp right
      have unit := Nat.dvd_gcd left d
      rw [co.gcd_eq_one] at unit
      exact Nat.dvd_one.mp unit
    rw [pow_succ] at hi
    by_cases h : i<2^k
    · have left := ih start i _ h pos val (reduce (norm_dvd _ _ _ _ h pos val) cop)
      simp [h,Nat.not_le.mpr h,left]
    · have bound : i-2^k<2^k := by omega
      have e : start+2^k+(i-2^k)=start+i := by omega
      have p : 0< start+2^k+(i-2^k) := by rwa [e]
      have v : start+2^k+(i-2^k)< g := by rwa [e]
      have c : (g^2+(start+2^k+(i-2^k))^2).Coprime r := by rwa [e]
      have right := ih (start+2^k) (i-2^k) _ bound p v (reduce (norm_dvd _ _ _ _ bound p v) c)
      simp [h,Nat.le_of_not_gt h,right]

private theorem coprime_tree (a k start : ℕ)
    (all : ∀ j<2^k, a.Coprime (2*(start+j)+1)) :
    a.Coprime (H2BatchSieve.oddTree k start) := by
  induction k generalizing start with
  | zero => simpa [H2BatchSieve.oddTree] using all 0 (by decide)
  | succ k ih =>
    rw [H2BatchSieve.oddTree]
    apply Nat.Coprime.mul_right
    · exact ih start (fun j hj => all j (by rw [pow_succ]; omega))
    · apply ih
      intro j hj
      simpa only [Nat.add_assoc] using all (2^k+j) (by rw [pow_succ]; omega)

/-- The prime and twice-prime norms used by the integer checker really
set the same bits in Lean, even when the odd-product bound is rounded up. -/
theorem prime_marks {g b k p : ℕ} (bp : 0< b) (bg : b< g) (size : g≤2^k)
    (prime : p.Prime) (above : 2*2^k< p)
    (value : g^2+b^2=p ∨ g^2+b^2=2*p) : (mask g k).testBit b := by
  apply mark_of_coprime _ _ 0 b _ (bg.trans_le size) (by omega) (by omega)
  rw [Nat.zero_add]
  apply coprime_tree
  intro j hj
  rw [Nat.zero_add]
  have cp : p.Coprime (2*j+1) := prime.coprime_iff_not_dvd.mpr (by
    intro d
    have le := Nat.le_of_dvd (by omega : 0<2*j+1) d
    omega)
  rcases value with h|h
  · simpa only [h] using cp
  · rw [h]
    apply Nat.Coprime.mul_left _ cp
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    omega

/-- Every retained leg meets the exact prime-factor condition used by
the long-row proof. The input to the sieve consists only of g and k. -/
theorem survives {g k b : ℕ} (size : g<2^k) (bg : b< g) (hit : (mask g k).testBit b) :
    ∀ q : ℕ, q.Prime → q≠2 → q^2≤2*g^2 → ¬q ∣ g^2+b^2 := by
  obtain ⟨_,_,cop⟩ := clean g k 0 b _ (bg.trans size) hit
  simp only [Nat.zero_add] at cop
  intro q prime odd bound divides
  have den := H2BatchSieve.prime_in_tree (by omega : 0< g) size prime odd bound
  have one := Nat.dvd_gcd divides den
  rw [cop.gcd_eq_one] at one
  exact prime.not_dvd_one one

end H2RemainderSieve
end

noncomputable section
/-! Replay an interval table using upper-triangular rows of squared norms.
A bit in the collision mask marks equal norms arising from different
larger legs. Numerical witnesses are independent of the permutation. -/
namespace H2IntervalReplay
open Finset OMAHalfTurnPrice H2LongRows

structure State where
  squares : ℕ
  reached : ℕ
  collisions : ℕ
deriving DecidableEq

def step (s : State) (a : ℕ) : State :=
  let sq := s.squares ||| (1 <<< (a*a))
  let row := sq <<< (a*a)
  ⟨sq,s.reached ||| row,s.collisions ||| (s.reached &&& row)⟩

def scan : ℕ → State
  | 0 => ⟨0,0,0⟩
  | k+1 => step (scan k) (k+1)

private theorem square_hit {b k : ℕ} (bp : 0< b) (bk : b≤ k) :
    (scan k).squares.testBit (b*b) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [scan,step,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : b=k+1
    · subst b
      right
      simp [Nat.one_shiftLeft]
    · exact Or.inl (ih (by omega))

private theorem current_row {a b : ℕ} (bp : 0< b) (ba : b≤ a) :
    ((scan a).squares <<< (a*a)).testBit (a^2+b^2) := by
  rw [Nat.testBit_shiftLeft,pow_two,pow_two]
  simp [square_hit bp ba]

private theorem reached_hit {a b k : ℕ} (bp : 0< b) (ba : b≤ a) (ak : a≤ k) :
    (scan k).reached.testBit (a^2+b^2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change ((scan k).reached ||| ((scan (k+1)).squares <<< ((k+1)*(k+1)))).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases e : a=k+1
    · subst a; exact Or.inr (current_row bp ba)
    · exact Or.inl (ih (by omega))

private theorem collision_persists {k j d : ℕ} (hi : k≤ j)
    (h : (scan k).collisions.testBit d) : (scan j).collisions.testBit d := by
  induction j with
  | zero =>
    cases k with
    | zero => exact h
    | succ k => omega
  | succ j ih =>
    by_cases e : k=j+1
    · simpa [← e] using h
    · simp only [scan,step,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl (ih (by omega))

private theorem collision_hit {a b g c k : ℕ} (bp : 0< b) (ba : b≤ a)
    (cp : 0< c) (cg : c≤ g) (ag : a< g) (gk : g≤ k) (eq : a^2+b^2=g^2+c^2) :
    (scan k).collisions.testBit (g^2+c^2) := by
  apply collision_persists gk
  cases g with
  | zero => omega
  | succ g =>
    change ((scan g).collisions ||| ((scan g).reached &&&
      ((scan (g+1)).squares <<< ((g+1)*(g+1))))).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨eq ▸ reached_hit bp ba (by omega : a≤ g), current_row cp cg⟩

private theorem unique_ordered {k g b a c : ℕ} (bp : 0< b) (bg : b≤ g) (gk : g≤ k)
    (cp : 0< c) (ca : c≤ a) (ak : a≤ k) (eq : a^2+c^2=g^2+b^2)
    (clean : (scan k).collisions.testBit (g^2+b^2)=false) : a=g ∧ c=b := by
  have same : a=g := by
    rcases lt_trichotomy a g with lt | e | gt
    · have h := collision_hit cp ca bp bg lt gk eq
      simp [clean] at h
    · exact e
    · have h := collision_hit bp bg cp ca gt ak eq.symm
      simp [eq,clean] at h
  subst a
  have sq : c^2=b^2 := Nat.add_left_cancel eq
  exact ⟨rfl,by nlinarith only [sq, Nat.zero_le c, Nat.zero_le b]⟩

theorem clean_unique {Y g b a c : ℕ} (bp : 0< b) (bg : b< g) (gy : g< Y)
    (ap : 0< a) (ay : a< Y) (cp : 0< c) (cy : c< Y) (eq : a^2+c^2=g^2+b^2)
    (clean : (scan (Y-1)).collisions.testBit (g^2+b^2)=false) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  rcases le_total c a with h | h
  · exact Or.inl (unique_ordered bp bg.le (by omega) cp h (by omega) eq clean)
  · obtain ⟨r,s⟩ := unique_ordered bp bg.le (by omega) ap h (by omega)
      ((Nat.add_comm _ _).trans eq) clean
    exact Or.inr ⟨s,r⟩

def bit (m k : ℕ) : Bool := decide ((m >>> k)%2=1)

private theorem bit_eq (m k : ℕ) : bit m k = m.testBit k := by
  rw [bit,← Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]

def prefixCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => prefixCount m k + (bit m k).toNat

def lengths (X m : ℕ) := (range X).filter (fun b => bit m b)

private theorem prefix_card (m k : ℕ) : (lengths k m).card = prefixCount m k := by
  induction k with
  | zero => simp [lengths,prefixCount]
  | succ k ih =>
    rw [lengths,range_add_one,filter_insert]
    by_cases h : bit m k = true
    · rw [if_pos h,card_insert_of_notMem (fun e => Nat.lt_irrefl k
        (mem_range.mp (mem_filter.mp e).1))]
      simp [prefixCount,h,← ih,lengths]
    · simp [h,prefixCount,← ih,lengths]

private theorem cut_prefix {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := by
  rw [← prefix_card]
  congr 1
  ext b
  simp only [lengths,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨_,bit⟩,le⟩; exact ⟨by omega,bit⟩
  · rintro ⟨lt,bit⟩; exact ⟨⟨by omega,bit⟩,by omega⟩

theorem lengths_le_card {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := cut_prefix m hk

private theorem prefix_mono (m : ℕ) {a b : ℕ} (h : a≤ b) : prefixCount m a ≤ prefixCount m b := by
  rw [← prefix_card,← prefix_card]
  apply card_le_card
  exact filter_subset_filter _ (range_mono h)

def rowOK (X Y width M m f g : ℕ) : Bool :=
  if m=0 then decide (f=0) else
  ((List.range X).all (fun b => !(bit m b) ||
     (decide (0< b ∧ b< g) && !(bit M (g^2+b^2))))) &&
  ((List.range ((X-1)/width+1)).all (fun j =>
    let q := 2*((Y-g+1)/2)
    decide (f ≤ ((prefixCount m (j*width+1)-q) + (prefixCount m (X-(j+1)*width+1)-q))-3)))

def verify (X Y width M : ℕ) (mask floor : ℕ → ℕ) : Bool :=
  (List.range X).all (fun g => rowOK X Y width M (mask g) (floor g) g) &&
  decide (3*Y < ((List.range X).map floor).sum)

private theorem range_sum (f : ℕ → ℕ) (X : ℕ) :
    ((List.range X).map f).sum = ∑ g ∈ range X, f g := by
  induction X with
  | zero => simp
  | succ X ih => simp [List.range_succ,sum_range_succ,ih]

/-- The mask and the floor array are literal certificate inputs. The width
checks consecutive blocks of anchor columns by monotonicity at both ends. -/
theorem replay_up_to {X Y n width M K : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (width_pos : 0< width) (cap : Y-1≤ K) (exactMask : (scan K).collisions=M)
    (mask floor : ℕ → ℕ) (checked : verify X Y width M mask floor = true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  simp only [verify,Bool.and_eq_true] at checked
  obtain ⟨rows,large⟩ := checked
  have intervals (g : ℕ) (hg : g∈range X) := List.all_eq_true.mp rows g
    (List.mem_range.mpr (mem_range.mp hg))
  have data (g : ℕ) (hg : g∈range X) (b : ℕ) (hb : b∈lengths X (mask g)) :
      (0< b ∧ b< g) ∧ (scan (Y-1)).collisions.testBit (g^2+b^2)=false := by
    obtain ⟨bx,hit⟩ := mem_filter.mp hb
    have r := intervals g hg
    by_cases empty : mask g=0
    · simp [empty,bit_eq] at hit
    · simp only [rowOK,if_neg empty,Bool.and_eq_true] at r
      have q := List.all_eq_true.mp r.1 b (List.mem_range.mpr (mem_range.mp bx))
      simp only [hit,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true'] at q
      have h : (0< b ∧ b< g) ∧ (scan K).collisions.testBit (g^2+b^2)=false := by
        simpa only [exactMask,bit_eq] using q
      refine ⟨h.1,?_⟩
      cases v : (scan (Y-1)).collisions.testBit (g^2+b^2) with
      | false => rfl
      | true =>
        have e := collision_persists cap v
        simp [h.2] at e
  apply H2IntervalCertificate.interval start lo hi (range X)
    (fun g => lengths X (mask g)) floor (fun _ hg => mem_range.mp hg)
    (fun g hg b hb => (data g hg b hb).1)
  · intro g hg b hb a c ap ay cp cy eq
    have d := data g hg b hb
    exact clean_unique d.1.1 d.1.2 ((mem_range.mp hg).trans_le (lo.trans hi)) ap ay cp cy eq d.2
  · intro g hg k hk
    have r := intervals g hg
    by_cases empty : mask g=0
    · simp only [rowOK,if_pos empty,decide_eq_true_eq] at r
      simp [r]
    · simp only [rowOK,if_neg empty,Bool.and_eq_true] at r
      let j := k/width
      have jle : j≤(X-1)/width := Nat.div_le_div_right (by omega : k≤ X-1)
      have q := List.all_eq_true.mp r.2 j (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at q
      have l1 : j*width≤ k := Nat.div_mul_le_self _ _
      have modw := Nat.mod_lt k width_pos
      have kd : k%width+j*width=k := by simpa [j,Nat.mul_comm] using Nat.mod_add_div k width
      have l2 : X-(j+1)*width+1≤ X-1-k+1 := by rw [Nat.add_mul,one_mul]; omega
      have leftBound := prefix_mono (mask g) (Nat.succ_le_succ l1)
      have rightBound := prefix_mono (mask g) l2
      rw [cut_prefix _ hk,cut_prefix _ (by omega)]
      exact q.trans (Nat.sub_le_sub_right (Nat.add_le_add (Nat.sub_le_sub_right leftBound _)
        (Nat.sub_le_sub_right rightBound _)) _)
  · have sum := of_decide_eq_true large
    simpa [range_sum] using sum
  · exact turn

theorem replay {X Y n width M : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (width_pos : 0< width) (exactMask : (scan (Y-1)).collisions=M)
    (mask floor : ℕ → ℕ) (checked : verify X Y width M mask floor = true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card :=
  replay_up_to start lo hi width_pos le_rfl exactMask mask floor checked p turn

end H2IntervalReplay
end

noncomputable section
namespace H2IntervalSweep
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay

/-- Move the trial column by one. The left prefix gains its next bit and
the right prefix loses its last bit, so each column takes constant work. -/
def sweep (m q f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | t+1, k, r, L, R => decide (f≤((L-q)+(R-q))-3) &&
      sweep m q f t (k+1) (r-1) (L+(bit m (k+1)).toNat) (R-(bit m r).toNat)

private theorem sweep_spec {m q f t k r : ℕ} (rt : t≤ r+1)
    (ok : sweep m q f t k r (prefixCount m (k+1)) (prefixCount m (r+1))=true) :
    ∀ z< t, f≤((prefixCount m (k+z+1)-q)+(prefixCount m (r-z+1)-q))-3 := by
  induction t generalizing k r with
  | zero => omega
  | succ t ih =>
    rw [sweep,Bool.and_eq_true] at ok
    intro z hz
    cases z with
    | zero => simpa only [Nat.add_zero,Nat.sub_zero] using of_decide_eq_true ok.1
    | succ z =>
      have nextR : prefixCount m (r+1)-(bit m r).toNat=prefixCount m ((r-1)+1) := by
        rw [show (r-1)+1=r by omega,prefixCount,Nat.add_sub_cancel]
      have next := ok.2
      rw [nextR] at next
      have e := ih (k := k+1) (r := r-1) (by omega) next z (by omega)
      simpa only [show k+1+z=k+(z+1) by omega,show r-1-z=r-(z+1) by omega] using e

def row (X Y M m f g : ℕ) : Bool :=
  if m=0 then decide (f=0) else
  ((List.range X).all (fun b => !(bit m b) ||
     (decide (0< b ∧ b< g) && !(bit M (g^2+b^2))))) &&
  sweep m (2*((Y-g+1)/2)) f X 0 (X-1) (bit m 0).toNat (prefixCount m X)

def check (X Y M : ℕ) (mask floor : ℕ → ℕ) : Bool :=
  (List.range X).all (fun g => row X Y M (mask g) (floor g) g) &&
    decide (3*Y < ((List.range X).map floor).sum)

/-- A standalone row floor. Its verification is independent of the
method used to certify uniqueness of squared norms. -/
def floorOK (X Y g m f : ℕ) : Bool :=
  if f=0 then true else
    sweep m (2*((Y-g+1)/2)) f X 0 (X-1) (bit m 0).toNat (prefixCount m X)

theorem lower {X Y g m f : ℕ} (xp : 0< X) (ok : floorOK X Y g m f=true)
    (k : ℕ) (hk : k< X) :
    f ≤ (((lengths X m).filter (fun b => b≤ k)).card-2*((Y-g+1)/2) +
      (((lengths X m).filter (fun b => b≤ X-1-k)).card-2*((Y-g+1)/2)))-3 := by
  by_cases zero : f=0
  · simp [zero]
  simp only [floorOK,if_neg zero] at ok
  have data : sweep m (2*((Y-g+1)/2)) f X 0 (X-1)
      (prefixCount m (0+1)) (prefixCount m (X-1+1)) = true := by
    rw [show X-1+1=X by omega,show prefixCount m (0+1)=(bit m 0).toNat by simp [prefixCount]]
    exact ok
  rw [lengths_le_card _ hk,lengths_le_card _ (by omega)]
  simpa only [Nat.zero_add] using sweep_spec (by omega : X≤(X-1)+1) data k hk

private theorem sweep_of_bounds {m q f t k r : ℕ} (rt : t≤ r+1)
    (floor : ∀ z< t, f≤((prefixCount m (k+z+1)-q)+(prefixCount m (r-z+1)-q))-3) :
    sweep m q f t k r (prefixCount m (k+1)) (prefixCount m (r+1))=true := by
  induction t generalizing k r with
  | zero => rfl
  | succ t ih =>
    rw [sweep,Bool.and_eq_true]
    refine ⟨decide_eq_true (by simpa using floor 0 (by omega)),?_⟩
    by_cases stop : t=0
    · simp [stop,sweep]
    have nextR : prefixCount m (r+1)-(bit m r).toNat=prefixCount m ((r-1)+1) := by
      rw [show r-1+1=r by omega,prefixCount,Nat.add_sub_cancel]
    rw [nextR]
    apply ih (by omega)
    intro z hz
    simpa only [show k+1+z=k+(z+1) by omega,show r-1-z=r-(z+1) by omega] using
      floor (z+1) (by omega)

/-- An independently computed subset of the mask suffices to certify the
two-sided window minimum. -/
theorem of_subset {X Y g m f : ℕ} (xp : 0< X) (B : Finset ℕ) (sub : B⊆lengths X m)
    (floor : ∀ k< X, f≤((B.filter (fun b => b≤ k)).card-2*((Y-g+1)/2) +
        ((B.filter (fun b => b≤ X-1-k)).card-2*((Y-g+1)/2)))-3) :
    floorOK X Y g m f=true := by
  by_cases hf : f=0
  · simp [floorOK,hf]
  rw [floorOK,if_neg hf]
  have right : X-1+1=X := by omega
  have left : prefixCount m (0+1)=(bit m 0).toNat := by simp [prefixCount]
  have result := @sweep_of_bounds m (2*((Y-g+1)/2)) f X 0 (X-1) (by omega)
  rw [left,right] at result
  apply result
  intro k hk
  have mono (a : ℕ) (ha : a< X) : (B.filter (fun b => b≤ a)).card ≤ prefixCount m (a+1) := by
    rw [← lengths_le_card m ha]
    exact card_le_card (filter_subset_filter _ sub)
  simpa only [Nat.zero_add] using (floor k hk).trans (Nat.sub_le_sub_right
    (Nat.add_le_add (Nat.sub_le_sub_right (mono k hk) _) (Nat.sub_le_sub_right (mono _ (by omega)) _)) _)

private theorem check_sound {X Y M : ℕ} (xp : 0< X) (mask floor : ℕ → ℕ)
    (ok : check X Y M mask floor=true) : verify X Y 1 M mask floor=true := by
  simp only [check,Bool.and_eq_true] at ok
  simp only [verify,Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_,ok.2⟩
  intro g hg
  have src := List.all_eq_true.mp ok.1 g hg
  by_cases empty : mask g=0
  · simpa only [row,rowOK,if_pos empty] using src
  simp only [row,if_neg empty,Bool.and_eq_true] at src
  simp only [rowOK,if_neg empty,Bool.and_eq_true]
  refine ⟨src.1,List.all_eq_true.mpr ?_⟩
  intro j hj
  have jk := List.mem_range.mp hj
  simp only [Nat.div_one] at jk
  have data : sweep (mask g) (2*((Y-g+1)/2)) (floor g) X 0 (X-1)
      (prefixCount (mask g) (0+1)) (prefixCount (mask g) (X-1+1)) = true := by
    rw [show X-1+1=X by omega,show prefixCount (mask g) (0+1)=(bit (mask g) 0).toNat by
      simp [prefixCount]]
    exact src.2
  have e := sweep_spec (by omega : X≤(X-1)+1) data j (by omega)
  simp only [Nat.zero_add] at e
  simpa only [Nat.mul_one,show X-(j+1)=X-1-j by omega,decide_eq_true_eq] using e

theorem replay {X Y n M K : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (cap : Y-1≤ K) (exactMask : (scan K).collisions=M)
    (mask floor : ℕ → ℕ) (checked : check X Y M mask floor=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card :=
  replay_up_to start lo hi (by decide : 0<1) cap exactMask mask floor
    (check_sound (by omega) mask floor checked) p turn

end H2IntervalSweep
end

noncomputable section
namespace H2CompactInterval
open Finset H2LongRows H2IntervalReplay OMAHalfTurnPrice

/-- Supply the row gaps and their claimed floors. Their leg masks are
computed from the gaps and a single common depth. -/
theorem from_floors {X Y n k : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (width : X≤2^k) (G : Finset ℕ) (floor : ℕ → ℕ)
    (checks : ∀ g∈G, g< X ∧ g%2=1)
    (lower : ∀ g∈G, ∀ c< X,
      let B := lengths X (H2RemainderSieve.mask g k)
      floor g ≤ ((B.filter (fun b => b≤ c)).card-2*((Y-g+1)/2) +
        ((B.filter (fun b => b≤ X-1-c)).card-2*((Y-g+1)/2)))-3)
    (budget : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  let B := fun g => lengths X (H2RemainderSieve.mask g k)
  have hit {g b : ℕ} (hb : b∈B g) : (H2RemainderSieve.mask g k).testBit b := by
    have e := (mem_filter.mp hb).2
    simpa only [bit,← Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero] using e
  have bounds {g b : ℕ} (hb : b∈B g) : 0< b ∧ b< g := by
    have lt := (mem_range.mp (mem_filter.mp hb).1).trans_le width
    obtain ⟨positive,valid,_⟩ := H2RemainderSieve.clean g k 0 b _ lt (hit hb)
    simpa only [Nat.zero_add] using And.intro positive valid
  apply H2IntervalCertificate.sieved_interval start lo hi G B floor
      (fun g hg => (checks g hg).1) (fun g hg => (checks g hg).2)
      (fun _ _ _ hb => bounds hb) _ lower budget p turn
  · intro g hg b hb
    exact H2RemainderSieve.survives ((checks g hg).1.trans_le width) (bounds hb).2 (hit hb)

theorem replay {X Y n k : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (width : X≤2^k) (G : Finset ℕ) (floor : ℕ → ℕ)
    (checks : ∀ g∈G, g< X ∧ g%2=1 ∧
      H2IntervalSweep.floorOK X Y g (H2RemainderSieve.mask g k) (floor g)=true)
    (budget : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  apply from_floors start lo hi width G floor (fun g hg => ⟨(checks g hg).1,(checks g hg).2.1⟩)
    _ budget p turn
  exact fun g hg c hc => H2IntervalSweep.lower (by omega) (checks g hg).2.2 c hc

end H2CompactInterval
end

noncomputable section
namespace H2FiniteCover
open Finset H2LongRows OMAHalfTurnPrice

structure Window where
  first : ℕ
  last : ℕ
  depth : ℕ
  rows : List (ℕ × ℕ)

def Window.gaps (w : Window) := (w.rows.map Prod.fst).toFinset
def Window.floor (w : Window) (g : ℕ) := (w.rows.lookup g).getD 0

def Shape (w : Window) : Prop :=
  3< w.first ∧ w.first≤2^w.depth ∧
    (∀ g∈w.gaps, g< w.first ∧ g%2=1) ∧ 3*w.last < ∑ g∈w.gaps, w.floor g

instance (w : Window) : Decidable (Shape w) := by unfold Shape; infer_instance

/-- A ground numerical test for a specific row. All norms and prefixes here
are determined by the numbers in the window. -/
def RowOK (w : Window) (g : ℕ) : Prop :=
  H2IntervalSweep.floorOK w.first w.last g (H2RemainderSieve.mask g w.depth) (w.floor g)=true

instance (w : Window) (g : ℕ) : Decidable (RowOK w g) := by unfold RowOK; infer_instance

theorem row_of_coprime_mask (w : Window) {g m : ℕ} (shape : Shape w)
    (limit : m<2^g) (zero : m%2=0)
    (cop : (H2BatchSieve.norms g w.depth 0 m).Coprime (H2BatchSieve.oddTree w.depth 0))
    (floor : ∀ k< w.first, let B := H2IntervalReplay.lengths w.first m
      w.floor g ≤ ((B.filter (fun b => b≤ k)).card-2*((w.last-g+1)/2) +
      ((B.filter (fun b => b≤ w.first-1-k)).card-2*((w.last-g+1)/2)))-3) : RowOK w g := by
  obtain ⟨start,width,gaps,_⟩ := shape
  apply H2IntervalSweep.of_subset (by omega) _ _ floor
  intro b hb
  obtain ⟨range,src⟩ := mem_filter.mp hb
  have small := (mem_range.mp range).trans_le width
  have hit : m.testBit b := by
    simpa only [H2IntervalReplay.bit,← Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero] using src
  have pos : 0< b := by
    by_contra! fail
    have e : b=0 := by omega
    simp [e,Nat.testBit_zero,zero] at hit
  have leg : b< g := by
    by_contra! fail
    have high := limit.trans_le (Nat.pow_le_pow_right (by decide) fail)
    simp [Nat.testBit_lt_two_pow high] at hit
  have marked : (H2RemainderSieve.mask g w.depth).testBit b :=
    H2RemainderSieve.mark_of_coprime g w.depth 0 b _ small (by simpa) (by simpa)
    (by simpa using H2BatchSieve.leg_coprime small hit cop)
  apply mem_filter.mpr
  exact ⟨range,by simpa only [H2IntervalReplay.bit,← Nat.testBit_zero,
    Nat.testBit_shiftRight,Nat.add_zero] using marked⟩

theorem row_of_prime_legs (w : Window) {g : ℕ} (shape : Shape w) (gap : g∈w.gaps)
    (B : Finset ℕ) (legs : ∀ b∈B, 0< b ∧ b< g ∧ ∃ p : ℕ, p.Prime ∧ 2*2^w.depth< p ∧
      (g^2+b^2=p ∨ g^2+b^2=2*p))
    (floor : ∀ k< w.first, w.floor g ≤ ((B.filter (fun b => b≤ k)).card-2*((w.last-g+1)/2) +
       ((B.filter (fun b => b≤ w.first-1-k)).card-2*((w.last-g+1)/2)))-3) : RowOK w g := by
  obtain ⟨start,width,gaps,_⟩ := shape
  have valid := (gaps g gap).1
  apply H2IntervalSweep.of_subset (by omega) B _ floor
  intro b hb
  obtain ⟨bp,bg,p,prime,large,norm⟩ := legs b hb
  have bit := H2RemainderSieve.prime_marks bp bg (valid.le.trans width) prime large norm
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (bg.trans valid),by
    simpa only [H2IntervalReplay.bit,← Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero] using bit⟩

def chain (first last : ℕ) : List Window → Bool
  | [] => decide (first=last+1)
  | w::ws => decide (w.first=first ∧ first≤ w.last) && chain (w.last+1) last ws

theorem locate {n first last : ℕ} {ws : List Window} (valid : chain first last ws=true)
    (lo : first≤ n) (hi : n≤ last) : ∃ w∈ws, w.first≤ n ∧ n≤ w.last := by
  induction ws generalizing first with
  | nil => simp [chain] at valid; omega
  | cons w ws ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at valid
    by_cases left : n≤ w.last
    · exact ⟨w,List.mem_cons_self,by omega,left⟩
    · obtain ⟨a,ha,l,r⟩ := ih valid.2 (by omega)
      exact ⟨a,List.mem_cons_of_mem _ ha,l,r⟩

theorem trials {n first last : ℕ} [NeZero n] (ws : List Window)
    (cover : chain first last ws=true) (shapes : ∀ w∈ws, Shape w)
    (numeric : ∀ w∈ws, ∀ g∈w.gaps, RowOK w g)
    (lo : first≤ n) (hi : n≤ last)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  obtain ⟨w,hm,lower,upper⟩ := locate cover lo hi
  obtain ⟨start,width,gaps,budget⟩ := shapes w hm
  exact H2CompactInterval.replay start lower upper width w.gaps w.floor
    (fun g hg => ⟨(gaps g hg).1,(gaps g hg).2,numeric w hm g hg⟩) budget p turn

end H2FiniteCover
end

noncomputable section
namespace H2SwapTailCore
open Finset

/-- The strong row-exchange property on a specified board. -/
abbrev Swap {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧
    (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
    4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card

/-- A surplus over the row-exchange trials gives four new colors on this board. -/
theorem of_average {n : ℕ} (σ : Equiv.Perm (Fin n))
    (trials : ∃ x : Fin n, ∃ s : Finset (Fin n),
      (∀ y ∈ s, H2LongRows.legal x y) ∧
      3 * s.card < ∑ y ∈ s, (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card) :
    Swap σ := by
  classical
  obtain ⟨x, s, legal, more⟩ := trials
  have hit : ∃ y ∈ s, 4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card := by
    by_contra! fail
    have bounded := sum_le_sum (s := s) (g := fun _ => 3)
      (fun y hy => Nat.le_of_lt_succ (fail y hy))
    simp only [sum_const, smul_eq_mul] at bounded
    omega
  obtain ⟨y, hy, gain⟩ := hit
  exact ⟨x, y, (legal y hy).1, (legal y hy).2, gain⟩

/-- Each independently verified window supplies a swap for every half-turn board in it. -/
theorem of_window (w : H2FiniteCover.Window) (shape : H2FiniteCover.Shape w)
    (numeric : ∀ g ∈ w.gaps, H2FiniteCover.RowOK w g) {n : ℕ}
    (lo : w.first ≤ n) (hi : n ≤ w.last) (σ : Equiv.Perm (Fin n))
    (turn : Fin.revPerm * σ * Fin.revPerm = σ) : Swap σ := by
  obtain ⟨start, width, gaps, budget⟩ := shape
  let : NeZero n := ⟨by omega⟩
  apply of_average σ
  exact H2CompactInterval.replay start lo hi width w.gaps w.floor
    (fun g hg => ⟨(gaps g hg).1, (gaps g hg).2, numeric g hg⟩) budget σ turn

end H2SwapTailCore
end

namespace SieveWindow5207
open H2FiniteCover
def w : Window := ⟨5207,5366,13,[(5185,801),(5135,732),(5195,716),(5165,678),(5155,671),(5125,636),(5105,560),(5095,542),(5189,491),(5065,488),(5191,487),(5161,486),(5197,475),(5015,441),(5179,435),(5171,432),(5045,427),(5153,426),(5167,425),(5183,417),(5205,410),(5141,395),(5177,383),(5075,382),(5147,377),(5083,375),(5203,371),(5035,362),(5201,359),(5143,358),(4985,346),(5123,326),(5107,316),(5057,313),(5175,303)]⟩
set_option maxRecDepth 50000 in
theorem shape : Shape w := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5185 : H2IntervalSweep.floorOK 5207 5366 5185 (H2RemainderSieve.mask 5185 13) 801=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5135 : H2IntervalSweep.floorOK 5207 5366 5135 (H2RemainderSieve.mask 5135 13) 732=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5195 : H2IntervalSweep.floorOK 5207 5366 5195 (H2RemainderSieve.mask 5195 13) 716=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5165 : H2IntervalSweep.floorOK 5207 5366 5165 (H2RemainderSieve.mask 5165 13) 678=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5155 : H2IntervalSweep.floorOK 5207 5366 5155 (H2RemainderSieve.mask 5155 13) 671=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5125 : H2IntervalSweep.floorOK 5207 5366 5125 (H2RemainderSieve.mask 5125 13) 636=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5105 : H2IntervalSweep.floorOK 5207 5366 5105 (H2RemainderSieve.mask 5105 13) 560=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5095 : H2IntervalSweep.floorOK 5207 5366 5095 (H2RemainderSieve.mask 5095 13) 542=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5189 : H2IntervalSweep.floorOK 5207 5366 5189 (H2RemainderSieve.mask 5189 13) 491=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5065 : H2IntervalSweep.floorOK 5207 5366 5065 (H2RemainderSieve.mask 5065 13) 488=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5191 : H2IntervalSweep.floorOK 5207 5366 5191 (H2RemainderSieve.mask 5191 13) 487=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5161 : H2IntervalSweep.floorOK 5207 5366 5161 (H2RemainderSieve.mask 5161 13) 486=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5197 : H2IntervalSweep.floorOK 5207 5366 5197 (H2RemainderSieve.mask 5197 13) 475=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5015 : H2IntervalSweep.floorOK 5207 5366 5015 (H2RemainderSieve.mask 5015 13) 441=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5179 : H2IntervalSweep.floorOK 5207 5366 5179 (H2RemainderSieve.mask 5179 13) 435=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5171 : H2IntervalSweep.floorOK 5207 5366 5171 (H2RemainderSieve.mask 5171 13) 432=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5045 : H2IntervalSweep.floorOK 5207 5366 5045 (H2RemainderSieve.mask 5045 13) 427=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5153 : H2IntervalSweep.floorOK 5207 5366 5153 (H2RemainderSieve.mask 5153 13) 426=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5167 : H2IntervalSweep.floorOK 5207 5366 5167 (H2RemainderSieve.mask 5167 13) 425=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5183 : H2IntervalSweep.floorOK 5207 5366 5183 (H2RemainderSieve.mask 5183 13) 417=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5205 : H2IntervalSweep.floorOK 5207 5366 5205 (H2RemainderSieve.mask 5205 13) 410=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5141 : H2IntervalSweep.floorOK 5207 5366 5141 (H2RemainderSieve.mask 5141 13) 395=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5177 : H2IntervalSweep.floorOK 5207 5366 5177 (H2RemainderSieve.mask 5177 13) 383=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5075 : H2IntervalSweep.floorOK 5207 5366 5075 (H2RemainderSieve.mask 5075 13) 382=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5147 : H2IntervalSweep.floorOK 5207 5366 5147 (H2RemainderSieve.mask 5147 13) 377=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5083 : H2IntervalSweep.floorOK 5207 5366 5083 (H2RemainderSieve.mask 5083 13) 375=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5203 : H2IntervalSweep.floorOK 5207 5366 5203 (H2RemainderSieve.mask 5203 13) 371=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5035 : H2IntervalSweep.floorOK 5207 5366 5035 (H2RemainderSieve.mask 5035 13) 362=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5201 : H2IntervalSweep.floorOK 5207 5366 5201 (H2RemainderSieve.mask 5201 13) 359=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5143 : H2IntervalSweep.floorOK 5207 5366 5143 (H2RemainderSieve.mask 5143 13) 358=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row4985 : H2IntervalSweep.floorOK 5207 5366 4985 (H2RemainderSieve.mask 4985 13) 346=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5123 : H2IntervalSweep.floorOK 5207 5366 5123 (H2RemainderSieve.mask 5123 13) 326=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5107 : H2IntervalSweep.floorOK 5207 5366 5107 (H2RemainderSieve.mask 5107 13) 316=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5057 : H2IntervalSweep.floorOK 5207 5366 5057 (H2RemainderSieve.mask 5057 13) 313=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5175 : H2IntervalSweep.floorOK 5207 5366 5175 (H2RemainderSieve.mask 5175 13) 303=true := by decide +kernel
theorem numeric : ∀ g ∈ w.gaps, RowOK w g := by
  intro g hg
  change g ∈ ([5185,5135,5195,5165,5155,5125,5105,5095,5189,5065,5191,5161,5197,5015,5179,5171,5045,5153,5167,5183,5205,5141,5177,5075,5147,5083,5203,5035,5201,5143,4985,5123,5107,5057,5175] : List Nat).toFinset at hg
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5185
  · exact row5135
  · exact row5195
  · exact row5165
  · exact row5155
  · exact row5125
  · exact row5105
  · exact row5095
  · exact row5189
  · exact row5065
  · exact row5191
  · exact row5161
  · exact row5197
  · exact row5015
  · exact row5179
  · exact row5171
  · exact row5045
  · exact row5153
  · exact row5167
  · exact row5183
  · exact row5205
  · exact row5141
  · exact row5177
  · exact row5075
  · exact row5147
  · exact row5083
  · exact row5203
  · exact row5035
  · exact row5201
  · exact row5143
  · exact row4985
  · exact row5123
  · exact row5107
  · exact row5057
  · exact row5175
end SieveWindow5207
namespace SieveWindow5367
open H2FiniteCover
def w : Window := ⟨5367,5530,13,[(5365,851),(5345,761),(5305,711),(5315,658),(5335,624),(5275,623),(5245,606),(5255,561),(5351,516),(5285,512),(5185,509),(5333,482),(5353,480),(5363,475),(5321,467),(5359,452),(5347,449),(5135,444),(5317,440),(5195,425),(5323,424),(5329,418),(5309,403),(5303,402),(5291,393),(5311,387),(5165,383),(5357,380),(5155,379),(5225,374),(5287,370),(5339,363),(5297,355),(5125,353),(5355,341)]⟩
set_option maxRecDepth 50000 in
theorem shape : Shape w := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5365 : H2IntervalSweep.floorOK 5367 5530 5365 (H2RemainderSieve.mask 5365 13) 851=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5345 : H2IntervalSweep.floorOK 5367 5530 5345 (H2RemainderSieve.mask 5345 13) 761=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5305 : H2IntervalSweep.floorOK 5367 5530 5305 (H2RemainderSieve.mask 5305 13) 711=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5315 : H2IntervalSweep.floorOK 5367 5530 5315 (H2RemainderSieve.mask 5315 13) 658=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5335 : H2IntervalSweep.floorOK 5367 5530 5335 (H2RemainderSieve.mask 5335 13) 624=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5275 : H2IntervalSweep.floorOK 5367 5530 5275 (H2RemainderSieve.mask 5275 13) 623=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5245 : H2IntervalSweep.floorOK 5367 5530 5245 (H2RemainderSieve.mask 5245 13) 606=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5255 : H2IntervalSweep.floorOK 5367 5530 5255 (H2RemainderSieve.mask 5255 13) 561=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5351 : H2IntervalSweep.floorOK 5367 5530 5351 (H2RemainderSieve.mask 5351 13) 516=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5285 : H2IntervalSweep.floorOK 5367 5530 5285 (H2RemainderSieve.mask 5285 13) 512=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5185 : H2IntervalSweep.floorOK 5367 5530 5185 (H2RemainderSieve.mask 5185 13) 509=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5333 : H2IntervalSweep.floorOK 5367 5530 5333 (H2RemainderSieve.mask 5333 13) 482=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5353 : H2IntervalSweep.floorOK 5367 5530 5353 (H2RemainderSieve.mask 5353 13) 480=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5363 : H2IntervalSweep.floorOK 5367 5530 5363 (H2RemainderSieve.mask 5363 13) 475=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5321 : H2IntervalSweep.floorOK 5367 5530 5321 (H2RemainderSieve.mask 5321 13) 467=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5359 : H2IntervalSweep.floorOK 5367 5530 5359 (H2RemainderSieve.mask 5359 13) 452=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5347 : H2IntervalSweep.floorOK 5367 5530 5347 (H2RemainderSieve.mask 5347 13) 449=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5135 : H2IntervalSweep.floorOK 5367 5530 5135 (H2RemainderSieve.mask 5135 13) 444=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5317 : H2IntervalSweep.floorOK 5367 5530 5317 (H2RemainderSieve.mask 5317 13) 440=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5195 : H2IntervalSweep.floorOK 5367 5530 5195 (H2RemainderSieve.mask 5195 13) 425=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5323 : H2IntervalSweep.floorOK 5367 5530 5323 (H2RemainderSieve.mask 5323 13) 424=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5329 : H2IntervalSweep.floorOK 5367 5530 5329 (H2RemainderSieve.mask 5329 13) 418=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5309 : H2IntervalSweep.floorOK 5367 5530 5309 (H2RemainderSieve.mask 5309 13) 403=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5303 : H2IntervalSweep.floorOK 5367 5530 5303 (H2RemainderSieve.mask 5303 13) 402=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5291 : H2IntervalSweep.floorOK 5367 5530 5291 (H2RemainderSieve.mask 5291 13) 393=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5311 : H2IntervalSweep.floorOK 5367 5530 5311 (H2RemainderSieve.mask 5311 13) 387=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5165 : H2IntervalSweep.floorOK 5367 5530 5165 (H2RemainderSieve.mask 5165 13) 383=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5357 : H2IntervalSweep.floorOK 5367 5530 5357 (H2RemainderSieve.mask 5357 13) 380=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5155 : H2IntervalSweep.floorOK 5367 5530 5155 (H2RemainderSieve.mask 5155 13) 379=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5225 : H2IntervalSweep.floorOK 5367 5530 5225 (H2RemainderSieve.mask 5225 13) 374=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5287 : H2IntervalSweep.floorOK 5367 5530 5287 (H2RemainderSieve.mask 5287 13) 370=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5339 : H2IntervalSweep.floorOK 5367 5530 5339 (H2RemainderSieve.mask 5339 13) 363=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5297 : H2IntervalSweep.floorOK 5367 5530 5297 (H2RemainderSieve.mask 5297 13) 355=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5125 : H2IntervalSweep.floorOK 5367 5530 5125 (H2RemainderSieve.mask 5125 13) 353=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5355 : H2IntervalSweep.floorOK 5367 5530 5355 (H2RemainderSieve.mask 5355 13) 341=true := by decide +kernel
theorem numeric : ∀ g ∈ w.gaps, RowOK w g := by
  intro g hg
  change g ∈ ([5365,5345,5305,5315,5335,5275,5245,5255,5351,5285,5185,5333,5353,5363,5321,5359,5347,5135,5317,5195,5323,5329,5309,5303,5291,5311,5165,5357,5155,5225,5287,5339,5297,5125,5355] : List Nat).toFinset at hg
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5365
  · exact row5345
  · exact row5305
  · exact row5315
  · exact row5335
  · exact row5275
  · exact row5245
  · exact row5255
  · exact row5351
  · exact row5285
  · exact row5185
  · exact row5333
  · exact row5353
  · exact row5363
  · exact row5321
  · exact row5359
  · exact row5347
  · exact row5135
  · exact row5317
  · exact row5195
  · exact row5323
  · exact row5329
  · exact row5309
  · exact row5303
  · exact row5291
  · exact row5311
  · exact row5165
  · exact row5357
  · exact row5155
  · exact row5225
  · exact row5287
  · exact row5339
  · exact row5297
  · exact row5125
  · exact row5355
end SieveWindow5367
namespace SieveWindow5531
open H2FiniteCover
def w : Window := ⟨5531,5699,13,[(5525,1037),(5515,755),(5485,694),(5465,676),(5455,645),(5435,622),(5395,621),(5495,583),(5365,554),(5405,530),(5527,523),(5521,521),(5513,521),(5501,491),(5473,484),(5519,479),(5503,476),(5375,471),(5345,470),(5491,466),(5507,460),(5497,438),(5447,437),(5305,421),(5471,414),(5477,410),(5425,392),(5483,387),(5505,385),(5479,385),(5449,370),(5489,365),(5459,362),(5437,362)]⟩
set_option maxRecDepth 50000 in
theorem shape : Shape w := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5525 : H2IntervalSweep.floorOK 5531 5699 5525 (H2RemainderSieve.mask 5525 13) 1037=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5515 : H2IntervalSweep.floorOK 5531 5699 5515 (H2RemainderSieve.mask 5515 13) 755=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5485 : H2IntervalSweep.floorOK 5531 5699 5485 (H2RemainderSieve.mask 5485 13) 694=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5465 : H2IntervalSweep.floorOK 5531 5699 5465 (H2RemainderSieve.mask 5465 13) 676=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5455 : H2IntervalSweep.floorOK 5531 5699 5455 (H2RemainderSieve.mask 5455 13) 645=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5435 : H2IntervalSweep.floorOK 5531 5699 5435 (H2RemainderSieve.mask 5435 13) 622=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5395 : H2IntervalSweep.floorOK 5531 5699 5395 (H2RemainderSieve.mask 5395 13) 621=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5495 : H2IntervalSweep.floorOK 5531 5699 5495 (H2RemainderSieve.mask 5495 13) 583=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5365 : H2IntervalSweep.floorOK 5531 5699 5365 (H2RemainderSieve.mask 5365 13) 554=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5405 : H2IntervalSweep.floorOK 5531 5699 5405 (H2RemainderSieve.mask 5405 13) 530=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5527 : H2IntervalSweep.floorOK 5531 5699 5527 (H2RemainderSieve.mask 5527 13) 523=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5521 : H2IntervalSweep.floorOK 5531 5699 5521 (H2RemainderSieve.mask 5521 13) 521=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5513 : H2IntervalSweep.floorOK 5531 5699 5513 (H2RemainderSieve.mask 5513 13) 521=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5501 : H2IntervalSweep.floorOK 5531 5699 5501 (H2RemainderSieve.mask 5501 13) 491=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5473 : H2IntervalSweep.floorOK 5531 5699 5473 (H2RemainderSieve.mask 5473 13) 484=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5519 : H2IntervalSweep.floorOK 5531 5699 5519 (H2RemainderSieve.mask 5519 13) 479=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5503 : H2IntervalSweep.floorOK 5531 5699 5503 (H2RemainderSieve.mask 5503 13) 476=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5375 : H2IntervalSweep.floorOK 5531 5699 5375 (H2RemainderSieve.mask 5375 13) 471=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5345 : H2IntervalSweep.floorOK 5531 5699 5345 (H2RemainderSieve.mask 5345 13) 470=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5491 : H2IntervalSweep.floorOK 5531 5699 5491 (H2RemainderSieve.mask 5491 13) 466=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5507 : H2IntervalSweep.floorOK 5531 5699 5507 (H2RemainderSieve.mask 5507 13) 460=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5497 : H2IntervalSweep.floorOK 5531 5699 5497 (H2RemainderSieve.mask 5497 13) 438=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5447 : H2IntervalSweep.floorOK 5531 5699 5447 (H2RemainderSieve.mask 5447 13) 437=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5305 : H2IntervalSweep.floorOK 5531 5699 5305 (H2RemainderSieve.mask 5305 13) 421=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5471 : H2IntervalSweep.floorOK 5531 5699 5471 (H2RemainderSieve.mask 5471 13) 414=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5477 : H2IntervalSweep.floorOK 5531 5699 5477 (H2RemainderSieve.mask 5477 13) 410=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5425 : H2IntervalSweep.floorOK 5531 5699 5425 (H2RemainderSieve.mask 5425 13) 392=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5483 : H2IntervalSweep.floorOK 5531 5699 5483 (H2RemainderSieve.mask 5483 13) 387=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5505 : H2IntervalSweep.floorOK 5531 5699 5505 (H2RemainderSieve.mask 5505 13) 385=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5479 : H2IntervalSweep.floorOK 5531 5699 5479 (H2RemainderSieve.mask 5479 13) 385=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5449 : H2IntervalSweep.floorOK 5531 5699 5449 (H2RemainderSieve.mask 5449 13) 370=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5489 : H2IntervalSweep.floorOK 5531 5699 5489 (H2RemainderSieve.mask 5489 13) 365=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5459 : H2IntervalSweep.floorOK 5531 5699 5459 (H2RemainderSieve.mask 5459 13) 362=true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 400000 in
theorem row5437 : H2IntervalSweep.floorOK 5531 5699 5437 (H2RemainderSieve.mask 5437 13) 362=true := by decide +kernel
theorem numeric : ∀ g ∈ w.gaps, RowOK w g := by
  intro g hg
  change g ∈ ([5525,5515,5485,5465,5455,5435,5395,5495,5365,5405,5527,5521,5513,5501,5473,5519,5503,5375,5345,5491,5507,5497,5447,5305,5471,5477,5425,5483,5505,5479,5449,5489,5459,5437] : List Nat).toFinset at hg
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5525
  · exact row5515
  · exact row5485
  · exact row5465
  · exact row5455
  · exact row5435
  · exact row5395
  · exact row5495
  · exact row5365
  · exact row5405
  · exact row5527
  · exact row5521
  · exact row5513
  · exact row5501
  · exact row5473
  · exact row5519
  · exact row5503
  · exact row5375
  · exact row5345
  · exact row5491
  · exact row5507
  · exact row5497
  · exact row5447
  · exact row5305
  · exact row5471
  · exact row5477
  · exact row5425
  · exact row5483
  · exact row5505
  · exact row5479
  · exact row5449
  · exact row5489
  · exact row5459
  · exact row5437
end SieveWindow5531
theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n _ lo hi σ turn
  by_cases h5207 : n ≤ 5366
  · exact H2SwapTailCore.of_window SieveWindow5207.w SieveWindow5207.shape SieveWindow5207.numeric (show 5207 ≤ n by omega) (show n ≤ 5366 by omega) σ turn
  by_cases h5367 : n ≤ 5530
  · exact H2SwapTailCore.of_window SieveWindow5367.w SieveWindow5367.shape SieveWindow5367.numeric (show 5367 ≤ n by omega) (show n ≤ 5530 by omega) σ turn
  exact H2SwapTailCore.of_window SieveWindow5531.w SieveWindow5531.shape SieveWindow5531.numeric (show 5531 ≤ n by omega) (show n ≤ 5699 by omega) σ turn
