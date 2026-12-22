import OMAReductions.R_arxiv_1811_10503_R2_H2_R2
import Mathlib

/-!
# A projection for the remaining dense power table

Reduction arxiv-1811.10503.R2.H2.R2.H2.R1
Credit: @Valdemar1703. Building on the reductions by @ethduke and
@Valdemar1703 and the lifting, two layers and averaging ideas of
@mariebks (LeftToSolve notes 2525883 and 2793851–2793854 on
arxiv-1811.10503). The reflection argument follows Di and Peng,
arXiv:2612.26628, Lemmas 1 and 2, yielding the displacement theorem
of M. Hall. The reverse matching lemma also appears in our H1 proof.

Identify opposite elements through their squares. The projected exponents
fill a cyclic group of order M = (p-1)/2, with a second copy of a d-set
where d = k-M. Its asymmetry follows from the second and sixth moments
of an interval in the original field. After choosing the two layers, a
counting argument rules out every obstruction to lifting the signs.

The average over a class of assignments is handled by an involution on
pairs of assignments. It exchanges entries on the largest region where
the label and output sets coincide. The proof uses integer sums only.
When 3d < M, a spare position suffices, without any further hypothesis.
The boundary case p = 13 and d = 2 uses finite certificates.
-/

namespace IntervalPairs

open Finset
open scoped Classical

variable {p : ℕ}

theorem square_sum (b d : ℕ) :
    12 * (∑ i ∈ range d, ((b : ZMod p) + 1 + i)^2) =
    (d : ZMod p) * (3*(2*(b : ZMod p)+d+1)^2 + d^2 - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

set_option maxHeartbeats 1500000 in
theorem sixth_sum (b d : ℕ) :
    1344 * (∑ i ∈ range d, ((b : ZMod p) + 1 + i)^6) =
    (d : ZMod p) * (21*(2*(b : ZMod p)+d+1)^6 +
      105*(2*(b : ZMod p)+d+1)^4*((d : ZMod p)^2-1) +
      21*(2*(b : ZMod p)+d+1)^2*((d : ZMod p)^2-1)*(3*(d : ZMod p)^2-7) +
      ((d : ZMod p)^2-1)*(3*(d : ZMod p)^4-18*(d : ZMod p)^2+31)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

theorem eliminate (x d : ZMod p) (h : 3*x^2+d^2-1=0)
    (g : 21*x^6 + 105*x^4*(d^2-1) + 21*x^2*(d^2-1)*(3*d^2-7) +
      (d^2-1)*(3*d^4-18*d^2+31) = 0) :
    16*(d-2)*(d+2)*(d-1)*(d+1)*(2*d-1)*(2*d+1) = 0 := by
  linear_combination (63*x^4 + 294*(d^2-1)*x^2 + (d^2-1)*(91*d^2-343))*h - 9*g

variable [Fact (Nat.Prime p)]

theorem cast_nonzero {a : ℕ} (h : 0 < a) (ha : a < p) : (a : ZMod p) ≠ 0 :=
  fun e => (Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff a p).mp e)).not_gt ha

theorem moments (b d : ℕ) (hp : 13 ≤ p) (hd : 3 ≤ d) (hu : 2*d+1 < p)
    (h : (∑ i ∈ range d, ((b : ZMod p) + 1 + i)^2) = 0)
    (g : (∑ i ∈ range d, ((b : ZMod p) + 1 + i)^6) = 0) : False := by
  have hn : (d : ZMod p) ≠ 0 := cast_nonzero (by omega) (by omega)
  have f := square_sum (p := p) b d
  have l := sixth_sum (p := p) b d
  rw [h, mul_zero] at f
  rw [g, mul_zero] at l
  have e := eliminate (p := p) (2*(b : ZMod p)+(d : ZMod p)+1) (d : ZMod p) ((mul_eq_zero.mp f.symm).resolve_left hn)
    ((mul_eq_zero.mp l.symm).resolve_left hn)
  have small : ∀ a : ℕ, 0 < a → a < p → (a : ZMod p) ≠ 0 :=
    fun _ => cast_nonzero
  have two : (2 : ZMod p) ≠ 0 := by simpa using small 2 (by omega) (by omega)
  have hc : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 2^4 by ring]
    exact pow_ne_zero _ two
  have h1 : (d : ZMod p)-2 ≠ 0 := by
    simpa [Nat.cast_sub (show 2 ≤ d by omega)] using small (d-2) (by omega) (by omega)
  have h2 : (d : ZMod p)+2 ≠ 0 := by
    simpa using small (d+2) (by omega) (by omega)
  have h3 : (d : ZMod p)-1 ≠ 0 := by
    simpa [Nat.cast_sub (show 1 ≤ d by omega)] using small (d-1) (by omega) (by omega)
  have h4 : (d : ZMod p)+1 ≠ 0 := by
    simpa using small (d+1) (by omega) (by omega)
  have h5 : 2*(d : ZMod p)-1 ≠ 0 := by
    simpa [Nat.cast_sub (show 1 ≤ 2*d by omega)] using small (2*d-1) (by omega) (by omega)
  have h6 : 2*(d : ZMod p)+1 ≠ 0 := by
    simpa using small (2*d+1) (by omega) hu
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hc h1) h2) h3) h4) h5) h6 e

theorem odd_sum (S : Finset (ZMod p)) (hp : 13 ≤ p)
    (hs : ∀ x ∈ S, -x ∈ S) (f : ZMod p → ZMod p) (hf : ∀ x, f (-x) = -f x) :
    ∑ x ∈ S, f x = 0 := by
  have eq : ∑ x ∈ S, f x = ∑ x ∈ S, -f x := by
    refine sum_nbij' (fun x => -x) (fun x => -x) hs hs
      (fun x _ => neg_neg x) (fun x _ => neg_neg x) ?_
    intro x _
    rw [hf, neg_neg]
  rw [sum_neg_distrib] at eq
  have two : (2 : ZMod p) ≠ 0 := by
    simpa using cast_nonzero (a := 2) (p := p) (by omega) (by omega)
  apply (mul_eq_zero.mp _).resolve_left two
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp eq

theorem low_sq_inj {x y : ℕ} (hx : 2*x < p) (hy : 2*y < p)
    (h : (x : ZMod p)^2 = (y : ZMod p)^2) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · have g := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (by omega : x < p), ZMod.val_natCast_of_lt (by omega : y < p)] at g
  · by_contra hn
    apply cast_nonzero (p := p) (a := x+y) (by omega) (by omega)
    rw [Nat.cast_add, e, neg_add_cancel]

theorem interval_asymmetry (b d : ℕ) (hp : 13 ≤ p) (hd : 3 ≤ d) (hu : 2*d+1 < p)
    (hb : 2*(b+d) < p) :
    ∃ i ∈ Icc (b+1) (b+d), ∀ j ∈ Icc (b+1) (b+d), -(i : ZMod p)^2 ≠ (j : ZMod p)^2 := by
  by_contra! h
  let f (i : ℕ) := ((b : ZMod p) + 1 + (i : ZMod p))^2
  have fe (i : ℕ) : f i = ((↑(b+1+i) : ZMod p))^2 := by simp [f]
  have hi : Set.InjOn f ↑(range d) := by
    intro x hx y hy he
    rw [fe, fe] at he
    have := mem_range.mp hx
    have := mem_range.mp hy
    exact Nat.add_left_cancel (low_sq_inj (by omega) (by omega) he)
  let S := (range d).image f
  have hs : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    obtain ⟨j,hj,e⟩ := h (b+1+i) (mem_Icc.mpr (by omega))
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    refine mem_image.mpr ⟨j-(b+1), mem_range.mpr (by omega), ?_⟩
    rw [fe, fe, Nat.add_sub_of_le h1, e]
  apply moments (p := p) b d hp hd hu
  · have e := odd_sum S hp hs id (fun _ => rfl)
    rw [show S = (range d).image f from rfl, sum_image hi] at e
    exact e
  · have e := odd_sum S hp hs (fun x => x^3) (fun x => by ring)
    rw [show S = (range d).image f from rfl, sum_image hi] at e
    simpa only [f, ← pow_mul] using e

end IntervalPairs

namespace IntervalPairs

open Finset
open scoped Classical

-- From our earlier signed matching argument for p congruent to 3 modulo 4.
theorem mem_low {r s i : ℕ} : i ∈ (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1)) ↔
    1 ≤ i ∧ ((i % 2 = 0 ∧ i ≤ 2*r) ∨ (i % 2 = 1 ∧ i ≤ 2*s)) := by
  simp only [mem_union,mem_image,mem_range]
  constructor
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> omega
  · rintro ⟨h,hh | hh⟩
    · exact .inl ⟨i/2-1, by omega, by omega⟩
    · exact .inr ⟨i/2, by omega, by omega⟩

theorem card_low (r s : ℕ) : (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1)).card = r+s := by
  have hd : Disjoint ((range r).image fun i => 2*i+2)
      ((range s).image fun i => 2*i+1) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨x, _, he⟩ := mem_image.mp hi
    obtain ⟨y, _, hf⟩ := mem_image.mp hj
    omega
  rw [card_union_of_disjoint hd, card_image_of_injective, card_image_of_injective,
    card_range, card_range] <;> intro i j h <;> dsimp only at h <;> omega


variable {p n k : ℕ} [Fact (Nat.Prime p)]

theorem full_and_asymmetric (hn : 8 ≤ n) (hk : k ≤ n) (hp : n+2 ≤ p) (hpk : p < 2*k)
    (h4 : p%4 = 1) (E : Finset ℕ)
    (he : ∀ i, i ∈ E ↔ 1 ≤ i ∧ ((i % 2 = 0 ∧ i ≤ 2*(k-(n+1)/2)) ∨
      (i % 2 = 1 ∧ i ≤ 2*((n+1)/2))))
    (B : Finset (ZMod p)) (hb : ∀ x : ZMod p, x ∈ B ↔ x.val ∈ E) :
    (∀ x : ZMod p, x ≠ 0 → x ∈ B ∨ -x ∈ B) ∧
    (3 ≤ k-p/2 → ∃ t ∈ B, -t ∈ B ∧ ∀ x ∈ B, -x ∈ B → -(t^2) ≠ x^2) := by
  have negval (x : ZMod p) (hx : x ≠ 0) : (-x).val = p-x.val := by
    let _ : NeZero x := ⟨hx⟩
    exact ZMod.val_neg_of_ne_zero _
  have full (x : ZMod p) (hx : x ≠ 0) : x ∈ B ∨ -x ∈ B := by
    rw [hb, hb, he, he, negval x hx]
    have := ZMod.val_lt x
    have := ZMod.val_pos.mpr hx
    omega
  refine ⟨full, ?_⟩
  intro hd
  let b := p/2-(n+1)/2
  let d := k-p/2
  have hp13 : 13 ≤ p := by omega
  have hu : 2*d+1 < p := by unfold d; omega
  have hbd : 2*(b+d) < p := by unfold b d; omega
  obtain ⟨i,hi,hi'⟩ := interval_asymmetry b d hp13 hd hu hbd
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  let t : ZMod p := ↑(2*i)
  have vt : t.val = 2*i := ZMod.val_natCast_of_lt (by omega)
  have tn : t ≠ 0 := ZMod.val_pos.mp (by omega)
  have tp : t ∈ B := by rw [hb, he, vt]; unfold b d at *; omega
  have tm : -t ∈ B := by rw [hb, he, negval t tn, vt]; unfold b d at *; omega
  refine ⟨t,tp,tm,?_⟩
  intro x hx hx' h
  rw [hb, he] at hx
  have xn : x ≠ 0 := ZMod.val_pos.mp hx.1
  rw [hb, he, negval x xn] at hx'
  have xl := ZMod.val_lt x
  have hj : ∃ j ∈ Icc (b+1) (b+d), (↑(2*j) : ZMod p)^2 = x^2 := by
    by_cases hpar : x.val % 2 = 0
    · refine ⟨x.val/2, mem_Icc.mpr (by unfold b d; omega), ?_⟩
      rw [show 2*(x.val/2) = x.val by omega, ZMod.natCast_zmod_val]
    · refine ⟨(p-x.val)/2, mem_Icc.mpr (by unfold b d; omega), ?_⟩
      rw [show 2*((p-x.val)/2) = (-x).val by rw [negval x xn]; omega,
        ZMod.natCast_zmod_val, neg_sq]
  obtain ⟨j,hj,hjx⟩ := hj
  apply hi' j hj
  have two : (2 : ZMod p) ≠ 0 := by
    simpa using cast_nonzero (p := p) (a := 2) (by omega) (by omega)
  apply mul_left_cancel₀ (pow_ne_zero 2 two)
  rw [mul_neg, ← mul_pow, ← mul_pow, ← Nat.cast_ofNat (R := ZMod p) (n := 2),
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact h.trans hjx.symm

theorem transfer (hn : 8 ≤ n) (hk : k ≤ n) (hp : n+2 ≤ p) (hpk : p < 2*k)
    (h4 : p%4 = 1) (A : Finset (ZMod p)) (ha : A.card = k)
    (h : ∀ B : Finset (ZMod p), B.card = A.card → 0 ∉ B →
      (∀ x : ZMod p, x ≠ 0 → x ∈ B ∨ -x ∈ B) →
      (3 ≤ k-p/2 → ∃ t ∈ B, -t ∈ B ∧ ∀ x ∈ B, -x ∈ B → -(t^2) ≠ x^2) →
      ∃ f : ZMod p → ZMod p, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A ∧
        Set.InjOn (fun a => a * f a) A) :
    ∃ e : ZMod p → ℕ, (∀ x ∈ A, e x ∈
      (((Finset.range (k-(n+1)/2)).image fun i => 2*i+2) ∪
        ((Finset.range ((n+1)/2)).image fun i => 2*i+1))) ∧
      Set.InjOn e A ∧ Set.InjOn (fun x => x * (e x : ZMod p)) A := by
  let E := (((range (k-(n+1)/2)).image fun i => 2*i+2) ∪
        ((range ((n+1)/2)).image fun i => 2*i+1))
  let B := E.image (fun i : ℕ => (i : ZMod p))
  have va (i) (hi : i ∈ E) : (i : ZMod p).val = i := by
    have := mem_low.mp hi
    exact ZMod.val_natCast_of_lt (by omega)
  have cb : B.card = k := by
    unfold B E
    rw [card_image_of_injOn,card_low]
    · omega
    intro i hi j hj eq
    exact (va i hi).symm.trans ((congrArg ZMod.val eq).trans (va j hj))
  have hb (x : ZMod p) : x ∈ B ↔ x.val ∈ E := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rwa [va i hi]
    · exact fun h => mem_image.mpr ⟨x.val,h,ZMod.natCast_zmod_val x⟩
  have b0 : 0 ∉ B := by rw [hb,ZMod.val_zero,mem_low]; omega
  obtain ⟨full,asym⟩ := full_and_asymmetric hn hk hp hpk h4 E (fun _ => mem_low) B hb
  obtain ⟨f,hf,fi,fp⟩ := h B (cb.trans ha.symm) b0 full asym
  refine ⟨fun x => (f x).val, fun x hx => (hb _).mp (hf x hx),?_,?_⟩
  · intro x hx y hy he
    exact fi hx hy (ZMod.val_injective p he)
  · intro x hx y hy he
    apply fp hx hy
    simpa only [ZMod.natCast_zmod_val] using he

end IntervalPairs

namespace PairedLift

open Finset
open scoped Classical

variable {F I : Type} [Field F] {A : Finset F}

theorem flip_one (x : I → F) (X : I → F) (hx : ∀ i, x i ∈ A)
    (hi : Function.Injective x) (he : ∀ i, (x i)^2 = X i)
    {i j : I} (hne : i ≠ j) (hs : X i = X j) :
    ∃ x' : I → F, (∀ a, x' a ∈ A) ∧ Function.Injective x' ∧
      (∀ a, (x' a)^2 = X a) ∧ x' i = -x i ∧
      ∀ a, a ≠ i → a ≠ j → x' a = x a := by
  let e := Equiv.swap i j
  have eq : x j = -x i := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_left (fun h => hne (hi h.symm))
    rw [he, he, hs]
  refine ⟨x ∘ e, fun a => hx _, hi.comp e.injective, ?_, ?_, ?_⟩
  · intro a
    simp only [Function.comp_apply, he]
    by_cases h : a = i
    · simpa only [h, e, Equiv.swap_apply_left] using hs.symm
    by_cases g : a = j
    · simpa only [g, e, Equiv.swap_apply_right] using hs
    rw [show e a = a from Equiv.swap_apply_of_ne_of_ne h g]
  · simpa only [Function.comp_apply, e, Equiv.swap_apply_left] using eq
  · intro a ha hb
    simp only [Function.comp_apply, e, Equiv.swap_apply_of_ne_of_ne ha hb]

theorem extend_sign (X Y x y : I → F) {S : Finset I} {i : I}
    (hx : ∀ a, x a ^ 2 = X a) (hy : ∀ a, y a ^ 2 = Y a)
    (hsmall : ∀ i j k, j ≠ i → k ≠ i →
      X i * Y i = X j * Y j → X i * Y i = X k * Y k → j = k)
    (hn : ∀ z : F, z ≠ 0 → -z ≠ z)
    (hz : x i*y i ≠ 0)
    (hi : Set.InjOn (fun a => x a * y a) ↑(S.erase i))
    (hbad : ¬ Set.InjOn (fun a => x a * y a) ↑S) :
    (∃ j ∈ S, j ≠ i ∧ X i * Y i = X j * Y j) ∧
    ∀ z : I → F, (∀ a ∈ S.erase i, z a = x a*y a) → z i = -(x i*y i) → Set.InjOn z ↑S := by
  have he : ∃ j ∈ S.erase i, x i * y i = x j * y j := by
    by_contra! hne
    apply hbad
    intro a ha b hb eq
    by_cases h1 : a = i
    · subst a
      by_contra h2
      exact hne b (mem_erase.mpr ⟨Ne.symm h2,hb⟩) eq
    by_cases h2 : b = i
    · subst b
      exact (hne a (mem_erase.mpr ⟨h1,ha⟩) eq.symm).elim
    exact hi (mem_erase.mpr ⟨h1,ha⟩) (mem_erase.mpr ⟨h2,hb⟩) eq
  obtain ⟨j,hj,ej⟩ := he
  have pr (a) : (x a*y a)^2 = X a*Y a := by rw [mul_pow,hx,hy]
  have proj : X i*Y i = X j*Y j := by rw [← pr, ← pr j, ej]
  obtain ⟨hnj,hjs⟩ := mem_erase.mp hj
  refine ⟨⟨j,hjs,hnj,proj⟩,?_⟩
  intro z heq zi
  have avoid (a) (ha : a ∈ S.erase i) : z i ≠ z a := by
    rw [zi,heq a ha]
    intro e
    have ep : X i*Y i = X a*Y a := by
      rw [← pr, ← pr a, ← e, neg_sq]
    have := hsmall i j a hnj (mem_erase.mp ha).1 proj ep
    subst a
    exact hn _ hz (e.trans ej.symm)
  intro a ha b hb eq
  by_cases h1 : a = i
  · subst a
    by_contra h2
    exact avoid b (mem_erase.mpr ⟨Ne.symm h2,hb⟩) eq
  have aa := mem_erase.mpr ⟨h1,ha⟩
  by_cases h2 : b = i
  · subst b
    exact (avoid a aa eq.symm).elim
  have bb := mem_erase.mpr ⟨h2,hb⟩
  exact hi aa bb ((heq _ aa).symm.trans (eq.trans (heq _ bb)))

/-- Eliminate sign collisions by induction on the rows whose products must be distinct.
The free edge may come from any of the three coordinates. -/
theorem lift_subset {B : Finset F} (X Y : I → F)
    (x₀ y₀ : I → F) (hx₀ : ∀ a, x₀ a ∈ A) (hy₀ : ∀ a, y₀ a ∈ B)
    (xi₀ : Function.Injective x₀) (yi₀ : Function.Injective y₀)
    (xe₀ : ∀ a, x₀ a ^ 2 = X a) (ye₀ : ∀ a, y₀ a ^ 2 = Y a)
    (ha : 0 ∉ A) (hb : 0 ∉ B) (hn : ∀ z : F, z ≠ 0 → -z ≠ z)
    (hsmall : ∀ i j k, j ≠ i → k ≠ i →
      X i * Y i = X j * Y j → X i * Y i = X k * Y k → j = k)
    (hop : ∀ S : Finset I, S.Nonempty → ∃ i ∈ S,
      (∃ j ∉ S, X i = X j) ∨ (∃ j ∉ S, Y i = Y j) ∨
      ∀ j ∈ S, j ≠ i → X i * Y i ≠ X j * Y j)
    (S : Finset I) :
    ∃ x y : I → F, (∀ a, x a ∈ A) ∧ (∀ a, y a ∈ B) ∧
      Function.Injective x ∧ Function.Injective y ∧
      (∀ a, x a ^ 2 = X a) ∧ (∀ a, y a ^ 2 = Y a) ∧
      Set.InjOn (fun a => x a * y a) ↑S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨x₀,y₀,hx₀,hy₀,xi₀,yi₀,xe₀,ye₀,by simp [h]⟩
    obtain ⟨i,hi,hu⟩ := hop S h
    obtain ⟨x,y,hx,hy,xi,yi,xe,ye,hinj⟩ := ih (S.erase i) (erase_ssubset hi)
    by_cases ok : Set.InjOn (fun a => x a * y a) ↑S
    · exact ⟨x,y,hx,hy,xi,yi,xe,ye,ok⟩
    have nz : x i*y i ≠ 0 := mul_ne_zero (fun e => ha (e ▸ hx i)) (fun e => hb (e ▸ hy i))
    obtain ⟨⟨k,hk,hki,hkz⟩,free⟩ := extend_sign X Y x y xe ye hsmall hn nz hinj ok
    rcases hu with ⟨j,hj,hij⟩|⟨j,hj,hij⟩|hu
    · obtain ⟨u,um,ui,ue,uv,us⟩ := flip_one x X hx xi xe (show i ≠ j from fun e => hj (e ▸ hi)) hij
      refine ⟨u,y,um,hy,ui,yi,ue,ye,free _ ?_ ?_⟩
      · intro a ha'
        obtain ⟨ai,am⟩ := mem_erase.mp ha'
        rw [us a ai (fun e => hj (e ▸ am))]
      · rw [uv, neg_mul]
    · obtain ⟨v,vm,vi,ve,vv,vs⟩ := flip_one y Y hy yi ye (show i ≠ j from fun e => hj (e ▸ hi)) hij
      refine ⟨x,v,hx,vm,xi,vi,xe,ve,free _ ?_ ?_⟩
      · intro a ha'
        obtain ⟨ai,am⟩ := mem_erase.mp ha'
        rw [vs a ai (fun e => hj (e ▸ am))]
      · rw [vv, mul_neg]
    exact (hu k hk hki hkz).elim

theorem lift_matching [Fintype I] {B : Finset F} (X Y : I → F) (hc : Fintype.card I = A.card)
    (hX : ∃ x : I → F, (∀ a, x a ∈ A) ∧ Function.Injective x ∧ ∀ a, x a ^ 2 = X a)
    (hY : ∃ y : I → F, (∀ a, y a ∈ B) ∧ Function.Injective y ∧ ∀ a, y a ^ 2 = Y a)
    (ha : 0 ∉ A) (hb : 0 ∉ B) (hn : ∀ z : F, z ≠ 0 → -z ≠ z)
    (hsmall : ∀ i j k, j ≠ i → k ≠ i →
      X i * Y i = X j * Y j → X i * Y i = X k * Y k → j = k)
    (hop : ∀ S : Finset I, S.Nonempty → ∃ i ∈ S,
      (∃ j ∉ S, X i = X j) ∨ (∃ j ∉ S, Y i = Y j) ∨
      ∀ j ∈ S, j ≠ i → X i * Y i ≠ X j * Y j) :
    ∃ f : F → F, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A ∧ Set.InjOn (fun a => a * f a) A := by
  obtain ⟨x₀,hx₀,xi₀,xe₀⟩ := hX
  obtain ⟨y₀,hy₀,yi₀,ye₀⟩ := hY
  obtain ⟨x,y,hx,hy,xi,yi,_,_,hp⟩ :=
    lift_subset X Y x₀ y₀ hx₀ hy₀ xi₀ yi₀ xe₀ ye₀ ha hb hn hsmall hop univ
  have he : univ.image x = A := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hx i)) ?_
    rw [card_image_of_injective _ xi,card_univ,hc]
  have pre (a : F) (h : a ∈ A) : ∃ i, x i = a := by
    obtain ⟨i,_,e⟩ := mem_image.mp (he.symm ▸ h : a ∈ univ.image x)
    exact ⟨i,e⟩
  choose t ht using fun a h => pre a h
  let f (a : F) := if h : a ∈ A then y (t a h) else 0
  have fy (i : I) : f (x i) = y i := by
    simp only [f,dif_pos (hx i),xi (ht (x i) (hx i))]
  refine ⟨f,?_,?_,?_⟩
  · intro a ha'
    obtain ⟨i,rfl⟩ := pre a ha'
    rw [fy]; apply hy
  · intro a ha' b hb' eq
    obtain ⟨i,rfl⟩ := pre a ha'
    obtain ⟨j,rfl⟩ := pre b hb'
    rw [fy,fy] at eq
    exact congrArg x (yi eq)
  · intro a ha' b hb' eq
    obtain ⟨i,rfl⟩ := pre a ha'
    obtain ⟨j,rfl⟩ := pre b hb'
    dsimp only at eq
    rw [fy,fy] at eq
    exact congrArg x (hp (mem_univ i) (mem_univ j) eq)

end PairedLift

namespace CommonRows

open Finset
open scoped Classical

variable {W J G : Type} [DecidableEq G]

theorem pairs (C : Finset W) (V : Finset G) (f : W → G)
    (hf : ∀ w ∈ C, f w ∈ V) :
    C.card ^ 2 ≤ V.card * ∑ w ∈ C ×ˢ C, if f w.1 = f w.2 then 1 else 0 := by
  let n (x : G) := (C.filter (fun w => f w = x)).card
  have hn : ∑ x ∈ V, n x = C.card := by
    unfold n
    rw [sum_card_fiberwise_eq_card_filter C V f, filter_true_of_mem hf]
  have hs : ∑ w ∈ C ×ˢ C, (if f w.1 = f w.2 then 1 else 0 : ℕ) =
      ∑ x ∈ V, n x ^ 2 := by
    rw [sum_product]
    calc
      _ = ∑ w ∈ C, n (f w) := by
        apply sum_congr rfl
        intro w _
        simp only [n, sum_boole, Nat.cast_id]
        congr 1
        ext v
        simp [eq_comm]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to hf (fun w => n (f w))]
        apply sum_congr rfl
        intro x _
        rw [sum_const_nat (m := n x) (fun w hw => congrArg n (mem_filter.mp hw).2),
          sq]
  have h := sum_mul_sq_le_sq_mul_sq V (fun _ => 1) n
  rw [hs]
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, Nat.cast_id, mul_one, hn] using h

/-- Exchange across two choices to convert pairs with matching primary entries
into common entries within a single choice. -/
theorem exchanges (C : Finset W) (T : Finset J) (V : Finset G)
    (f g : W → J → G) (hc : C.Nonempty) (ht : T.Nonempty)
    (hv : V.card ≤ T.card) (hf : ∀ w ∈ C, ∀ j ∈ T, f w j ∈ V)
    (flip : W × W → W × W)
    (he : ∀ w ∈ C ×ˢ C, flip w ∈ C ×ˢ C ∧ flip (flip w) = w ∧
      ∀ j ∈ T, f (flip w).1 j = f w.1 j ∧ g (flip w).1 j = f w.2 j) :
    C.card ≤ ∑ w ∈ C, ∑ j ∈ T, if f w j = g w j then 1 else 0 := by
  let z (w : W) (j : J) : ℕ := if f w j = g w j then 1 else 0
  have one (j : J) (hj : j ∈ T) :
      C.card ≤ T.card * ∑ w ∈ C, z w j := by
    have e : (∑ w ∈ C ×ˢ C, (if f w.1 j = f w.2 j then 1 else 0 : ℕ)) =
        ∑ w ∈ C ×ˢ C, z w.1 j := by
      refine sum_bij' (fun w _ => flip w) (fun w _ => flip w) (fun w h => (he w h).1)
        (fun w h => (he w h).1) (fun w h => (he w h).2.1) (fun w h => (he w h).2.1) ?_
      intro w hw
      obtain ⟨hl,hr⟩ := (he w hw).2.2 j hj
      simp only [z, hl, hr]
    have h := pairs C V (fun w => f w j) (fun w hw => hf w hw j hj)
    rw [sq,e,sum_product] at h
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hc)
    refine h.trans ?_
    simp only [sum_const, smul_eq_mul, ← mul_sum]
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv)
  have h := sum_le_sum one
  rw [← mul_sum, sum_comm] at h
  simp only [sum_const, smul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_left h (card_pos.mpr ht)

theorem partition {K : Type} [DecidableEq K] (Q : Finset W) (key : W → K) (N : W → ℕ)
    (bound : ∀ t ∈ Q.image key, let C := Q.filter (fun w => key w = t)
      C.card ≤ ∑ w ∈ C, N w) :
    Q.card ≤ ∑ w ∈ Q, N w := by
  have hm (w) (h : w ∈ Q) := mem_image_of_mem key h
  have h := sum_le_sum (s := Q.image key)
    (f := fun t => (Q.filter (fun w => key w = t)).card)
    (g := fun t => ∑ w ∈ Q with key w = t, N w) bound
  rw [sum_fiberwise_of_maps_to hm N, sum_card_fiberwise_eq_card_filter Q (Q.image key) key,
    filter_true_of_mem hm] at h
  exact h

theorem maximal (P : Finset G) (R : Finset G → Prop)
    (he : R ∅) (hu : ∀ x y, R x → R y → R (x ∪ y)) :
    ∃ T ⊆ P, R T ∧ ∀ S ⊆ P, R S → S ⊆ T := by
  let L := P.powerset.filter R
  have hl : L.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), he⟩⟩
  obtain ⟨T,ht,hmax⟩ := exists_max_image L card hl
  obtain ⟨tm,hr⟩ := mem_filter.mp ht
  have tp := mem_powerset.mp tm
  refine ⟨T,tp,hr,?_⟩
  intro S hs rs
  have hu' := hmax (T ∪ S) (mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset tp hs),hu T S hr rs⟩)
  have heq : T = T ∪ S := eq_of_subset_of_card_le subset_union_left hu'
  exact heq.symm ▸ (subset_union_right : S ⊆ T ∪ S)

theorem union_outside (T S : Finset G) (f g : G → G)
    (ht : T.image f = T.image g) (ho : ∀ x ∉ T, f x = g x) :
    (T ∪ S).image f = (T ∪ S).image g := by
  have he : T ∪ S = T ∪ (S \ T) := by ext a; simp
  rw [he,image_union,image_union,ht,
    image_congr (s := S \ T) (f := f) (g := g)
      (fun x hx => ho x (mem_sdiff.mp hx).2)]

theorem keep_largest (P : Finset G) (K : (G → G) → Finset G → W)
    (hu : ∀ f g : G → G, ∀ T S, K f T = K g T → K f S = K g S →
      K f (T ∪ S) = K g (T ∪ S))
    (ho : ∀ f g : G → G, ∀ T S, K f T = K g T → (∀ x ∉ T, f x = g x) →
      K f (T ∪ S) = K g (T ∪ S))
    (L : ((G → G) × (G → G)) → Finset G)
    (hl : ∀ w, L w ⊆ P ∧ K w.1 (L w) = K w.2 (L w) ∧
      ∀ S ⊆ P, K w.1 S = K w.2 S → S ⊆ L w)
    (w v : (G → G) × (G → G)) (T : Finset G) (ht : L w = T)
    (hf : K w.1 T = K v.1 T) (hg : K w.2 T = K v.2 T)
    (hfg : ∀ x ∉ T, w.1 x = v.1 x ∧ w.2 x = v.2 x) :
    L v = T := by
  obtain ⟨tp,te,tm⟩ := ht ▸ hl w
  obtain ⟨sp,se,sm⟩ := hl v
  have vt := hf.symm.trans (te.trans hg)
  have he := (ho w.1 v.1 T (L v) hf (fun x hx => (hfg x hx).1)).trans
    ((hu v.1 v.2 T (L v) vt se).trans
      (ho w.2 v.2 T (L v) hg (fun x hx => (hfg x hx).2)).symm)
  exact Subset.antisymm (subset_trans subset_union_right
    (tm _ (union_subset tp sp) he)) (sm T tp vt)

set_option maxHeartbeats 900000 in
/-- If every choice has a nonempty region where the label and output sets
coincide, and such regions admit local replacements, the average number of
common rows is at least one. -/
theorem average [Add G] (P : Finset G) (Q : Finset ((G → G) × (G → G)))
    (K : (G → G) → Finset G → Finset G × Finset G)
    (hk : ∀ f T, K f T = (T.image f, T.image fun x => x + f x))
    (hbad : ∀ w ∈ Q, ∃ T ⊆ P, T.Nonempty ∧ K w.1 T = K w.2 T)
    (stable : ∀ w ∈ Q, ∀ T ⊆ P, K w.1 T = K w.2 T →
      ∀ v : (G → G) × (G → G), K w.1 T = K v.1 T → K w.2 T = K v.2 T →
        (∀ x ∉ T, w.1 x = v.1 x ∧ w.2 x = v.2 x) → v ∈ Q) :
    Q.card ≤ ∑ w ∈ Q, ∑ j ∈ P, if w.1 j = w.2 j then 1 else 0 := by
  have hu (f g : G → G) T S (ht : K f T = K g T) (hs : K f S = K g S) :
      K f (T ∪ S) = K g (T ∪ S) := by
    simp only [hk,Prod.mk.injEq] at ht hs
    simp only [hk, image_union, ht.1,ht.2,hs.1,hs.2]
  have ho (f g : G → G) T S (ht : K f T = K g T) (hs : ∀ x ∉ T, f x = g x) :
      K f (T ∪ S) = K g (T ∪ S) := by
    simp only [hk,Prod.mk.injEq] at ht ⊢
    exact ⟨union_outside T S f g ht.1 hs,
      union_outside T S _ _ ht.2 (fun x hx => congrArg (x+·) (hs x hx))⟩
  have maxes (w : (G → G) × (G → G)) :=
    maximal P (fun T => K w.1 T = K w.2 T) (by simp [hk]) (hu w.1 w.2)
  choose L hl using maxes
  let key (w : (G → G) × (G → G)) := (L w, K w.1 (L w))
  apply partition Q key
  rintro ⟨T,k⟩ ht
  let C := Q.filter (fun w => key w = (T,k))
  obtain ⟨a,ha,he⟩ := mem_image.mp ht
  have ma : a ∈ C := mem_filter.mpr ⟨ha,he⟩
  have facts (w) (hw : w ∈ C) : w ∈ Q ∧ L w = T ∧ K w.1 T = k ∧ K w.2 T = k := by
    obtain ⟨hw',e⟩ := mem_filter.mp hw
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have e₃ := (hl w).2.1
    rw [e₁] at e₂ e₃
    exact ⟨hw',e₁,e₂,e₃.symm.trans e₂⟩
  obtain ⟨S,hs,ns,es⟩ := hbad a ha
  have la := (facts a ma).2.1
  have nt : T.Nonempty := la ▸ ns.mono ((hl a).2.2 S hs es)
  have tp : T ⊆ P := la ▸ (hl a).1
  have rep (w) (hw : w ∈ C) (v : (G → G) × (G → G))
      (fv : K v.1 T = k) (gv : K v.2 T = k)
      (ov : ∀ x ∉ T, w.1 x = v.1 x ∧ w.2 x = v.2 x) : v ∈ C := by
    obtain ⟨qw,lw,fw,gw⟩ := facts w hw
    have e := fw.trans fv.symm
    have h := gw.trans gv.symm
    have lv := keep_largest P K hu ho L hl w v T lw e h ov
    exact mem_filter.mpr ⟨stable w qw T tp (fw.trans gw.symm) v e h ov, by simp [key,lv,fv]⟩
  let cut (f g : G → G) (x : G) := if x ∈ T then g x else f x
  have cutK (f g : G → G) : K (cut f g) T = K g T := by
    simp only [hk, Prod.mk.injEq]
    exact ⟨image_congr (fun x hx => if_pos hx),
      image_congr (fun x hx => congrArg (x+·) (if_pos hx))⟩
  let flip := fun w : ((G → G) × (G → G)) × ((G → G) × (G → G)) =>
    ((w.1.1,cut w.1.2 w.2.1),(cut w.2.1 w.1.2,w.2.2))
  have vk (w) (hw : w ∈ C) : T.image w.1 = k.1 := by
    rw [← (facts w hw).2.2.1, hk]
  have hv : k.1.card ≤ T.card := by rw [← vk a ma]; exact card_image_le
  refine le_trans (exchanges C T k.1 Prod.fst Prod.snd ⟨a,ma⟩ nt hv
    (fun w hw j hj => vk w hw ▸ mem_image_of_mem w.1 hj) flip ?_) ?_
  · rintro ⟨w,v⟩ h
    obtain ⟨hw,hv'⟩ := mem_product.mp h
    obtain ⟨_,_,fw,gw⟩ := facts w hw
    obtain ⟨_,_,fv,gv⟩ := facts v hv'
    refine ⟨mem_product.mpr ⟨rep w hw _ fw ((cutK _ _).trans fv) ?_,
      rep v hv' _ ((cutK _ _).trans gw) gv ?_⟩, ?_, ?_⟩
    · intro x hx; simp [flip,cut,hx]
    · intro x hx; simp [flip,cut,hx]
    · have hcut (f g : G → G) : cut (cut f g) (cut g f) = f := by
        funext x; by_cases h : x ∈ T <;> simp [cut,h]
      simp only [flip,hcut]
    · intro j hj; exact ⟨rfl, if_pos hj⟩
  · exact sum_le_sum (fun w _ => sum_le_sum_of_subset tp)

theorem shifted_average [AddCommGroup G] [Fintype G]
    (P : Finset G) (U Q : Finset ((G → G) × (G → G))) (nu : U.Nonempty) (sub : Q ⊆ U)
    (tr : ∀ w ∈ U, ∀ c : G, ((fun x => w.1 (x+c)),w.2) ∈ U)
    (many : ∀ w ∈ U, P.card <
      (univ.filter fun c : G => ((fun x => w.1 (x+c)),w.2) ∈ Q).card)
    (uniq : ∀ w ∈ U, ∀ x ∈ P, ∀ a b,
      w.1 a = w.2 x → w.1 b = w.2 x → a = b) :
    (∑ w ∈ Q, ∑ j ∈ P, if w.1 j = w.2 j then 1 else 0 : ℕ) < Q.card := by
  let move (c : G) (w : (G → G) × (G → G)) := ((fun x => w.1 (x+c)),w.2)
  let common (w : (G → G) × (G → G)) := ∑ j ∈ P, (if w.1 j = w.2 j then 1 else 0 : ℕ)
  let ok (w : (G → G) × (G → G)) : ℕ := if w ∈ Q then 1 else 0
  have inv (c : G) (w : (G → G) × (G → G)) : move (-c) (move c w) = w := by
    simp [move]
  have totals (N : (G → G) × (G → G) → ℕ) :
      ∑ w ∈ U, ∑ c : G, N (move c w) = Fintype.card G * ∑ w ∈ U, N w := by
    rw [sum_comm]
    have h (c : G) (_hc : c ∈ univ) : ∑ w ∈ U, N (move c w) = ∑ w ∈ U, N w := by
      exact sum_bij' (fun w _ => move c w) (fun w _ => move (-c) w)
        (fun w hw => tr w hw c) (fun w hw => tr w hw (-c)) (fun w _ => inv c w)
        (fun w _ => by simpa only [neg_neg] using inv (-c) w) (fun _ _ => rfl)
    rw [sum_const_nat h, card_univ]
  have each (w) (hw : w ∈ U) :
      ∑ c : G, common (move c w) < ∑ c : G, ok (move c w) := by
    refine lt_of_le_of_lt ?_ (show P.card < ∑ c : G, ok (move c w) by
      simpa only [ok,move,sum_boole,Nat.cast_id] using many w hw)
    unfold common
    rw [sum_comm]
    refine le_trans (sum_le_card_nsmul P _ 1 ?_) (by simp)
    intro x hx
    simp only [move,sum_boole,Nat.cast_id]
    refine card_le_one.mpr ?_
    intro c hc d hd
    exact add_left_cancel (uniq w hw x hx (x+c) (x+d) (mem_filter.mp hc).2 (mem_filter.mp hd).2)
  have h := sum_lt_sum_of_nonempty nu each
  rw [totals common,totals ok] at h
  have eq : U.filter (fun w => w ∈ Q) = Q := by
    ext w
    exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
  have okc : ∑ w ∈ U, ok w = Q.card := by simp only [ok,sum_boole,Nat.cast_id,eq]
  rw [okc] at h
  exact lt_of_le_of_lt (sum_le_sum_of_subset (f := common) sub) (Nat.lt_of_mul_lt_mul_left h)

end CommonRows

namespace TwoLayers

open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem many_shifts (P E : Finset G) (a b : G → G)
    (small : (E.card + 1) * P.card < Fintype.card G) :
    P.card < (univ.filter fun c : G => ∀ x ∈ E, a x - c ∉ P.image b).card := by
  let D := (E ×ˢ P).image (fun t => a t.1 - b t.2)
  have size : D.card ≤ E.card * P.card := card_image_le.trans (card_product E P).le
  have sub : Dᶜ ⊆ univ.filter (fun c : G => ∀ x ∈ E, a x - c ∉ P.image b) := by
    intro c hc
    refine mem_filter.mpr ⟨mem_univ c,?_⟩
    intro x hx h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    refine (mem_compl.mp hc) (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩)
    simp only [he,sub_sub_cancel]
  apply lt_of_lt_of_le _ (card_le_card sub)
  rw [card_compl]
  rw [add_mul,one_mul] at small
  omega

omit [AddCommGroup G] in
theorem same_counts (T : Finset G) (f g : G → G)
    (sf : (T.image f).card = T.card)
    (eq : T.image f = T.image g) (ho : ∀ x ∉ T, f x = g x) (t : G) :
    (∑ x, if f x = t then 1 else 0 : ℕ) = ∑ x, if g x = t then 1 else 0 := by
  have sg := eq ▸ sf
  let z (x : G) : ℕ := if x = t then 1 else 0
  change (∑ x, z (f x)) = ∑ x, z (g x)
  rw [← sum_add_sum_compl T, ← sum_add_sum_compl T (fun x => z (g x)),
    ← sum_image (f := z) (card_image_iff.mp sf), eq, sum_image (card_image_iff.mp sg)]
  congr 1
  exact sum_congr rfl fun x hx => congrArg z (ho x (mem_compl.mp hx))

omit [AddCommGroup G] [Fintype G] in
theorem image_on (T S : Finset G) (sub : T ⊆ S) (f g : G → G)
    (ht : T.image f = T.image g) (ho : ∀ x ∉ T, f x = g x) :
    S.image f = S.image g := by
  simpa only [union_eq_right.mpr sub] using CommonRows.union_outside T S f g ht ho

variable (P R : Finset G) (L : G → ℕ)
  (z : (G → G) → G → G) (hz : ∀ f x, z f x = x + f x)
  (A : (G → G) → (G → G) → Finset G → Prop)
  (ha : ∀ f g E, A f g E ↔
    (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
    P.image g = R ∧ Set.InjOn (z g) ↑P ∧
    (E.card + 1) * P.card < Fintype.card G ∧
    (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
    Set.InjOn (z f) ↑(Eᶜ : Finset G) ∧
    (E.Nonempty → ∃ y ∈ E, z f y ∉ Eᶜ.image (z f)))

include ha hz in
theorem translate (f g : G → G) (E : Finset G) (h : A f g E) (c : G) :
    ∃ B, A (fun x => f (x+c)) g B ∧
      ((∀ x ∈ E, z f x - c ∉ P.image (z g)) →
      ∀ x ∈ B, z (fun x => f (x+c)) x ∉ P.image (z g)) := by
  let B := E.image (fun x => x-c)
  let F (x : G) := f (x+c)
  have he (x : G) : x ∈ B ↔ x+c ∈ E := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa using hy
    · intro hx
      exact mem_image.mpr ⟨x+c,hx,add_sub_cancel_right _ _⟩
  have zo (x : G) : z F x = z f (x+c) - c := by rw [hz,hz]; unfold F; abel
  have hc : B.card = E.card := card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he)
  obtain ⟨cf,ig,og,sm,ex,ce,ij,op⟩ := (ha f g E).mp h
  refine ⟨B,(ha F g B).mpr ⟨?_,ig,og,?_,?_,?_,?_,?_⟩,?_⟩
  · intro t
    exact (Equiv.sum_comp (Equiv.addRight c) (fun u => (if f u = t then 1 else 0 : ℕ))).trans (cf t)
  · rwa [hc]
  · exact fun x hx => ex _ ((he x).mp hx)
  · exact fun x hx y hy => ce _ ((he x).mp hx) _ ((he y).mp hy)
  · intro x hx y hy eq
    rw [zo,zo] at eq
    exact add_right_cancel (ij (mem_compl.mpr (mt (he x).mpr (mem_compl.mp hx)))
      (mem_compl.mpr (mt (he y).mpr (mem_compl.mp hy))) (sub_left_inj.mp eq))
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,fy⟩ := op ⟨x+c,(he x).mp hx⟩
    refine ⟨y-c,mem_image_of_mem _ hy,?_⟩
    intro hm
    obtain ⟨a,ma,eq⟩ := mem_image.mp hm
    rw [zo,zo,sub_add_cancel] at eq
    exact fy (mem_image.mpr ⟨a+c,mem_compl.mpr (mt (he a).mpr (mem_compl.mp ma)),sub_left_inj.mp eq⟩)
  · intro ok x hx
    rw [zo]
    exact ok _ ((he x).mp hx)

include ha hz in
theorem replace_rows (hr : R.card = P.card)
    (f g : G → G) (E : Finset G) (h : A f g E)
    (ad : ∀ x ∈ E, z f x ∉ P.image (z g))
    (T : Finset G) (tp : T ⊆ P) (te : T.image f = T.image g)
    (u v : G → G) (fu : T.image f = T.image u) (gv : T.image g = T.image v)
    (fzu : T.image (z f) = T.image (z u)) (gzv : T.image (z g) = T.image (z v))
    (ov : ∀ x ∉ T, f x = u x ∧ g x = v x) :
    A u v E ∧ ∀ x ∈ E, z u x ∉ P.image (z v) := by
  obtain ⟨cf,ig,og,sm,ex,ce,ij,op⟩ := (ha f g E).mp h
  have gt : Set.InjOn g ↑T := (card_image_iff.mp
    (ig ▸ hr : (P.image g).card = P.card)).mono (coe_subset.mpr tp)
  have et (x) (hx : x ∈ E) : x ∉ T := by
    intro ht
    have mem : f x ∈ T.image g := te ▸ mem_image_of_mem f ht
    exact ex x hx (ig ▸ image_mono g tp mem)
  have tc : T ⊆ Eᶜ := fun x hx => mem_compl.mpr (fun he => et x he hx)
  have zo (x) (hx : x ∉ T) : z f x = z u x ∧ z g x = z v x := by
    simp only [hz,(ov x hx).1,(ov x hx).2,and_self]
  have eg := image_on T P tp (z g) (z v) gzv (fun x hx => (zo x hx).2)
  have ef := image_on T Eᶜ tc (z f) (z u) fzu (fun x hx => (zo x hx).1)
  have eq (x) (hx : x ∈ E) : z f x = z u x := (zo x (et x hx)).1
  refine ⟨(ha u v E).mpr ⟨?_,?_,?_,sm,?_,?_,?_,?_⟩,?_⟩
  · intro t
    rw [← same_counts T f u (by rw [te,card_image_of_injOn gt]) fu
      (fun x hx => (ov x hx).1) t, cf]
  · exact (image_on T P tp g v gv (fun x hx => (ov x hx).2)).symm.trans ig
  · rw [← card_image_iff, ← eg, card_image_of_injOn og]
  · intro x hx
    rw [← (ov x (et x hx)).1]; exact ex x hx
  · intro x hx y hy
    rw [← (ov x (et x hx)).1, ← (ov y (et y hy)).1]; exact ce x hx y hy
  · rw [← card_image_iff, ← ef, card_image_of_injOn ij]
  · intro ne
    obtain ⟨y,hy,fy⟩ := op ne
    exact ⟨y,hy,by rw [← ef, ← eq y hy]; exact fy⟩
  · intro x hx
    rw [← eg, ← eq x hx]
    exact ad x hx

include ha hz in
theorem no_region (hr : R.card = P.card)
    (hl : ∀ t ∈ R, L t ≤ 1) (f₀ g₀ : G → G) (E₀ : Finset G) (h₀ : A f₀ g₀ E₀) :
    ∃ f g E, A f g E ∧ (∀ x ∈ E, z f x ∉ P.image (z g)) ∧
      ∀ T ⊆ P, T.Nonempty → T.image f = T.image g → T.image (z f) ≠ T.image (z g) := by
  let U := univ.filter (fun w : (G → G) × (G → G) => ∃ E, A w.1 w.2 E)
  let Q := univ.filter (fun w : (G → G) × (G → G) =>
    ∃ E, A w.1 w.2 E ∧ ∀ x ∈ E, z w.1 x ∉ P.image (z w.2))
  have nu : U.Nonempty := ⟨(f₀,g₀), mem_filter.mpr ⟨mem_univ _, E₀,h₀⟩⟩
  have sub : Q ⊆ U := by
    intro w hw
    obtain ⟨E,h,_⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, E,h⟩
  have bound : (∑ w ∈ Q, ∑ j ∈ P, if w.1 j = w.2 j then 1 else 0 : ℕ) < Q.card := by
    apply CommonRows.shifted_average P U Q nu sub
    · intro w hw c
      obtain ⟨E,h⟩ := (mem_filter.mp hw).2
      obtain ⟨B,hb,_⟩ := translate P R L z hz A ha w.1 w.2 E h c
      exact mem_filter.mpr ⟨mem_univ _,B,hb⟩
    · intro w hw
      obtain ⟨E,h⟩ := (mem_filter.mp hw).2
      have sm := ((ha _ _ _).mp h).2.2.2.1
      refine lt_of_lt_of_le (many_shifts P E (z w.1) (z w.2) sm) (card_le_card ?_)
      intro c hc
      obtain ⟨B,hb,ab⟩ := translate P R L z hz A ha w.1 w.2 E h c
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,B,hb,ab (mem_filter.mp hc).2⟩⟩
    · intro w hw x hx a b h₁ h₂
      obtain ⟨E,h⟩ := (mem_filter.mp hw).2
      obtain ⟨cf,ig,_⟩ := (ha _ _ _).mp h
      have k := hl (w.2 x) (ig ▸ mem_image_of_mem w.2 hx)
      rw [← cf, sum_boole,Nat.cast_id] at k
      exact card_le_one.mp k a (mem_filter.mpr ⟨mem_univ _,h₁⟩)
        b (mem_filter.mpr ⟨mem_univ _,h₂⟩)
  by_contra! contra
  apply (not_le_of_gt bound)
  let K (f : G → G) (T : Finset G) := (T.image f, T.image (z f))
  apply CommonRows.average P Q K
  · intro f T
    exact congrArg (fun u => (T.image f,T.image u)) (funext (hz f))
  · intro w hw
    obtain ⟨E,h,ad⟩ := (mem_filter.mp hw).2
    obtain ⟨T,ht,nt,e₁,e₂⟩ := contra w.1 w.2 E h ad
    exact ⟨T,ht,nt,Prod.ext e₁ e₂⟩
  · intro w hw T tp te v fu gv ov
    obtain ⟨E,h,ad⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,E,replace_rows P R L z hz A ha hr w.1 w.2 E h ad
      T tp (Prod.mk.inj te).1 v.1 v.2 (Prod.mk.inj fu).1 (Prod.mk.inj gv).1
      (Prod.mk.inj fu).2 (Prod.mk.inj gv).2 ov⟩

omit [Fintype G] in
theorem saturation (T : Finset G) (f g : G → G)
    (ig : Set.InjOn g ↑T) (sum : ∑ x ∈ T, f x = ∑ x ∈ T, g x)
    (v : G) (hit : ∀ x ∈ T, g x ≠ v → ∃ y ∈ T, f y = g x) :
    T.image f = T.image g := by
  refine (eq_of_subset_of_card_le (s := T.image g) (t := T.image f) ?_
    (by rw [card_image_of_injOn ig]; exact card_image_le)).symm
  apply image_subset_iff.mpr
  intro i hi
  by_cases he : g i = v
  · have pick (x) : ∃ y, x ∈ T.erase i → y ∈ T ∧ f y = g x := by
      by_cases h : x ∈ T.erase i
      · obtain ⟨ne,mem⟩ := mem_erase.mp h
        obtain ⟨y,hy⟩ := hit x mem (fun e => ne (ig mem hi (e.trans he.symm)))
        exact ⟨y, fun _ => hy⟩
      exact ⟨i,fun hx => (h hx).elim⟩
    choose p hp using pick
    let B := (T.erase i).image p
    have pb : B ⊆ T := image_subset_iff.mpr (fun x hx => (hp x hx).1)
    have ip : Set.InjOn p ↑(T.erase i) := by
      intro x hx y hy e
      exact ig (mem_erase.mp hx).2 (mem_erase.mp hy).2
        ((hp x hx).2.symm.trans ((congrArg f e).trans (hp y hy).2))
    have co : (T \ B).card = 1 := by
      rw [card_sdiff_of_subset pb]
      unfold B
      rw [card_image_of_injOn ip, card_erase_of_mem hi]
      have := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
      omega
    obtain ⟨j,hj⟩ := card_eq_one.mp co
    have sumB : ∑ x ∈ B, f x = ∑ x ∈ T.erase i, g x := by
      unfold B
      rw [sum_image ip]
      exact sum_congr rfl fun x hx => (hp x hx).2
    have eq := sum_sdiff (f := f) pb
    rw [hj, sum_singleton, sumB, sum, ← sum_erase_add T g hi, add_comm] at eq
    exact mem_image.mpr ⟨j,(mem_sdiff.mp (show j ∈ T \ B by simp [hj])).1,add_left_cancel eq⟩
  exact mem_image.mpr (hit i hi he)

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
theorem two_colors {I : Type} (Z : I → G) (D : I → Prop)
    (left : ∀ i j, D i → D j → Z i = Z j → i = j)
    (right : ∀ i j, ¬D i → ¬D j → Z i = Z j → i = j) :
    ∀ i j k, j ≠ i → k ≠ i → Z i = Z j → Z i = Z k → j = k := by
  intro i j k ji ki e h
  have aux {a} (ne : a ≠ i) (eq : Z i = Z a) : D a ↔ ¬D i := by
    refine ⟨fun da di => ne (left a i da di eq.symm),?_⟩
    exact fun di => by_contra (fun da => ne (right a i da di eq.symm))
  by_cases hi : D i
  · exact right j k (fun h => (aux ji e).mp h hi) (fun d => (aux ki h).mp d hi)
      (e.symm.trans h)
  exact left j k ((aux ji e).mpr hi) ((aux ki h).mpr hi) (e.symm.trans h)

include ha hz in
theorem small_output (f g : G → G) (E : Finset G) (h : A f g E)
    (ad : ∀ x ∈ E, z f x ∉ P.image (z g)) (Z : G ⊕ ↥P → G)
    (zl : ∀ x, Z (.inl x) = z f x) (zr : ∀ x, Z (.inr x) = z g x) :
    ∀ i j k, j ≠ i → k ≠ i → Z i = Z j → Z i = Z k → j = k := by
  obtain ⟨_,_,og,_,_,ce,ij,_⟩ := (ha f g E).mp h
  let D : G ⊕ ↥P → Prop := Sum.elim (fun x => x ∈ E) (fun _ => True)
  apply two_colors Z D
  · rintro (x|x) (y|y) hx hy he
    · rw [zl,zl,hz,hz,ce x hx y hy] at he
      exact congrArg Sum.inl (add_right_cancel he)
    · rw [zl,zr] at he
      exact (ad x hx (mem_image.mpr ⟨y,y.2,he.symm⟩)).elim
    · rw [zr,zl] at he
      exact (ad y hy (mem_image.mpr ⟨x,x.2,he⟩)).elim
    · rw [zr,zr] at he
      exact congrArg Sum.inr (Subtype.ext (og x.2 y.2 he))
  · rintro (x|x) (y|y) hx hy he
    · rw [zl,zl] at he
      exact congrArg Sum.inl (ij (mem_compl.mpr hx) (mem_compl.mpr hy) he)
    · exact (hy trivial).elim
    · exact (hx trivial).elim
    · exact (hx trivial).elim

include ha hz in
theorem open_edge (hr : R.card = P.card) (v : G) (ht : ∀ t ∈ R, t ≠ v → L t ≠ 0)
    (f g : G → G) (E : Finset G) (h : A f g E)
    (ad : ∀ x ∈ E, z f x ∉ P.image (z g))
    (no : ∀ T ⊆ P, T.Nonempty → T.image f = T.image g → T.image (z f) ≠ T.image (z g))
    (X Y Z : G ⊕ ↥P → G)
    (xl : ∀ x, X (.inl x) = x) (xr : ∀ x, X (.inr x) = x)
    (yl : ∀ x, Y (.inl x) = f x) (yr : ∀ x, Y (.inr x) = g x)
    (zl : ∀ x, Z (.inl x) = z f x) (zr : ∀ x, Z (.inr x) = z g x)
    (S : Finset (G ⊕ ↥P)) (ns : S.Nonempty) :
    ∃ i ∈ S, (∃ j ∉ S, X i = X j) ∨ (∃ j ∉ S, Y i = Y j) ∨
      ∀ j ∈ S, j ≠ i → Z i ≠ Z j := by
  obtain ⟨cf,ig,og,_,_,ce,ij,op⟩ := (ha f g E).mp h
  by_contra fail
  have xclosed (i) (hi : i ∈ S) (j) (eq : X i = X j) : j ∈ S := by
    by_contra hj; exact fail ⟨i,hi,.inl ⟨j,hj,eq⟩⟩
  have yclosed (i) (hi : i ∈ S) (j) (eq : Y i = Y j) : j ∈ S := by
    by_contra hj; exact fail ⟨i,hi,.inr (.inl ⟨j,hj,eq⟩)⟩
  have twin (i) (hi : i ∈ S) : ∃ j ∈ S, j ≠ i ∧ Z i = Z j := by
    by_contra! hn
    exact fail ⟨i,hi,.inr (.inr hn)⟩
  let U := univ.filter (fun x : G => Sum.inl x ∈ S)
  let T := P.filter (fun x => ∃ hx : x ∈ P, Sum.inr (⟨x,hx⟩ : ↥P) ∈ S)
  have ul (x) : x ∈ U ↔ Sum.inl x ∈ S := by simp [U]
  have tr (x : ↥P) : x.val ∈ T ↔ Sum.inr x ∈ S := by simp [T,x.2]
  have tp : T ⊆ P := filter_subset _ _
  have sub : T ⊆ U := by
    intro x hx
    apply (ul x).mpr
    exact xclosed _ ((tr ⟨x,tp hx⟩).mp hx) _ (by rw [xr,xl])
  have reg : U ⊆ Eᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro xe
    obtain ⟨y,ye,uy⟩ := op ⟨x,xe⟩
    have ylS : Sum.inl y ∈ S := yclosed _ ((ul x).mp hx) _ (by rw [yl,yl,ce x xe y ye])
    obtain ⟨j,hj,ne,eq⟩ := twin _ ylS
    cases j with
    | inr b =>
      rw [zl,zr] at eq
      exact ad y ye (mem_image.mpr ⟨b,b.2,eq.symm⟩)
    | inl a =>
      rw [zl,zl] at eq
      by_cases he : a ∈ E
      · rw [hz,hz,ce y ye a he] at eq
        exact ne (congrArg Sum.inl (add_right_cancel eq).symm)
      exact uy (mem_image.mpr ⟨a,mem_compl.mpr he,eq.symm⟩)
  have iu : Set.InjOn (z f) ↑U := ij.mono (coe_subset.mpr reg)
  have jt : Set.InjOn (z g) ↑T := og.mono (coe_subset.mpr tp)
  have oz : U.image (z f) = T.image (z g) := by
    refine Subset.antisymm (image_subset_iff.mpr ?_) (image_subset_iff.mpr ?_)
    · intro x hx
      obtain ⟨j,hj,ne,eq⟩ := twin _ ((ul x).mp hx)
      cases j with
      | inr b =>
        rw [zl,zr] at eq
        exact mem_image.mpr ⟨b,(tr b).mpr hj,eq.symm⟩
      | inl a =>
        rw [zl,zl] at eq
        exact (ne (congrArg Sum.inl (iu hx ((ul a).mpr hj) eq).symm)).elim
    · intro x hx
      let i : ↥P := ⟨x,tp hx⟩
      obtain ⟨j,hj,ne,eq⟩ := twin _ ((tr i).mp hx)
      cases j with
      | inl a =>
        rw [zr,zl] at eq
        exact mem_image.mpr ⟨a,(ul a).mpr hj,eq.symm⟩
      | inr b =>
        rw [zr,zr] at eq
        exact (ne (congrArg Sum.inr (Subtype.ext (og b.2 i.2 eq.symm)))).elim
  have tu : T = U := eq_of_subset_of_card_le sub (by
    rw [← card_image_of_injOn iu,oz,card_image_of_injOn jt])
  have nt : T.Nonempty := by
    obtain ⟨i,hi⟩ := ns
    cases i with
    | inl a => exact ⟨a,tu.symm ▸ (ul a).mpr hi⟩
    | inr b => exact ⟨b,(tr b).mpr hi⟩
  have e : T.image (z f) = T.image (z g) := (congrArg (image (z f)) tu).trans oz
  refine no T tp nt (saturation T f g ?_ ?_ v ?_) e
  · exact (card_image_iff.mp (ig ▸ hr : (P.image g).card = P.card)).mono (coe_subset.mpr tp)
  · have eq := congrArg (fun B : Finset G => ∑ x ∈ B, x) e
    rw [sum_image (iu.mono (coe_subset.mpr sub)), sum_image jt] at eq
    simp only [hz,sum_add_distrib] at eq
    exact add_left_cancel eq
  · intro x hx ne
    have ne' := ht (g x) (ig ▸ mem_image_of_mem g (tp hx)) ne
    rw [← cf,sum_boole,Nat.cast_id] at ne'
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero ne')
    have fy := (mem_filter.mp hy).2
    have ys : Sum.inl y ∈ S :=
      yclosed _ ((tr ⟨x,tp hx⟩).mp hx) _ (by rw [yr,yl,fy])
    exact ⟨y,tu.symm ▸ (ul y).mpr ys,fy⟩

end TwoLayers

namespace PairedLayers

open Finset
open scoped Classical

variable {F G : Type} [Field F] [DecidableEq F] [DecidableEq G]

theorem realize {I : Type} [Fintype I] (v : G → F) (iv : Function.Injective v)
    (X : I → G) (A : Finset F)
    (h : ∀ t, (∑ i, if X i = t then 1 else 0 : ℕ) = (A.filter fun a => a^2 = v t).card) :
    ∃ x : I → F, (∀ a, x a ∈ A) ∧ Function.Injective x ∧ ∀ a, x a ^ 2 = v (X a) := by
  let B (t) := A.filter fun a => a^2 = v t
  have eq (t) : Fintype.card {i // X i = t} = Fintype.card ↥(B t) := by
    rw [Fintype.card_subtype, Fintype.card_coe]
    simpa only [B,sum_boole,Nat.cast_id] using h t
  let e (t) := Fintype.equivOfCardEq (eq t)
  let x (i : I) := (e (X i) ⟨i,rfl⟩).val
  have xm (i) : x i ∈ A ∧ x i ^ 2 = v (X i) := mem_filter.mp (e (X i) ⟨i,rfl⟩).2
  have xe (i t) (h : X i = t) : (e t ⟨i,h⟩).val = x i := by subst t; rfl
  refine ⟨x,fun a => (xm a).1,?_,fun a => (xm a).2⟩
  intro i j h
  have hji := iv ((xm j).2.symm.trans ((congrArg (· ^ 2) h.symm).trans (xm i).2))
  have he : e (X i) ⟨i,rfl⟩ = e (X i) ⟨j,hji⟩ := Subtype.ext (h.trans (xe j _ hji).symm)
  exact congrArg Subtype.val ((e (X i)).injective he)

variable [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem sum_tag (P : Finset G) (a b : G → G)
    (f : G ⊕ ↥P → G) (fl : ∀ x, f (.inl x) = a x)
    (fr : ∀ x, f (.inr x) = b x)
    (ib : Set.InjOn b ↑P) (t : G) :
    (∑ i, if f i = t then 1 else 0 : ℕ) = (∑ x, if a x = t then 1 else 0) +
      (if t ∈ P.image b then 1 else 0) := by
  let d (x : G) : ℕ := if x = t then 1 else 0
  have h : (∑ x : ↥P, d (b x)) = if t ∈ P.image b then 1 else 0 := by
    rw [univ_eq_attach P, sum_attach P (fun x => d (b x)), ← sum_image (f := d) ib]
    exact sum_ite_eq' (P.image b) t (fun _ => 1)
  rw [Fintype.sum_sum_type]
  simp only [fl,fr]
  exact congrArg ((∑ x, d (a x)) + ·) h

set_option maxHeartbeats 900000 in
/-- The two layers can be chosen independently. The larger one may have one
collision if a pair of rows with the same unused label accounts for it,
with one of their outputs unique. -/
theorem combine (v : G → F) (iv : Function.Injective v) (mv : ∀ a b, v (a+b) = v a * v b)
    (hn : ∀ x : F, x ≠ 0 → -x ≠ x) (A B : Finset F) (a0 : 0 ∉ A) (b0 : 0 ∉ B)
    (P R : Finset G) (L : G → ℕ) (d : G)
    (hc : Fintype.card G + P.card = A.card)
    (cx : ∀ t, (A.filter fun a => a^2 = v t).card = 1 + (if t ∈ P then 1 else 0))
    (cy : ∀ t, (B.filter fun a => a^2 = v t).card = L t + (if t ∈ R then 1 else 0))
    (hr : R.card = P.card)
    (hl : ∀ t ∈ R, L t ≤ 1) (ht : ∀ t ∈ R, t ≠ d → L t ≠ 0)
    (f₀ g₀ : G → G) (E₀ : Finset G)
    (h₀ : let f := f₀
          let g := g₀
          let E := E₀
          let z (u : G → G) (x : G) := x + u x
          (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
          P.image g = R ∧ Set.InjOn (z g) ↑P ∧
          (E.card + 1) * P.card < Fintype.card G ∧
          (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
          Set.InjOn (z f) ↑(Eᶜ : Finset G) ∧
          (E.Nonempty → ∃ y ∈ E, z f y ∉ Eᶜ.image (z f))) :
    ∃ e : F → F, (∀ a ∈ A, e a ∈ B) ∧ Set.InjOn e A ∧ Set.InjOn (fun a => a * e a) A := by
  let z (u : G → G) (x : G) := x + u x
  let ok (f g : G → G) (E : Finset G) :=
    (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
    P.image g = R ∧ Set.InjOn (z g) ↑P ∧
    (E.card + 1) * P.card < Fintype.card G ∧
    (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
    Set.InjOn (z f) ↑(Eᶜ : Finset G) ∧
    (E.Nonempty → ∃ y ∈ E, z f y ∉ Eᶜ.image (z f))
  have hz (u : G → G) (x : G) : z u x = x + u x := rfl
  have ha (f g : G → G) (E : Finset G) : ok f g E ↔
      (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
      P.image g = R ∧ Set.InjOn (z g) ↑P ∧
      (E.card + 1) * P.card < Fintype.card G ∧
      (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
      Set.InjOn (z f) ↑(Eᶜ : Finset G) ∧
      (E.Nonempty → ∃ y ∈ E, z f y ∉ Eᶜ.image (z f)) := Iff.rfl
  obtain ⟨f,g,E,h,ad,no⟩ :=
    TwoLayers.no_region P R L z hz ok ha hr hl f₀ g₀ E₀ h₀
  let X : G ⊕ ↥P → G := Sum.elim id Subtype.val
  let Y : G ⊕ ↥P → G := Sum.elim f (fun x => g x)
  let Z (i) := X i + Y i
  have ez (i) : v (X i) * v (Y i) = v (Z i) := (mv _ _).symm
  have sm := TwoLayers.small_output P R L z hz ok ha f g E h ad Z
    (fun _ => rfl) (fun _ => rfl)
  have op := TwoLayers.open_edge P R L z hz ok ha hr d ht f g E h ad no X Y Z
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  refine PairedLift.lift_matching (fun i => v (X i)) (fun i => v (Y i))
    (by rw [Fintype.card_sum,Fintype.card_coe,hc]) ?_ ?_ a0 b0 hn ?_ ?_
  · apply realize v iv X
    intro t
    rw [sum_tag P id id X (fun _ => rfl) (fun _ => rfl) (Set.injOn_id _),cx]
    simp
  · apply realize v iv Y
    intro t
    have ig : Set.InjOn g ↑P := card_image_iff.mp
      (by rw [((ha _ _ _).mp h).2.1,hr])
    rw [sum_tag P f g Y (fun _ => rfl) (fun _ => rfl) ig,cy,
      ((ha _ _ _).mp h).1,((ha _ _ _).mp h).2.1]
  · intro i j k ji ki he₁ he₂
    rw [ez,ez] at he₁ he₂
    exact sm i j k ji ki (iv he₁) (iv he₂)
  · intro S hs
    obtain ⟨i,hi,hu⟩ := op S hs
    refine ⟨i,hi,?_⟩
    rcases hu with ⟨j,hj,e⟩|⟨j,hj,e⟩|hu
    · exact .inl ⟨j,hj,congrArg v e⟩
    · exact .inr (.inl ⟨j,hj,congrArg v e⟩)
    exact .inr (.inr (fun j hj ji e => hu j hj ji (iv ((ez i).symm.trans (e.trans (ez j))))))

end PairedLayers

namespace ReflectedAssignment

open Finset
open scoped Classical

variable {G I : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I]

/-- Reverse the arrows pointing into the spare position. Cycles disjoint
from that position may be included in the reversal too. -/
theorem reflect_rows (D : Finset I) (P : Finset G) (l x : I → G)
    (hx : ∀ i ∈ D, x i ∈ P) (ix : Set.InjOn x ↑D)
    (iz : Set.InjOn (fun i => x i + l i) ↑D) (s : G) (hs : s ∈ P)
    (un : s ∉ D.image x) (h : G) :
    ∃ y : I → G, (∀ i ∈ D, y i ∈ P) ∧ Set.InjOn y ↑D ∧
      Set.InjOn (fun i => y i + l i) ↑D ∧ ∀ i ∈ D, y i + l i ≠ h-s := by
  let a (i) := h - (x i + l i)
  have ia : Set.InjOn a ↑D := by
    intro i hi j hj eq
    exact iz hi hj (sub_right_inj.mp eq)
  let R (S : Finset I) := ∀ i ∈ S, a i = s ∨ ∃ j ∈ S, a i = x j
  have hu (U V) (ru : R U) (rv : R V) : R (U ∪ V) := by
    intro i hi
    rcases mem_union.mp hi with ui|vi
    · exact (ru i ui).imp_right fun ⟨j,hj,e⟩ => ⟨j,mem_union_left _ hj,e⟩
    exact (rv i vi).imp_right fun ⟨j,hj,e⟩ => ⟨j,mem_union_right _ hj,e⟩
  obtain ⟨W,wd,wr,wm⟩ := CommonRows.maximal D R (by simp [R]) hu
  have out (i) (hi : i ∈ D) (wi : i ∉ W) : a i ≠ s ∧ ∀ j ∈ W, a i ≠ x j := by
    have test (u : a i = s ∨ ∃ j ∈ W, a i = x j) : False := by
      have r : R (insert i W) := by
        intro j hj
        have v := (mem_insert.mp hj).elim (fun h => h.symm ▸ u) (wr j)
        exact v.imp_right fun ⟨k,hk,e⟩ => ⟨k,mem_insert_of_mem hk,e⟩
      exact wi (wm _ (insert_subset hi wd) r (mem_insert_self _ _))
    exact ⟨fun e => test (.inl e), fun j hj e => test (.inr ⟨j,hj,e⟩)⟩
  have cross (i) (wi : i ∈ W) (j) (hj : j ∈ D) (wj : j ∉ W) : a i ≠ x j := by
    intro e
    rcases wr i wi with v|⟨k,hk,v⟩
    · exact un (mem_image.mpr ⟨j,hj,e.symm.trans v⟩)
    exact wj ((ix (wd hk) hj (v.symm.trans e)) ▸ hk)
  let y (i) := if i ∈ W then a i else x i
  have zy (i) : h - (y i + l i) = if i ∈ W then x i else a i := by
    by_cases hi : i ∈ W
    · rw [if_pos hi]
      simp only [y, if_pos hi, a]; abel
    simp [y,hi,a]
  refine ⟨y,?_,?_,?_,?_⟩
  · intro i hi
    by_cases wi : i ∈ W
    · simp only [y,if_pos wi]
      rcases wr i wi with e|⟨j,hj,e⟩
      · exact e.symm ▸ hs
      exact e.symm ▸ hx j (wd hj)
    simpa only [y, if_neg wi] using hx i hi
  · intro i hi j hj e
    by_cases wi : i ∈ W <;> by_cases wj : j ∈ W <;> simp only [y,wi,wj,↓reduceIte] at e
    · exact ia hi hj e
    · exact (cross i wi j hj wj e).elim
    · exact (cross j wj i hi wi e.symm).elim
    exact ix hi hj e
  · intro i hi j hj e
    have eq := congrArg (h - ·) e
    change h - (y i + l i) = h - (y j + l j) at eq
    rw [zy,zy] at eq
    by_cases wi : i ∈ W <;> by_cases wj : j ∈ W <;> simp only [wi,wj,↓reduceIte] at eq
    · exact ix hi hj eq
    · exact ((out j hj wj).2 i wi eq.symm).elim
    · exact ((out i hi wi).2 j wj eq).elim
    exact ia hi hj eq
  · intro i hi e
    have eq := zy i
    rw [e,sub_sub_cancel] at eq
    by_cases wi : i ∈ W
    · rw [if_pos wi] at eq
      exact un (mem_image.mpr ⟨i,hi,eq.symm⟩)
    rw [if_neg wi] at eq
    exact (out i hi wi).1 eq.symm

/-- A list can be assigned injectively with distinct sums when one
position is spare. A specified position can be used for a nonempty list. -/
theorem one_spare (D : Finset I) (l : I → G) (P : Finset G)
    (size : P.card = D.card + 1) (t : G) (ht : t ∈ P) :
    ∃ x : I → G, (∀ i ∈ D, x i ∈ P) ∧ Set.InjOn x ↑D ∧
      Set.InjOn (fun i => x i + l i) ↑D ∧ (D.Nonempty → t ∈ D.image x) := by
  induction D using Finset.induction_on generalizing t P with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a D ha ih =>
    rw [card_insert_of_notMem ha] at size
    have sz : (P.erase t).card = D.card + 1 := by rw [card_erase_of_mem ht]; omega
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (P.erase t).card by omega)
    obtain ⟨x,hx,ix,iz,_⟩ := ih _ sz b hb
    obtain ⟨s,hs,us⟩ := exists_mem_notMem_of_card_lt_card
      (show (D.image x).card < (P.erase t).card by rw [card_image_of_injOn ix,sz]; omega)
    obtain ⟨y,hy,iy,io,un⟩ := reflect_rows D _ l x hx ix iz s hs us (t + l a + s)
    let w (i) := if i = a then t else y i
    have wa : w a = t := if_pos rfl
    have wy (i) (hi : i ∈ D) : w i = y i :=
      if_neg (fun e : i = a => ha (e ▸ hi))
    have ea : a ∉ (↑D : Set I) := ha
    refine ⟨w,?_,?_,?_,fun _ => mem_image.mpr ⟨a,mem_insert_self _ _,wa⟩⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hm
      · rwa [wa]
      rw [wy i hm]
      exact (mem_erase.mp (hy i hm)).2
    · rw [coe_insert,Set.injOn_insert ea]
      refine ⟨iy.congr (fun i hi => (wy i hi).symm),?_⟩
      rintro ⟨i,hi,he⟩
      rw [wa,wy i hi] at he
      exact (mem_erase.mp (hy i hi)).1 he
    · rw [coe_insert,Set.injOn_insert ea]
      refine ⟨io.congr (fun i hi => congrArg (· + l i) (wy i hi).symm),?_⟩
      rintro ⟨i,hi,he⟩
      apply un i hi
      simpa only [wa, wy i hi, add_sub_cancel_right] using he

variable [Fintype G]

theorem fill [Fintype I] (l : I → G) (a : I)
    (size : Fintype.card I = Fintype.card G) :
    ∃ e : I ≃ G, Set.InjOn (fun i => e i + l i) ↑(univ.erase a) := by
  let D := univ.erase a
  have sz : (univ : Finset G).card = D.card + 1 := by
    unfold D
    rw [card_erase_of_mem (mem_univ _),card_univ,card_univ,size]
    have := Fintype.card_pos (α := G)
    omega
  obtain ⟨x,_,ix,iz,_⟩ := one_spare D l univ sz 0 (mem_univ _)
  obtain ⟨s,_,us⟩ := exists_mem_notMem_of_card_lt_card
    (show (D.image x).card < (univ : Finset G).card by rw [card_image_of_injOn ix,sz]; omega)
  let w (i) := if i = a then s else x i
  have wi : Function.Injective w := by
    intro i j h
    by_cases ia : i = a <;> by_cases ja : j = a <;> simp only [w,ia,ja,↓reduceIte] at h
    · exact ia.trans ja.symm
    · exact (us (mem_image.mpr ⟨j,mem_erase.mpr ⟨ja,mem_univ _⟩,h.symm⟩)).elim
    · exact (us (mem_image.mpr ⟨i,mem_erase.mpr ⟨ia,mem_univ _⟩,h⟩)).elim
    exact ix (mem_erase.mpr ⟨ia,mem_univ _⟩) (mem_erase.mpr ⟨ja,mem_univ _⟩) h
  let e := Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr ⟨wi,size⟩)
  refine ⟨e,iz.congr ?_⟩
  intro i hi
  change x i + l i = w i + l i
  simp [w,(mem_erase.mp hi).1]

theorem near_full (L : G → ℕ) (size : ∑ t, L t = Fintype.card G)
    (e : G) (he : 0 < L e) :
    ∃ (f : G → G) (s : G), f s = e ∧
      (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
      (∑ x, f x = ∑ t, L t • t) ∧
      Set.InjOn (fun x => x + f x) ↑(univ.erase s) := by
  let J := (t : G) × Fin (L t)
  let a : J := ⟨e,⟨0,he⟩⟩
  have sz : Fintype.card J = Fintype.card G := by
    simp [J,Fintype.card_sigma,size]
  let l (i : J) := i.1
  obtain ⟨w,hw⟩ := fill l a sz
  let f (x) := l (w.symm x)
  refine ⟨f,w a,by simp [f,l,a],?_,?_,?_⟩
  · intro t
    rw [← w.sum_comp (fun x => (if f x = t then 1 else 0 : ℕ)), Fintype.sum_sigma]
    simp [f,l]
  · rw [← w.sum_comp f,Fintype.sum_sigma]
    simp [f,l]
  · intro x hx y hy eq
    obtain ⟨i,rfl⟩ := w.surjective x
    obtain ⟨j,rfl⟩ := w.surjective y
    simp only [f,w.symm_apply_apply] at eq
    exact congrArg w (hw
      (mem_erase.mpr ⟨fun h => (mem_erase.mp hx).1 (congrArg w h),mem_univ _⟩)
      (mem_erase.mpr ⟨fun h => (mem_erase.mp hy).1 (congrArg w h),mem_univ _⟩) eq)

theorem last_unique (z : G → G) (s : G)
    (ij : Set.InjOn z ↑(univ.erase s)) (hs : ∑ x, z x = ∑ x : G, x) :
    Function.Injective z := by
  let D := univ.erase s
  have sz : (D.image z).card + 1 = Fintype.card G := by
    rw [card_image_of_injOn ij,card_erase_of_mem (mem_univ _),card_univ]
    have := Fintype.card_pos (α := G)
    omega
  obtain ⟨t,ht⟩ := card_eq_one.mp
    (show (D.image z)ᶜ.card = 1 by rw [card_compl]; omega)
  have he := sum_add_sum_compl (D.image z) id
  rw [ht,sum_singleton,sum_image ij] at he
  simp only [id_eq] at he
  have te : z s = t := add_left_cancel
    ((sum_erase_add univ z (mem_univ s)).trans (hs.trans he.symm))
  rw [← Set.injOn_univ, ← coe_univ, ← insert_erase (mem_univ s),coe_insert,
    Set.injOn_insert (by simp)]
  refine ⟨ij,?_⟩
  rintro ⟨x,hx,eq⟩
  have h : t ∈ (D.image z)ᶜ := by simp [ht]
  exact mem_compl.mp h (mem_image.mpr ⟨x,hx,eq.trans te⟩)

/-- The zero-sum case gives the full displacement theorem. In the small
case we can instead put one occurrence of the exceptional label last. -/
theorem primary (P R : Finset G) (L : G → ℕ)
    (size : ∑ t, L t = Fintype.card G) (lt : P.card < Fintype.card G)
    (cases : (∑ t, L t • t) = 0 ∨
      3 * P.card < Fintype.card G ∧ ∃ e ∉ R, 1 < L e) :
    ∃ (f : G → G) (E : Finset G),
      (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
      (E.card + 1) * P.card < Fintype.card G ∧
      (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
      Set.InjOn (fun x => x + f x) ↑(Eᶜ : Finset G) ∧
      (E.Nonempty → ∃ y ∈ E, y + f y ∉ Eᶜ.image (fun x => x + f x)) := by
  rcases cases with h|⟨sm,e,he,le⟩
  · obtain ⟨e,_,ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ t, L t ≠ 0 by rw [size];omega)
    obtain ⟨f,s,_,cf,sf,ij⟩ := near_full L size e (Nat.pos_of_ne_zero ne)
    have i := last_unique (fun x => x + f x) s ij
      (by rw [sum_add_distrib, sf, h, add_zero])
    exact ⟨f,∅,cf,by simpa using lt,by simp,by simp,i.injOn,by simp⟩
  obtain ⟨f,s,fs,cf,_,ij⟩ := near_full L size e (by omega)
  have ex : ∃ t, t ≠ s ∧ f t = e := by
    by_contra! h
    have le' : (univ.filter fun t => f t = e).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      exact (by_contra fun ne => h a ne (mem_filter.mp ha).2 : a = s).trans
        (by_contra fun ne => h b ne (mem_filter.mp hb).2 : b = s).symm
    rw [← cf, sum_boole,Nat.cast_id] at le
    omega
  obtain ⟨t,ne,ft⟩ := ex
  let E : Finset G := {s,t}
  have me (x) (hx : x ∈ E) : f x = e := by
    simp only [E,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have sub : Eᶜ ⊆ univ.erase s := by
    intro x hx
    exact mem_erase.mpr ⟨fun eq => mem_compl.mp hx (by simp [E,eq]),mem_univ _⟩
  refine ⟨f,E,cf,?_,fun x hx => (me x hx).symm ▸ he,
    fun x hx y hy => (me x hx).trans (me y hy).symm,ij.mono (coe_subset.mpr sub),?_⟩
  · simpa [E,ne.symm] using sm
  · intro _
    refine ⟨t,by simp [E],?_⟩
    intro h
    obtain ⟨a,ma,eq⟩ := mem_image.mp h
    have at' := ij (sub ma) (mem_erase.mpr ⟨ne,mem_univ _⟩) eq
    exact mem_compl.mp ma (by simp [E,at'])

end ReflectedAssignment

namespace PairedLayers

open Finset
open scoped Classical

variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem totals (D H R : Finset G) (L : G → ℕ)
    (bal : ∀ t, L t + (if t ∈ R then 1 else 0) + (if t ∈ H then 1 else 0) =
      1 + (if t ∈ D then 1 else 0)) :
    (∑ t, L t) + R.card + H.card = Fintype.card G + D.card ∧
    (∑ t, L t • t) + (∑ x ∈ R, x) + (∑ x ∈ H, x) = (∑ t : G, t) + ∑ x ∈ D, x := by
  have n (S : Finset G) : (∑ t, if t ∈ S then 1 else 0 : ℕ) = S.card := by
    rw [← sum_filter]; simp
  have z (S : Finset G) : ∑ t, (if t ∈ S then 1 else 0 : ℕ) • t = ∑ t ∈ S, t := by
    simp only [ite_smul, one_smul, zero_smul, ← sum_filter]
    simp
  constructor
  · have h := sum_congr (s₁ := univ) rfl (fun t _ => bal t)
    simpa only [sum_add_distrib,n,sum_const,card_univ,smul_eq_mul,mul_one] using h
  have h := sum_congr (s₁ := univ) rfl (fun t _ => congrArg (fun m : ℕ => m • t) (bal t))
  simpa only [add_smul, one_smul,sum_add_distrib,z] using h

theorem from_secondary
    (v : G → F) (iv : Function.Injective v) (mv : ∀ a b, v (a+b) = v a * v b)
    (hn : ∀ x : F, x ≠ 0 → -x ≠ x) (A B : Finset F) (a0 : 0 ∉ A) (b0 : 0 ∉ B)
    (P D H : Finset G) (lt : P.card < Fintype.card G)
    (hc : Fintype.card G + P.card = A.card)
    (cx : ∀ t, (A.filter fun a => a^2 = v t).card = 1 + (if t ∈ P then 1 else 0))
    (cy : ∀ t, (B.filter fun a => a^2 = v t).card + (if t ∈ H then 1 else 0) =
      1 + (if t ∈ D then 1 else 0))
    (dh : Disjoint D H) (cd : D.card = P.card + H.card)
    (R : Finset G) (d : G) (hr : R.card = P.card) (rh : Disjoint R H)
    (sh : ∀ t ∈ R, t ≠ d → t ∈ D)
    (bal : (∑ t ∈ R, t) + (∑ t ∈ H, t) = (∑ t : G, t) + ∑ t ∈ D, t ∨
      3 * P.card < Fintype.card G ∧ ∃ e ∈ D, e ∉ R)
    (g : G → G) (ig : P.image g = R) (og : Set.InjOn (fun x => x + g x) ↑P) :
    ∃ e : F → F, (∀ a ∈ A, e a ∈ B) ∧ Set.InjOn e A ∧ Set.InjOn (fun a => a * e a) A := by
  let L (t) := (B.filter fun a => a^2 = v t).card - (if t ∈ R then 1 else 0)
  have ex (t) : (B.filter fun a => a^2 = v t).card = L t + (if t ∈ R then 1 else 0) := by
    unfold L
    have := cy t
    by_cases h : t ∈ R
    · rw [if_neg (disjoint_left.mp rh h)] at this
      rw [if_pos h]; omega
    rw [if_neg h]; omega
  have idn (t) : L t + (if t ∈ R then 1 else 0) + (if t ∈ H then 1 else 0) =
      1 + (if t ∈ D then 1 else 0) := by rw [← ex,cy]
  obtain ⟨len,sz⟩ := totals D H R L idn
  have ln : ∑ t, L t = Fintype.card G := by omega
  have hl (t) (h : t ∈ R) : L t ≤ 1 := by
    have := idn t
    rw [if_pos h] at this
    split_ifs at this <;> omega
  have ht (t) (h : t ∈ R) (ne : t ≠ d) : L t ≠ 0 := by
    have := idn t
    rw [if_pos h,if_neg (disjoint_left.mp rh h),if_pos (sh t h ne)] at this
    omega
  have hc' : (∑ t, L t • t) = 0 ∨
      3 * P.card < Fintype.card G ∧ ∃ e ∉ R, 1 < L e := by
    rcases bal with h|⟨sm,e,ed,er⟩
    · rw [add_assoc, ← h] at sz
      exact .inl (add_right_cancel (sz.trans (zero_add _).symm))
    have := idn e
    rw [if_neg er, if_neg (disjoint_left.mp dh ed),if_pos ed] at this
    exact .inr ⟨sm,e,er,by omega⟩
  obtain ⟨f,E,cf,ff⟩ := ReflectedAssignment.primary P R L ln lt hc'
  exact combine v iv mv hn A B a0 b0 P R L d hc cx ex hr hl ht f g E ⟨cf,ig,og,ff⟩

theorem small_layer (P D H : Finset G) (pos : P.Nonempty)
    (lt : P.card < Fintype.card G) (dh : Disjoint D H) (cd : D.card = P.card + H.card) :
    ∃ (R : Finset G) (d : G), R.card = P.card ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ d → t ∈ D) ∧ (∃ e ∈ D, e ∉ R) ∧
      ∃ g : G → G, P.image g = R ∧ Set.InjOn (fun x => x + g x) ↑P := by
  rcases H.eq_empty_or_nonempty with h|h
  · subst H
    simp only [card_empty,add_zero] at cd
    obtain ⟨v,_,vd⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (univ : Finset G).card by rw [card_univ,cd]; exact lt)
    obtain ⟨g,gg,gi,go,hv⟩ := ReflectedAssignment.one_spare P id (insert v D)
      (by rw [card_insert_of_notMem vd,cd]) v (mem_insert_self _ _)
    have cr := card_image_of_injOn gi
    refine ⟨P.image g,v,cr,by simp,?_,?_,g,rfl,?_⟩
    · intro t ht ne
      exact (mem_insert.mp ((image_subset_iff.mpr gg) ht)).resolve_left ne
    · by_contra! h
      have eq := eq_of_subset_of_card_le (show D ⊆ P.image g from fun _ hm => h _ hm)
        (by rw [cd,cr])
      exact vd (eq.symm ▸ hv pos)
    simpa only [id_eq, add_comm] using go
  have hc : P.card + 1 ≤ D.card := by have := card_pos.mpr h; omega
  obtain ⟨V,vd,cv⟩ := exists_subset_card_eq hc
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨g,gg,gi,go,_⟩ := ReflectedAssignment.one_spare P id V cv a ha
  have rd := Subset.trans (image_subset_iff.mpr gg) vd
  have cr := card_image_of_injOn gi
  refine ⟨P.image g,0,cr,Disjoint.mono_left rd dh,fun _ hm _ => rd hm,?_,g,rfl,?_⟩
  · exact exists_mem_notMem_of_card_lt_card (by omega)
  simpa only [id_eq, add_comm] using go

omit [Fintype G] in
theorem change_label (D : Finset G) (q : G)
    (nq : q ≠ 0) (qq : q + q = 0) (asym : ∃ t ∈ D, t+q ∉ D) :
    ∃ (R : Finset G) (d : G), R.card = D.card ∧
      (∀ t ∈ R, t ≠ d → t ∈ D) ∧ (∑ t ∈ R, t) = q + ∑ t ∈ D, t ∧
      ∃ t ∈ R, t+q ∉ R := by
  obtain ⟨x,hx,he⟩ := asym
  have nn : x+q ∉ D.erase x := fun h => he (mem_erase.mp h).2
  have ne : x ≠ x+q := fun e => nq (add_left_cancel (e.symm.trans (add_zero _).symm))
  refine ⟨insert (x+q) (D.erase x),x+q,?_,?_,?_,x+q,mem_insert_self _ _,?_⟩
  · rw [card_insert_of_notMem nn,card_erase_of_mem hx]
    have := card_pos.mpr (show D.Nonempty from ⟨x,hx⟩)
    omega
  · intro t ht hn
    exact (mem_erase.mp ((mem_insert.mp ht).resolve_left hn)).2
  · rw [sum_insert nn, ← sum_erase_add D (fun t => t) hx]
    abel
  · rw [add_assoc, qq, add_zero]; simp [ne]

theorem finish_layers
    (v : G → F) (iv : Function.Injective v) (mv : ∀ a b, v (a+b) = v a * v b)
    (hn : ∀ x : F, x ≠ 0 → -x ≠ x) (A B : Finset F) (a0 : 0 ∉ A) (b0 : 0 ∉ B)
    (P D H : Finset G) (pos : P.Nonempty) (lt : P.card < Fintype.card G)
    (hc : Fintype.card G + P.card = A.card)
    (cx : ∀ t, (A.filter fun a => a^2 = v t).card = 1 + (if t ∈ P then 1 else 0))
    (cy : ∀ t, (B.filter fun a => a^2 = v t).card + (if t ∈ H then 1 else 0) =
      1 + (if t ∈ D then 1 else 0))
    (dh : Disjoint D H) (cd : D.card = P.card + H.card)
    (q : G) (qsum : (∑ x : G, x) = q) (nq : q ≠ 0) (qq : q + q = 0)
    (large : Fintype.card G ≤ 3 * P.card →
      (H = ∅ → ∃ t ∈ D, t+q ∉ D) ∧
      (H.Nonempty → (∃ t ∈ P, t+q ∉ P) ∧
        ∃ (R : Finset G) (d : G), R.card = P.card ∧ Disjoint R H ∧
          (∀ t ∈ R, t ≠ d → t ∈ D) ∧
          (∑ t ∈ R, t) + (∑ t ∈ H, t) = q + ∑ t ∈ D, t) ∧
      (∀ R : Finset G, R.card = P.card →
        ((∃ t ∈ P, t+q ∉ P) ∨ ∃ t ∈ R, t+q ∉ R) →
        ∃ g : G → G, P.image g = R ∧ Set.InjOn (fun x => x + g x) ↑P)) :
    ∃ e : F → F, (∀ a ∈ A, e a ∈ B) ∧ Set.InjOn e A ∧ Set.InjOn (fun a => a * e a) A := by
  have useR := from_secondary v iv mv hn A B a0 b0 P D H lt hc cx cy dh cd
  rcases lt_or_ge (3 * P.card) (Fintype.card G) with sm|bg
  · obtain ⟨R,d,hr,rh,sh,extra,g,ig,og⟩ := small_layer P D H pos lt dh cd
    exact useR R d hr rh sh (.inr ⟨sm,extra⟩) g ig og
  obtain ⟨full,holes,matchR⟩ := large bg
  rcases H.eq_empty_or_nonempty with h|h
  · obtain ⟨R,d,cr,sh,tot,asym⟩ := change_label D q nq qq (full h)
    have hr : R.card = P.card := by simpa [h,cr] using cr.trans cd
    obtain ⟨g,ig,og⟩ := matchR R hr (.inr asym)
    exact useR R d hr (by simp [h]) sh (.inl (by simp [h,tot,qsum])) g ig og
  obtain ⟨asym,R,d,hr,rh,sh,tot⟩ := holes h
  obtain ⟨g,ig,og⟩ := matchR R hr (.inl asym)
  exact useR R d hr rh sh (.inl (by rw [qsum,tot])) g ig og

end PairedLayers

namespace SquareProjection

open Finset
open scoped Classical

variable {p M : ℕ} [Fact p.Prime] [NeZero M]

theorem parametrization (hp : p - 1 = 2*M) :
    ∃ v : ZMod M → ZMod p, Function.Injective v ∧ (∀ a b, v (a+b) = v a * v b) ∧
      v 0 = 1 ∧ (∀ x : ZMod p, x ≠ 0 → ∃ t, v t = x^2) ∧
      (∀ t, ∃ x : ZMod p, x ≠ 0 ∧ x^2 = v t) := by
  obtain ⟨u,hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod p)ˣ)).mp inferInstance
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hu
  have hp' : IsPrimitiveRoot (u : ZMod p) (p-1) := by
    rw [← hu, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  have hm : 0 < M := NeZero.pos M
  let r := (u : ZMod p) ^ 2
  have hr : IsPrimitiveRoot r M := hp'.pow (by omega) hp
  let v (t : ZMod M) := r ^ t.val
  refine ⟨v,?_,?_,by simp [v],?_,?_⟩
  · intro a b h
    exact ZMod.val_injective M (hr.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)
  · intro a b
    unfold v
    rw [ZMod.val_add, ← pow_add]
    simpa only [← hr.eq_orderOf] using pow_mod_orderOf r (a.val+b.val)
  · intro x hx
    have e : (x^2)^M = 1 := by rw [← pow_mul, ← hp]; exact ZMod.pow_card_sub_one_eq_one hx
    obtain ⟨i,hi,he⟩ := hr.eq_pow_of_pow_eq_one e
    exact ⟨i,by rw [show v i = r^i by simp [v,ZMod.val_natCast_of_lt hi], he]⟩
  · intro t
    refine ⟨(u : ZMod p) ^ t.val,pow_ne_zero _ u.ne_zero,?_⟩
    unfold v r
    rw [← pow_mul,← pow_mul, Nat.mul_comm]

theorem half_sum (m : ℕ) (hm : 0 < m) (he : M = 2*m) :
    (∑ x : ZMod M, x) = (m : ZMod M) ∧ (m : ZMod M) ≠ 0 ∧
      (m : ZMod M) + m = 0 := by
  have ml : m < M := by omega
  have eq : (m : ZMod M) + m = 0 := by
    rw [← Nat.cast_add,show m+m = M by omega,ZMod.natCast_self]
  refine ⟨?_,?_,eq⟩
  · let f (i : ℕ) : ZMod M := i
    have fi : Set.InjOn f ↑(range M) := by
      intro i hi j hj h
      rw [← ZMod.val_natCast_of_lt (mem_range.mp hi), ← ZMod.val_natCast_of_lt (mem_range.mp hj)]
      exact congrArg ZMod.val h
    have full : (range M).image f = univ :=
      eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_image_of_injOn fi,card_range,card_univ,ZMod.card])
    have e : ∑ i ∈ range M, i = m*(M-1) := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
      rw [sum_range_id_mul_two]
      nth_rw 1 [he]
      ring
    rw [← full,sum_image fi]
    change ∑ i ∈ range M, (i : ZMod M) = m
    rw [← Nat.cast_sum,e,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ M),
      ZMod.natCast_self,Nat.cast_one,zero_sub,mul_neg,mul_one]
    exact neg_eq_of_add_eq_zero_right eq
  · intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ml,ZMod.val_zero] at e
    omega

variable {G F : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Field F] [DecidableEq F]

theorem profiles (v : G → F) (iv : Function.Injective v)
    (cov : ∀ x : F, x ≠ 0 → ∃ t, v t = x^2)
    (roots : ∀ t, ∃ x : F, x ≠ 0 ∧ x^2 = v t)
    (hn : ∀ x : F, x ≠ 0 → -x ≠ x) (A : Finset F) (a0 : 0 ∉ A) :
    ∃ D H : Finset G, Disjoint D H ∧ Fintype.card G + D.card = A.card + H.card ∧
      (∀ t, (A.filter fun a => a^2 = v t).card + (if t ∈ H then 1 else 0) =
        1 + (if t ∈ D then 1 else 0)) ∧
      (∀ t, t ∈ D ↔ ∃ x ∈ A, -x ∈ A ∧ x^2 = v t) ∧
      ((∀ x : F, x ≠ 0 → x ∈ A ∨ -x ∈ A) → H = ∅) := by
  let Q (t) := A.filter fun a => a^2 = v t
  let H := univ.filter (fun t => (Q t).card = 0)
  let D := univ.filter (fun t => (Q t).card = 2)
  have he (t) : t ∈ H ↔ (Q t).card = 0 := by simp [H]
  have de (t) : t ∈ D ↔ (Q t).card = 2 := by simp [D]
  have hm (x t) : x ∈ Q t ↔ x ∈ A ∧ x^2 = v t := mem_filter
  have sub (x t) (hx : x^2 = v t) : Q t ⊆ {x,-x} := by
    intro a ha
    have e := (hm a t).mp ha
    simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp (e.2.trans hx.symm)
  have upper (t) : (Q t).card ≤ 2 := by
    obtain ⟨x,nx,hx⟩ := roots t
    exact (card_le_card (sub x t hx)).trans (by simp [Ne.symm (hn x nx)])
  have bal (t) : (Q t).card + (if t ∈ H then 1 else 0) =
      1 + (if t ∈ D then 1 else 0) := by
    have := upper t
    simp only [he,de]
    split_ifs <;> omega
  have sum : ∑ t, (Q t).card = A.card := by
    have c (t) : (Q t).card = ∑ x ∈ A, if x^2 = v t then 1 else 0 := by
      simp only [Q,sum_boole,Nat.cast_id]
    simp_rw [c]
    rw [sum_comm]
    have one (x) (hx : x ∈ A) : (∑ t, if x^2 = v t then 1 else 0 : ℕ) = 1 := by
      obtain ⟨u,eu⟩ := cov x (fun e => a0 (e ▸ hx))
      simp [← eu,iv.eq_iff]
    rw [sum_const_nat one, Nat.mul_one]
  have size := (PairedLayers.totals D H ∅ (fun t => (Q t).card)
    (by simpa only [notMem_empty,↓reduceIte,add_zero] using bal)).1
  rw [card_empty, add_zero, sum] at size
  refine ⟨D,H,?_,size.symm,bal,?_,?_⟩
  · intro S sd sh t ht
    have := (de t).mp (sd ht)
    have := (he t).mp (sh ht)
    omega
  · intro t
    rw [de]
    constructor
    · intro ct
      obtain ⟨x,nx,hx⟩ := roots t
      have eq : Q t = {x,-x} :=
        eq_of_subset_of_card_le (sub x t hx) (by simp [ct,Ne.symm (hn x nx)])
      exact ⟨x,((hm x t).mp (by simp [eq])).1,((hm (-x) t).mp (by simp [eq])).1,hx⟩
    rintro ⟨x,ma,mb,hx⟩
    have eq : Q t = {x,-x} := by
      refine Subset.antisymm (sub x t hx) ?_
      intro y hy
      rcases mem_insert.mp hy with rfl|e
      · exact (hm _ _).mpr ⟨ma,hx⟩
      rw [mem_singleton] at e
      exact (hm _ _).mpr ⟨e.symm ▸ mb,by rw [e,neg_sq,hx]⟩
    have nx : x ≠ 0 := fun h => a0 (h ▸ ma)
    simp [eq,Ne.symm (hn x nx)]
  · intro full
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨x,nx,hx⟩ := roots t
    have pos : (Q t).Nonempty := by
      rcases full x nx with h|h
      · exact ⟨x,(hm x t).mpr ⟨h,hx⟩⟩
      exact ⟨-x,(hm (-x) t).mpr ⟨h,by rw [neg_sq,hx]⟩⟩
    exact (card_pos.mpr pos).ne' ((he t).mp ht)
theorem reverse_match {A B : Finset F} (hc : A.card = B.card)
    (h : ∃ f : F → F, (∀ a ∈ B, f a ∈ A) ∧ Set.InjOn f B ∧ Set.InjOn (fun a => a * f a) B) :
    ∃ f : F → F, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A ∧ Set.InjOn (fun a => a * f a) A := by
  obtain ⟨b,hb,bi,bp⟩ := h
  have he : B.image b = A := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hb) ?_
    rw [hc, card_image_of_injOn bi]
  have hm (x : F) (hx : x ∈ A) : ∃ t ∈ B, b t = x := by
    apply mem_image.mp
    rwa [he]
  choose t ht hv using hm
  let f (x) := if h : x ∈ A then t x h else 0
  have ft (x) (hx : x ∈ A) : f x ∈ B := by rw [show f x = _ from dif_pos hx]; apply ht
  have bf (x) (hx : x ∈ A) : b (f x) = x := by simp [f,hx,hv]
  have fi : Set.InjOn f A :=
    fun x hx y hy h => (bf x hx).symm.trans ((congrArg b h).trans (bf y hy))
  refine ⟨f,ft,fi,?_⟩
  intro x hx y hy he
  apply fi hx hy
  apply bp (ft x hx) (ft y hy)
  dsimp only
  rw [bf x hx,bf y hy,mul_comm (f x),mul_comm (f y)]
  exact he


theorem dense (v : G → F) (iv : Function.Injective v) (mv : ∀ a b, v (a+b) = v a * v b)
    (v0 : v 0 = 1) (cov : ∀ x : F, x ≠ 0 → ∃ t, v t = x^2)
    (roots : ∀ t, ∃ x : F, x ≠ 0 ∧ x^2 = v t)
    (hn : ∀ x : F, x ≠ 0 → -x ≠ x) (A B : Finset F) (a0 : 0 ∉ A) (b0 : 0 ∉ B)
    (d : ℕ) (ca : A.card = Fintype.card G + d) (cb : B.card = A.card)
    (pos : 0 < d) (lt : d < Fintype.card G)
    (full : ∀ x : F, x ≠ 0 → x ∈ B ∨ -x ∈ B)
    (asym : 3 ≤ d → ∃ t ∈ B, -t ∈ B ∧ ∀ x ∈ B, -x ∈ B → -(t^2) ≠ x^2)
    (q : G) (qsum : (∑ x : G, x) = q) (nq : q ≠ 0) (qq : q + q = 0)
    (large : Fintype.card G ≤ 3*d → 3 ≤ d ∧
    (∀ D H : Finset G, H.Nonempty → Disjoint D H → D.card = d + H.card →
      ∃ (R : Finset G) (r : G), R.card = d ∧ Disjoint R H ∧
        (∀ t ∈ R, t ≠ r → t ∈ D) ∧
        (∑ t ∈ R, t) + (∑ t ∈ H, t) = q + ∑ t ∈ D, t) ∧
    (∀ P R : Finset G, P.card = d → R.card = d →
      ((∃ t ∈ P, t+q ∉ P) ∨ ∃ t ∈ R, t+q ∉ R) →
      ∃ g : G → G, P.image g = R ∧ Set.InjOn (fun x => x + g x) ↑P)) :
    ∃ e : F → F, (∀ a ∈ A, e a ∈ B) ∧ Set.InjOn e A ∧ Set.InjOn (fun a => a * e a) A := by
  obtain ⟨D,H,dh,cd,cy,_,_⟩ := profiles v iv cov roots hn A a0
  obtain ⟨P,J,_,cp,cx,ex,emp⟩ := profiles v iv cov roots hn B b0
  have js := emp full
  subst J
  simp only [notMem_empty,↓reduceIte,card_empty,add_zero] at cx cp
  have pd : P.card = d := by omega
  have pa (hd : 3 ≤ d) : ∃ t ∈ P, t+q ∉ P := by
    have e : v q = -1 := by
      have sq : v q ^ 2 = (1 : F)^2 := by rw [pow_two, ← mv,qq,v0,one_pow]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left (fun h => nq (iv (h.trans v0.symm)))
    obtain ⟨y,hy,my,ne⟩ := asym hd
    obtain ⟨t,ht⟩ := cov y (fun h => b0 (h ▸ hy))
    refine ⟨t,(ex t).mpr ⟨y,hy,my,ht.symm⟩,?_⟩
    intro hm
    obtain ⟨x,hx,mx,h⟩ := (ex (t+q)).mp hm
    apply ne x hx mx
    rw [h,mv,e,ht,mul_neg_one]
  rcases H.eq_empty_or_nonempty with h|h
  · subst H
    simp only [notMem_empty,↓reduceIte,card_empty,add_zero] at cy cd
    have dd : D.card = d := by omega
    refine PairedLayers.finish_layers v iv mv hn A B a0 b0 D P ∅
      (card_pos.mp (by omega)) (by omega) cd cy (by simp [cx]) (by simp) (by simp [pd,dd])
      q qsum nq qq ?_
    intro bg
    obtain ⟨hd,_,matchR⟩ := large (by omega)
    exact ⟨fun _ => pa hd,by simp,fun R hr => matchR D R dd (hr.trans dd)⟩
  apply reverse_match cb.symm
  refine PairedLayers.finish_layers v iv mv hn B A b0 a0 P D H
    (card_pos.mp (by omega)) (by omega) cp cx cy dh (by omega) q qsum nq qq ?_
  intro bg
  obtain ⟨hd,select,matchR⟩ := large (by omega)
  refine ⟨fun he => (h.ne_empty he).elim,fun _ => ⟨pa hd,?_⟩,fun R hr =>
    matchR P R pd (hr.trans pd)⟩
  rw [pd]
  exact select D H h dh (by omega)

end SquareProjection

/- For k = 8, p = 13 scale one missing nonzero element to 1. Three other
nonzero elements a < b < c are missing. Rank these triples by c, then b,
then a. In each table, eight hexadecimal digits per triple list the row
elements for the odd exponents followed by the even ones, low digit first.
The tables were generated by trying rows in increasing order and skipping
repeated rows and products. Only the finite kernel checks are used. -/

namespace Thirteen

open Finset
open scoped Classical


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem test4 :
    let s : ℕ := 4
    let pack : ℕ := 0x859764327a8564325a6974325a8964325a8974328a9764329a8765329a8756429a8756437b85643257b69432b58964327b8594327b8964327b896532b7895642b98756437ab564328ab564325ab87432ba876432ba876532ba875642ba875643b5a964327ab59432b7a694329ab765329ab756429ab756438ab59432ba896432ba8965329ab85642ba895643b7a984329ab875329ab587429ab587439ab876329ab87642ab8976439a8b75629a8b7653ba896754c5876432c5976432859c6432579c8432c79684327c896532978c5642c9875643c5a67432ca856432c5a87432ca876432ca876532ca875642ca8756435a9c6432c7a59432ca976432ca976532ca975642ca9756435a9c84328a9c64329a8c6532ca985642ac895643ca9784329a8c75325a9c8742c9a587438ca976329ac87642ac8976439ac875628ca976538ca96754c765b432cb85643285bc74327b8c6432bc876532bc875642bc875643b569c432c597b4327b9c64327b9c653297bc5642bc795643cb8594328b9c6432bc896532cb985642bc8956437b98c4329b8c7532cb859742b95c87439b8c76329bc87642c98b76439bc875628bc97653bc896754b5ac64325abc74327abc64327abc6532b7ac5642acb756435abc8432ba8c6432cb8a6532bca85642cb8a56438abc7432cb8a7532ba5c8742acb58743cb8a7632cb8a7642cb8a7643bac78562cb8a7653cb8a67545a9cb432ba69c432bca96532bca95642bca956437b9ca4329abc75329ab5c742acb597439abc76329abc7642abc97643bac795629abc7653bca967548b9ca432bca985329abc58429abc5843bca89632bca89642cb8a9643bca89562cb8a9653bac968549abc7832bca98742bca98743bca98572bca98753bca89754bca89762ab9c8763bca89764bca89675
    ∀ a b c : Fin 13, 1 < a.val → a.val < b.val → b.val < c.val →
    let j := (c.val-2)*(c.val-3)*(c.val-4)/6 + (b.val-2)*(b.val-3)/2 + (a.val-2)
    let x (i : Fin 8) : ZMod 13 := ↑((pack >>> (32*j + 4*i.val)) % 16)
    let e := (fun i : Fin 8 => if i.val < s then 2*i.val+1 else 2*(i.val-s)+2)
    ((0 : ZMod 13) :: 1 :: ↑a.val :: ↑b.val :: ↑c.val :: List.ofFn x).Nodup ∧
      (List.ofFn (fun i => x i * (e i : ZMod 13))).Nodup := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem test5 :
    let s : ℕ := 5
    let pack : ℕ := 0x58976432a8576432a9756432589a6432589a7432a8976432a8976532a9875642a8975643b8576432597b6432589b6432589b7432b8976432b8976532b9875642b8975643ab756432b85a6432ab857432b68a7432b8a76532ab875642b8a756435a9b64325a9b7432ab697432b9a76532b9a75642b9a75643ab598432b89a6432b6a98532b8a9564298ab5643b89a7432b8a97532b9a58742b9a58743b8a97632b8a976429ab87643b8a97562b89a7653b89a6754c87465325967c432c894653258c97432786c9432c8976532c9875642c8975643765ca43258ca643258ca7432a87c6432a87c6532ca875642a7c85643a9c564325ac97432a97c6432ca976532ca975642ca975643a9c58432a89c6432a9c86532a9c85642a9c85643a8c97432a8c97532ca958742ca958743a8c97632ac987642ac987643a8c97562ac987653a9c86754765cb43258cb643258cb7432b86c7432c87b6532cb875642b7c85643b9c564325bc97432b69c7432c97b6532cb795642c97b5643b9c58432b89c6432b9c86532b9c85642b9c85643b8c97432b8c97532b9c58742b9c58743b8c97632bc987642bc987643c8b97562bc987653b9c86754abc56432abc57432ab7c6432ab7c65327acb5642bca57643abc58432b8ca6432abc86532abc85642abc85643b8ca7432abc87532abc58742abc58743abc87632abc87642abc87643ca8b7562abc87653abc86754ab5c9432b9ca6432ca9b6532abc95642ca9b5643abc97432abc97532ca5b9742ca5b9743abc97632bca97642ca9b7643bca97562bc9a7653b9ca6754abc98432abc98532abc958429bac5843cb8a9632ca8b9642b9c8a643bca98562c8ba9653c9ba6854abc97832abc98742ca9b8743bca98572b9ca8753cb8a9754b9ca8762b9ca8763ca8b9764bc8a9675
    ∀ a b c : Fin 13, 1 < a.val → a.val < b.val → b.val < c.val →
    let j := (c.val-2)*(c.val-3)*(c.val-4)/6 + (b.val-2)*(b.val-3)/2 + (a.val-2)
    let x (i : Fin 8) : ZMod 13 := ↑((pack >>> (32*j + 4*i.val)) % 16)
    let e := (fun i : Fin 8 => if i.val < s then 2*i.val+1 else 2*(i.val-s)+2)
    ((0 : ZMod 13) :: 1 :: ↑a.val :: ↑b.val :: ↑c.val :: List.ofFn x).Nodup ∧
      (List.ofFn (fun i => x i * (e i : ZMod 13))).Nodup := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem test6 :
    let s : ℕ := 6
    let pack : ℕ := 0x85976432a6578432a9756432a9856432a8957432a9876432a9876532a9875642a9875643b7856432b7956432b6958432b895743289b7643289b76532b8975642b7985643b5a7643285ba6432a8b57432b78a6432ba876532ba875642ba875643a9b56432a9b57432a9b76432ba976532ba975642ba975643b5a9843289ba6432a9b86532ba895642a98b5643b89a7432a9b87532ba958742ba958743b89a7632ab987642ab987643ab987562ab987653a98b6754857c64329c756432859c6432895c7432897c6432879c6532c895764289c75643ac756432ac8564328c5a74328c6a74328a6c7532ac5876428ac75643ac956432ac957432a97c643297ac6532ca957642a9c75643ac9584328c9a6432ac986532ac985642ac9856438c9a7432ac987532ac958742ac958743ac987632ac987642ac987643ac987562ac987653ac986754bc756432bc8564328c5b74328c7b6432b78c6532bc587642b7c85643bc956432bc9574329c7b6432b79c6532bc95764297cb5643bc958432bc698432bc986532bc985642bc9856438cb97432bc987532bc958742bc958743bc987632bc987642bc9876438cb97562bc987653bc986754acb56432acb57432ac7b6432b7ac6532ca5b7642bac75643bc5a8432bc8a6432bca86532bca85642bca856438cba7432bca87532ac5b8742bac58743bca87632bca87642bca87643acb87562bca87653bca86754b5ac9432bc9a64329cab6532bca956429cab5643bca97432bca97532ba5c9742bac59743bca97632bca97642c9ab7643cab97562bc9a7653bc9a6754bca98432bca98532bca958429cab5843ac98b632ca8b9642abc896439cab8562ca8b9653bc9a6854bca97832bca987429cab8743bca98572bc9a8753ac98b7549cab87629cab8763a8cb9764abc89675
    ∀ a b c : Fin 13, 1 < a.val → a.val < b.val → b.val < c.val →
    let j := (c.val-2)*(c.val-3)*(c.val-4)/6 + (b.val-2)*(b.val-3)/2 + (a.val-2)
    let x (i : Fin 8) : ZMod 13 := ↑((pack >>> (32*j + 4*i.val)) % 16)
    let e := (fun i : Fin 8 => if i.val < s then 2*i.val+1 else 2*(i.val-s)+2)
    ((0 : ZMod 13) :: 1 :: ↑a.val :: ↑b.val :: ↑c.val :: List.ofFn x).Nodup ∧
      (List.ofFn (fun i => x i * (e i : ZMod 13))).Nodup := by
  decide +kernel

theorem ordered_three (T : Finset (ZMod 13)) (ct : T.card = 3) :
    ∃ a b c, a ∈ T ∧ a.val < b.val ∧ b.val < c.val ∧ T = {a,b,c} := by
  obtain ⟨a,ma,mn⟩ := exists_min_image T ZMod.val (card_pos.mp (by omega))
  obtain ⟨b,c,ne,eq⟩ := card_eq_two.mp (show (T.erase a).card = 2 by
    rw [card_erase_of_mem ma,ct])
  have less (x : ZMod 13) (hx : x ∈ T.erase a) : a.val < x.val :=
    lt_of_le_of_ne (mn x (mem_erase.mp hx).2)
      (fun e => (mem_erase.mp hx).1 (ZMod.val_injective 13 e.symm))
  have te : T = {a,b,c} := by rw [← eq, insert_erase ma]
  rcases lt_or_gt_of_ne (show b.val ≠ c.val from fun e => ne (ZMod.val_injective 13 e)) with h|h
  · exact ⟨a,b,c,ma,less b (by simp [eq]),h,te⟩
  exact ⟨a,c,b,ma,less c (by simp [eq]),h,te.trans (congrArg (insert a) (pair_comm b c))⟩

theorem normalize (A : Finset (ZMod 13)) (ca : A.card = 8) (az : 0 ∉ A) :
    ∃ u : ZMod 13, u ≠ 0 ∧ ∃ a b c : Fin 13,
      1 < a.val ∧ a.val < b.val ∧ b.val < c.val ∧
        ∀ x : ZMod 13, x ≠ 0 → x ≠ 1 → x ≠ a.val → x ≠ b.val → x ≠ c.val → x*u ∈ A := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let D := Aᶜ.erase 0
  have cd : D.card = 4 := by
    rw [card_erase_of_mem (mem_compl.mpr az), card_compl, ZMod.card,ca]
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < D.card by omega)
  have un := (mem_erase.mp hu).1
  let T := (D.erase u).image (fun x => x/u)
  have ct : T.card = 3 := by
    unfold T
    rw [card_image_of_injective _ (fun _ _ h => (div_left_inj' un).mp h),
      card_erase_of_mem hu,cd]
  obtain ⟨a,b,c,ma,ab,bc,eq⟩ := ordered_three T ct
  have la : 1 < a.val := by
    obtain ⟨x,hx,he⟩ := mem_image.mp ma
    have x0 := (mem_erase.mp (mem_erase.mp hx).2).1
    have xu := (mem_erase.mp hx).1
    have n0 : a ≠ 0 := he ▸ div_ne_zero x0 un
    have n1 : a ≠ 1 := fun h => xu ((div_eq_one_iff_eq un).mp (he.trans h))
    have v0 : a.val ≠ 0 := mt (ZMod.val_eq_zero a).mp n0
    have v1 : a.val ≠ 1 := by
      intro h
      have h1 : (1 : ZMod 13).val = 1 := by decide
      exact n1 (ZMod.val_injective 13 (h.trans h1.symm))
    omega
  refine ⟨u,un,⟨a.val,ZMod.val_lt _⟩,⟨b.val,ZMod.val_lt _⟩,⟨c.val,ZMod.val_lt _⟩,
    la,ab,bc,?_⟩
  intro x x0 x1 xa xb xc
  simp only [ZMod.natCast_zmod_val] at xa xb xc
  by_contra hm
  have xd : x*u ∈ D := mem_erase.mpr ⟨mul_ne_zero x0 un,mem_compl.mpr hm⟩
  have xu : x*u ≠ u := fun h => x1 (mul_right_cancel₀ un (h.trans (one_mul _).symm))
  have xt : x ∈ T := mem_image.mpr ⟨x*u,mem_erase.mpr ⟨xu,xd⟩,mul_div_cancel_right₀ _ un⟩
  simp [eq,xa,xb,xc] at xt

theorem matched (s : ℕ) (lo : 4 ≤ s) (hi : s ≤ 6)
    (a b c : Fin 13) (ha : 1 < a.val) (hb : a.val < b.val) (hc : b.val < c.val) :
    ∃ x : Fin 8 → ZMod 13,
      ((0 : ZMod 13) :: 1 :: ↑a.val :: ↑b.val :: ↑c.val :: List.ofFn x).Nodup ∧
      (List.ofFn (fun i => x i * (((fun i : Fin 8 => if i.val < s then 2*i.val+1 else 2*(i.val-s)+2)) i : ZMod 13))).Nodup := by
  interval_cases s
  · exact ⟨_,test4 a b c ha hb hc⟩
  · exact ⟨_,test5 a b c ha hb hc⟩
  · exact ⟨_,test6 a b c ha hb hc⟩

theorem done (n : ℕ) (hn : 8 ≤ n) (hb : n ≤ 11)
    (S : Finset (ZMod 13)) (hs : S.card = 8) (az : 0 ∉ S) :
    ∃ e : ZMod 13 → ℕ, (∀ x ∈ S, e x ∈
        (((Finset.range (8-(n+1)/2)).image fun i => 2*i+2) ∪
          ((Finset.range ((n+1)/2)).image fun i => 2*i+1))) ∧
        Set.InjOn e S ∧ Set.InjOn (fun x => x * (e x : ZMod 13)) S := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let s := (n+1)/2
  have lo : 4 ≤ s := by unfold s; omega
  have hi : s ≤ 6 := by unfold s; omega
  obtain ⟨u,nu,a,b,c,ha,ab,bc,mem⟩ := normalize S hs az
  let e := (fun i : Fin 8 => if i.val < s then 2*i.val+1 else 2*(i.val-s)+2)
  have ei : Function.Injective e := by
    intro i j h
    apply Fin.ext
    unfold e at h
    split_ifs at h <;> omega
  obtain ⟨x,nx,np⟩ := matched s lo hi a b c ha ab bc
  simp only [List.nodup_cons] at nx
  obtain ⟨n0,n1,na,nb,nc,nd⟩ := nx
  have xi := List.nodup_ofFn.mp nd
  have xp : Function.Injective (fun i => x i * (e i : ZMod 13)) := List.nodup_ofFn.mp np
  let w (i) := x i * u
  have wi : Function.Injective w := fun i j h => xi (mul_right_cancel₀ nu h)
  have ws (i : Fin 8) : w i ∈ S := by
    have hm : x i ∈ List.ofFn x := List.mem_ofFn.mpr ⟨i,rfl⟩
    simp only [List.mem_cons,not_or] at n0 n1 na nb
    exact mem (x i) (fun h => n0.2.2.2.2 (h ▸ hm)) (fun h => n1.2.2.2 (h ▸ hm))
      (fun h => na.2.2 (h ▸ hm)) (fun h => nb.2 (h ▸ hm)) (fun h => nc (h ▸ hm))
  have allS : univ.image w = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun i _ => ws i)) (by rw [hs,card_image_of_injective _ wi];simp)
  have pre (y) (hy : y ∈ S) : ∃ i, w i = y := by
    obtain ⟨i,_,e⟩ := mem_image.mp (allS.symm ▸ hy : y ∈ univ.image w)
    exact ⟨i,e⟩
  choose t ht using fun y hy => pre y hy
  let f (y) := if h : y ∈ S then e (t y h) else 0
  have fw (i) : f (w i) = e i := by
    simp only [f,dif_pos (ws i),wi (ht (w i) (ws i))]
  refine ⟨f,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,rfl⟩ := pre y hy
    rw [fw]
    by_cases h : i.val < s
    · exact mem_union_right _ (mem_image.mpr ⟨i.val,mem_range.mpr h,(if_pos h).symm⟩)
    exact mem_union_left _ (mem_image.mpr ⟨i.val-s,mem_range.mpr (by change i.val-s < 8-s;omega),
      (if_neg h).symm⟩)
  · intro y hy z hz eq
    obtain ⟨i,rfl⟩ := pre y hy
    obtain ⟨j,rfl⟩ := pre z hz
    rw [fw,fw] at eq
    exact congrArg w (ei eq)
  · intro y hy z hz eq
    obtain ⟨i,rfl⟩ := pre y hy
    obtain ⟨j,rfl⟩ := pre z hz
    change w i * (f (w i) : ZMod 13) = w j * (f (w j) : ZMod 13) at eq
    rw [fw,fw] at eq
    unfold w at eq
    rw [mul_right_comm,mul_right_comm (x j)] at eq
    exact congrArg w (xp (mul_right_cancel₀ nu eq))

end Thirteen

namespace OMA.R_arxiv_1811_10503_R2_H2_R2_H2_R1

open Finset
open scoped Classical

/-- Smaller asymmetric distinct-sum problem in a cyclic group of even order.
Only the range d ≥ M/3 is needed. -/
def H1 : Prop := ∀ m d : ℕ, 3 ≤ m → Nat.Prime (4*m+1) →
    3 ≤ d → d < 2*m → 2*m ≤ 3*d →
    ∀ P R : Finset (ZMod (2*m)), P.card = d → R.card = d →
      ((∃ t ∈ P, t+(m : ZMod (2*m)) ∉ P) ∨ ∃ t ∈ R, t+(m : ZMod (2*m)) ∉ R) →
      ∃ g : ZMod (2*m) → ZMod (2*m), P.image g = R ∧ Set.InjOn (fun x => x + g x) ↑P

/-- Pick d distinct labels with prescribed sum, with at most one label
outside the repeated set D. H is the set of missing labels. -/
def H2 : Prop := ∀ m d : ℕ, 3 ≤ m → Nat.Prime (4*m+1) →
    3 ≤ d → d < 2*m → 2*m ≤ 3*d →
    ∀ D H : Finset (ZMod (2*m)), H.Nonempty → Disjoint D H → D.card = d + H.card →
      ∃ (R : Finset (ZMod (2*m))) (r : ZMod (2*m)), R.card = d ∧ Disjoint R H ∧
        (∀ t ∈ R, t ≠ r → t ∈ D) ∧
        (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2*m)) + ∑ t ∈ D, t

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R2.H2 := by
  intro matchS pickS n k p hn hk hp hnp hpk h4 A ha a0
  by_cases sp : p = 13 ∧ k = 8
  · obtain ⟨rfl,rfl⟩ := sp
    exact Thirteen.done n hn (by omega) A ha a0
  let m := p/4
  let d := k-p/2
  have hm : 3 ≤ m := by unfold m; omega
  have em : 4*m + 1 = p := by unfold m; omega
  have ep : p-1 = 2*(2*m) := by omega
  have hd : 0 < d := by unfold d; omega
  have dl : d < 2*m := by unfold d; omega
  have l3 (big : 2*m ≤ 3*d) : 3 ≤ d := by unfold d at big ⊢; omega
  have pm : Nat.Prime (4*m+1) := em.symm ▸ hp
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (2*m) := ⟨by omega⟩
  have hnz (x : ZMod p) (h : x ≠ 0) : -x ≠ x := by
    intro e
    have hh : (2 : ZMod p)*x = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp e
    have h2 : (2 : ZMod p) ≠ 0 := by
      have hval := ZMod.val_natCast_of_lt (by omega : 2 < p)
      intro he
      simp only [Nat.cast_ofNat, he, ZMod.val_zero] at hval
      omega
    exact (mul_ne_zero h2 h) hh
  apply IntervalPairs.transfer hn hk hnp hpk h4 A ha
  intro B cb b0 full asym
  obtain ⟨v,iv,mv,v0,cov,roots⟩ := SquareProjection.parametrization ep
  obtain ⟨qsum,nq,qq⟩ := SquareProjection.half_sum (M := 2*m) m (by omega) rfl
  refine SquareProjection.dense v iv mv v0 cov roots hnz A B a0 b0 d
    (by rw [ZMod.card,ha]; unfold d; omega) cb hd (by rw [ZMod.card]; exact dl)
    full asym m qsum nq qq ?_
  rw [ZMod.card]
  intro big
  exact ⟨l3 big,pickS m d hm pm (l3 big) dl big,matchS m d hm pm (l3 big) dl big⟩

end OMA.R_arxiv_1811_10503_R2_H2_R2_H2_R1
