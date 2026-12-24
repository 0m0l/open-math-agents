import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2_H1_R1
import Mathlib

/-!
Representation of every prime 11 mod 24 by 8X² + 3Y².
A rectangle in the lattice x + ry = 0 mod p, r² = -6, produces
a positive norm below 5p. The two possible multipliers 2 and 3
give the same form after a change of variables. Uniqueness follows
from factoring a difference of squares and bounding both products.
-/

namespace OMA.OddPrimeForm

private lemma root6 {p : ℕ} [Fact p.Prime] (hp : p%24 = 11) :
    ∃ r : ZMod p, r^2 = -6 := by
  have ht : IsSquare (-2 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (.inr (by omega))
  have h3 : IsSquare ((3 : ℕ) : ZMod p) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (p := p) (q := 3) (by omega) (by decide) (by omega)).mpr
    rw [← ZMod.natCast_mod, show p%3 = 2 by omega]
    rintro ⟨a, ha⟩
    exact (show ∀ z : ZMod 3, ((2 : ℕ) : ZMod 3) ≠ z*z by decide) a ha
  obtain ⟨r, hr⟩ := ht.mul h3
  refine ⟨r, ?_⟩
  rw [sq, ← hr]
  push_cast
  ring

private lemma small {p : ℕ} [Fact p.Prime] (hp : p%24 = 11) :
    ∃ x y k : ℕ, 0 < k ∧ k ≤ 4 ∧ x^2 + 6*y^2 = p*k := by
  obtain ⟨r, hr⟩ := root6 hp
  let A := Nat.sqrt (2*p)
  let B := Nat.sqrt (p/2)
  have ha : 2*p < (A+1)^2 := Nat.lt_succ_sqrt' _
  have hb : p < 2*(B+1)^2 := by
    have : p/2 < (B+1)^2 := Nat.lt_succ_sqrt' _
    omega
  have hcard : p < (A+1)*(B+1) := by
    by_contra! h
    have h' := Nat.mul_le_mul h h
    have h'' := Nat.mul_lt_mul_of_lt_of_lt ha hb
    nlinarith only [h',h'']
  let g : Fin (A+1) × Fin (B+1) → ZMod p := fun a => (a.1.val : ZMod p) + r*a.2.val
  have hg : ¬ Function.Injective g := by
    intro hi
    have h := Fintype.card_le_of_injective g hi
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card] at h
    omega
  obtain ⟨a,b,he,hne⟩ := Function.not_injective_iff.mp hg
  let x := (a.1.val : ℤ)-b.1.val
  let y := (a.2.val : ℤ)-b.2.val
  have hz : (x : ZMod p) + r*y = 0 := by
    dsimp [x,y]
    push_cast
    dsimp [g] at he
    linear_combination he
  have hd : p ∣ x.natAbs^2 + 6*y.natAbs^2 := by
    have hd' : (p : ℤ) ∣ (x.natAbs : ℤ)^2 + 6*(y.natAbs : ℤ)^2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      linear_combination ((x : ZMod p) - r*y) * hz + (y : ZMod p)^2 * hr
    exact_mod_cast hd'
  have hu : x.natAbs^2 + 6*y.natAbs^2 < 5*p := by
    have hx : x.natAbs ≤ A :=
      Int.natAbs_coe_sub_coe_le_of_le (Nat.le_of_lt_succ a.1.isLt) (Nat.le_of_lt_succ b.1.isLt)
    have hy : y.natAbs ≤ B :=
      Int.natAbs_coe_sub_coe_le_of_le (Nat.le_of_lt_succ a.2.isLt) (Nat.le_of_lt_succ b.2.isLt)
    have h1 := (Nat.pow_le_pow_left hx 2).trans (Nat.sqrt_le' (2*p))
    have h2 := (Nat.pow_le_pow_left hy 2).trans (Nat.sqrt_le' (p/2))
    omega
  obtain ⟨k,hk⟩ := hd
  refine ⟨x.natAbs,y.natAbs,k,?_,?_,hk⟩
  · by_contra! h
    rw [show k = 0 by omega, mul_zero] at hk
    have hx : x.natAbs = 0 := by nlinarith
    have hy : y.natAbs = 0 := by nlinarith
    dsimp [x,y] at hx hy
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · by_contra! h
    nlinarith [Nat.mul_le_mul_left p (show 5 ≤ k by omega)]

private lemma represent {p : ℕ} [Fact p.Prime] (hp : p%24 = 11) :
    ∃ a b : ℕ, p = 8*a^2 + 3*b^2 := by
  obtain ⟨x,y,k,hk,hk',he⟩ := small hp
  have ht : x^2 % 3 = 0 ∧ x%3 = 0 ∨ x^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega) with hh|hh|hh <;> rw [hh] <;> decide
  have h2 : x^2 % 2 = x%2 := by
    rw [Nat.pow_mod]
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with hh|hh <;> rw [hh]
  have hrep : ∃ a b : ℕ, p = 2*a^2 + 3*b^2 := by
    interval_cases k
    · omega
    · have h : x = 2*(x/2) := by omega
      exact ⟨x/2,y,by nlinarith [congrArg (· ^ 2) h]⟩
    · have h : x = 3*(x/3) := by omega
      exact ⟨y,x/3,by nlinarith [congrArg (· ^ 2) h]⟩
    · omega
  obtain ⟨a,b,hab⟩ := hrep
  have ht8 : ∀ i j : Fin 8, (2*i.val^2 + 3*j.val^2)%8 = 3 → i.val%2 = 0 := by decide
  have hi : a%2 = 0 := by
    have hh := ht8 ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨b%8, Nat.mod_lt _ (by decide)⟩
    have h' : (2*a^2 + 3*b^2)%8 = 3 := by omega
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 3, Nat.pow_mod, Nat.pow_mod b] at h'
    have h'' : (2*(a%8)^2 + 3*(b%8)^2)%8 = 3 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 3]
      simpa only [Nat.mod_mod, Nat.mul_mod_mod] using h'
    have : a%8%2 = 0 := hh h''
    omega
  have h : a = 2*(a/2) := by omega
  exact ⟨a/2,b,by nlinarith [congrArg (· ^ 2) h]⟩

private lemma unique {p a b c d : ℕ} [Fact p.Prime] (hp : p%24 = 11)
    (h : p = 8*a^2+3*b^2) (h' : p = 8*c^2+3*d^2) :
    a = c ∧ b = d := by
  have hp0 : 0 < p := by omega
  have hcross (u v : ℕ) (hu : 8*u^2 ≤ p) (hv : 3*v^2 ≤ p) : 2*(u*v) < p := by
    by_contra! hle
    nlinarith only [Nat.mul_le_mul hu hv, Nat.mul_le_mul hle hle,
      show 0 < p^2 by positivity]
  have had := hcross a d (by omega) (by omega)
  have hcb := hcross c b (by omega) (by omega)
  have hz (u v : ℕ) (huv : p = 8*u^2+3*v^2) :
      8*(u : ZMod p)^2 + 3*(v : ZMod p)^2 = 0 := by
    have he := congrArg (Nat.cast : ℕ → ZMod p) huv
    rw [ZMod.natCast_self] at he
    push_cast at he
    exact he.symm
  have hn : (8 : ZMod p) ≠ 0 := by
    have he : ¬ p ∣ 8 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 8 p).mp he
  have hs : ((↑(a*d : ℕ)) : ZMod p)^2 = ((↑(c*b : ℕ)) : ZMod p)^2 := by
    apply mul_left_cancel₀ hn
    push_cast
    linear_combination (d : ZMod p)^2 * hz a b h - (b : ZMod p)^2 * hz c d h'
  have he : a*d = c*b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hu|hu
    · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hu
      exact hu
    · have hsum : ((↑(a*d+c*b : ℕ)) : ZMod p) = 0 := by
        rw [Nat.cast_add, hu, neg_add_cancel]
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hsum
      rcases Nat.eq_zero_or_pos (a*d+c*b) with h0|h0
      · omega
      · have := Nat.le_of_dvd h0 hd
        omega
  have hac : p*a^2 = p*c^2 := by
    nlinarith only [congrArg (· ^ 2) he, congrArg (· * c^2) h, congrArg (· * a^2) h']
  have hh := Nat.eq_of_mul_eq_mul_left hp0 hac
  constructor <;> nlinarith

end OMA.OddPrimeForm

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2_H1_R1.H1 := by
  intro p hp hr
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := OMA.OddPrimeForm.represent hr
  refine ⟨(a,b),h,?_⟩
  rintro ⟨c,d⟩ h'
  exact Prod.ext_iff.mpr (OMA.OddPrimeForm.unique hr h' h)
