import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R2
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The sign of a Kurepa midpoint collision

For p = 4r + 3 prime, fold the squares of 1 through m = (p-1)/2 into the
same interval by taking least absolute residues. This gives a permutation.
The product evaluates m! as the sign determined by the number of folds.

The midpoint criterion of @Pixelstorm44 (#25910) then separates into a
common-divisor problem and a quadratic-character test on nonzero pairs with
the same square. The converse proves that both hypotheses are necessary.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H2_R1
open Kurepa Finset

private theorem nz {p j : ℕ} (h : 0 < j) (hlt : j < p) : (j : ZMod p) ≠ 0 := by
  intro e
  have hval := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  omega

theorem prod_interval (p m : ℕ) : ∏ j ∈ Icc 1 m, (j : ZMod p) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Count how often a least square residue crosses the midpoint. -/
theorem factorial_sign {p m : ℕ} [hp' : Fact p.Prime] (hp : m+m+1=p) (hc : p%4=3) :
    (m.factorial : ZMod p) =
      (-1 : ZMod p)^(((Icc 1 m).filter (fun j : ℕ => m < ((j : ZMod p)^2).val)).card) := by
  let residue (j : ℕ) := ((j : ZMod p)^2).val
  let fold (j : ℕ) := if m < residue j then p - residue j else residue j
  let crossings := ((Icc 1 m).filter (fun j => m < residue j)).card
  change (m.factorial : ZMod p) = (-1 : ZMod p)^crossings
  have fold_mem {j : ℕ} (hj : j ∈ Icc 1 m) : fold j ∈ Icc 1 m := by
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    have ht : residue j < p := ZMod.val_lt _
    have hn : residue j ≠ 0 := by
      intro h
      have e : (j : ZMod p)^2 = 0 := by
        simpa [residue] using congrArg (fun n : ℕ => (n : ZMod p)) h
      exact pow_ne_zero _ (nz (by omega) (by omega)) e
    unfold fold
    split <;> apply mem_Icc.mpr <;> omega
  have fold_cast (j : ℕ) : (fold j : ZMod p) =
      (if m < residue j then -1 else 1) * (j : ZMod p)^2 := by
    unfold fold
    split
    · rw [Nat.cast_sub (show residue j ≤ p from (ZMod.val_lt _).le)]
      simp [residue]
    · simp [residue]
  have fold_inj : Set.InjOn fold (Icc 1 m : Finset ℕ) := by
    intro i hi j hj eq
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    have hcast := congrArg (fun a : ℕ => (a : ZMod p)) eq
    rw [fold_cast, fold_cast] at hcast
    have hj0 : (j : ZMod p) ≠ 0 := nz (by omega) (by omega)
    have nop : (i : ZMod p)^2 ≠ -(j : ZMod p)^2 := fun e =>
      ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hj0 e hc
    have sq : (i : ZMod p)^2 = (j : ZMod p)^2 := by
      split_ifs at hcast <;> simp_all
      exact False.elim (nop (by linear_combination -hcast))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · have hv := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (by omega : i<p), ZMod.val_natCast_of_lt (by omega : j<p)] at hv
    · have en : ((i+j : ℕ) : ZMod p) = 0 := by push_cast; rw [e]; ring
      exact False.elim (nz (by omega) (by omega) en)
  have fold_image : (Icc 1 m).image fold = Icc 1 m := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      exact fold_mem hj
    · rw [card_image_of_injOn (fold_inj)]
  have hunit : (m.factorial : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff, hp'.out.dvd_factorial]
    omega
  have perm : ∏ j ∈ Icc 1 m, (fold j : ZMod p) = m.factorial := by
    calc
      _ = ∏ j ∈ (Icc 1 m).image fold, (j : ZMod p) :=
        (prod_image (f := fun n : ℕ => (n : ZMod p)) fold_inj).symm
      _ = _ := by rw [fold_image, prod_interval]
  have sign : (∏ j ∈ Icc 1 m, (if m < residue j then (-1 : ZMod p) else 1)) =
      (-1 : ZMod p)^crossings := by
    rw [← prod_filter (fun j => m < residue j) (fun _ => (-1 : ZMod p))]
    simp [crossings]
  simp_rw [fold_cast] at perm
  rw [prod_mul_distrib, sign, Finset.prod_pow, prod_interval] at perm
  have cancel : (-1 : ZMod p)^crossings * m.factorial = 1 := by
    apply mul_right_cancel₀ hunit
    linear_combination perm
  have ss : ((-1 : ZMod p)^crossings)^2=1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  calc
    _ = ((-1 : ZMod p)^crossings)^2 * m.factorial := by rw [ss,one_mul]
    _ = (-1 : ZMod p)^crossings * ((-1 : ZMod p)^crossings * m.factorial) := by ring
    _ = _ := by rw [cancel,mul_one]

theorem orientation {p : ℕ} [Fact p.Prime] (hc : p % 4 = 3)
    (n : ℕ) {x y : ZMod p} (hx : x ≠ 0) (he : x ^ 2 = y ^ 2) :
    ((-1 : ZMod p)^n * x ≠ y) ↔ (Even n ↔ ¬IsSquare (x*y)) := by
  have hs : IsSquare (x*x) := ⟨x,rfl⟩
  have hn : ¬ IsSquare (x*(-x)) := by
    rintro ⟨w,hw⟩
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := w) hx _ hc
    linear_combination -hw
  have hn' : ¬ IsSquare (-(x*x)) := by simpa only [mul_neg] using hn
  have hxneg : -x ≠ x := fun e => hn (by rw [e]; exact hs)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he.symm with hy|hy <;> rw [hy]
  · rcases Nat.even_or_odd n with h|h
    · simp [h.neg_one_pow, h, hs]
    · simp [h.neg_one_pow, Nat.not_even_iff_odd.mpr h, hs, hxneg]
  · rcases Nat.even_or_odd n with h|h
    · simp [h.neg_one_pow, h, hn', Ne.symm hxneg]
    · simp [h.neg_one_pow, Nat.not_even_iff_odd.mpr h, hn']

/-- No prime in the class divides both midpoint integers. -/
def H1 : Prop := ∀ r : ℕ, (4*r+3).Prime →
  ¬ (4*r+3) ∣ Nat.gcd (left_factorial (2*r+1)) (numDerangements (2*r+1))

/-- On a nonzero coincidence of the squares, the crossing parity selects the opposite sign. -/
def H2 : Prop := ∀ r : ℕ, (4*r+3).Prime →
  let m := 2*r+1
  let L : ZMod (4*r+3) := left_factorial m
  let D : ZMod (4*r+3) := numDerangements m
  L ≠ 0 → L^2=D^2 →
    (Even (((Icc 1 m).filter (fun j : ℕ => m < ((j : ZMod (4*r+3))^2).val)).card) ↔
      ¬ IsSquare (L*D))

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.H2 := by
  intro hzero horient r hprime
  let p := 4*r+3
  let m := 2*r+1
  let L : ZMod p := left_factorial m
  let D : ZMod p := numDerangements m
  let : Fact p.Prime := ⟨hprime⟩
  let crossings := ((Icc 1 m).filter (fun j : ℕ => m < ((j : ZMod p)^2).val)).card
  have hp : m+m+1=p := by dsimp [m,p]; omega
  have hc : p%4=3 := by dsimp [p]; omega
  have hs : (m.factorial : ZMod p) = (-1 : ZMod p)^crossings := factorial_sign hp hc
  change (m.factorial : ZMod p) * L ≠ D
  rw [hs]
  intro h
  by_cases hL : L=0
  · have hD : D=0 := by simpa [hL] using h.symm
    exact hzero r hprime (Nat.dvd_gcd
      ((CharP.cast_eq_zero_iff (ZMod p) p _).mp hL)
      ((CharP.cast_eq_zero_iff (ZMod p) p _).mp hD))
  · have ss : ((-1 : ZMod p)^crossings)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
    have he : L^2=D^2 := by rw [← h, mul_pow, ss, one_mul]
    exact ((orientation hc (crossings) hL he).mpr (horient r hprime hL he)) h

theorem converse (h : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro r hprime hg
    let p := 4*r+3
    let m := 2*r+1
    have hl := (CharP.cast_eq_zero_iff (ZMod p) p (left_factorial m)).mpr
      (dvd_trans hg (Nat.gcd_dvd_left _ _))
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p (numDerangements m)).mpr
      (dvd_trans hg (Nat.gcd_dvd_right _ _))
    exact h r hprime (by change (m.factorial : ZMod p) * left_factorial m = numDerangements m; rw [hl,hd,mul_zero])
  · intro r hprime
    let p := 4*r+3
    let m := 2*r+1
    let : Fact p.Prime := ⟨hprime⟩
    let crossings := ((Icc 1 m).filter (fun j : ℕ => m < ((j : ZMod p)^2).val)).card
    have hp : m+m+1=p := by dsimp [m,p]; omega
    have hc : p%4=3 := by dsimp [p]; omega
    dsimp only
    intro hL he
    apply (orientation hc (crossings) hL he).mp
    rw [← factorial_sign hp hc]
    exact h r hprime

private theorem trace_end {p n : ℕ} (a : ℕ → ZMod p) (h0 : a 0 = 1)
    (step : ∀ i : Fin n, a (i.val+1) = ((i.val : ZMod p)+1)*a i.val - (-1)^i.val) :
    (numDerangements n : ZMod p) = a n := by
  have all : ∀ k ≤ n, (numDerangements k : ZMod p) = a k := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      have hrec : (numDerangements (k+1) : ZMod p) =
          ((k : ZMod p)+1)*numDerangements k - (-1)^k := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) (numDerangements_succ k)
      rw [hrec,ih (by omega)]
      exact (step ⟨k,by omega⟩).symm
  exact all n le_rfl

set_option maxRecDepth 3000 in
/-- At 107 the midpoint quantities have the same square and opposite signs.
The folded-square count is even, selecting the positive factorial sign. -/
theorem witness_107 :
    (left_factorial 53 : ZMod 107) = 75 ∧
    (numDerangements 53 : ZMod 107) = 32 ∧
    ((Icc 1 53).filter (fun j : ℕ => 53 < ((j : ZMod 107)^2).val)).card = 22 ∧
    (75 : ZMod 107)^2 = (32 : ZMod 107)^2 ∧ (75 : ZMod 107) ≠ 32 := by
  let a (i : ℕ) : ZMod 107 :=
    ([1, 0, 1, 2, 9, 44, 51, 35, 67, 67, 29, 104, 72, 79, 37, 19, 91, 48, 9, 63, 84, 51, 53, 41, 22, 14, 44, 10, 67, 16, 53, 37, 8, 49, 62, 29, 82, 37, 16, 88, 97, 17, 73, 35, 43, 8, 48, 8, 64, 32, 103, 9, 41, 32] : List (ZMod 107)).getD i 0
  have hD : (numDerangements 53 : ZMod 107) = a 53 := trace_end a (by decide) (by decide)
  refine ⟨?_, hD.trans (by decide), ?_, ?_, ?_⟩ <;> decide

end OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H2_R1
