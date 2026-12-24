import OMAReductions.R_OeisA71524_conjecture1_R2_H1_R1

-- Reduction OeisA71524.conjecture1.R2.H1.R1.H2.R1 of step OeisA71524.conjecture1.R2.H1.R1.H2
-- Credit: @Schnuffel356

namespace OMA.R_OeisA71524_conjecture1_R2_H1_R1_H2_R1

/-! Split the rows into two blocks. Binary independence lifts through
all powers of two. A small intersection of the lifted spans then
bounds the index of the full row image. -/
open Matrix
open scoped Matrix

def H1 : Prop := ∀ n : ℕ, 15 ≤ n →
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  ∀ x : Fin n → ℤ,
    ((∀ i, i.val < n/2 → x i = 0) ∨ (∀ i, n/2 ≤ i.val → x i = 0)) →
    (∀ i, 2 ∣ (x ᵥ* A) i) → ∀ i, 2 ∣ x i

def H2 : Prop := ∀ n : ℕ, 15 ≤ n →
  let q := 2^(Nat.log 2 (n^2) + 1)
  let A : Matrix (Fin n) (Fin n) (ZMod q) := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  Nat.card {v : Fin n → ZMod q //
    (∃ x : Fin n → ZMod q, (∀ i, n/2 ≤ i.val → x i = 0) ∧ x ᵥ* A = v) ∧
    (∃ y : Fin n → ZMod q, (∀ i, i.val < n/2 → y i = 0) ∧ y ᵥ* A = v)} < q

variable {n : ℕ}

theorem lift_block (A : Matrix (Fin n) (Fin n) ℤ)
    (test : ∀ x : Fin n → ℤ,
      ((∀ i, i.val < n/2 → x i = 0) ∨ (∀ i, n/2 ≤ i.val → x i = 0)) →
      (∀ i, 2 ∣ (x ᵥ* A) i) → ∀ i, 2 ∣ x i)
    (r : ℕ) (x : Fin n → ℤ)
    (supp : (∀ i, i.val < n/2 → x i = 0) ∨ (∀ i, n/2 ≤ i.val → x i = 0))
    (h : ∀ i, (2:ℤ)^r ∣ (x ᵥ* A) i) : ∀ i, (2:ℤ)^r ∣ x i := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have even := test x supp (fun i => dvd_trans
      (dvd_pow_self (2:ℤ) (Nat.succ_ne_zero r)) (h i))
    choose y hy using even
    have eq : x = (2:ℤ) • y := funext hy
    have sy : (∀ i, i.val < n/2 → y i = 0) ∨ (∀ i, n/2 ≤ i.val → y i = 0) := by
      rcases supp with s | s
      · left; intro i hi; have := s i hi; have := hy i; omega
      · right; intro i hi; have := s i hi; have := hy i; omega
    have dy : ∀ i, (2:ℤ)^r ∣ (y ᵥ* A) i := by
      intro i
      have u := h i
      rw [eq, smul_vecMul, Pi.smul_apply, smul_eq_mul, pow_succ'] at u
      exact (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp u
    intro i
    rw [hy i, pow_succ']
    exact mul_dvd_mul_left _ (ih y sy dy i)

theorem reduce_row {q : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    ((x ᵥ* A) i : ZMod q) =
      ((fun j => (x j : ZMod q)) ᵥ* A.map (Int.cast : ℤ → ZMod q)) i := by
  simp [vecMul, dotProduct, Matrix.map_apply]

theorem blocks_injective (A : Matrix (Fin n) (Fin n) ℤ)
    (test : ∀ x : Fin n → ℤ,
      ((∀ i, i.val < n/2 → x i = 0) ∨ (∀ i, n/2 ≤ i.val → x i = 0)) →
      (∀ i, 2 ∣ (x ᵥ* A) i) → ∀ i, 2 ∣ x i)
    (r : ℕ) (x : Fin n → ZMod (2^r))
    (supp : (∀ i, i.val < n/2 → x i = 0) ∨ (∀ i, n/2 ≤ i.val → x i = 0))
    (h : x ᵥ* A.map (Int.cast : ℤ → ZMod (2^r)) = 0) : x = 0 := by
  let y : Fin n → ℤ := fun i => (x i).val
  have cy : (fun i => (y i : ZMod (2^r))) = x := by ext i; simp [y]
  have sy : (∀ i, i.val < n/2 → y i = 0) ∨ (∀ i, n/2 ≤ i.val → y i = 0) := by
    rcases supp with s | s
    · left; intro i hi; simp [y, s i hi]
    · right; intro i hi; simp [y, s i hi]
  have dy : ∀ i, (2:ℤ)^r ∣ (y ᵥ* A) i := by
    intro i
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y ᵥ* A) i) (2^r)).mp (by
      rw [reduce_row, cy, h]; rfl)
    simpa using d
  rw [← cy]
  funext i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by
    simpa using lift_block A test r y sy dy i)

theorem small_kernel {q : ℕ} [NeZero q] (B : Matrix (Fin n) (Fin n) (ZMod q))
    (inj : ∀ x : Fin n → ZMod q,
      ((∀ i, i.val < n/2 → x i = 0) ∨ (∀ i, n/2 ≤ i.val → x i = 0)) →
      x ᵥ* B = 0 → x = 0)
    (bound : Nat.card {v : Fin n → ZMod q //
      (∃ x : Fin n → ZMod q, (∀ i, n/2 ≤ i.val → x i = 0) ∧ x ᵥ* B = v) ∧
      (∃ y : Fin n → ZMod q, (∀ i, i.val < n/2 → y i = 0) ∧ y ᵥ* B = v)} < q)
    (f : (Fin n → ZMod q) →+ (Fin n → ZMod q))
    (hf : ∀ x, f x = x ᵥ* B) : f.range.index < q := by
  let L := fun x : Fin n → ZMod q => fun i : Fin n => if i.val < n/2 then x i else 0
  let T := {v : Fin n → ZMod q //
      (∃ x : Fin n → ZMod q, (∀ i, n/2 ≤ i.val → x i = 0) ∧ x ᵥ* B = v) ∧
      (∃ y : Fin n → ZMod q, (∀ i, i.val < n/2 → y i = 0) ∧ y ᵥ* B = v)}
  have ker (x : f.ker) : x.val ᵥ* B = 0 := (hf _).symm.trans x.property
  let g : f.ker → T := fun x => ⟨L x.val ᵥ* B,
    ⟨L x.val, fun i h => if_neg (not_lt.mpr h), rfl⟩,
    ⟨L x.val - x.val, fun i h => by simp [L, h], by rw [sub_vecMul, ker x, sub_zero]⟩⟩
  have gi : Function.Injective g := by
    intro x y he
    have eq : L x.val ᵥ* B = L y.val ᵥ* B := congrArg Subtype.val he
    have leq : L x.val - L y.val = 0 := by
      apply inj
      · right; intro i hi; simp [L, not_lt.mpr hi]
      · rw [sub_vecMul, eq, sub_self]
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply inj
    · left; intro i hi
      simpa [L, hi] using congrFun leq i
    · rw [sub_vecMul, ker x, ker y, sub_self]
  rw [AddSubgroup.index_range]
  exact lt_of_le_of_lt (Nat.card_le_card_of_injective g gi) bound

theorem reach (k : ℕ)
    (f : (Fin n → ZMod (2^(k+1))) →+ (Fin n → ZMod (2^(k+1))))
    (small : f.range.index < 2^(k+1)) (v : Fin n → ZMod (2^(k+1))) :
    (2^k : ℕ) • v ∈ f.range := by
  have d : f.range.index ∣ 2^((k+1)*n) := by
    rw [pow_mul]
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] using f.range.index_dvd_card
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  rw [he] at small
  have ek : e ≤ k := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h)) small
  have m := f.range.nsmul_index_mem v
  rw [he] at m
  have a := f.range.nsmul_mem m (2^(k-e))
  rwa [← mul_nsmul, ← pow_add, Nat.add_sub_of_le ek] at a

theorem witnesses (k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ)
    (h : ∃ w : Fin n → ZMod (2^(k+1)),
      w ᵥ* A.map (Int.cast : ℤ → ZMod (2^(k+1))) =
        (2^k : ℕ) • (fun i => (v i : ZMod (2^(k+1))))) :
    ∃ y z : Fin n → ℤ, y ᵥ* A = (2:ℤ)^k • (v + (2:ℤ) • z) := by
  obtain ⟨w, hw⟩ := h
  let y : Fin n → ℤ := fun i => (w i).val
  have cy : (fun i => (y i : ZMod (2^(k+1)))) = w := by funext i; simp [y]
  have div (i) : (2:ℤ)^(k+1) ∣ (y ᵥ* A) i - 2^k * v i := by
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y ᵥ* A) i - 2^k * v i) (2^(k+1))).mp (by
      rw [Int.cast_sub, reduce_row, cy, hw]
      simp [nsmul_eq_mul])
    simpa using d
  choose z hz using div
  refine ⟨y, z, ?_⟩
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have e := hz i
  rw [pow_succ] at e
  linear_combination e

theorem main : H1 → H2 → OMA.R_OeisA71524_conjecture1_R2_H1_R1.H2 := by
  intro test bound n hn A k
  let q := 2^(k+1)
  have : NeZero q := ⟨by unfold q; positivity⟩
  let B := A.map (Int.cast : ℤ → ZMod q)
  let f : (Fin n → ZMod q) →+ (Fin n → ZMod q) :=
    { toFun := fun x => x ᵥ* B
      map_zero' := zero_vecMul B
      map_add' := fun x y => add_vecMul B x y }
  have hb : B = (fun i j : Fin n =>
      if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1:ZMod q) else 0) := by
    ext i j
    change (↑(A i j) : ZMod q) = _
    dsimp only [A]
    split <;> simp
  have small : f.range.index < q := by
    apply small_kernel B (blocks_injective A (test n hn) (k+1)) _ f (fun _ => rfl)
    rw [hb]
    exact bound n hn
  let a : Fin n := ⟨0, by omega⟩
  refine ⟨a, ∅, by simp; omega, ?_⟩
  intro j _
  apply witnesses k A (Pi.single j 1 - Pi.single a 1)
  exact reach k f small _

end OMA.R_OeisA71524_conjecture1_R2_H1_R1_H2_R1
