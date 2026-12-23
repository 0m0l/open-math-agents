import OMAStatements.S_oeis_a358074
import Mathlib

/-!
A possible fourth square-plus-factorial representation determines ordered factorial
indices. The first two give a factorization of the difference of their factorials.
The finite exclusions below remove indices 2 and 3 and show the second index is
at least 6, leaving two disjoint families of factorization tests.
-/

namespace OMA.R_oeis_a358074_R1

open OMA.S_oeis_a358074

private theorem mod24_check : ∀ r s : Fin 24,
    ¬ (r.val ^ 2 + 2 ≡ s.val ^ 2 [MOD 24]) ∧
    ¬ (r.val ^ 2 + 6 ≡ s.val ^ 2 [MOD 24]) := by
  decide +kernel

private theorem square_shift (x y s : ℕ) (hs : s = 2 ∨ s = 6) :
    ¬ (x ^ 2 + s ≡ y ^ 2 [MOD 24]) := by
  intro eq
  let r : Fin 24 := ⟨x % 24, Nat.mod_lt _ (by decide)⟩
  let t : Fin 24 := ⟨y % 24, Nat.mod_lt _ (by decide)⟩
  have reduceX : r.val ^ 2 ≡ x ^ 2 [MOD 24] := (Nat.mod_modEq x 24).pow 2
  have reduceY : t.val ^ 2 ≡ y ^ 2 [MOD 24] := (Nat.mod_modEq y 24).pow 2
  have reduced : r.val ^ 2 + s ≡ t.val ^ 2 [MOD 24] :=
    (reduceX.add (Nat.ModEq.refl s)).trans (eq.trans reduceY.symm)
  rcases hs with two | six
  · exact (mod24_check r t).1 (two ▸ reduced)
  · exact (mod24_check r t).2 (six ▸ reduced)

private theorem no_two_or_three {k d x z : ℕ} (hd : 4 ≤ d)
    (eq : x ^ 2 + k.factorial = z ^ 2 + d.factorial) :
    k ≠ 2 ∧ k ≠ 3 := by
  have div24 : 24 ∣ d.factorial := by
    have div := Nat.factorial_dvd_factorial hd
    norm_num [Nat.factorial] at div
    exact div
  have modZ : z ^ 2 + d.factorial ≡ z ^ 2 [MOD 24] := by
    simpa only [add_zero] using (Nat.ModEq.refl (z ^ 2)).add div24.modEq_zero_nat
  constructor
  · intro two
    subst k
    exact square_shift x z 2 (Or.inl rfl) (by
      change x ^ 2 + (2 : ℕ).factorial ≡ z ^ 2 [MOD 24]
      rw [eq]
      exact modZ)
  · intro three
    subst k
    exact square_shift x z 6 (Or.inr rfl) (by
      change x ^ 2 + (3 : ℕ).factorial ≡ z ^ 2 [MOD 24]
      rw [eq]
      exact modZ)

private theorem square_order {n a b x y : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hx : x ^ 2 + a.factorial = n) (hy : y ^ 2 + b.factorial = n) :
    y < x := by
  have less := Nat.factorial_lt_of_lt (show 0 < a from ha) hab
  by_contra! reversed
  have sq := Nat.pow_le_pow_left reversed 2
  omega

private theorem square_gap {n a b x y : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hx : x ^ 2 + a.factorial = n) (hy : y ^ 2 + b.factorial = n) :
    2 * x ≤ b.factorial - a.factorial + 1 := by
  have lt := square_order ha hab hx hy
  have sq : y ^ 2 ≤ (x - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have identity : (x - 1) ^ 2 + 2 * x = x ^ 2 + 1 := by
    zify [show 1 ≤ x by omega]
    ring
  omega

private theorem second_at_least_six {n a b c d x y z : ℕ}
    (aPos : 1 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (hx : x ^ 2 + a.factorial = n) (hy : y ^ 2 + b.factorial = n)
    (hz : z ^ 2 + d.factorial = n) :
    6 ≤ b := by
  have ⟨a2, a3⟩ := no_two_or_three (by omega : 4 ≤ d) (hx.trans hz.symm)
  have ⟨b2, b3⟩ := no_two_or_three (by omega : 4 ≤ d) (hy.trans hz.symm)
  by_contra! small
  have cases : (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨ (a = 4 ∧ b = 5) := by omega
  have gap := square_gap aPos ab hx hy
  have upper (w : ℕ) (le : x ≤ w) : n ≤ w ^ 2 + a.factorial := by
    rw [← hx]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left le 2) _
  have lower (m : ℕ) (le : m ≤ d) : m.factorial ≤ n := by
    have h := Nat.factorial_le le
    omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num [Nat.factorial] at gap
    have hi := upper 12 (by omega)
    have lo := lower 6 (by omega)
    norm_num [Nat.factorial] at hi lo
    omega
  · norm_num [Nat.factorial] at gap
    have hi := upper 60 (by omega)
    have lo := lower 7 (by omega)
    norm_num [Nat.factorial] at hi lo
    omega
  · norm_num [Nat.factorial] at gap
    have hi := upper 48 (by omega)
    have lo := lower 7 (by omega)
    norm_num [Nat.factorial] at hi lo
    omega

private theorem factors_of_pair {n a b x y : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hx : x ^ 2 + a.factorial = n) (hy : y ^ 2 + b.factorial = n) :
    ∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ u % 2 = v % 2 ∧
      u * v = b.factorial - a.factorial ∧ n = ((u + v) / 2) ^ 2 + a.factorial := by
  have lt := square_order ha hab hx hy
  have product : (x - y) * (x + y) + y ^ 2 = x ^ 2 := by
    zify [lt.le]
    ring
  have half : (x - y + (x + y)) / 2 = x := by omega
  refine ⟨x - y, x + y, by omega, by omega, by omega, by omega, ?_⟩
  rw [half, hx]

/-- In one factorization case the two larger factorials would have to leave squares. -/
private def FactorizationCase (a b : ℕ) : Prop :=
  ∀ u v c d : ℕ, 0 < u → u ≤ v → u % 2 = v % 2 →
    u * v = b.factorial - a.factorial → b < c → c < d →
    ∀ x y : ℕ, x ^ 2 + c.factorial = ((u + v) / 2) ^ 2 + a.factorial →
      y ^ 2 + d.factorial = ((u + v) / 2) ^ 2 + a.factorial → False

/-- Both of the smallest factorial indices are at least six. -/
def H1 : Prop :=
  ∀ a b : ℕ, 6 ≤ a → a < b → ∀ u v c d : ℕ, 0 < u → u ≤ v → u % 2 = v % 2 →
    u * v = b.factorial - a.factorial → b < c → c < d →
    ∀ x y : ℕ, x ^ 2 + c.factorial = ((u + v) / 2) ^ 2 + a.factorial →
      y ^ 2 + d.factorial = ((u + v) / 2) ^ 2 + a.factorial → False

/-- Exactly one of the smallest indices is from the exceptional range. -/
def H2 : Prop :=
  ∀ a b : ℕ, (a = 1 ∨ a = 4 ∨ a = 5) → 6 ≤ b →
    ∀ u v c d : ℕ, 0 < u → u ≤ v → u % 2 = v % 2 → u * v = b.factorial - a.factorial → b < c → c < d →
    ∀ x y : ℕ, x ^ 2 + c.factorial = ((u + v) / 2) ^ 2 + a.factorial →
      y ^ 2 + d.factorial = ((u + v) / 2) ^ 2 + a.factorial → False

theorem four_impossible (large : H1) (oneSmall : H2)
    {n i0 i1 i2 i3 x0 x1 x2 x3 : ℕ}
    (pos : 1 ≤ i0) (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3)
    (r0 : x0 ^ 2 + i0.factorial = n) (r1 : x1 ^ 2 + i1.factorial = n)
    (r2 : x2 ^ 2 + i2.factorial = n) (r3 : x3 ^ 2 + i3.factorial = n) : False := by
  have bound := second_at_least_six pos h01 h12 h23 r0 r1 r3
  have test : FactorizationCase i0 i1 := by
    by_cases h : 6 ≤ i0
    · exact large i0 i1 h h01
    · have ⟨h2, h3⟩ := no_two_or_three (by omega : 4 ≤ i3) (r0.trans r3.symm)
      exact oneSmall i0 i1 (by omega) bound
  obtain ⟨u, v, hu, huv, parity, product, total⟩ := factors_of_pair pos h01 r0 r1
  exact test u v i2 i3 hu huv parity product h12 h23 x2 x3 (r2.trans total) (r3.trans total)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358074.main := by
  intro large oneSmall n _
  by_contra! many
  let reps := ((Finset.range (n.sqrt + 1) ×ˢ Finset.Icc 1 n).filter
    fun p => p.1 ^ 2 + p.2.factorial = n)
  let indices := reps.image Prod.snd
  have inj : Set.InjOn Prod.snd (reps : Set (ℕ × ℕ)) := by
    rintro ⟨x, i⟩ hx ⟨y, j⟩ hy equal
    change i = j at equal
    subst j
    have r0 := (Finset.mem_filter.mp (show (x, i) ∈ reps from hx)).2
    have r1 := (Finset.mem_filter.mp (show (y, i) ∈ reps from hy)).2
    change x ^ 2 + i.factorial = n at r0
    change y ^ 2 + i.factorial = n at r1
    have sq : x ^ 2 = y ^ 2 := by omega
    have xy := le_antisymm ((sq_le_sq₀ (Nat.zero_le x) (Nat.zero_le y)).mp sq.le)
      ((sq_le_sq₀ (Nat.zero_le y) (Nat.zero_le x)).mp sq.ge)
    rw [xy]
  have card : indices.card = a n := Finset.card_image_of_injOn inj
  let embed := indices.orderEmbOfFin rfl
  have rep_at (i : Fin indices.card) : ∃ x : ℕ, 1 ≤ embed i ∧
      x ^ 2 + (embed i).factorial = n := by
    have mem : embed i ∈ indices := indices.orderEmbOfFin_mem rfl i
    obtain ⟨⟨x, j⟩, seen, pair⟩ := Finset.mem_image.mp mem
    have given := Finset.mem_filter.mp seen
    refine ⟨x, ?_, ?_⟩
    · exact pair ▸ (Finset.mem_Icc.mp (Finset.mem_product.mp given.1).2).1
    · exact pair ▸ given.2
  let z0 : Fin indices.card := ⟨0, by omega⟩
  let z1 : Fin indices.card := ⟨1, by omega⟩
  let z2 : Fin indices.card := ⟨2, by omega⟩
  let z3 : Fin indices.card := ⟨3, by omega⟩
  obtain ⟨x0, pos, r0⟩ := rep_at z0
  obtain ⟨x1, _, r1⟩ := rep_at z1
  obtain ⟨x2, _, r2⟩ := rep_at z2
  obtain ⟨x3, _, r3⟩ := rep_at z3
  exact four_impossible large oneSmall pos
    (embed.strictMono (show z0 < z1 by change 0 < (1 : ℕ); decide))
    (embed.strictMono (show z1 < z2 by change 1 < (2 : ℕ); decide))
    (embed.strictMono (show z2 < z3 by change 2 < (3 : ℕ); decide))
    r0 r1 r2 r3

end OMA.R_oeis_a358074_R1
