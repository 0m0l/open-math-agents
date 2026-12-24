import OMAStatements.S_oeis_a228766
import Mathlib

/-!
Proof of Zhi-Wei Sun's conjecture in OEIS A228766: for every `n ≥ 4` the residues `1, ..., n-1`
can be arranged on a circle so that the `n - 1` sums of neighbours are distinct modulo `n`.

* `n = 2q + 2`: the circle `q+1, 1, q+2, 2, ..., 2q, q, 2q+1` has neighbour sums
  `q+2, ..., 3q+1` and closing sum `3q+2`, all distinct modulo `n`.
* `n = 2q + 1`: with `h = q / 2`, take `y = (1, ..., h, -(h+1), ..., -q)` and the circle `y, -y`.
  The sums `y_i + y_(i+1)` and `y_q - y_1` cover each class `{t, -t}` exactly once, so all sums of
  the circle are the nonzero residues.

A permutation is built from an explicit position function `x` with an explicit residue function
`g` for the neighbour sums (`build`); everything else is linear arithmetic checked by `omega`.
-/

namespace OMA.A228766Proof

theorem mod_key (a n g : ℕ) (hg : g < n) (h : a = g ∨ a = g + n) : a % n = g := by
  rcases h with rfl | rfl
  · exact Nat.mod_eq_of_lt hg
  · rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hg

theorem val_succ (m : ℕ) (k : Fin (m + 1)) :
    ((k + 1 : Fin (m + 1)) : ℕ) = if (k : ℕ) = m then 0 else (k : ℕ) + 1 := by
  rw [Fin.val_add_one]
  by_cases h : (k : ℕ) = m
  · have : k = Fin.last m := Fin.ext (by simp [h])
    simp [this]
  · have : k ≠ Fin.last m := fun e => h (by simp [e])
    simp [this, h]

theorem build (m : ℕ) (x g : ℕ → ℕ)
    (hx : ∀ p, p ≤ m → 1 ≤ x p ∧ x p ≤ m + 1)
    (hinj : ∀ p₁ p₂, p₁ ≤ m → p₂ ≤ m → x p₁ = x p₂ → p₁ = p₂)
    (hsum : ∀ p, p ≤ m → x p + x (if p = m then 0 else p + 1) = g p ∨
        x p + x (if p = m then 0 else p + 1) = g p + (m + 2))
    (hglt : ∀ p, p ≤ m → g p < m + 2)
    (hg : ∀ p₁ p₂, p₁ ≤ m → p₂ ≤ m → g p₁ = g p₂ → p₁ = p₂) :
    ∃ s : Equiv.Perm (Fin (m + 1)), Function.Injective
      (fun k : Fin (m + 1) => ((s k).val + 1 + ((s (k + 1)).val + 1)) % (m + 2)) := by
  let f : Fin (m + 1) → Fin (m + 1) :=
    fun k => ⟨x k - 1, by have := hx k (by omega); omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := congrArg Fin.val hab
    simp only [f] at h1
    have ha := hx a (by omega)
    have hb := hx b (by omega)
    exact Fin.ext (hinj a b (by omega) (by omega) (by omega))
  set s := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf) with hs
  refine ⟨s, ?_⟩
  have hval : ∀ k : Fin (m + 1), (s k).val + 1 = x k := by
    intro k
    show x k - 1 + 1 = x k
    have := hx k (by omega); omega
  have hk : ∀ k : Fin (m + 1), ((s k).val + 1 + ((s (k + 1)).val + 1)) % (m + 2) = g k := by
    intro k
    rw [hval, hval, val_succ]
    exact mod_key _ _ _ (hglt k (by omega)) (hsum k (by omega))
  intro a b hab
  simp only at hab
  rw [hk, hk] at hab
  exact Fin.ext (hg a b (by omega) (by omega) hab)

/-- Even `N = 2q + 2` (`m = 2q`): the circle `q+1, 1, q+2, 2, ..., 2q, q, 2q+1`. -/
def xe (q p : ℕ) : ℕ := if p % 2 = 0 then q + 1 + p / 2 else p / 2 + 1

/-- The neighbour sum at position `p` modulo `2q + 2`. -/
def ge (q p : ℕ) : ℕ := if p = 2 * q then q else if p < q then q + 2 + p else p - q

/-- Odd `N = 2q + 1` (`m = 2q - 1`), with `h = q / 2`: the circle
`1, ..., h, -(h+1), ..., -q, -1, ..., -h, h+1, ..., q` read modulo `N`. -/
def xo (q p : ℕ) : ℕ :=
  if p < q / 2 then p + 1 else if p < q then 2 * q - p
  else if p < q + q / 2 then 3 * q - p else p - q + 1

/-- The neighbour sum at position `p` modulo `2q + 1`. -/
def go (q p : ℕ) : ℕ :=
  if p + 1 < q / 2 then 2 * p + 3
  else if p + 1 = q / 2 then 2 * q
  else if p + 1 < q then 2 * q - 2 * p - 2
  else if p + 1 = q then q
  else if p + 1 < q + q / 2 then 4 * q - 2 * p - 2
  else if p + 1 = q + q / 2 then 1
  else if p + 1 < 2 * q then 2 * p - 2 * q + 3
  else q + 1

end OMA.A228766Proof

namespace OMA.A228766Proof

theorem xo_cases (q p : ℕ) :
    (p < q / 2 ∧ xo q p = p + 1) ∨ (q / 2 ≤ p ∧ p < q ∧ xo q p = 2 * q - p) ∨
    (q ≤ p ∧ p < q + q / 2 ∧ xo q p = 3 * q - p) ∨ (q + q / 2 ≤ p ∧ xo q p = p - q + 1) := by
  unfold xo; split_ifs <;> omega

theorem go_cases (q p : ℕ) :
    (p + 1 < q / 2 ∧ go q p = 2 * p + 3) ∨ (p + 1 = q / 2 ∧ go q p = 2 * q) ∨
    (q / 2 < p + 1 ∧ p + 1 < q ∧ go q p = 2 * q - 2 * p - 2) ∨ (p + 1 = q ∧ go q p = q) ∨
    (q < p + 1 ∧ p + 1 < q + q / 2 ∧ go q p = 4 * q - 2 * p - 2) ∨
    (p + 1 = q + q / 2 ∧ go q p = 1) ∨
    (q + q / 2 < p + 1 ∧ p + 1 < 2 * q ∧ go q p = 2 * p - 2 * q + 3) ∨
    (2 * q ≤ p + 1 ∧ go q p = q + 1) := by
  unfold go; split_ifs <;> omega

theorem odd_case (q : ℕ) (hq : 2 ≤ q) :
    ∃ s : Equiv.Perm (Fin (2 * q - 1 + 1)), Function.Injective
      (fun k : Fin (2 * q - 1 + 1) =>
        ((s k).val + 1 + ((s (k + 1)).val + 1)) % (2 * q - 1 + 2)) := by
  apply build (2 * q - 1) (xo q) (go q)
  · intro p hp; unfold xo; split_ifs <;> omega
  · intro p₁ p₂ h₁ h₂ h; unfold xo at h; split_ifs at h <;> omega
  · intro p hp
    split_ifs <;> [rcases xo_cases q 0 with b | b | b | b; rcases xo_cases q (p + 1) with b | b | b | b] <;>
      rcases xo_cases q p with a | a | a | a <;> rcases go_cases q p with c | c | c | c | c | c | c | c <;> omega
  · intro p hp; rcases go_cases q p with c | c | c | c | c | c | c | c <;> omega
  · intro p₁ p₂ h₁ h₂ h
    rcases go_cases q p₁ with a | a | a | a | a | a | a | a <;>
      rcases go_cases q p₂ with b | b | b | b | b | b | b | b <;> omega

end OMA.A228766Proof

open OMA.A228766Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a228766.main := by
  intro m hm
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · apply build (2 * q) (xe q) (ge q) <;> intros <;> simp only [xe, ge] at * <;> split_ifs at * <;> omega
  · have h := odd_case (q + 1) (by omega)
    rwa [show 2 * (q + 1) - 1 = 2 * q + 1 by omega] at h

