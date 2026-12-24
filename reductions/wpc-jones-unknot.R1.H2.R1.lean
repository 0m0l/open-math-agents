import OMAReductions.R_wpc_jones_unknot_R1

/-!
# Reduction of `wpc-jones-unknot.R1.H2`

Proves unconditionally via the sign homomorphism on `Equiv.Perm (Fin (n + 1))` that any closed
braid word `w : Word n` (`n ≥ 1`) with `closesToKnot w` induces a transitive `(n + 1)`-cycle of
sign `(-1)^n`, forcing exact length and writhe parity `w.length % 2 = n % 2` and
`writhe(w) % 2 = (n : ℤ) % 2`. Together with `n + 1 ≤ w.length`, this discharges `w.length = n + 1`
and upgrades the lower bound to `n + 2 ≤ w.length` with `Even (w.length - n)`.
Splits `3 ≤ n` into:
- `H1`: 4-strand closed knot braids (`n = 3`, `5 ≤ w.length`, `Odd w.length`), and
- `H2`: 5-or-more-strand closed knot braids (`4 ≤ n`, `n + 2 ≤ w.length`, `Even (w.length - n)`).
-/

namespace OMA.R_wpc_jones_unknot_R1_H2_R1

open OMA.S_wpc_jones_unknot
open scoped BigOperators

private lemma sign_word_perm {n : ℕ} :
    ∀ w : Word n,
      Equiv.Perm.sign (w.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod =
        (-1 : ℤˣ) ^ w.length
  | [] => by simp
  | c :: rest => by
      simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons, sign_word_perm rest]
      rw [Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := c.1)).ne, pow_succ']

private lemma zpow_fixed {α : Type*} {σ : Equiv.Perm α} {x : α} (hx : σ x = x) :
    ∀ k : ℤ, (σ ^ k) x = x := by
  have hinv : σ⁻¹ x = x := by
    calc
      σ⁻¹ x = σ⁻¹ (σ x) := by rw [hx]
      _ = x := σ.symm_apply_apply x
  intro k
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, hx, ih]
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]

private lemma length_mod_two_of_closesToKnot {n : ℕ} (hn : 1 ≤ n) {w : Word n}
    (hknot : closesToKnot w) : w.length % 2 = n % 2 := by
  let σ : Equiv.Perm (Fin (n + 1)) :=
    (w.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod
  have hmove : ∀ i : Fin (n + 1), σ i ≠ i := by
    intro i hi
    have hother : ∃ j : Fin (n + 1), j ≠ i := by
      by_cases hi0 : i = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [hi0]
        intro heq
        have := congrArg Fin.val heq
        simp at this
      · exact ⟨0, Ne.symm hi0⟩
    rcases hother with ⟨j, hji⟩
    rcases hknot i j with ⟨k, hk⟩
    have hfix : (σ ^ k) i = i := zpow_fixed hi k
    exact hji (hk.symm.trans hfix)
  have hcyc : σ.IsCycle :=
    ⟨0, hmove 0, fun y _ => hknot 0 y⟩
  have hsupp : σ.support = Finset.univ := by
    ext i
    simp [Equiv.Perm.mem_support, hmove i]
  have hcard : σ.support.card = n + 1 := by
    rw [hsupp, Finset.card_univ, Fintype.card_fin]
  have hsign1 : Equiv.Perm.sign σ = -((-1 : ℤˣ) ^ (n + 1)) := by
    rw [hcyc.sign, hcard]
  have hsign2 : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ w.length := sign_word_perm w
  have hEq : ((-1 : ℤˣ) ^ w.length : ℤˣ) = -((-1 : ℤˣ) ^ (n + 1)) := hsign2.symm.trans hsign1
  have hInt : (-1 : ℤ) ^ w.length = (-1 : ℤ) ^ n := by
    have hv := congrArg Units.val hEq
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hv
    rw [pow_succ] at hv
    linarith
  rcases Nat.even_or_odd w.length with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd n with ⟨b, hb⟩ | ⟨b, hb⟩
  · omega
  · have h1 : (-1 : ℤ) ^ w.length = 1 := Even.neg_one_pow ⟨a, ha⟩
    have h2 : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow ⟨b, hb⟩
    omega
  · have h1 : (-1 : ℤ) ^ w.length = -1 := Odd.neg_one_pow ⟨a, ha⟩
    have h2 : (-1 : ℤ) ^ n = 1 := Even.neg_one_pow ⟨b, hb⟩
    omega
  · omega

private lemma sum_pm_one_mod_two :
    ∀ {m : ℕ} (f : Fin m → ℤ), (∀ k, f k = 1 ∨ f k = -1) →
      (∑ k : Fin m, f k) % 2 = (m : ℤ) % 2
  | 0, _, _ => by simp
  | m + 1, f, hf => by
      rw [Fin.sum_univ_succ]
      have ih := sum_pm_one_mod_two (fun k : Fin m => f k.succ) (fun k => hf k.succ)
      rcases hf 0 with h0 | h0 <;> rw [h0] <;> push_cast <;> omega

/-- 4-strand closed knot braids (`n = 3`) with odd length `≥ 5` and odd writhe. -/
def H1 : Prop :=
  ∀ w : Word 3, 5 ≤ w.length → Odd w.length →
    Odd (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) →
    (∀ i : Fin 3, ∃ c ∈ w, c.1 = i) →
    closesToKnot w → jones w = 1 →
    Relation.EqvGen MarkovMove ⟨3, w⟩ ⟨0, []⟩

/-- 5-or-more-strand closed knot braids (`4 ≤ n`) with `n + 2 ≤ w.length`, `Even (w.length - n)`,
and writhe congruent to `n` modulo `2`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ w : Word n, n + 2 ≤ w.length → Even (w.length - n) →
      (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) % 2 = (n : ℤ) % 2 →
      (∀ i : Fin n, ∃ c ∈ w, c.1 = i) →
      closesToKnot w → jones w = 1 →
      Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩

theorem main : H1 → H2 → OMA.R_wpc_jones_unknot_R1.H2 := by
  intro h1 h2 n hn w hlen hsurj hknot hjones
  have hmod : w.length % 2 = n % 2 := length_mod_two_of_closesToKnot (by omega) hknot
  have hlen2 : n + 2 ≤ w.length := by omega
  have heven_diff : Even (w.length - n) := by
    refine ⟨(w.length - n) / 2, ?_⟩
    omega
  have hwrithe_mod :
      (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) % 2 = (n : ℤ) % 2 := by
    have h1' := sum_pm_one_mod_two
      (fun k : Fin w.length => if (w.get k).2 then (1 : ℤ) else -1)
      (fun k => by cases (w.get k).2 <;> simp)
    rw [h1']
    have hmodz : (w.length : ℤ) % 2 = (n : ℤ) % 2 := by exact_mod_cast hmod
    exact hmodz
  by_cases hn3 : n = 3
  · subst hn3
    have hodd_len : Odd w.length := ⟨w.length / 2, by omega⟩
    have hodd_w : Odd (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) := by
      refine ⟨(∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) / 2, ?_⟩
      omega
    exact h1 w (by omega) hodd_len hodd_w hsurj hknot hjones
  · exact h2 n (by omega) w hlen2 heven_diff hwrithe_mod hsurj hknot hjones

end OMA.R_wpc_jones_unknot_R1_H2_R1
