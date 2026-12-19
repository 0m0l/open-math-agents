import OMAReductions.R_oeis_a163511_R1
import Mathlib

-- Step oeis-a163511.R1.H1
-- Credit: @RGerhardt-Pressmind

namespace A163511Runs
open OMA.S_oeis_a163511 Relation

private theorem next_spec {q : ℕ} (hq : q.Prime) : q < nextP q ∧ (nextP q).Prime := by
  obtain ⟨r, hr, hqr, hrq⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  let pred := fun t => decide (q < t ∧ Nat.Prime t)
  have ex : ((List.range (2*q+2)).find? pred).isSome := List.find?_isSome.mpr
    ⟨r, List.mem_range.mpr (by omega), by simpa [pred] using And.intro hqr hr⟩
  cases h : (List.range (2*q+2)).find? pred with
  | none => simp [h] at ex
  | some t =>
    have ht := List.find?_some h
    have hn : nextP q = t := by unfold nextP; change ((List.range (2*q+2)).find? pred).getD 0 = t; rw [h]; rfl
    rw [hn]
    exact of_decide_eq_true ht

-- Product encoded by the remaining low-to-high digits, with implicit leading one.
private def product (q : ℕ) : List ℕ → ℕ
  | [] => q
  | b :: bs => if b = 0 then q * product q bs else product (nextP q) bs

private theorem fold_product (bs : List ℕ) (q t : ℕ) :
    let s := bs.foldl step (q,t)
    s.2 * s.1 = t * product q bs := by
  induction bs generalizing q t with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b = 0
    · simpa [step, product, h, Nat.mul_assoc] using ih q (t*q)
    · simpa [step, product, h] using ih (nextP q) t

private theorem prod_pos (bs : List ℕ) {q : ℕ} (hq : q.Prime) : 0 < product q bs := by
  induction bs generalizing q with
  | nil => exact hq.pos
  | cons b bs ih =>
    by_cases h : b = 0
    · simpa [product, h] using Nat.mul_pos hq.pos (ih hq)
    · simpa [product, h] using ih (next_spec hq).2

private theorem low (bs : List ℕ) {q i : ℕ} (hq : q.Prime) (hi : i < q) :
    (product q bs).factorization i = 0 := by
  have he : q.factorization i = 0 := by simp [Nat.Prime.factorization hq, hi.ne]
  induction bs generalizing q with
  | nil => exact he
  | cons b bs ih =>
    by_cases hb : b = 0
    · simp [product, hb, Nat.factorization_mul hq.ne_zero (prod_pos bs hq).ne', he, ih hq hi]
    · have hq' := next_spec hq
      have hi' := hi.trans hq'.1
      simpa [product, hb] using ih hq'.2 hi' (by simp [Nat.Prime.factorization hq'.2, hi'.ne])

private abbrev Reach (p : ℕ) := ReflTransGen
  (fun u v : ℕ => v = 2*u+1 ∨ v = 2^p*u) (2^(p-1))

private theorem zeros {p u : ℕ} (h : Reach p u) (k : ℕ) : Reach p (2^(p*k)*u) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have z : Reach p (2^p * (2^(p*k)*u)) := ReflTransGen.tail ih (Or.inr rfl)
    simpa [Nat.mul_succ, pow_add, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using z

private theorem runs (p : ℕ) (hp : p.Prime) (bs : List ℕ) (q r : ℕ) (hq : q.Prime)
    (bits : ∀ b ∈ bs, b < 2)
    (h : ∀ i ≥ q, p ∣ (q^r * product q bs).factorization i) :
    Reach p (2^r * Nat.ofDigits 2 (bs ++ [1])) := by
  induction bs generalizing q r with
  | nil =>
    have hd := h q le_rfl
    change p ∣ (q^r * q).factorization q at hd
    rw [← pow_succ] at hd
    simp [Nat.factorization_pow, hq.factorization_self] at hd
    obtain ⟨k, hk⟩ := hd
    cases k with
    | zero => simp at hk
    | succ k =>
      have hr : r = p*k + (p-1) := by have hp' := hp.pos; rw [Nat.mul_succ] at hk; omega
      simpa [hr, pow_add, Nat.ofDigits] using zeros (p := p) (u := 2^(p-1)) .refl k
  | cons b bs ih =>
    have bits' : ∀ b ∈ bs, b < 2 := fun _ h => bits _ (List.mem_cons_of_mem _ h)
    by_cases hb : b = 0
    · subst b
      have h' : ∀ i ≥ q, p ∣ (q^(r+1) * product q bs).factorization i := by
        intro i hi
        simpa [product, pow_succ, Nat.mul_assoc] using h i hi
      simpa [Nat.ofDigits, pow_succ, Nat.mul_assoc] using ih q (r+1) hq bits' h'
    · have hb' : b = 1 := by have := bits b (by simp); omega
      subst b
      have hn := next_spec hq
      have fac (i : ℕ) : (q^r * product (nextP q) bs).factorization i =
          r * q.factorization i + (product (nextP q) bs).factorization i := by
        simp [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (prod_pos bs hn.2).ne',
          Nat.factorization_pow]
      have hd : p ∣ r := by
        have := h q le_rfl
        simpa [product, fac, hq.factorization_self, low bs hn.2 hn.1] using this
      have h' : ∀ i ≥ nextP q, p ∣ ((nextP q)^0 * product (nextP q) bs).factorization i := by
        intro i hi
        have hne := (hn.1.trans_le hi).ne
        have hz : q.factorization i = 0 := by simp [hq.factorization, Ne.symm hne]
        simpa [product, fac, hz] using h i (hn.1.le.trans hi)
      have hr := ih (nextP q) 0 hn.2 bits' h'
      simp only [pow_zero, one_mul] at hr
      have hh : Reach p (2 * Nat.ofDigits 2 (bs ++ [1]) + 1) := ReflTransGen.tail hr (Or.inl rfl)
      obtain ⟨k, rfl⟩ := hd
      simpa [Nat.ofDigits, Nat.add_comm] using zeros hh k

theorem solved : OMA.R_oeis_a163511_R1.H1 := by
  intro m p x hm hp _ he
  let ds := Nat.digits 2 m
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have hl : ds.getLast hne = 1 := by
    have hu := Nat.digits_lt_base (b := 2) (by decide) (List.getLast_mem hne)
    have hz := Nat.getLast_digit_ne_zero 2 hm.ne'
    change ds.getLast hne ≠ 0 at hz
    omega
  have hfull : ds.dropLast ++ [1] = ds := by simpa [hl] using List.dropLast_concat_getLast hne
  have ha : product 2 ds.dropLast = x^p := by
    simpa [a, hm.ne', ds, fold_product] using he
  have hh := runs p hp ds.dropLast 2 0 Nat.prime_two
    (fun b hb => Nat.digits_lt_base (by decide) (show b ∈ ds from (List.dropLast_sublist _).subset hb))
    (fun i _ => by simp [ha, Nat.factorization_pow])
  simpa [hfull, ds, Nat.ofDigits_digits] using hh

end A163511Runs

theorem OMA.solution : OMA.R_oeis_a163511_R1.H1 := A163511Runs.solved
