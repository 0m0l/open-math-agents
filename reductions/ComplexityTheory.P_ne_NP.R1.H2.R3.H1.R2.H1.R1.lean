import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1

open ComplexityTheory Finset
open scoped BigOperators

/- A single advice bit selects which candidate bit to test. Both predictions
therefore have the same hard length, even though the assumption only gives
one length per predictor. See Trevisan, CS276 lecture 13,
https://lucatrevisan.wordpress.com/2009/03/16/cs276-lecture-13-pseudorandom-generators/ -/

private theorem count (f : List Bool → List Bool) (b : List Bool → Bool)
    (inj : Function.Injective f) (len : ∀ x, (f x).length = x.length)
    (n : ℕ) (test : List Bool → Bool) :
    let correct := fun c : Bool => ((Finset.univ.filter fun x : Fin n → Bool =>
      decide (test (c :: f (List.ofFn x)) = c) = b (List.ofFn x)).card : ℚ) / 2 ^ n
    ((Finset.univ.filter fun x : Fin n → Bool =>
      test (b (List.ofFn x) :: f (List.ofFn x)) = true).card : ℚ) / 2 ^ n =
    ((Finset.univ.filter fun y : Fin (n + 1) → Bool =>
      test (List.ofFn y) = true).card : ℚ) / 2 ^ (n + 1) +
        (correct false + correct true - 1) / 2 := by
  have rep (x : (Fin n → Bool)) : ∃ y : (Fin n → Bool), List.ofFn y = f (List.ofFn x) := by
    have h : (f (List.ofFn x)).length = n := by rw [len, List.length_ofFn]
    exact ⟨fun i => (f (List.ofFn x))[i.val]'(by omega), by
      apply List.ext_getElem
      · simp [h]
      · intro i hi hj
        simp⟩
  choose g hg using rep
  let pair : Bool × (Fin n → Bool) → (Fin (n+1) → Bool) := fun z => Fin.cons z.1 (g z.2)
  have form (z : Bool × (Fin n → Bool)) : List.ofFn (pair z) = z.1 :: f (List.ofFn z.2) := by
    rw [List.ofFn_succ]
    simp [pair,hg]
  have ip : Function.Injective pair := by
    intro x y e
    have q := congrArg List.ofFn e
    rw [form,form] at q
    obtain ⟨u,v⟩ := List.cons.inj q
    exact Prod.ext u (List.ofFn_injective (inj v))
  let E := Equiv.ofBijective pair ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ip, by simp [pow_succ, mul_comm]⟩)
  let A := fun c (x : (Fin n → Bool)) => if test (c :: f (List.ofFn x)) = true then 1 else 0
  have uniform : (univ.filter fun y : (Fin (n+1) → Bool) => test (List.ofFn y) = true).card =
      ∑ x : (Fin n → Bool), (A false x + A true x) := by
    rw [card_filter, ← Equiv.sum_comp E, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
    simp only [E, Equiv.ofBijective_apply, form, A, add_comm]
  let C := fun c (x : (Fin n → Bool)) => if decide (test (c :: f (List.ofFn x)) = c) = b (List.ofFn x) then 1 else 0
  have point (x : (Fin n → Bool)) :
      2 * A (b (List.ofFn x)) x + 1 = (A false x + A true x) + (C false x + C true x) := by
    unfold A C
    cases b (List.ofFn x) <;> cases test (false :: f (List.ofFn x)) <;>
      cases test (true :: f (List.ofFn x)) <;> decide
  have total := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => point x)
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one, card_univ,
    sum_add_distrib, ← uniform, sum_add_distrib] at total
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at total
  have rational := congrArg (Nat.cast : ℕ → ℚ) total
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at rational
  dsimp only
  rw [card_filter, card_filter (p := fun x : (Fin n → Bool) => decide (test (false :: f (List.ofFn x)) = false) = b (List.ofFn x)),
    card_filter (p := fun x : (Fin n → Bool) => decide (test (true :: f (List.ofFn x)) = true) = b (List.ofFn x)), pow_succ]
  field_simp
  unfold A C at rational
  linarith only [rational]

private lemma prob (n : ℕ) (T : (Fin n → Bool) → Bool) :
    (𝔼 x, if T x then (1 : ℚ) else 0) =
      ((univ.filter fun x => T x = true).card : ℚ) / 2 ^ n := by
  rw [Fintype.expect_eq_sum_div_card, card_filter]
  simp

def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime (fun x => bit x :: f x) ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ∀ P : List Bool × List Bool → Bool, IsPolyTime P → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 2 →
        ((univ.filter fun x : Fin n → Bool =>
          P (f (List.ofFn x), r) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
            1/2 + 1 / (2 * ((n : ℚ) + 1))

def H2 : Prop :=
  ∀ D : List Bool × List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun p : List Bool × List Bool =>
      let c := p.2.headD false
      decide (D (c :: p.1, p.2.tail) = c))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2.H1 := by
  rintro ⟨f,bit,fast,inj,len,hard⟩ compile
  refine ⟨fun x => bit x :: f x, fast, fun x => by simp [len], ?_⟩
  intro D hD
  obtain ⟨n,h⟩ := hard _ (compile D hD)
  refine ⟨n, ?_⟩
  intro r hr
  have left := h (false :: r) (by simpa using hr)
  have right := h (true :: r) (by simpa using hr)
  have eq := count f bit inj len n (fun y => D (y,r))
  dsimp only at eq
  rw [prob n (fun s => D (bit (List.ofFn s) :: f (List.ofFn s), r)),
      prob (n+1) (fun x => D (List.ofFn x, r))]
  simp only [List.headD_cons, List.tail_cons] at left right
  have bound (x y e : ℚ) (hx : x < 1/2 + e) (hy : y < 1/2 + e) : (x+y-1)/2 < e := by linarith
  rw [eq, add_sub_cancel_left]
  exact bound _ _ _ left right

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1
