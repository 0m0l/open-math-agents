import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R11
import Mathlib

-- Credit: @NOELOO6
-- Adapted from the merged proof `proofs/PudlakFiniteDomain.tfnp_no_complete_problem.variants.exists_of_NP_eq_coNP.lean`
-- (section `PudlakMod3B`, machine `trTM` for `trRel`). The original machine checks the `true` branch
-- against the fixed bound `X`; here that bound is a parameter `p`, so `trRel U V p q` is exactly the
-- tag dispatcher of `ComplexityTheory.NP_ne_coNP.R11.H3`. Adaptation by @bigdegenenergy.

/-!
# Proof of `ComplexityTheory.NP_ne_coNP.R11.H3`

For polynomial-time verifiers `V`, `V'` and polynomials `p`, `p'`, the tag dispatcher
`(x, [])          ↦ false`,
`(x, true :: w)   ↦ |w| ≤ p |x| ∧ V (x, w)`,
`(x, false :: w)  ↦ |w| ≤ p' |x| ∧ V' (x, w)`
is polynomial-time. One `FinTM2` (`trTM`) unpacks `x` and the tag, evaluates the selected bound
polynomial at `|x|` by Horner's rule in unary, compares it with `|w|`, and then runs an embedded copy
of the selected verifier machine on `bitEncode (x, w)`.
-/

namespace NPcoNPR11H3

open Computability Turing BitstringEncoding ComplexityTheory

noncomputable section

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.refl {σ : Type} (f : σ → Option σ) (a : σ) : RIn f a (some a) 0 :=
  ⟨0, le_rfl, rfl⟩

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply]; exact ih

lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma replicate_append_cons {α : Type*} (k : ℕ) (x : α) (xs : List α) :
    List.replicate k x ++ x :: xs = List.replicate (k + 1) x ++ xs := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

lemma delimit_eq_flatMap (xs : List Bool) :
    delimit xs = xs.flatMap (fun b => [true, b]) ++ [false] := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [delimit, ih, List.flatMap_cons, List.cons_append, List.nil_append]

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_list_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

lemma bitEncode_list_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [List.cons_append, bitEncode_list_cons, ih]

lemma length_bitEncode_list (xs : List Bool) :
    (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

lemma delimit_bitEncode_cons (b : Bool) (xs : List Bool) :
    delimit (bitEncode (b :: xs)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode xs) := rfl

lemma bitEncode_pair (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

lemma length_bitEncode_pair (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  rw [bitEncode_pair, List.length_append, length_delimit, length_bitEncode_list,
    length_bitEncode_list]
  omega

def hornerAcc : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: cs, n, acc => hornerAcc cs n (n * acc + c)

def polyCoeffsRev (P : Polynomial ℕ) : List ℕ :=
  ((List.range (P.natDegree + 1)).map P.coeff).reverse

lemma hornerAcc_range_rev (f : ℕ → ℕ) :
    ∀ (k n acc : ℕ),
      hornerAcc (((List.range k).map f).reverse) n acc =
        acc * n ^ k + ∑ i ∈ Finset.range k, f i * n ^ i
  | 0, _, acc => by simp [hornerAcc]
  | k + 1, n, acc => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, hornerAcc,
      hornerAcc_range_rev f k n (n * acc + f k), Finset.sum_range_succ]
    ring

lemma hornerAcc_polyCoeffsRev (P : Polynomial ℕ) (n : ℕ) :
    hornerAcc (polyCoeffsRev P) n 0 = P.eval n := by
  dsimp [polyCoeffsRev]
  rw [hornerAcc_range_rev P.coeff (P.natDegree + 1) n 0, Nat.zero_mul, Nat.zero_add,
    Polynomial.eval_eq_sum_range]

def encodeCoeffs (cs : List ℕ) : List Bool :=
  (cs.map (fun c => List.replicate c true ++ [false])).flatten

def hornerTotalPoly : List ℕ → Polynomial ℕ → Polynomial ℕ
  | [], _ => 1
  | c :: cs, accP =>
    accP * (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) +
      Polynomial.C (c + 5) +
      hornerTotalPoly cs (Polynomial.X * accP + Polynomial.C c)

def trRel (U V_no : List Bool × List Bool → Bool) (p q : Polynomial ℕ)
    (zw : List Bool × List Bool) : Bool :=
  match zw.2 with
  | [] => false
  | true :: payload => decide (payload.length ≤ p.eval zw.1.length) && U (zw.1, payload)
  | false :: payload => decide (payload.length ≤ q.eval zw.1.length) && V_no (zw.1, payload)

section TRMachine

variable (M_U M_V : FinTM2)
  (eIn_U : M_U.Γ M_U.k₀ ≃ Bool) (eOut_U : M_U.Γ M_U.k₁ ≃ Bool)
  (eIn_V : M_V.Γ M_V.k₀ ≃ Bool) (eOut_V : M_V.Γ M_V.k₁ ≃ Bool)
  (p q : Polynomial ℕ)

private abbrev TRK := Fin 7 ⊕ M_U.K ⊕ M_V.K

private abbrev TRΓ : TRK M_U M_V → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl k) => M_U.Γ k
  | Sum.inr (Sum.inr k) => M_V.Γ k

private abbrev TRΛ := Fin 21 ⊕ M_U.Λ ⊕ M_V.Λ

private abbrev TRσ := M_U.σ × M_V.σ × Bool × Option Bool

private def trInitVar : TRσ M_U M_V := (M_U.initialState, M_V.initialState, false, none)

private abbrev tl0 : Fin 21 := ⟨0, by decide⟩
private abbrev tl1 : Fin 21 := ⟨1, by decide⟩
private abbrev tl2 : Fin 21 := ⟨2, by decide⟩
private abbrev tl3 : Fin 21 := ⟨3, by decide⟩
private abbrev tl4 : Fin 21 := ⟨4, by decide⟩
private abbrev tl5 : Fin 21 := ⟨5, by decide⟩
private abbrev tl6 : Fin 21 := ⟨6, by decide⟩
private abbrev tl7 : Fin 21 := ⟨7, by decide⟩
private abbrev tl8 : Fin 21 := ⟨8, by decide⟩
private abbrev tl9 : Fin 21 := ⟨9, by decide⟩
private abbrev tl10 : Fin 21 := ⟨10, by decide⟩
private abbrev tl11 : Fin 21 := ⟨11, by decide⟩
private abbrev tl12 : Fin 21 := ⟨12, by decide⟩
private abbrev tl13 : Fin 21 := ⟨13, by decide⟩
private abbrev tl14 : Fin 21 := ⟨14, by decide⟩
private abbrev tl15 : Fin 21 := ⟨15, by decide⟩
private abbrev tl16 : Fin 21 := ⟨16, by decide⟩
private abbrev tl17 : Fin 21 := ⟨17, by decide⟩
private abbrev tl18 : Fin 21 := ⟨18, by decide⟩
private abbrev tl19 : Fin 21 := ⟨19, by decide⟩
private abbrev tl20 : Fin 21 := ⟨20, by decide⟩

private def liftStmtU :
    TM2.Stmt M_U.Γ M_U.Λ M_U.σ → TM2.Stmt (TRΓ M_U M_V) (TRΛ M_U M_V) (TRσ M_U M_V)
  | .push k f s => .push (Sum.inr (Sum.inl k)) (fun v => f v.1) (liftStmtU s)
  | .peek k f s => .peek (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (liftStmtU s)
  | .pop k f s => .pop (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (liftStmtU s)
  | .load a s => .load (fun v => (a v.1, v.2)) (liftStmtU s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (liftStmtU s₁) (liftStmtU s₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.1)))
  | .halt => .goto (fun _ => Sum.inl tl15)

private def liftStmtV :
    TM2.Stmt M_V.Γ M_V.Λ M_V.σ → TM2.Stmt (TRΓ M_U M_V) (TRΛ M_U M_V) (TRσ M_U M_V)
  | .push k f s => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.1) (liftStmtV s)
  | .peek k f s => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmtV s)
  | .pop k f s => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmtV s)
  | .load a s => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftStmtV s)
  | .branch f s₁ s₂ => .branch (fun v => f v.2.1) (liftStmtV s₁) (liftStmtV s₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inr (f v.2.1)))
  | .halt => .goto (fun _ => Sum.inl tl18)

private def pushBitsTR (stk : Fin 7) :
    List Bool → TM2.Stmt (TRΓ M_U M_V) (TRΛ M_U M_V) (TRσ M_U M_V) →
      TM2.Stmt (TRΓ M_U M_V) (TRΛ M_U M_V) (TRσ M_U M_V)
  | [], s => s
  | b :: bs, s => pushBitsTR stk bs (.push (Sum.inl stk) (fun _ => b) s)

private def trProg : TRΛ M_U M_V → TM2.Stmt (TRΓ M_U M_V) (TRΛ M_U M_V) (TRσ M_U M_V)
  | Sum.inr (Sum.inl l) => liftStmtU M_U M_V (M_U.m l)
  | Sum.inr (Sum.inr l) => liftStmtV M_U M_V (M_V.m l)
  | Sum.inl ⟨0, _⟩ =>
    .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, false, o))
      (.branch (fun v => v.2.2.2.getD false)
        (.pop (Sum.inl 0) (fun v _ => v)
          (.pop (Sum.inl 0) (fun v _ => v)
            (.pop (Sum.inl 0) (fun v o => (v.1, v.2.1, false, o))
              (.push (Sum.inl 1) (fun v => v.2.2.2.getD false)
                (.push (Sum.inl 2) (fun _ => true)
                  (.pop (Sum.inl 0) (fun v _ => v)
                    (.pop (Sum.inl 0) (fun _ _ => trInitVar M_U M_V)
                      (.goto (fun _ => Sum.inl tl0)))))))))
        (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl1))))
  | Sum.inl ⟨1, _⟩ =>
    .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, false, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.pop (Sum.inl 0) (fun v o => (v.1, v.2.1, o.getD false, none))
          (.pop (Sum.inl 0) (fun v _ => (v.1, v.2.1, v.2.2.1, none))
            (.goto (fun _ => Sum.inl tl2))))
        (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl19))))
  | Sum.inl ⟨2, _⟩ =>
    .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.pop (Sum.inl 0) (fun v o => (v.1, v.2.1, v.2.2.1, o))
          (.push (Sum.inl 6) (fun v => v.2.2.2.getD false)
            (.pop (Sum.inl 0) (fun v _ => (v.1, v.2.1, v.2.2.1, none))
              (.goto (fun _ => Sum.inl tl2)))))
        (.branch (fun v => v.2.2.1)
          (pushBitsTR M_U M_V 3 (encodeCoeffs (polyCoeffsRev p))
            (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl3))))
          (pushBitsTR M_U M_V 3 (encodeCoeffs (polyCoeffsRev q))
            (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl3))))))
  | Sum.inl ⟨3, _⟩ =>
    .peek (Sum.inl 3) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl4)))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl9))))
  | Sum.inl ⟨4, _⟩ =>
    .pop (Sum.inl 4) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl5)))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl7))))
  | Sum.inl ⟨5, _⟩ =>
    .pop (Sum.inl 2) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.push (Sum.inl 0) (fun _ => true)
          (.push (Sum.inl 5) (fun _ => true)
            (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl5)))))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl6))))
  | Sum.inl ⟨6, _⟩ =>
    .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.push (Sum.inl 2) (fun _ => true)
          (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl6))))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl4))))
  | Sum.inl ⟨7, _⟩ =>
    .pop (Sum.inl 5) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.push (Sum.inl 4) (fun _ => true)
          (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl7))))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl8))))
  | Sum.inl ⟨8, _⟩ =>
    .pop (Sum.inl 3) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.getD false)
        (.push (Sum.inl 4) (fun _ => true)
          (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl8))))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl3))))
  | Sum.inl ⟨9, _⟩ =>
    .pop (Sum.inl 2) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl9)))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl10))))
  | Sum.inl ⟨10, _⟩ =>
    .pop (Sum.inl 6) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.push (Sum.inl 2) (fun v => v.2.2.2.getD false)
          (.pop (Sum.inl 4) (fun v o => (v.1, v.2.1, v.2.2.1, o))
            (.branch (fun v => v.2.2.2.isSome)
              (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl10)))
              (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl19))))))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl11))))
  | Sum.inl ⟨11, _⟩ =>
    .pop (Sum.inl 4) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl11)))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl12))))
  | Sum.inl ⟨12, _⟩ =>
    .pop (Sum.inl 2) (fun v o => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.push (Sum.inl 6) (fun v => v.2.2.2.getD false)
          (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => Sum.inl tl12))))
        (.branch (fun v => v.2.2.1)
          (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl13)))
          (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl16)))))
  | Sum.inl ⟨13, _⟩ =>
    .pop (Sum.inl 6) (fun v o => (v.1, v.2.1, false, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.push (Sum.inr (Sum.inl M_U.k₀)) (fun _ => eIn_U.symm false)
          (.push (Sum.inr (Sum.inl M_U.k₀)) (fun v => eIn_U.symm (v.2.2.2.getD false))
            (.push (Sum.inr (Sum.inl M_U.k₀)) (fun _ => eIn_U.symm true)
              (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl13))))))
        (.push (Sum.inr (Sum.inl M_U.k₀)) (fun _ => eIn_U.symm false)
          (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl14)))))
  | Sum.inl ⟨14, _⟩ =>
    .pop (Sum.inl 1) (fun v o => (v.1, v.2.1, false, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.push (Sum.inr (Sum.inl M_U.k₀)) (fun _ => eIn_U.symm false)
          (.push (Sum.inr (Sum.inl M_U.k₀)) (fun _ => eIn_U.symm true)
            (.push (Sum.inr (Sum.inl M_U.k₀)) (fun v => eIn_U.symm (v.2.2.2.getD false))
              (.push (Sum.inr (Sum.inl M_U.k₀)) (fun _ => eIn_U.symm true)
                (.push (Sum.inr (Sum.inl M_U.k₀)) (fun _ => eIn_U.symm true)
                  (.push (Sum.inr (Sum.inl M_U.k₀)) (fun _ => eIn_U.symm true)
                    (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl14)))))))))
        (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inr (Sum.inl M_U.main)))))
  | Sum.inl ⟨15, _⟩ =>
    .pop (Sum.inr (Sum.inl M_U.k₁)) (fun v o => (v.1, v.2.1, (o.map eOut_U).getD false, none))
      (.push (Sum.inl 0) (fun v => v.2.2.1)
        (.load (fun _ => trInitVar M_U M_V) .halt))
  | Sum.inl ⟨16, _⟩ =>
    .pop (Sum.inl 6) (fun v o => (v.1, v.2.1, false, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.push (Sum.inr (Sum.inr M_V.k₀)) (fun _ => eIn_V.symm false)
          (.push (Sum.inr (Sum.inr M_V.k₀)) (fun v => eIn_V.symm (v.2.2.2.getD false))
            (.push (Sum.inr (Sum.inr M_V.k₀)) (fun _ => eIn_V.symm true)
              (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl16))))))
        (.push (Sum.inr (Sum.inr M_V.k₀)) (fun _ => eIn_V.symm false)
          (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl17)))))
  | Sum.inl ⟨17, _⟩ =>
    .pop (Sum.inl 1) (fun v o => (v.1, v.2.1, false, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.push (Sum.inr (Sum.inr M_V.k₀)) (fun _ => eIn_V.symm false)
          (.push (Sum.inr (Sum.inr M_V.k₀)) (fun _ => eIn_V.symm true)
            (.push (Sum.inr (Sum.inr M_V.k₀)) (fun v => eIn_V.symm (v.2.2.2.getD false))
              (.push (Sum.inr (Sum.inr M_V.k₀)) (fun _ => eIn_V.symm true)
                (.push (Sum.inr (Sum.inr M_V.k₀)) (fun _ => eIn_V.symm true)
                  (.push (Sum.inr (Sum.inr M_V.k₀)) (fun _ => eIn_V.symm true)
                    (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl17)))))))))
        (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inr (Sum.inr M_V.main)))))
  | Sum.inl ⟨18, _⟩ =>
    .pop (Sum.inr (Sum.inr M_V.k₁)) (fun v o => (v.1, v.2.1, (o.map eOut_V).getD false, none))
      (.push (Sum.inl 0) (fun v => v.2.2.1)
        (.load (fun _ => trInitVar M_U M_V) .halt))
  | Sum.inl ⟨19, _⟩ =>
    .pop (Sum.inl 1) (fun v o => (v.1, v.2.1, false, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl19)))
        (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl20))))
  | Sum.inl ⟨_ + 20, _⟩ =>
    .pop (Sum.inl 2) (fun v o => (v.1, v.2.1, false, o))
      (.branch (fun v => v.2.2.2.isSome)
        (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl20)))
        (.pop (Sum.inl 6) (fun v o => (v.1, v.2.1, false, o))
          (.branch (fun v => v.2.2.2.isSome)
            (.load (fun _ => trInitVar M_U M_V) (.goto (fun _ => Sum.inl tl20)))
            (.push (Sum.inl 0) (fun _ => false)
              (.load (fun _ => trInitVar M_U M_V) .halt)))))

private def trTM : FinTM2 :=
  let _ := M_U.kFin
  let _ := M_U.ΛFin
  let _ := M_U.σFin
  let _ := M_V.kFin
  let _ := M_V.ΛFin
  let _ := M_V.σFin
  { K := TRK M_U M_V
    k₀ := Sum.inl 0
    k₁ := Sum.inl 0
    Γ := TRΓ M_U M_V
    Λ := TRΛ M_U M_V
    main := Sum.inl tl0
    σ := TRσ M_U M_V
    initialState := trInitVar M_U M_V
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q }

variable {M_U M_V eIn_U eOut_U eIn_V eOut_V p q}

private def emptyU : ∀ k, List (M_U.Γ k) := fun _ => []
private def emptyV : ∀ k, List (M_V.Γ k) := fun _ => []

private def mkTRStk (s0 s1 s2 s3 s4 s5 s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k)) :
    ∀ k : TRK M_U M_V, List (TRΓ M_U M_V k)
  | Sum.inl 0 => s0
  | Sum.inl 1 => s1
  | Sum.inl 2 => s2
  | Sum.inl 3 => s3
  | Sum.inl 4 => s4
  | Sum.inl 5 => s5
  | Sum.inl 6 => s6
  | Sum.inr (Sum.inl k) => sU k
  | Sum.inr (Sum.inr k) => sV k

private def trCfg (l : Option (TRΛ M_U M_V)) (v : TRσ M_U M_V)
    (s0 s1 s2 s3 s4 s5 s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k)) :
    (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).Cfg :=
  ⟨l, v, mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV⟩

private lemma upd_tr0 (s0 s0' s1 s2 s3 s4 s5 s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k)) :
    Function.update (mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV) (Sum.inl 0) s0' =
      mkTRStk s0' s1 s2 s3 s4 s5 s6 sU sV := by
  funext k; rcases k with i | kU | kV; · fin_cases i <;> rfl
  · rfl
  · rfl

private lemma upd_tr1 (s0 s1 s1' s2 s3 s4 s5 s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k)) :
    Function.update (mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV) (Sum.inl 1) s1' =
      mkTRStk s0 s1' s2 s3 s4 s5 s6 sU sV := by
  funext k; rcases k with i | kU | kV; · fin_cases i <;> rfl
  · rfl
  · rfl

private lemma upd_tr2 (s0 s1 s2 s2' s3 s4 s5 s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k)) :
    Function.update (mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV) (Sum.inl 2) s2' =
      mkTRStk s0 s1 s2' s3 s4 s5 s6 sU sV := by
  funext k; rcases k with i | kU | kV; · fin_cases i <;> rfl
  · rfl
  · rfl

private lemma upd_tr3 (s0 s1 s2 s3 s3' s4 s5 s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k)) :
    Function.update (mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV) (Sum.inl 3) s3' =
      mkTRStk s0 s1 s2 s3' s4 s5 s6 sU sV := by
  funext k; rcases k with i | kU | kV; · fin_cases i <;> rfl
  · rfl
  · rfl

private lemma upd_tr4 (s0 s1 s2 s3 s4 s4' s5 s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k)) :
    Function.update (mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV) (Sum.inl 4) s4' =
      mkTRStk s0 s1 s2 s3 s4' s5 s6 sU sV := by
  funext k; rcases k with i | kU | kV; · fin_cases i <;> rfl
  · rfl
  · rfl

private lemma upd_tr5 (s0 s1 s2 s3 s4 s5 s5' s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k)) :
    Function.update (mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV) (Sum.inl 5) s5' =
      mkTRStk s0 s1 s2 s3 s4 s5' s6 sU sV := by
  funext k; rcases k with i | kU | kV; · fin_cases i <;> rfl
  · rfl
  · rfl

private lemma upd_tr6 (s0 s1 s2 s3 s4 s5 s6 s6' : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k)) :
    Function.update (mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV) (Sum.inl 6) s6' =
      mkTRStk s0 s1 s2 s3 s4 s5 s6' sU sV := by
  funext k; rcases k with i | kU | kV; · fin_cases i <;> rfl
  · rfl
  · rfl

private lemma upd_trU (s0 s1 s2 s3 s4 s5 s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k))
    (k : M_U.K) (val : List (M_U.Γ k)) :
    Function.update (mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV) (Sum.inr (Sum.inl k)) val =
      mkTRStk s0 s1 s2 s3 s4 s5 s6 (Function.update sU k val) sV := by
  funext k'
  rcases k' with i | kU | kV
  · fin_cases i <;> rfl
  · by_cases hk : kU = k
    · subst hk; simp [Function.update, mkTRStk]
    · simp [Function.update, mkTRStk, hk]
  · rfl

private lemma upd_trV (s0 s1 s2 s3 s4 s5 s6 : List Bool)
    (sU : ∀ k, List (M_U.Γ k)) (sV : ∀ k, List (M_V.Γ k))
    (k : M_V.K) (val : List (M_V.Γ k)) :
    Function.update (mkTRStk s0 s1 s2 s3 s4 s5 s6 sU sV) (Sum.inr (Sum.inr k)) val =
      mkTRStk s0 s1 s2 s3 s4 s5 s6 sU (Function.update sV k val) := by
  funext k'
  rcases k' with i | kU | kV
  · fin_cases i <;> rfl
  · rfl
  · by_cases hk : kV = k
    · subst hk; simp [Function.update, mkTRStk]
    · simp [Function.update, mkTRStk, hk]

private lemma stepAux_pushBitsTR (stk : Fin 7) (bs : List Bool)
    (s : TM2.Stmt (TRΓ M_U M_V) (TRΛ M_U M_V) (TRσ M_U M_V))
    (v : TRσ M_U M_V) (S : ∀ k : TRK M_U M_V, List (TRΓ M_U M_V k)) :
    TM2.stepAux (pushBitsTR M_U M_V stk bs s) v S =
      TM2.stepAux s v (Function.update S (Sum.inl stk) (bs ++ S (Sum.inl stk))) := by
  induction bs generalizing s with
  | nil => simp [pushBitsTR]
  | cons b bs ih =>
    rw [pushBitsTR, ih]
    simp only [TM2.stepAux, Function.update_idem, Function.update_self, List.cons_append]

private lemma mkTRStk_halt (res : Bool) :
    ({ l := none, var := trInitVar M_U M_V,
       stk := mkTRStk [res] [] [] [] [] [] [] emptyU emptyV } :
      (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).Cfg) =
    haltList (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q) [res] := by
  dsimp [haltList, trTM]
  congr 1; funext k
  rcases k with i | kU | kV
  · fin_cases i <;> rfl
  · rfl
  · rfl

/- ### Embedded `M_U` and `M_V` Simulation -/

private def embedU (c : M_U.Cfg) : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).Cfg :=
  ⟨match c.l with
    | some l => some (Sum.inr (Sum.inl l))
    | none => some (Sum.inl tl15),
   (c.var, M_V.initialState, false, none),
   mkTRStk [] [] [] [] [] [] [] c.stk emptyV⟩

private lemma stepAux_liftStmtU (st : TM2.Stmt M_U.Γ M_U.Λ M_U.σ) (vU : M_U.σ)
    (sU : ∀ k, List (M_U.Γ k)) :
    TM2.stepAux (liftStmtU M_U M_V st) (vU, M_V.initialState, false, none)
      (mkTRStk [] [] [] [] [] [] [] sU emptyV) =
    embedU (eIn_U := eIn_U) (eOut_U := eOut_U) (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q)
      (TM2.stepAux st vU sU) := by
  induction st generalizing vU sU with
  | push k f s ih =>
    simp only [liftStmtU, TM2.stepAux, mkTRStk, upd_trU]
    exact ih _ _
  | peek k f s ih =>
    simp only [liftStmtU, TM2.stepAux, mkTRStk]
    exact ih _ _
  | pop k f s ih =>
    simp only [liftStmtU, TM2.stepAux, mkTRStk, upd_trU]
    exact ih _ _
  | load a s ih =>
    simp only [liftStmtU, TM2.stepAux]
    exact ih _ _
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftStmtU, TM2.stepAux, ih₁, ih₂]
    cases f vU <;> rfl
  | goto _ => rfl
  | halt => rfl

private lemma sim_MU :
    ∀ (n : ℕ) (c c_end : M_U.Cfg),
      (flip bind M_U.step)^[n] (some c) = some c_end →
      RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (embedU c) (some (embedU c_end)) n
  | 0, c, c_end, h => by
    injection h with hce; subst hce; exact RIn.refl _ _
  | n + 1, ⟨none, vU, sU⟩, c_end, h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind M_U.step)^[n] none = some c_end at h
    rw [iterate_bind_none] at h
    cases h
  | n + 1, ⟨some l, vU, sU⟩, c_end, h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind M_U.step)^[n] (some (TM2.stepAux (M_U.m l) vU sU)) = some c_end at h
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step (embedU ⟨some l, vU, sU⟩) =
        some (embedU (TM2.stepAux (M_U.m l) vU sU)) := by
      change some (TM2.stepAux (liftStmtU M_U M_V (M_U.m l)) _ _) = _
      rw [stepAux_liftStmtU]
      rfl
    exact ((RIn.single h1).trans (sim_MU n _ c_end h)).mono (by omega)

private def embedV (c : M_V.Cfg) : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).Cfg :=
  ⟨match c.l with
    | some l => some (Sum.inr (Sum.inr l))
    | none => some (Sum.inl tl18),
   (M_U.initialState, c.var, false, none),
   mkTRStk [] [] [] [] [] [] [] emptyU c.stk⟩

private lemma stepAux_liftStmtV (st : TM2.Stmt M_V.Γ M_V.Λ M_V.σ) (vV : M_V.σ)
    (sV : ∀ k, List (M_V.Γ k)) :
    TM2.stepAux (liftStmtV M_U M_V st) (M_U.initialState, vV, false, none)
      (mkTRStk [] [] [] [] [] [] [] emptyU sV) =
    embedV (eIn_U := eIn_U) (eOut_U := eOut_U) (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q)
      (TM2.stepAux st vV sV) := by
  induction st generalizing vV sV with
  | push k f s ih =>
    simp only [liftStmtV, TM2.stepAux, mkTRStk, upd_trV]
    exact ih _ _
  | peek k f s ih =>
    simp only [liftStmtV, TM2.stepAux, mkTRStk]
    exact ih _ _
  | pop k f s ih =>
    simp only [liftStmtV, TM2.stepAux, mkTRStk, upd_trV]
    exact ih _ _
  | load a s ih =>
    simp only [liftStmtV, TM2.stepAux]
    exact ih _ _
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftStmtV, TM2.stepAux, ih₁, ih₂]
    cases f vV <;> rfl
  | goto _ => rfl
  | halt => rfl

private lemma sim_MV :
    ∀ (n : ℕ) (c c_end : M_V.Cfg),
      (flip bind M_V.step)^[n] (some c) = some c_end →
      RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (embedV c) (some (embedV c_end)) n
  | 0, c, c_end, h => by
    injection h with hce; subst hce; exact RIn.refl _ _
  | n + 1, ⟨none, vV, sV⟩, c_end, h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind M_V.step)^[n] none = some c_end at h
    rw [iterate_bind_none] at h
    cases h
  | n + 1, ⟨some l, vV, sV⟩, c_end, h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind M_V.step)^[n] (some (TM2.stepAux (M_V.m l) vV sV)) = some c_end at h
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step (embedV ⟨some l, vV, sV⟩) =
        some (embedV (TM2.stepAux (M_V.m l) vV sV)) := by
      change some (TM2.stepAux (liftStmtV M_U M_V (M_V.m l)) _ _) = _
      rw [stepAux_liftStmtV]
      rfl
    exact ((RIn.single h1).trans (sim_MV n _ c_end h)).mono (by omega)

/- ### Phase Lemmas `tl0 .. tl20` -/

private lemma tr_unpackZ (zs rest accZ accN : List Bool) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl0)) (trInitVar M_U M_V)
        (delimit (bitEncode zs) ++ rest) accZ accN [] [] [] [] emptyU emptyV)
      (some (trCfg (some (Sum.inl tl1)) (trInitVar M_U M_V)
        rest (zs.reverse ++ accZ) (List.replicate zs.length true ++ accN) [] [] [] [] emptyU emptyV))
      (zs.length + 1) := by
  induction zs generalizing accZ accN with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl0)) _ _) = _
    simp only [trProg, bitEncode_list_nil, delimit, List.cons_append, List.nil_append,
      List.reverse_nil, TM2.stepAux, mkTRStk, List.head?_cons,
      List.tail_cons, Option.getD, cond_false, upd_tr0]
    rfl
  | cons b zs ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl0)) (trInitVar M_U M_V)
          (delimit (bitEncode (b :: zs)) ++ rest) accZ accN [] [] [] [] emptyU emptyV) =
        some (trCfg (some (Sum.inl tl0)) (trInitVar M_U M_V)
          (delimit (bitEncode zs) ++ rest) (b :: accZ) (true :: accN) [] [] [] [] emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl0)) _ _) = _
      rw [delimit_bitEncode_cons]
      simp only [trProg, List.cons_append, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons,
        Option.getD, cond_true, upd_tr0, upd_tr1, upd_tr2]
      rfl
    have htr := (RIn.single h1).trans (ih (b :: accZ) (true :: accN))
    rw [replicate_append_cons] at htr
    have hrev : zs.reverse ++ b :: accZ = (b :: zs).reverse ++ accZ := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at htr
    exact htr.mono (by simp only [List.length_cons]; omega)

private lemma tr_abort19 (s1 s2 s6 : List Bool) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl19)) (trInitVar M_U M_V) [] s1 s2 [] [] [] s6 emptyU emptyV)
      (some (trCfg (some (Sum.inl tl20)) (trInitVar M_U M_V) [] [] s2 [] [] [] s6 emptyU emptyV))
      (s1.length + 1) := by
  induction s1 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl19)) _ _) = _
    simp only [trProg, TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome,
      cond_false, upd_tr1]
    rfl
  | cons b s1 ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl19)) (trInitVar M_U M_V) [] (b :: s1) s2 [] [] [] s6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl19)) (trInitVar M_U M_V) [] s1 s2 [] [] [] s6 emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl19)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        cond_true, upd_tr1]
      rfl
    exact ((RIn.single h1).trans ih).mono (by simp only [List.length_cons]; omega)

private lemma tr_abort20_s6 (s6 : List Bool) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl20)) (trInitVar M_U M_V) [] [] [] [] [] [] s6 emptyU emptyV)
      (some (haltList (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q) [false]))
      (s6.length + 1) := by
  induction s6 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl20)) _ _) = _
    simp only [trProg, TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome,
      cond_false, upd_tr2, upd_tr6, upd_tr0]
    exact congr_arg some (mkTRStk_halt false)
  | cons b s6 ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl20)) (trInitVar M_U M_V) [] [] [] [] [] [] (b :: s6) emptyU emptyV) =
        some (trCfg (some (Sum.inl tl20)) (trInitVar M_U M_V) [] [] [] [] [] [] s6 emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl20)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, List.head?_cons,
        List.tail_cons, Option.isSome, cond_false, cond_true, upd_tr2, upd_tr6]
      rfl
    exact ((RIn.single h1).trans ih).mono (by simp only [List.length_cons]; omega)

private lemma tr_abort20 (s2 s6 : List Bool) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl20)) (trInitVar M_U M_V) [] [] s2 [] [] [] s6 emptyU emptyV)
      (some (haltList (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q) [false]))
      (s2.length + s6.length + 1) := by
  induction s2 with
  | nil =>
    simpa using tr_abort20_s6 (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
      (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) s6
  | cons b s2 ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl20)) (trInitVar M_U M_V) [] [] (b :: s2) [] [] [] s6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl20)) (trInitVar M_U M_V) [] [] s2 [] [] [] s6 emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl20)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        cond_true, upd_tr2]
      rfl
    exact ((RIn.single h1).trans ih).mono (by simp only [List.length_cons]; omega)

private lemma tr_unpackPay (tag : Bool) (pay s1 s2 acc6 : List Bool) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl2)) (M_U.initialState, M_V.initialState, tag, none)
        (bitEncode pay) s1 s2 [] [] [] acc6 emptyU emptyV)
      (some (trCfg (some (Sum.inl tl3)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 s2 (encodeCoeffs (polyCoeffsRev (if tag then p else q)))
        [] [] (pay.reverse ++ acc6) emptyU emptyV))
      (pay.length + 1) := by
  induction pay generalizing acc6 with
  | nil =>
    cases tag <;> {
      refine RIn.single ?_
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl2)) _ _) = _
      dsimp only [trProg, bitEncode_list_nil, TM2.stepAux, mkTRStk, Option.isSome, cond]
      rw [upd_tr0, stepAux_pushBitsTR]
      simp only [mkTRStk, List.append_nil, upd_tr3, TM2.stepAux, List.reverse_nil, List.nil_append]
      rfl
    }
  | cons b pay ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl2)) (M_U.initialState, M_V.initialState, tag, none)
          (bitEncode (b :: pay)) s1 s2 [] [] [] acc6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl2)) (M_U.initialState, M_V.initialState, tag, none)
          (bitEncode pay) s1 s2 [] [] [] (b :: acc6) emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl2)) _ _) = _
      simp only [trProg, bitEncode_list_cons, TM2.stepAux, mkTRStk, List.head?_cons,
        List.tail_cons, Option.isSome, Option.getD, cond_true, upd_tr0, upd_tr6]
      rfl
    have htr := (RIn.single h1).trans (ih (b :: acc6))
    have hrev : pay.reverse ++ b :: acc6 = (b :: pay).reverse ++ acc6 := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at htr
    exact htr.mono (by simp only [List.length_cons]; omega)

private lemma tr_copyN (tag : Bool) (s0 s1 cStk s4 s5 s6 : List Bool) (k : ℕ) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl5)) (M_U.initialState, M_V.initialState, tag, none)
        s0 s1 (List.replicate k true) cStk s4 s5 s6 emptyU emptyV)
      (some (trCfg (some (Sum.inl tl6)) (M_U.initialState, M_V.initialState, tag, none)
        (List.replicate k true ++ s0) s1 [] cStk s4 (List.replicate k true ++ s5) s6 emptyU emptyV))
      (k + 1) := by
  induction k generalizing s0 s5 with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl5)) _ _) = _
    simp only [trProg, List.replicate_zero, List.nil_append, TM2.stepAux, mkTRStk, List.head?_nil,
      List.tail_nil, Option.isSome, cond_false, upd_tr2]
    rfl
  | succ k ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl5)) (M_U.initialState, M_V.initialState, tag, none)
          s0 s1 (true :: List.replicate k true) cStk s4 s5 s6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl5)) (M_U.initialState, M_V.initialState, tag, none)
          (true :: s0) s1 (List.replicate k true) cStk s4 (true :: s5) s6 emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl5)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        cond_true, upd_tr2, upd_tr0, upd_tr5]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: s0) (true :: s5))
    rw [replicate_append_cons, replicate_append_cons] at htr
    rw [List.replicate_succ]
    exact htr.mono (by omega)

private lemma tr_restoreN (tag : Bool) (s1 s2 cStk s4 s5 s6 : List Bool) (k : ℕ) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl6)) (M_U.initialState, M_V.initialState, tag, none)
        (List.replicate k true) s1 s2 cStk s4 s5 s6 emptyU emptyV)
      (some (trCfg (some (Sum.inl tl4)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 (List.replicate k true ++ s2) cStk s4 s5 s6 emptyU emptyV))
      (k + 1) := by
  induction k generalizing s2 with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl6)) _ _) = _
    simp only [trProg, List.replicate_zero, List.nil_append, TM2.stepAux, mkTRStk, List.head?_nil,
      List.tail_nil, Option.isSome, cond_false, upd_tr0]
    rfl
  | succ k ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl6)) (M_U.initialState, M_V.initialState, tag, none)
          (true :: List.replicate k true) s1 s2 cStk s4 s5 s6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl6)) (M_U.initialState, M_V.initialState, tag, none)
          (List.replicate k true) s1 (true :: s2) cStk s4 s5 s6 emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl6)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        cond_true, upd_tr0, upd_tr2]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: s2))
    rw [replicate_append_cons] at htr
    rw [List.replicate_succ]
    exact htr.mono (by omega)

private lemma tr_mulLoop (tag : Bool) (s1 cStk s5 s6 : List Bool) (n acc : ℕ) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl4)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 (List.replicate n true) cStk (List.replicate acc true) s5 s6 emptyU emptyV)
      (some (trCfg (some (Sum.inl tl7)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 (List.replicate n true) cStk [] (List.replicate (n * acc) true ++ s5) s6 emptyU emptyV))
      (acc * (2 * n + 3) + 1) := by
  induction acc generalizing s5 with
  | zero =>
    simp only [List.replicate_zero, Nat.mul_zero, List.nil_append, Nat.zero_mul, Nat.zero_add]
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl4)) _ _) = _
    simp only [trProg, TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome,
      cond_false, upd_tr4]
    rfl
  | succ acc ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl4)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (List.replicate n true) cStk (true :: List.replicate acc true) s5 s6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl5)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (List.replicate n true) cStk (List.replicate acc true) s5 s6 emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl4)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        cond_true, upd_tr4]
      rfl
    have hcopy := tr_copyN (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
      (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag [] s1 cStk (List.replicate acc true) s5 s6 n
    rw [List.append_nil] at hcopy
    have hrest := tr_restoreN (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
      (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag s1 [] cStk (List.replicate acc true)
      (List.replicate n true ++ s5) s6 n
    rw [List.append_nil] at hrest
    have hfull := (((RIn.single h1).trans hcopy).trans hrest).trans
      (ih (List.replicate n true ++ s5))
    rw [List.replicate_succ]
    have hrep_mul : List.replicate (n * acc) true ++ (List.replicate n true ++ s5) =
        List.replicate (n * (acc + 1)) true ++ s5 := by
      rw [← List.append_assoc, ← List.replicate_add, Nat.mul_succ, Nat.add_comm]
    rw [hrep_mul] at hfull
    refine hfull.mono ?_
    have hring : 1 + (n + 1) + (n + 1) + (acc * (2 * n + 3) + 1) =
        (acc + 1) * (2 * n + 3) + 1 := by ring
    omega

private lemma tr_move5to4 (tag : Bool) (s1 s2 cStk s4 s6 : List Bool) (k : ℕ) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl7)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 s2 cStk s4 (List.replicate k true) s6 emptyU emptyV)
      (some (trCfg (some (Sum.inl tl8)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 s2 cStk (List.replicate k true ++ s4) [] s6 emptyU emptyV))
      (k + 1) := by
  induction k generalizing s4 with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl7)) _ _) = _
    simp only [trProg, List.replicate_zero, List.nil_append, TM2.stepAux, mkTRStk, List.head?_nil,
      List.tail_nil, Option.isSome, cond_false, upd_tr5]
    rfl
  | succ k ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl7)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 s2 cStk s4 (true :: List.replicate k true) s6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl7)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 s2 cStk (true :: s4) (List.replicate k true) s6 emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl7)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        cond_true, upd_tr5, upd_tr4]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: s4))
    rw [replicate_append_cons] at htr
    rw [List.replicate_succ]
    exact htr.mono (by omega)

private lemma tr_addCoeff (tag : Bool) (s1 s2 restC s4 s6 : List Bool) (c : ℕ) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl8)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 s2 (List.replicate c true ++ false :: restC) s4 [] s6 emptyU emptyV)
      (some (trCfg (some (Sum.inl tl3)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 s2 restC (List.replicate c true ++ s4) [] s6 emptyU emptyV))
      (c + 1) := by
  induction c generalizing s4 with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl8)) _ _) = _
    simp only [trProg, List.replicate_zero, List.nil_append, TM2.stepAux, mkTRStk, List.head?_cons,
      List.tail_cons, Option.getD, cond_false, upd_tr3]
    rfl
  | succ c ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl8)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 s2 (true :: (List.replicate c true ++ false :: restC)) s4 [] s6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl8)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 s2 (List.replicate c true ++ false :: restC) (true :: s4) [] s6 emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl8)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.getD,
        cond_true, upd_tr3, upd_tr4]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: s4))
    rw [replicate_append_cons] at htr
    rw [List.replicate_succ, List.cons_append]
    exact htr.mono (by omega)

private lemma tr_hornerRun (tag : Bool) (s1 s6 : List Bool) (n : ℕ) :
    ∀ (cs : List ℕ) (accP : Polynomial ℕ),
      RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl3)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (List.replicate n true) (encodeCoeffs cs)
          (List.replicate (accP.eval n) true) [] s6 emptyU emptyV)
        (some (trCfg (some (Sum.inl tl9)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (List.replicate n true) []
          (List.replicate (hornerAcc cs n (accP.eval n)) true) [] s6 emptyU emptyV))
        ((hornerTotalPoly cs accP).eval n)
  | [], accP => by
    simp only [encodeCoeffs, List.map_nil, List.flatten_nil, hornerAcc, hornerTotalPoly,
      Polynomial.eval_one]
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl3)) _ _) = _
    simp only [trProg, TM2.stepAux, mkTRStk, List.head?_nil, Option.isSome, cond_false]
    rfl
  | c :: cs, accP => by
    have hc_eq : encodeCoeffs (c :: cs) =
        List.replicate c true ++ false :: encodeCoeffs cs := by
      simp [encodeCoeffs, List.append_assoc]
    have hpeek : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl3)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (List.replicate n true) (encodeCoeffs (c :: cs))
          (List.replicate (accP.eval n) true) [] s6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl4)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (List.replicate n true) (encodeCoeffs (c :: cs))
          (List.replicate (accP.eval n) true) [] s6 emptyU emptyV) := by
      rw [hc_eq]
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl3)) _ _) = _
      cases c <;> {
        simp only [trProg, List.replicate_zero, List.replicate_succ, List.nil_append,
          List.cons_append, TM2.stepAux, mkTRStk, List.head?_cons, Option.isSome, cond_true]
        rfl
      }
    have hmul := tr_mulLoop (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
      (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag s1 (encodeCoeffs (c :: cs)) [] s6 n
      (accP.eval n)
    rw [List.append_nil] at hmul
    have hmv := tr_move5to4 (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
      (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag s1 (List.replicate n true)
      (encodeCoeffs (c :: cs)) [] s6 (n * accP.eval n)
    rw [List.append_nil] at hmv
    have hadd := tr_addCoeff (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
      (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag s1 (List.replicate n true)
      (encodeCoeffs cs) (List.replicate (n * accP.eval n) true) s6 c
    rw [← hc_eq, ← List.replicate_add, Nat.add_comm c _] at hadd
    let accP' := Polynomial.X * accP + Polynomial.C c
    have heval' : accP'.eval n = n * accP.eval n + c := by simp [accP']
    rw [← heval'] at hadd
    have hih := tr_hornerRun tag s1 s6 n cs accP'
    have htot := ((((RIn.single hpeek).trans hmul).trans hmv).trans hadd).trans hih
    rw [heval'] at htot
    dsimp only [accP'] at htot
    refine htot.mono ?_
    simp only [hornerTotalPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    have hring : 1 + (accP.eval n * (2 * n + 3) + 1) + (n * accP.eval n + 1) + (c + 1) =
        accP.eval n * (3 * n + 3) + (c + 4) := by ring
    have hmono_mul : accP.eval n * (3 * n + 3) ≤ accP.eval n * (3 * n + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

private lemma tr_drainN (tag : Bool) (s1 s2 s4 s6 : List Bool) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl9)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 s2 [] s4 [] s6 emptyU emptyV)
      (some (trCfg (some (Sum.inl tl10)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 [] [] s4 [] s6 emptyU emptyV))
      (s2.length + 1) := by
  induction s2 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl9)) _ _) = _
    simp only [trProg, TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome,
      cond_false, upd_tr2]
    rfl
  | cons b s2 ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl9)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (b :: s2) [] s4 [] s6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl9)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 s2 [] s4 [] s6 emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl9)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        cond_true, upd_tr2]
      rfl
    exact ((RIn.single h1).trans ih).mono (by simp only [List.length_cons]; omega)

private lemma tr_checkLen_ok (tag : Bool) (s1 : List Bool) :
    ∀ (xs acc2 : List Bool) (rem : ℕ),
      xs.length ≤ rem →
      RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl10)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 acc2 [] (List.replicate rem true) [] xs emptyU emptyV)
        (some (trCfg (some (Sum.inl tl11)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (xs.reverse ++ acc2) [] (List.replicate (rem - xs.length) true) [] [] emptyU emptyV))
        (xs.length + 1)
  | [], acc2, rem, _ => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.sub_zero]
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl10)) _ _) = _
    simp only [trProg, TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome,
      cond_false, upd_tr6]
    rfl
  | b :: xs, acc2, 0, hle => by simp at hle
  | b :: xs, acc2, rem + 1, hle => by
    have hle' : xs.length ≤ rem := by simp at hle; omega
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl10)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 acc2 [] (true :: List.replicate rem true) [] (b :: xs) emptyU emptyV) =
        some (trCfg (some (Sum.inl tl10)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (b :: acc2) [] (List.replicate rem true) [] xs emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl10)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        Option.getD, cond_true, upd_tr6, upd_tr2, upd_tr4]
      rfl
    have htr := (RIn.single h1).trans (tr_checkLen_ok tag s1 xs (b :: acc2) rem hle')
    rw [List.replicate_succ]
    have hrev : xs.reverse ++ b :: acc2 = (b :: xs).reverse ++ acc2 := by
      simp [List.reverse_cons, List.append_assoc]
    have hsub : rem - xs.length = (rem + 1) - (b :: xs).length := by simp
    rw [hrev, hsub] at htr
    exact htr.mono (by simp only [List.length_cons]; omega)

private lemma tr_checkLen_fail (tag : Bool) (s1 : List Bool) :
    ∀ (rem : ℕ) (xs acc2 : List Bool),
      rem < xs.length →
      ∃ s2' s6',
        s2'.length + s6'.length = acc2.length + xs.length ∧
        RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
          (trCfg (some (Sum.inl tl10)) (M_U.initialState, M_V.initialState, tag, none)
            [] s1 acc2 [] (List.replicate rem true) [] xs emptyU emptyV)
          (some (trCfg (some (Sum.inl tl19)) (trInitVar M_U M_V)
            [] s1 s2' [] [] [] s6' emptyU emptyV))
          (xs.length + 1)
  | _, [], _, hlt => by simp at hlt
  | 0, b :: xs, acc2, _ => by
    refine ⟨b :: acc2, xs, by simp; omega, ?_⟩
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl10)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 acc2 [] [] [] (b :: xs) emptyU emptyV) =
        some (trCfg (some (Sum.inl tl19)) (trInitVar M_U M_V)
          [] s1 (b :: acc2) [] [] [] xs emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl10)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, List.head?_nil,
        List.tail_nil, Option.isSome, Option.getD, cond_true, cond_false, upd_tr6, upd_tr2, upd_tr4]
      rfl
    exact (RIn.single h1).mono (by simp)
  | rem + 1, b :: xs, acc2, hlt => by
    have hlt' : rem < xs.length := by simp at hlt; omega
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl10)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 acc2 [] (true :: List.replicate rem true) [] (b :: xs) emptyU emptyV) =
        some (trCfg (some (Sum.inl tl10)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (b :: acc2) [] (List.replicate rem true) [] xs emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl10)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        Option.getD, cond_true, upd_tr6, upd_tr2, upd_tr4]
      rfl
    obtain ⟨s2', s6', hlen, hrest⟩ := tr_checkLen_fail tag s1 rem xs (b :: acc2) hlt'
    rw [List.replicate_succ]
    refine ⟨s2', s6', by simp at hlen ⊢; omega, ((RIn.single h1).trans hrest).mono ?_⟩
    simp only [List.length_cons]; omega

private lemma tr_drain4 (tag : Bool) (s1 s2 s4 : List Bool) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl11)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 s2 [] s4 [] [] emptyU emptyV)
      (some (trCfg (some (Sum.inl tl12)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 s2 [] [] [] [] emptyU emptyV))
      (s4.length + 1) := by
  induction s4 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl11)) _ _) = _
    simp only [trProg, TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome,
      cond_false, upd_tr4]
    rfl
  | cons b s4 ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl11)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 s2 [] (b :: s4) [] [] emptyU emptyV) =
        some (trCfg (some (Sum.inl tl11)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 s2 [] s4 [] [] emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl11)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        cond_true, upd_tr4]
      rfl
    exact ((RIn.single h1).trans ih).mono (by simp only [List.length_cons]; omega)

private lemma tr_rev2to6 (tag : Bool) (s1 s2 acc6 : List Bool) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl12)) (M_U.initialState, M_V.initialState, tag, none)
        [] s1 s2 [] [] [] acc6 emptyU emptyV)
      (some (trCfg (some (Sum.inl (if tag then tl13 else tl16))) (trInitVar M_U M_V)
        [] s1 [] [] [] [] (s2.reverse ++ acc6) emptyU emptyV))
      (s2.length + 1) := by
  induction s2 generalizing acc6 with
  | nil =>
    cases tag <;> {
      refine RIn.single ?_
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl12)) _ _) = _
      simp only [trProg, List.reverse_nil, List.nil_append, TM2.stepAux, mkTRStk, List.head?_nil,
        List.tail_nil, Option.isSome, cond_false, cond_true, upd_tr2]
      rfl
    }
  | cons b s2 ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl12)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 (b :: s2) [] [] [] acc6 emptyU emptyV) =
        some (trCfg (some (Sum.inl tl12)) (M_U.initialState, M_V.initialState, tag, none)
          [] s1 s2 [] [] [] (b :: acc6) emptyU emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl12)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        Option.getD, cond_true, upd_tr2, upd_tr6]
      rfl
    have htr := (RIn.single h1).trans (ih (b :: acc6))
    have hrev : s2.reverse ++ b :: acc6 = (b :: s2).reverse ++ acc6 := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at htr
    exact htr.mono (by simp only [List.length_cons]; omega)

private lemma tr_pushPayU (s1 payRev : List Bool) (accU : List (M_U.Γ M_U.k₀)) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl13)) (trInitVar M_U M_V)
        [] s1 [] [] [] [] payRev (Function.update emptyU M_U.k₀ accU) emptyV)
      (some (trCfg (some (Sum.inl tl14)) (trInitVar M_U M_V)
        [] s1 [] [] [] [] []
        (Function.update emptyU M_U.k₀
          (eIn_U.symm false :: ((bitEncode payRev.reverse).map eIn_U.symm ++ accU)))
        emptyV))
      (payRev.length + 1) := by
  induction payRev generalizing accU with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl13)) _ _) = _
    simp only [trProg, List.reverse_nil, bitEncode_list_nil, List.map_nil, List.nil_append,
      TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome, cond_false,
      upd_tr6, upd_trU, Function.update_self, Function.update_idem]
    rfl
  | cons b pr ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl13)) (trInitVar M_U M_V)
          [] s1 [] [] [] [] (b :: pr) (Function.update emptyU M_U.k₀ accU) emptyV) =
        some (trCfg (some (Sum.inl tl13)) (trInitVar M_U M_V)
          [] s1 [] [] [] [] pr
          (Function.update emptyU M_U.k₀
            (eIn_U.symm true :: eIn_U.symm b :: eIn_U.symm false :: accU))
          emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl13)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        Option.getD, cond_true, upd_tr6, upd_trU, Function.update_self, Function.update_idem]
      rfl
    have htr := (RIn.single h1).trans
      (ih (eIn_U.symm true :: eIn_U.symm b :: eIn_U.symm false :: accU))
    have hbe : (bitEncode (b :: pr).reverse).map eIn_U.symm ++ accU =
        (bitEncode pr.reverse).map eIn_U.symm ++
          (eIn_U.symm true :: eIn_U.symm b :: eIn_U.symm false :: accU) := by
      rw [List.reverse_cons, bitEncode_list_append, List.map_append, List.append_assoc]
      rfl
    rw [← hbe] at htr
    exact htr.mono (by simp only [List.length_cons]; omega)

private lemma tr_pushZU (zRev : List Bool) (accU : List (M_U.Γ M_U.k₀)) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl14)) (trInitVar M_U M_V)
        [] zRev [] [] [] [] [] (Function.update emptyU M_U.k₀ accU) emptyV)
      (some (trCfg (some (Sum.inr (Sum.inl M_U.main))) (trInitVar M_U M_V)
        [] [] [] [] [] [] []
        (Function.update emptyU M_U.k₀
          (((bitEncode zRev.reverse).flatMap (fun b => [true, b])).map eIn_U.symm ++ accU))
        emptyV))
      (zRev.length + 1) := by
  induction zRev generalizing accU with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl14)) _ _) = _
    simp only [trProg, List.reverse_nil, bitEncode_list_nil, List.flatMap_nil, List.map_nil,
      List.nil_append, TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome,
      cond_false, upd_tr1]
    rfl
  | cons b zr ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl14)) (trInitVar M_U M_V)
          [] (b :: zr) [] [] [] [] [] (Function.update emptyU M_U.k₀ accU) emptyV) =
        some (trCfg (some (Sum.inl tl14)) (trInitVar M_U M_V)
          [] zr [] [] [] [] []
          (Function.update emptyU M_U.k₀
            (eIn_U.symm true :: eIn_U.symm true :: eIn_U.symm true ::
              eIn_U.symm b :: eIn_U.symm true :: eIn_U.symm false :: accU))
          emptyV) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl14)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        Option.getD, cond_true, upd_tr1, upd_trU, Function.update_self, Function.update_idem]
      rfl
    have htr := (RIn.single h1).trans
      (ih (eIn_U.symm true :: eIn_U.symm true :: eIn_U.symm true ::
            eIn_U.symm b :: eIn_U.symm true :: eIn_U.symm false :: accU))
    have hbe : (((bitEncode (b :: zr).reverse).flatMap (fun c => [true, c])).map eIn_U.symm) ++ accU =
        (((bitEncode zr.reverse).flatMap (fun c => [true, c])).map eIn_U.symm) ++
          (eIn_U.symm true :: eIn_U.symm true :: eIn_U.symm true ::
            eIn_U.symm b :: eIn_U.symm true :: eIn_U.symm false :: accU) := by
      rw [List.reverse_cons, bitEncode_list_append, List.flatMap_append, List.map_append,
        List.append_assoc]
      rfl
    rw [← hbe] at htr
    exact htr.mono (by simp only [List.length_cons]; omega)

private lemma tr_pushPayV (s1 payRev : List Bool) (accV : List (M_V.Γ M_V.k₀)) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl16)) (trInitVar M_U M_V)
        [] s1 [] [] [] [] payRev emptyU (Function.update emptyV M_V.k₀ accV))
      (some (trCfg (some (Sum.inl tl17)) (trInitVar M_U M_V)
        [] s1 [] [] [] [] [] emptyU
        (Function.update emptyV M_V.k₀
          (eIn_V.symm false :: ((bitEncode payRev.reverse).map eIn_V.symm ++ accV)))))
      (payRev.length + 1) := by
  induction payRev generalizing accV with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl16)) _ _) = _
    simp only [trProg, List.reverse_nil, bitEncode_list_nil, List.map_nil, List.nil_append,
      TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome, cond_false,
      upd_tr6, upd_trV, Function.update_self, Function.update_idem]
    rfl
  | cons b pr ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl16)) (trInitVar M_U M_V)
          [] s1 [] [] [] [] (b :: pr) emptyU (Function.update emptyV M_V.k₀ accV)) =
        some (trCfg (some (Sum.inl tl16)) (trInitVar M_U M_V)
          [] s1 [] [] [] [] pr emptyU
          (Function.update emptyV M_V.k₀
            (eIn_V.symm true :: eIn_V.symm b :: eIn_V.symm false :: accV))) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl16)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        Option.getD, cond_true, upd_tr6, upd_trV, Function.update_self, Function.update_idem]
      rfl
    have htr := (RIn.single h1).trans
      (ih (eIn_V.symm true :: eIn_V.symm b :: eIn_V.symm false :: accV))
    have hbe : (bitEncode (b :: pr).reverse).map eIn_V.symm ++ accV =
        (bitEncode pr.reverse).map eIn_V.symm ++
          (eIn_V.symm true :: eIn_V.symm b :: eIn_V.symm false :: accV) := by
      rw [List.reverse_cons, bitEncode_list_append, List.map_append, List.append_assoc]
      rfl
    rw [← hbe] at htr
    exact htr.mono (by simp only [List.length_cons]; omega)

private lemma tr_pushZV (zRev : List Bool) (accV : List (M_V.Γ M_V.k₀)) :
    RIn (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
      (trCfg (some (Sum.inl tl17)) (trInitVar M_U M_V)
        [] zRev [] [] [] [] [] emptyU (Function.update emptyV M_V.k₀ accV))
      (some (trCfg (some (Sum.inr (Sum.inr M_V.main))) (trInitVar M_U M_V)
        [] [] [] [] [] [] [] emptyU
        (Function.update emptyV M_V.k₀
          (((bitEncode zRev.reverse).flatMap (fun b => [true, b])).map eIn_V.symm ++ accV))))
      (zRev.length + 1) := by
  induction zRev generalizing accV with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl17)) _ _) = _
    simp only [trProg, List.reverse_nil, bitEncode_list_nil, List.flatMap_nil, List.map_nil,
      List.nil_append, TM2.stepAux, mkTRStk, List.head?_nil, List.tail_nil, Option.isSome,
      cond_false, upd_tr1]
    rfl
  | cons b zr ih =>
    have h1 : (trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q).step
        (trCfg (some (Sum.inl tl17)) (trInitVar M_U M_V)
          [] (b :: zr) [] [] [] [] [] emptyU (Function.update emptyV M_V.k₀ accV)) =
        some (trCfg (some (Sum.inl tl17)) (trInitVar M_U M_V)
          [] zr [] [] [] [] [] emptyU
          (Function.update emptyV M_V.k₀
            (eIn_V.symm true :: eIn_V.symm true :: eIn_V.symm true ::
              eIn_V.symm b :: eIn_V.symm true :: eIn_V.symm false :: accV))) := by
      change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl17)) _ _) = _
      simp only [trProg, TM2.stepAux, mkTRStk, List.head?_cons, List.tail_cons, Option.isSome,
        Option.getD, cond_true, upd_tr1, upd_trV, Function.update_self, Function.update_idem]
      rfl
    have htr := (RIn.single h1).trans
      (ih (eIn_V.symm true :: eIn_V.symm true :: eIn_V.symm true ::
            eIn_V.symm b :: eIn_V.symm true :: eIn_V.symm false :: accV))
    have hbe : (((bitEncode (b :: zr).reverse).flatMap (fun c => [true, c])).map eIn_V.symm) ++ accV =
        (((bitEncode zr.reverse).flatMap (fun c => [true, c])).map eIn_V.symm) ++
          (eIn_V.symm true :: eIn_V.symm true :: eIn_V.symm true ::
            eIn_V.symm b :: eIn_V.symm true :: eIn_V.symm false :: accV) := by
      rw [List.reverse_cons, bitEncode_list_append, List.flatMap_append, List.map_append,
        List.append_assoc]
      rfl
    rw [← hbe] at htr
    exact htr.mono (by simp only [List.length_cons]; omega)

end TRMachine

theorem isPolyTime_trRel {U V_no : List Bool × List Bool → Bool}
    (hU : IsPolyTime U) (hV : IsPolyTime V_no) (p q : Polynomial ℕ) :
    IsPolyTime (trRel U V_no p q) := by
  obtain ⟨DU⟩ := hU
  obtain ⟨DV⟩ := hV
  let M_U := DU.tm
  let M_V := DV.tm
  let eIn_U := DU.inputAlphabet
  let eOut_U := DU.outputAlphabet
  let eIn_V := DV.inputAlphabet
  let eOut_V := DV.outputAlphabet
  let TM := trTM M_U M_V eIn_U eOut_U eIn_V eOut_V p q
  let timePoly : Polynomial ℕ :=
    Polynomial.C 10 * Polynomial.X + Polynomial.C 30 +
      hornerTotalPoly (polyCoeffsRev p) 0 +
      hornerTotalPoly (polyCoeffsRev q) 0 + q + p + DU.time + DV.time
  have hout : ∀ zw : List Bool × List Bool,
      Nonempty (TM2OutputsInTime TM
        (List.map (Equiv.refl Bool).invFun (bitEncode zw))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode (trRel U V_no p q zw))))
        (timePoly.eval (bitEncode zw).length)) := by
    rintro ⟨z, w⟩
    have hinit : initList TM (bitEncode (z, w)) =
        trCfg (eIn_U := eIn_U) (eOut_U := eOut_U) (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q)
          (some (Sum.inl tl0)) (trInitVar M_U M_V)
          (delimit (bitEncode z) ++ bitEncode w) [] [] [] [] [] [] emptyU emptyV := by
      dsimp [initList, TM, trTM, trCfg, bitEncode_pair]
      congr 1; funext k
      rcases k with i | kU | kV
      · fin_cases i <;> rfl
      · rfl
      · rfl
    have s_uz := tr_unpackZ (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
      (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) z (bitEncode w) [] []
    simp only [List.append_nil] at s_uz
    have hrun_all : RIn TM.step (initList TM (bitEncode (z, w)))
        (some (haltList TM [trRel U V_no p q (z, w)]))
        (timePoly.eval (bitEncode (z, w)).length) := by
      rw [hinit]
      cases w with
      | nil =>
        have h1 : TM.step
            (trCfg (some (Sum.inl tl1)) (trInitVar M_U M_V)
              (bitEncode ([] : List Bool)) z.reverse (List.replicate z.length true)
              [] [] [] [] emptyU emptyV) =
            some (trCfg (some (Sum.inl tl19)) (trInitVar M_U M_V)
              [] z.reverse (List.replicate z.length true) [] [] [] [] emptyU emptyV) := by
          change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl1)) _ _) = _
          simp only [trProg, bitEncode_list_nil, TM2.stepAux, mkTRStk, List.head?_nil,
            List.tail_nil, Option.isSome, cond_false, upd_tr0]
          rfl
        have sab19 := tr_abort19 (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
          (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) z.reverse (List.replicate z.length true) []
        rw [List.length_reverse] at sab19
        have sab20 := tr_abort20 (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
          (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) (List.replicate z.length true) []
        simp only [List.length_replicate, List.length_nil] at sab20
        have hc := ((s_uz.trans (RIn.single h1)).trans sab19).trans sab20
        dsimp only [trRel]
        refine hc.mono ?_
        simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C, length_bitEncode_pair, List.length_nil]
        omega
      | cons tag payload =>
        have h1 : TM.step
            (trCfg (some (Sum.inl tl1)) (trInitVar M_U M_V)
              (bitEncode (tag :: payload)) z.reverse (List.replicate z.length true)
              [] [] [] [] emptyU emptyV) =
            some (trCfg (some (Sum.inl tl2)) (M_U.initialState, M_V.initialState, tag, none)
              (bitEncode payload) z.reverse (List.replicate z.length true)
              [] [] [] [] emptyU emptyV) := by
          change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl1)) _ _) = _
          simp only [trProg, bitEncode_list_cons, TM2.stepAux, mkTRStk, List.head?_cons,
            List.tail_cons, Option.isSome, Option.getD, cond_true, upd_tr0]
          rfl
        have s_up := tr_unpackPay (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
          (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag payload z.reverse
          (List.replicate z.length true) []
        rw [List.append_nil] at s_up
        let B_poly : Polynomial ℕ := if tag then p else q
        have s_hr := tr_hornerRun (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
          (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag z.reverse payload.reverse z.length
          (polyCoeffsRev B_poly) 0
        simp only [Polynomial.eval_zero, List.replicate_zero, hornerAcc_polyCoeffsRev] at s_hr
        have s_dn := tr_drainN (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
          (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag z.reverse
          (List.replicate z.length true) (List.replicate (B_poly.eval z.length) true) payload.reverse
        rw [List.length_replicate] at s_dn
        have spre := (((s_uz.trans (RIn.single h1)).trans s_up).trans s_hr).trans s_dn
        let N_in := (bitEncode (z, tag :: payload)).length
        have hz_le : z.length ≤ N_in := by
          dsimp [N_in]; rw [length_bitEncode_pair, List.length_cons]; omega
        have hpay_le : payload.length ≤ N_in := by
          dsimp [N_in]; rw [length_bitEncode_pair, List.length_cons]; omega
        have hpair_le : (bitEncode (z, payload)).length ≤ N_in := by
          dsimp [N_in]; rw [length_bitEncode_pair, length_bitEncode_pair, List.length_cons]; omega
        have hm_hx := poly_eval_mono (hornerTotalPoly (polyCoeffsRev p) 0) hz_le
        have hm_hq := poly_eval_mono (hornerTotalPoly (polyCoeffsRev q) 0) hz_le
        have hm_q := poly_eval_mono q hz_le
        have hm_p := poly_eval_mono p hz_le
        have hm_U := poly_eval_mono DU.time hpair_le
        have hm_V := poly_eval_mono DV.time hpair_le
        have hB_hr_le : (hornerTotalPoly (polyCoeffsRev B_poly) 0).eval z.length ≤
            (hornerTotalPoly (polyCoeffsRev p) 0).eval N_in +
              (hornerTotalPoly (polyCoeffsRev q) 0).eval N_in := by
          cases tag
          · change (hornerTotalPoly (polyCoeffsRev q) 0).eval z.length ≤ _; omega
          · change (hornerTotalPoly (polyCoeffsRev p) 0).eval z.length ≤ _; omega
        by_cases hlen_ok : payload.length ≤ B_poly.eval z.length
        · have hpr_ok : payload.reverse.length ≤ B_poly.eval z.length := by
            rwa [List.length_reverse]
          have s_chk := tr_checkLen_ok (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
            (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag z.reverse payload.reverse []
            (B_poly.eval z.length) hpr_ok
          rw [List.reverse_reverse, List.append_nil, List.length_reverse] at s_chk
          have s_d4 := tr_drain4 (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
            (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag z.reverse payload
            (List.replicate (B_poly.eval z.length - payload.length) true)
          rw [List.length_replicate] at s_d4
          have s_r26 := tr_rev2to6 (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
            (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) tag z.reverse payload []
          rw [List.append_nil] at s_r26
          have smid := ((spre.trans s_chk).trans s_d4).trans s_r26
          have hB_val_le : B_poly.eval z.length ≤ p.eval N_in + q.eval N_in := by
            cases tag
            · dsimp [B_poly]; omega
            · dsimp [B_poly]; omega
          cases tag with
          | true =>
            have hlen_z : payload.length ≤ p.eval z.length := by
              simpa [B_poly] using hlen_ok
            have htr_val : trRel U V_no p q (z, true :: payload) = U (z, payload) := by
              simp [trRel, hlen_z]
            rw [htr_val]
            have hemp_u : emptyU (M_U := M_U) = Function.update emptyU M_U.k₀ [] := by
              funext k; by_cases hk : k = M_U.k₀
              · subst hk; simp [emptyU]
              · simp [emptyU, hk]
            have s_pu := tr_pushPayU (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
              (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) z.reverse payload.reverse []
            rw [ ← hemp_u, List.reverse_reverse, List.append_nil, List.length_reverse] at s_pu
            have s_zu := tr_pushZU (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
              (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) z.reverse
              (eIn_U.symm false :: (bitEncode payload).map eIn_U.symm)
            rw [List.reverse_reverse, List.length_reverse] at s_zu
            have hinpU_eq : (((bitEncode z).flatMap (fun b => [true, b])).map eIn_U.symm ++
                (eIn_U.symm false :: (bitEncode payload).map eIn_U.symm)) =
                (bitEncode (z, payload)).map eIn_U.invFun := by
              rw [bitEncode_pair, delimit_eq_flatMap (bitEncode z), List.append_assoc,
                List.singleton_append, List.map_append, List.map_cons]
              rfl
            have hstk_initU : Function.update (emptyU (M_U := M_U)) M_U.k₀
                ((bitEncode (z, payload)).map eIn_U.invFun) =
                (initList M_U ((bitEncode (z, payload)).map eIn_U.invFun)).stk := by
              funext k; by_cases hk : k = M_U.k₀
              · subst hk; simp [initList]
              · simp [initList, hk, emptyU]
            rw [hinpU_eq, hstk_initU] at s_zu
            rcases DU.outputsFun (z, payload) with ⟨⟨nU, hevalU⟩, hnU_le⟩
            change nU ≤ DU.time.eval (bitEncode (z, payload)).length at hnU_le
            have hsimU := sim_MU (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
              (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) nU
              (initList M_U ((bitEncode (z, payload)).map eIn_U.invFun))
              (haltList M_U ((bitEncode (U (z, payload))).map eOut_U.invFun)) hevalU
            have hstep15 : TM.step (embedU (eIn_U := eIn_U) (eOut_U := eOut_U) (eIn_V := eIn_V)
                (eOut_V := eOut_V) (p := p) (q := q)
                (haltList M_U ((bitEncode (U (z, payload))).map eOut_U.invFun))) =
                some (haltList TM [U (z, payload)]) := by
              change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl15)) _ _) = _
              have hhk1 : (haltList M_U [eOut_U.symm (U (z, payload))]).stk M_U.k₁ =
                  [eOut_U.symm (U (z, payload))] := by simp [haltList]
              have hupd_emp : Function.update
                  (haltList M_U [eOut_U.symm (U (z, payload))]).stk M_U.k₁ [] = emptyU := by
                funext k; by_cases hk : k = M_U.k₁
                · subst hk; simp [emptyU]
                · simp [haltList, hk, emptyU]
              dsimp only [embedU, bitEncode_bool, List.map, Equiv.invFun_as_coe]
              simp only [trProg, TM2.stepAux, mkTRStk, hhk1, List.head?_cons, List.tail_cons,
                Option.map_some, Equiv.apply_symm_apply, Option.getD_some, upd_trU, hupd_emp,
                upd_tr0]
              exact congr_arg some (mkTRStk_halt (U (z, payload)))
            have s_all := (((smid.trans s_pu).trans s_zu).trans hsimU).trans (RIn.single hstep15)
            refine s_all.mono ?_
            dsimp only [N_in] at hz_le hpay_le hpair_le hm_hx hm_hq hm_q hm_p hm_U hm_V hB_hr_le hB_val_le
            simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C]
            omega
          | false =>
            have hlen_q : payload.length ≤ q.eval z.length := by
              simpa [B_poly] using hlen_ok
            have htr_val : trRel U V_no p q (z, false :: payload) = V_no (z, payload) := by
              simp [trRel, hlen_q]
            rw [htr_val]
            have hemp_v : emptyV (M_V := M_V) = Function.update emptyV M_V.k₀ [] := by
              funext k; by_cases hk : k = M_V.k₀
              · subst hk; simp [emptyV]
              · simp [emptyV, hk]
            have s_pv := tr_pushPayV (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
              (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) z.reverse payload.reverse []
            rw [← hemp_v, List.reverse_reverse, List.append_nil, List.length_reverse] at s_pv
            have s_zv := tr_pushZV (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
              (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) z.reverse
              (eIn_V.symm false :: (bitEncode payload).map eIn_V.symm)
            rw [List.reverse_reverse, List.length_reverse] at s_zv
            have hinpV_eq : (((bitEncode z).flatMap (fun b => [true, b])).map eIn_V.symm ++
                (eIn_V.symm false :: (bitEncode payload).map eIn_V.symm)) =
                (bitEncode (z, payload)).map eIn_V.invFun := by
              rw [bitEncode_pair, delimit_eq_flatMap (bitEncode z), List.append_assoc,
                List.singleton_append, List.map_append, List.map_cons]
              rfl
            have hstk_initV : Function.update (emptyV (M_V := M_V)) M_V.k₀
                ((bitEncode (z, payload)).map eIn_V.invFun) =
                (initList M_V ((bitEncode (z, payload)).map eIn_V.invFun)).stk := by
              funext k; by_cases hk : k = M_V.k₀
              · subst hk; simp [initList]
              · simp [initList, hk, emptyV]
            rw [hinpV_eq, hstk_initV] at s_zv
            rcases DV.outputsFun (z, payload) with ⟨⟨nV, hevalV⟩, hnV_le⟩
            change nV ≤ DV.time.eval (bitEncode (z, payload)).length at hnV_le
            have hsimV := sim_MV (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
              (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) nV
              (initList M_V ((bitEncode (z, payload)).map eIn_V.invFun))
              (haltList M_V ((bitEncode (V_no (z, payload))).map eOut_V.invFun)) hevalV
            have hstep18 : TM.step (embedV (eIn_U := eIn_U) (eOut_U := eOut_U) (eIn_V := eIn_V)
                (eOut_V := eOut_V) (p := p) (q := q)
                (haltList M_V ((bitEncode (V_no (z, payload))).map eOut_V.invFun))) =
                some (haltList TM [V_no (z, payload)]) := by
              change some (TM2.stepAux (trProg M_U M_V eIn_U eOut_U eIn_V eOut_V p q (Sum.inl tl18)) _ _) = _
              have hhk1 : (haltList M_V [eOut_V.symm (V_no (z, payload))]).stk M_V.k₁ =
                  [eOut_V.symm (V_no (z, payload))] := by simp [haltList]
              have hupd_emp : Function.update
                  (haltList M_V [eOut_V.symm (V_no (z, payload))]).stk M_V.k₁ [] = emptyV := by
                funext k; by_cases hk : k = M_V.k₁
                · subst hk; simp [emptyV]
                · simp [haltList, hk, emptyV]
              dsimp only [embedV, bitEncode_bool, List.map, Equiv.invFun_as_coe]
              simp only [trProg, TM2.stepAux, mkTRStk, hhk1, List.head?_cons, List.tail_cons,
                Option.map_some, Equiv.apply_symm_apply, Option.getD_some, upd_trV, hupd_emp,
                upd_tr0]
              exact congr_arg some (mkTRStk_halt (V_no (z, payload)))
            have s_all := (((smid.trans s_pv).trans s_zv).trans hsimV).trans (RIn.single hstep18)
            refine s_all.mono ?_
            dsimp only [N_in] at hz_le hpay_le hpair_le hm_hx hm_hq hm_q hm_p hm_U hm_V hB_hr_le hB_val_le
            simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C]
            omega
        · have hlt : B_poly.eval z.length < payload.reverse.length := by
            rw [List.length_reverse]; omega
          obtain ⟨s2', s6', hlen26, s_fail⟩ := tr_checkLen_fail (M_U := M_U) (M_V := M_V)
            (eIn_U := eIn_U) (eOut_U := eOut_U) (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q)
            tag z.reverse (B_poly.eval z.length) payload.reverse [] hlt
          rw [List.length_nil, Nat.zero_add, List.length_reverse] at hlen26
          rw [List.length_reverse] at s_fail
          have sab19 := tr_abort19 (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
            (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) z.reverse s2' s6'
          rw [List.length_reverse] at sab19
          have sab20 := tr_abort20 (M_U := M_U) (M_V := M_V) (eIn_U := eIn_U) (eOut_U := eOut_U)
            (eIn_V := eIn_V) (eOut_V := eOut_V) (p := p) (q := q) s2' s6'
          have htr_false : trRel U V_no p q (z, tag :: payload) = false := by
            cases tag
            · have hnq : ¬ (payload.length ≤ q.eval z.length) := by simpa [B_poly] using hlen_ok
              simp [trRel, hnq]
            · have hnz : ¬ (payload.length ≤ p.eval z.length) := by simpa [B_poly] using hlen_ok
              simp [trRel, hnz]
          rw [htr_false]
          have s_all := ((spre.trans s_fail).trans sab19).trans sab20
          refine s_all.mono ?_
          dsimp only [N_in] at hz_le hpay_le hpair_le hm_hx hm_hq hm_q hm_p hm_U hm_V hB_hr_le
          simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_C]
          omega
    obtain ⟨steps, hsteps, heval⟩ := hrun_all
    have heval' : (flip bind TM.step)^[steps]
        (some (initList TM (List.map (Equiv.refl Bool).invFun (bitEncode (z, w))))) =
        Option.map (haltList TM)
          (some (List.map (Equiv.refl Bool).invFun (bitEncode (trRel U V_no p q (z, w))))) :=
      ((congrArg (fun l : List Bool => (flip bind TM.step)^[steps] (some (initList TM l)))
        (List.map_id (bitEncode (z, w)))).trans heval).trans
        (congrArg (fun l : List Bool => some (haltList TM l))
          (List.map_id [trRel U V_no p q (z, w)]).symm)
    exact ⟨⟨⟨steps, heval'⟩, hsteps⟩⟩
  exact ⟨{
    tm := TM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun zw => Classical.choice (hout zw)
  }⟩

end

end NPcoNPR11H3

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R11.H3 := by
  intro V V' p p' hV hV'
  have h := NPcoNPR11H3.isPolyTime_trRel hV hV' p p'
  convert h using 2 with xw
  rcases xw with ⟨x, _ | ⟨b, w⟩⟩
  · rfl
  · cases b <;> rfl
