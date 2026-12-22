import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2
import Mathlib

/-!
# Reduction of Weak One-Way Function Existence to Prime-Product Factoring Hardness

Formalizes Goldreich (Foundations of Cryptography, Vol. 1, Proposition 2.3.1) on Mathlib's
`TM2ComputableInPolyTime` model:

* `H1`: Balanced integer multiplication `fMult(x) = encodeNat (a * b)` (returning `[]` when
  `a < 2` or `b < 2`, where `a, b` are the little-endian values of the two `|x|/2`-bit halves)
  is computable in polynomial time by a `TM2` machine.
* `H2`: Average-case hardness of factoring products `p * q` of two uniform primes `p, q < 2^m`:
  there exists `e : ℕ` such that every uniform probabilistic polynomial-time `TM2` factoring
  algorithm fails to produce a nontrivial divisor of `p * q` with probability at least `1 / m^e`
  for all sufficiently large `m`.
* `main`: Proves `H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H1` using:
  1. Chebyshev's elementary prime-density lower bound `2 * m * π(2^m) ≥ 2^m` (for `m ≥ 4`) via
     `Nat.centralBinom`,
  2. Explicit polynomial-time `TM2` composition and wrappers (`doublePrefix` and `firstHalf`)
     converting any weak-OWF inverter for `fMult` into factoring algorithms for even and odd `n`,
  3. Exact finite counting on prime-product fibers inside `(Fin n → Bool) × (Fin (coins.eval n) → Bool)`.
-/

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1
-- Credit: @Zauberio

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2

open ComplexityTheory Turing StateTransition
open Turing.TM2.Stmt

private lemma two_mul_le_two_pow (m : ℕ) (hm : 4 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have h1 := ih hk
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      omega
    · have : k = 3 := by omega
      subst this
      decide

private lemma not_prime_two_pow {m : ℕ} (hm : 2 ≤ m) : ¬ Nat.Prime (2 ^ m) := by
  intro hp
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h
  · omega
  · have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega

private lemma chebyshev_prime_density (m : ℕ) (hm : 4 ≤ m) :
    2 ^ m ≤ 2 * m * ((Finset.range (2 ^ m)).filter Nat.Prime).card := by
  set k : ℕ := 2 ^ (m - 1)
  have h2k : 2 * k = 2 ^ m := by
    have hm1 : (m - 1) + 1 = m := by omega
    calc 2 * k = 2 ^ (m - 1) * 2 := by rw [mul_comm]
      _ = 2 ^ ((m - 1) + 1) := (Nat.pow_succ 2 (m - 1)).symm
      _ = 2 ^ m := by rw [hm1]
  have hk4 : 4 ≤ k := by
    change 4 ≤ 2 ^ (m - 1)
    calc 4 ≤ 2 ^ 3 := by decide
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4k : 4 ^ k = 2 ^ (2 ^ m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul, h2k]
  have hlow : 2 ^ (2 ^ m) < k * k.centralBinom := by
    rw [← h4k]
    exact Nat.four_pow_lt_mul_centralBinom k hk4
  set P : Finset ℕ := (Finset.range (2 ^ m)).filter Nat.Prime
  have hprod_eq : k.centralBinom = ∏ p ∈ P, p ^ k.centralBinom.factorization p := by
    have hfull : k.centralBinom = ∏ p ∈ Finset.range (2 ^ m), p ^ k.centralBinom.factorization p := by
      have h0 := k.prod_pow_factorization_centralBinom.symm
      rw [h2k, Finset.prod_range_succ] at h0
      have hnotp : ¬ Nat.Prime (2 ^ m) := not_prime_two_pow (by omega)
      rw [Nat.factorization_eq_zero_of_not_prime k.centralBinom hnotp, pow_zero, mul_one] at h0
      exact h0
    conv_lhs => rw [hfull]
    symm
    change ∏ p ∈ (Finset.range (2 ^ m)).filter Nat.Prime, p ^ k.centralBinom.factorization p = _
    refine Finset.prod_filter_of_ne fun p _ hne => ?_
    by_contra hnp
    apply hne
    rw [Nat.factorization_eq_zero_of_not_prime k.centralBinom hnp, pow_zero]
  have hcb_le : k.centralBinom ≤ (2 ^ m) ^ P.card := by
    rw [hprod_eq]
    have hterm : ∀ p ∈ P, p ^ k.centralBinom.factorization p ≤ 2 ^ m := by
      intro p _
      rw [Nat.centralBinom_eq_two_mul_choose, ← h2k]
      exact Nat.pow_factorization_choose_le (by omega)
    exact (Finset.prod_le_prod' hterm).trans (by rw [Finset.prod_const])
  have hpow_lt : 2 ^ (2 ^ m) < 2 ^ (m - 1 + m * P.card) := by
    calc 2 ^ (2 ^ m) < k * k.centralBinom := hlow
      _ ≤ k * (2 ^ m) ^ P.card := Nat.mul_le_mul_left k hcb_le
      _ = 2 ^ (m - 1) * 2 ^ (m * P.card) := by rw [← Nat.pow_mul]
      _ = 2 ^ (m - 1 + m * P.card) := (Nat.pow_add 2 _ _).symm
  have hexp : 2 ^ m < m - 1 + m * P.card :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
  have h2m : 2 * m ≤ 2 ^ m := two_mul_le_two_pow m hm
  have hmul : 2 * m * P.card = 2 * (m * P.card) := by ring
  omega

private lemma val_ofFn_testBit (m : ℕ) :
    ∀ a : ℕ, a < 2 ^ m →
      List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
        (List.ofFn (fun i : Fin m => a.testBit i.val)) = a := by
  induction m with
  | zero =>
    intro a ha
    have : a = 0 := by omega
    subst this
    rfl
  | succ m ih =>
    intro a ha
    rw [List.ofFn_succ, List.foldr_cons]
    have hshift : (fun i : Fin m => a.testBit (Fin.succ i).val) =
        (fun i : Fin m => (a / 2).testBit i.val) := by
      funext i
      exact Nat.testBit_succ a i.val
    rw [hshift]
    have hdiv : a / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at ha
      omega
    rw [ih (a / 2) hdiv]
    simp only [Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private lemma factor_fail_imp_inv_fail (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (w : List Bool)
    (hfail : let d := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (w.take (w.length / 2))
      ¬ (1 < d ∧ d < p * q ∧ d ∣ p * q)) :
    (let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
     let m := w.length / 2
     let a := val (w.take m)
     let b := val ((w.drop m).take m)
     if 2 ≤ a ∧ 2 ≤ b then Computability.encodeNat (a * b) else []) ≠
      Computability.encodeNat (p * q) := by
  dsimp only at hfail ⊢
  intro heq
  set val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  set a := val (w.take (w.length / 2))
  set b := val ((w.drop (w.length / 2)).take (w.length / 2))
  by_cases hab : 2 ≤ a ∧ 2 ≤ b
  · rw [if_pos hab] at heq
    have hmul : a * b = p * q := by
      have hdec := congrArg Computability.decodeNat heq
      simpa [Computability.decode_encodeNat] using hdec
    apply hfail
    refine ⟨by omega, ?_, ⟨b, hmul.symm⟩⟩
    rw [← hmul]
    have ha0 : 0 < a := by omega
    nlinarith [hab.2]
  · rw [if_neg hab] at heq
    have hdec := congrArg Computability.decodeNat heq
    simp only [Computability.decode_encodeNat] at hdec
    have hzero : Computability.decodeNat [] = 0 := rfl
    rw [hzero] at hdec
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    nlinarith

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma evals_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : Nonempty (EvalsToInTime f a b m)) (hle : m ≤ m') :
    Nonempty (EvalsToInTime f a b m') :=
  h.map fun e => ⟨e.toEvalsTo, e.steps_le_m.trans hle⟩

private lemma evals_step_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hstep : f a = some b) (hrest : Nonempty (EvalsToInTime f b c m)) :
    Nonempty (EvalsToInTime f a c (m + 1)) :=
  hrest.map fun e =>
    ⟨⟨e.steps + 1, by
      rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from hstep]
      exact e.evals_in_steps⟩, Nat.add_le_add_right e.steps_le_m 1⟩

private lemma evals_one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    Nonempty (EvalsToInTime f a (some b) 1) :=
  ⟨⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩⟩

private lemma evals_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : Nonempty (EvalsToInTime f a (some b) m₁)) (h₂ : Nonempty (EvalsToInTime f b c m₂)) :
    Nonempty (EvalsToInTime f a c (m₁ + m₂)) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact evals_mono ⟨EvalsToInTime.trans f m₁ m₂ a b c e₁ e₂⟩ (by omega)

private lemma tm2_comp_poly {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  refine ⟨?_⟩
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  letI : Fintype hf.tm.K := hf.tm.kFin
  letI : Fintype hg.tm.K := hg.tm.kFin
  letI : Fintype hf.tm.Λ := hf.tm.ΛFin
  letI : Fintype hg.tm.Λ := hg.tm.ΛFin
  letI : Fintype hf.tm.σ := hf.tm.σFin
  letI : Fintype hg.tm.σ := hg.tm.σFin
  let stmtMaxPush : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ → ℕ :=
    TM2.Stmt.rec
      (motive := fun _ => ℕ)
      (fun _ _ _ n => n + 1)
      (fun _ _ _ n => n)
      (fun _ _ _ n => n)
      (fun _ _ n => n)
      (fun _ _ _ n₁ n₂ => max n₁ n₂)
      (fun _ => 0)
      0
  have hstepAux_len : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ)
      (v : hf.tm.σ) (S : ∀ k, List (hf.tm.Γ k)) (k : hf.tm.K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
    intro q
    induction q with
    | push k' fn q ih =>
      intro v S k
      have h := ih v (Function.update S k' (fn v :: S k')) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
      · simp only [Function.update_of_ne hk] at h; omega
    | peek k' fn q ih =>
      intro v S k
      exact ih (fn v (S k').head?) S k
    | pop k' fn q ih =>
      intro v S k
      have h := ih (fn v (S k').head?) (Function.update S k' (S k').tail) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
      · simp only [Function.update_of_ne hk] at h; exact h
    | load fn q ih =>
      intro v S k
      exact ih (fn v) S k
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro v S k
      dsimp only [TM2.stepAux, stmtMaxPush]
      cases fn v
      · exact (ih₂ v S k).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · exact (ih₁ v S k).trans (Nat.add_le_add_left (le_max_left _ _) _)
    | goto fn =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
    | halt =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
  let maxP : ℕ := Finset.univ.sup fun l : hf.tm.Λ => stmtMaxPush (hf.tm.m l)
  have hiter_len : ∀ (steps : ℕ) {c c' : hf.tm.Cfg},
      (flip bind hf.tm.step)^[steps] (some c) = some c' →
      ∀ k : hf.tm.K, (c'.stk k).length ≤ (c.stk k).length + maxP * steps := by
    intro steps
    induction steps with
    | zero =>
      intro c c' h k
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
    | succ n ih =>
      intro c c' h k
      rw [Function.iterate_succ_apply] at h
      cases hs : hf.tm.step c with
      | none =>
        have : flip bind hf.tm.step (some c) = none := hs
        rw [this, iterate_none] at h; cases h
      | some c1 =>
        have : flip bind hf.tm.step (some c) = some c1 := hs
        rw [this] at h
        have hstep1 : (c1.stk k).length ≤ (c.stk k).length + maxP := by
          cases c with
          | mk l v S =>
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hs
            | some l =>
              simp only [FinTM2.step, TM2.step] at hs
              injection hs with hs
              subst hs
              have h1 := hstepAux_len (hf.tm.m l) v S k
              have h2 : stmtMaxPush (hf.tm.m l) ≤ maxP :=
                Finset.le_sup (f := fun l' : hf.tm.Λ => stmtMaxPush (hf.tm.m l')) (Finset.mem_univ l)
              dsimp only
              omega
        have h2 := ih h k
        have hmul : maxP * (n + 1) = maxP * n + maxP := by ring
        omega
  let outPoly : Polynomial ℕ := Polynomial.X + Polynomial.C maxP * hf.time
  have hout_len : ∀ a : α, (eb (f a)).length ≤ outPoly.eval (ea a).length := by
    intro a
    have h := hf.outputsFun a
    have hlen := hiter_len h.steps h.evals_in_steps hf.tm.k₁
    have hout : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk hf.tm.k₁).length =
        (eb (f a)).length := by
      simp [haltList]
    have hin_all : ∀ k : hf.tm.K,
        ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk k).length ≤
          (ea a).length := by
      intro k
      unfold initList; dsimp only
      split_ifs with hk
      · subst hk; simp
      · simp
    have hin := hin_all hf.tm.k₁
    rw [hout] at hlen
    have hmul : maxP * h.steps ≤ maxP * hf.time.eval (ea a).length :=
      Nat.mul_le_mul_left _ h.steps_le_m
    simp only [outPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  let comb : (Unit → List βΓ) → (∀ k, List (hg.tm.Γ k)) → (∀ k, List (hf.tm.Γ k)) →
      ∀ k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K,
        List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁) :=
    fun Su S₂ S₁ k => match k with
      | Sum.inl (Sum.inl u) => Su u
      | Sum.inl (Sum.inr k₂) => S₂ k₂
      | Sum.inr k₁ => S₁ k₁
  have hcomb_u : ∀ Su S₂ S₁, comb Su S₂ S₁ (Sum.inl (Sum.inl ())) = Su () := fun _ _ _ => rfl
  have hcomb_2 : ∀ Su S₂ S₁ (k₂ : hg.tm.K), comb Su S₂ S₁ (Sum.inl (Sum.inr k₂)) = S₂ k₂ := fun _ _ _ _ => rfl
  have hcomb_1 : ∀ Su S₂ S₁ (k₁ : hf.tm.K), comb Su S₂ S₁ (Sum.inr k₁) = S₁ k₁ := fun _ _ _ _ => rfl
  have hupd_u : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (v : List βΓ),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inl ())) v =
        comb (fun _ => v) S₂ S₁ := by
    intro d Su S₂ S₁ v; funext k
    rcases k with (u | k₂) | k₁
    · cases u; rw [@Function.update_self _ _ d]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
  have hupd_2 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₂ : hg.tm.K) (v : List (hg.tm.Γ k₂)),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v =
        comb Su (Function.update S₂ k₂ v) S₁ := by
    intro d Su S₂ S₁ k₂ v; funext k
    rcases k with (u | k₂') | k₁
    · cases u; rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · by_cases h : k₂' = k₂
      · subst h
        have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂')) v (Sum.inl (Sum.inr k₂')) = v :=
          @Function.update_self _ _ d (Sum.inl (Sum.inr k₂')) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_self k₂' v S₂).symm
      · have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v (Sum.inl (Sum.inr k₂')) =
            comb Su S₂ S₁ (Sum.inl (Sum.inr k₂')) :=
          @Function.update_of_ne _ _ d (Sum.inl (Sum.inr k₂')) (Sum.inl (Sum.inr k₂)) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₂).symm
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
  have hupd_1 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₁ : hf.tm.K) (v : List (hf.tm.Γ k₁)),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inr k₁) v =
        comb Su S₂ (Function.update S₁ k₁ v) := by
    intro d Su S₂ S₁ k₁ v; funext k
    rcases k with (u | k₂) | k₁'
    · cases u; rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · by_cases h : k₁' = k₁
      · subst h
        have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inr k₁') v (Sum.inr k₁') = v :=
          @Function.update_self _ _ d (Sum.inr k₁') v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_self k₁' v S₁).symm
      · have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inr k₁) v (Sum.inr k₁') =
            comb Su S₂ S₁ (Sum.inr k₁') :=
          @Function.update_of_ne _ _ d (Sum.inr k₁') (Sum.inr k₁) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₁).symm
  let lift1 : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inr k) (fun s => fn s.2) r)
      (fun k fn _ r => peek (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun k fn _ r => pop (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun fn _ r => load (fun s => (s.1, fn s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inl (fn s.2)))
      (goto (fun _ => Sum.inr (Sum.inl false)))
  let lift2 : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inl (Sum.inr k)) (fun s => fn s.1.2) r)
      (fun k fn _ r => peek (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun k fn _ r => pop (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun fn _ r => load (fun s => ((s.1.1, fn s.1.2), s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.1.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inr (Sum.inr (fn s.1.2))))
      (load (fun s => ((none, s.1.2), s.2)) halt)
  have hstep1 : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ) (vc : Option βΓ × hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift1 q) (vc, v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₁ S₁
        ⟨some ((res.l.map Sum.inl).getD (Sum.inr (Sum.inl false))), (vc, res.var), comb Su S₂ res.stk⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]; exact ih vc v₁ Su S₂ _
    | peek k fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁ (S₁ k).head?) Su S₂ S₁
    | pop k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]
      exact ih vc (fn v₁ (S₁ k).head?) Su S₂ _
    | load fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁) Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]
      cases fn v₁
      · exact ih₂ vc v₁ Su S₂ S₁
      · exact ih₁ vc v₁ Su S₂ S₁
    | goto fn => intro vc v₁ Su S₂ S₁; rfl
    | halt => intro vc v₁ Su S₂ S₁; rfl
  have hstep2 : ∀ (q : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift2 q) ((b, v₂), v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₂ S₂
        ⟨res.l.map (fun l => Sum.inr (Sum.inr l)),
         ((if res.l.isSome then b else none, res.var), v₁),
         comb Su res.stk S₁⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]; exact ih b v₂ v₁ Su _ S₁
    | peek k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂ (S₂ k).head?) v₁ Su S₂ S₁
    | pop k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]
      exact ih b (fn v₂ (S₂ k).head?) v₁ Su _ S₁
    | load fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂) v₁ Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]
      cases fn v₂
      · exact ih₂ b v₂ v₁ Su S₂ S₁
      · exact ih₁ b v₂ v₁ Su S₂ S₁
    | goto fn => intro b v₂ v₁ Su S₂ S₁; rfl
    | halt => intro b v₂ v₁ Su S₂ S₁; rfl
  let prog : (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ)
    | Sum.inl l₁ => lift1 (hf.tm.m l₁)
    | Sum.inr (Sum.inl false) =>
      pop (Sum.inr hf.tm.k₁) (fun s o => ((o.map hf.outputAlphabet, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inl ())) (fun s => s.1.1.getD default) <| goto (fun _ => Sum.inr (Sum.inl false)))
          (goto (fun _ => Sum.inr (Sum.inl true)))
    | Sum.inr (Sum.inl true) =>
      pop (Sum.inl (Sum.inl ())) (fun s o => ((o, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inr hg.tm.k₀)) (fun s => hg.inputAlphabet.invFun (s.1.1.getD default)) <|
            goto (fun _ => Sum.inr (Sum.inl true)))
          (goto (fun _ => Sum.inr (Sum.inr hg.tm.main)))
    | Sum.inr (Sum.inr l₂) => lift2 (hg.tm.m l₂)
  have hrun1 : ∀ (steps : ℕ) (vc : Option βΓ × hg.tm.σ) Su S₂ (l : hf.tm.Λ) (v v_end : hf.tm.σ)
      (S S_end : ∀ k, List (hf.tm.Γ k)),
      (flip bind hf.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (vc, v_end), comb Su S₂ S_end⟩ := by
    intro steps
    induction steps with
    | zero => intro vc Su S₂ l v v_end S S_end heq; simp only [Function.iterate_zero_apply] at heq; cases heq
    | succ k ih =>
      intro vc Su S₂ l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hf.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hf.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
          some (TM2.stepAux (lift1 (hf.tm.m l)) (vc, v) (comb Su S₂ S)) := rfl
      rw [hhost, hstep1]
      cases hres : TM2.stepAux (hf.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hf.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hf.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l1 =>
          simp only [Option.map_some, Option.getD_some]
          exact ih vc Su S₂ l1 v' v_end S' S_end heq
  have hrun2 : ∀ (steps : ℕ) (b : Option βΓ) (v₁ : hf.tm.σ) Su S₁ (l : hg.tm.Λ) (v v_end : hg.tm.σ)
      (S S_end : ∀ k, List (hg.tm.Γ k)),
      (flip bind hg.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
        some ⟨none, ((none, v_end), v₁), comb Su S_end S₁⟩ := by
    intro steps
    induction steps with
    | zero => intro b v₁ Su S₁ l v v_end S S_end heq; simp only [Function.iterate_zero_apply] at heq; cases heq
    | succ k ih =>
      intro b v₁ Su S₁ l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hg.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hg.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
          some (TM2.stepAux (lift2 (hg.tm.m l)) ((b, v), v₁) (comb Su S S₁)) := rfl
      rw [hhost, hstep2]
      cases hres : TM2.stepAux (hg.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hg.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hg.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l2 =>
          simp only [Option.map_some, Option.isSome_some, ↓reduceIte]
          exact ih b v₁ Su S₁ l2 v' v_end S' S_end heq
  let s1 : ∀ (l : List (hf.tm.Γ hf.tm.k₁)) (k : hf.tm.K), List (hf.tm.Γ k) :=
    fun l k => if h : k = hf.tm.k₁ then h ▸ l else []
  let s2 : ∀ (l : List (hg.tm.Γ hg.tm.k₀)) (k : hg.tm.K), List (hg.tm.Γ k) :=
    fun l k => if h : k = hg.tm.k₀ then h ▸ l else []
  have hrev : ∀ (xs : List (hf.tm.Γ hf.tm.k₁)) (acc : List βΓ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁), comb (fun _ => acc) (fun _ => []) (s1 xs)⟩
        (some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
          comb (fun _ => (xs.map hf.outputAlphabet).reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
            comb (fun _ => acc) (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs10 : s1 [] hf.tm.k₁ = [] := by simp [s1]
        rw [hs10]
        simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
        rw [hupd_1 _]
        have hs1_eq : Function.update (s1 []) hf.tm.k₁ [] = fun _ => [] := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        rw [hs1_eq]
      simpa using evals_one hst
    | cons x xs ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 (x :: xs))⟩ =
          some ⟨some (Sum.inr (Sum.inl false)), ((some (hf.outputAlphabet x), v₂), v₁),
            comb (fun _ => hf.outputAlphabet x :: acc) (fun _ => []) (s1 xs)⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs1c : s1 (x :: xs) hf.tm.k₁ = x :: xs := by simp [s1]
        rw [hs1c]
        simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
          Option.getD_some]
        rw [hupd_1 _, hupd_u _]
        have hs1_eq : Function.update (s1 (x :: xs)) hf.tm.k₁ xs = s1 xs := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update, s1]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        rw [hs1_eq]
      have hrest := ih (hf.outputAlphabet x :: acc) (some (hf.outputAlphabet x)) v₂ v₁
      have hcat : (xs.map hf.outputAlphabet).reverse ++ hf.outputAlphabet x :: acc =
          ((x :: xs).map hf.outputAlphabet).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  have hcopy : ∀ (ys : List βΓ) (acc : List (hg.tm.Γ hg.tm.k₀)) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁), comb (fun _ => ys) (s2 acc) (fun _ => [])⟩
        (some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
          comb (fun _ => []) (s2 ((ys.map hg.inputAlphabet.invFun).reverse ++ acc)) (fun _ => [])⟩)
        (ys.length + 1)) := by
    intro ys
    induction ys with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => []) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
            comb (fun _ => []) (s2 acc) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        rw [hupd_u _]
      simpa using evals_one hst
    | cons y ys ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => y :: ys) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((some y, v₂), v₁),
            comb (fun _ => ys) (s2 (hg.inputAlphabet.invFun y :: acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [hupd_u _, hupd_2 _]
        have hs2a : s2 acc hg.tm.k₀ = acc := by simp [s2]
        have hs2_eq : Function.update (s2 acc) hg.tm.k₀ (hg.inputAlphabet.invFun y :: s2 acc hg.tm.k₀) =
            s2 (hg.inputAlphabet.invFun y :: acc) := by
          rw [hs2a]
          funext k
          by_cases hk : k = hg.tm.k₀
          · subst hk; simp [Function.update, s2]
          · rw [Function.update_of_ne hk]; simp [s2, hk]
        exact congrArg (fun S => some (TM2.Cfg.mk (some (Sum.inr (Sum.inl true))) ((some y, v₂), v₁)
          (comb (fun _ => ys) S (fun _ => [])))) hs2_eq
      have hrest := ih (hg.inputAlphabet.invFun y :: acc) (some y) v₂ v₁
      have hcat : (ys.map hg.inputAlphabet.invFun).reverse ++ hg.inputAlphabet.invFun y :: acc =
          ((y :: ys).map hg.inputAlphabet.invFun).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  let Tpoly : Polynomial ℕ :=
    hf.time + Polynomial.C 2 * outPoly + Polynomial.C 2 + hg.time.comp outPoly
  let tmC : FinTM2 := {
    K := (Unit ⊕ hg.tm.K) ⊕ hf.tm.K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := Sum.inr hf.tm.k₀
    k₁ := Sum.inl (Sum.inr hg.tm.k₁)
    Γ := fun k => match k with
      | Sum.inl (Sum.inl _) => βΓ
      | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
      | Sum.inr k₁ => hf.tm.Γ k₁
    Λ := hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ
    main := Sum.inl hf.tm.main
    ΛFin := inferInstance
    σ := (Option βΓ × hg.tm.σ) × hf.tm.σ
    initialState := ((none, hg.tm.initialState), hf.tm.initialState)
    σFin := inferInstance
    Γk₀Fin := hf.tm.Γk₀Fin
    m := prog
  }
  exact {
    tm := tmC
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := hg.outputAlphabet
    time := Tpoly
    outputsFun := fun a => Classical.choice (by
      have h1 := hf.outputsFun a
      have h2 := hg.outputsFun (f a)
      have hev1 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk⟩
          (some ⟨some (Sum.inr (Sum.inl false)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk⟩)
          (hf.time.eval (ea a).length)) :=
        ⟨⟨⟨h1.steps, hrun1 h1.steps (none, hg.tm.initialState) (fun _ => []) (fun _ => [])
          hf.tm.main hf.tm.initialState hf.tm.initialState _ _ h1.evals_in_steps⟩, h1.steps_le_m⟩⟩
      have hstk_halt1 : (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk =
          s1 (List.map hf.outputAlphabet.invFun (eb (f a))) := by
        funext k; unfold haltList; dsimp only [s1]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_halt1] at hev1
      have hrev1 := hrev (List.map hf.outputAlphabet.invFun (eb (f a))) [] none hg.tm.initialState hf.tm.initialState
      have hmap1 : (List.map hf.outputAlphabet.invFun (eb (f a))).map hf.outputAlphabet = eb (f a) := by
        simp [List.map_map]
      rw [hmap1, List.append_nil, List.length_map] at hrev1
      have hcopy1 := hcopy (eb (f a)).reverse [] none hg.tm.initialState hf.tm.initialState
      have hmap2 : ((eb (f a)).reverse.map hg.inputAlphabet.invFun).reverse =
          List.map hg.inputAlphabet.invFun (eb (f a)) := by
        rw [← List.map_reverse, List.reverse_reverse]
      rw [hmap2, List.append_nil, List.length_reverse] at hcopy1
      have hs2_nil : s2 [] = fun _ => [] := by
        funext k; simp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hs2_nil] at hcopy1
      have hstk_init2 : s2 (List.map hg.inputAlphabet.invFun (eb (f a))) =
          (initList hg.tm (List.map hg.inputAlphabet.invFun (eb (f a)))).stk := by
        funext k; unfold initList; dsimp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_init2] at hcopy1
      have hev2 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (initList hg.tm (List.map hg.inputAlphabet.invFun (eb (f a)))).stk (fun _ => [])⟩
          (some ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (haltList hg.tm (List.map hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩)
          (hg.time.eval (eb (f a)).length)) :=
        ⟨⟨⟨h2.steps, hrun2 h2.steps none hf.tm.initialState (fun _ => []) (fun _ => [])
          hg.tm.main hg.tm.initialState hg.tm.initialState _ _ h2.evals_in_steps⟩, h2.steps_le_m⟩⟩
      have hcomb_init :
          initList tmC (List.map hf.inputAlphabet.invFun (ea a)) =
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk⟩ := by
        unfold initList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₁ = hf.tm.k₀
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inr.injEq, ↓reduceDIte]
      have hcomb_halt :
          haltList tmC (List.map hg.outputAlphabet.invFun (ec (g (f a)))) =
          ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => [])
              (haltList hg.tm (List.map hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₂ = hg.tm.k₁
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inl.injEq, Sum.inr.injEq, ↓reduceDIte]
        · rfl
      have hchain := evals_trans (evals_trans (evals_trans hev1 hrev1) hcopy1) hev2
      have hlen_le := hout_len a
      have hg_le : hg.time.eval (eb (f a)).length ≤ (hg.time.comp outPoly).eval (ea a).length := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono hg.time hlen_le
      have htime : hf.time.eval (ea a).length + ((eb (f a)).length + 1) + ((eb (f a)).length + 1) +
          hg.time.eval (eb (f a)).length ≤ Tpoly.eval (ea a).length := by
        simp only [Tpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      have hres := evals_mono hchain htime
      change Nonempty (EvalsToInTime (TM2.step prog)
        (initList tmC (List.map hf.inputAlphabet.invFun (ea a)))
        (some (haltList tmC (List.map hg.outputAlphabet.invFun (ec (g (f a))))))
        (Tpoly.eval (ea a).length))
      rw [hcomb_init, hcomb_halt]
      exact hres)
  }

private lemma tm2_doublePrefix (odd : Bool) :
    let enc := fun p : ℕ × List Bool × List Bool =>
      List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
    Nonempty (TM2ComputableInPolyTime enc enc (fun p => (2 * p.1 + cond odd 1 0, p.2))) := by
  dsimp only
  let stk3 : List (Option Bool) → List (Option Bool) → List (Option Bool) →
      Fin 3 → List (Option Bool) := fun a b c i =>
    match i.val with
    | 0 => a
    | 1 => b
    | _ => c
  have hs0 : ∀ a b c, stk3 a b c 0 = a := fun _ _ _ => rfl
  have hs1 : ∀ a b c, stk3 a b c 1 = b := fun _ _ _ => rfl
  have hs2 : ∀ a b c, stk3 a b c 2 = c := fun _ _ _ => rfl
  have hu0 : ∀ a b c a', Function.update (stk3 a b c) 0 a' = stk3 a' b c := by
    intro a b c a'; funext i; fin_cases i <;> rfl
  have hu1 : ∀ a b c b', Function.update (stk3 a b c) 1 b' = stk3 a b' c := by
    intro a b c b'; funext i; fin_cases i <;> rfl
  have hu2 : ∀ a b c c', Function.update (stk3 a b c) 2 c' = stk3 a b c' := by
    intro a b c c'; funext i; fin_cases i <;> rfl
  let stmt0 : TM2.Stmt (fun _ : Fin 3 => Option Bool) (Fin 3) (Option (Option Bool)) :=
    pop 0 (fun _ o => o) <|
      branch (fun v => v.isSome)
        (branch (fun v => (v.getD none).isSome)
          (push 1 (fun _ => some true) <| push 1 (fun _ => some true) <| goto (fun _ => 0))
          (if odd then push 1 (fun _ => some true) <| push 1 (fun _ => none) <| goto (fun _ => 1)
           else push 1 (fun _ => none) <| goto (fun _ => 1)))
        (goto (fun _ => 2))
  let stmt1 : TM2.Stmt (fun _ : Fin 3 => Option Bool) (Fin 3) (Option (Option Bool)) :=
    pop 0 (fun _ o => o) <|
      branch (fun v => v.isSome)
        (push 1 (fun v => v.getD none) <| goto (fun _ => 1))
        (goto (fun _ => 2))
  let stmt2 : TM2.Stmt (fun _ : Fin 3 => Option Bool) (Fin 3) (Option (Option Bool)) :=
    pop 1 (fun _ o => o) <|
      branch (fun v => v.isSome)
        (push 2 (fun v => v.getD none) <| goto (fun _ => 2))
        halt
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 3 => Option Bool) (Fin 3) (Option (Option Bool)) :=
    fun l => match l.val with
    | 0 => stmt0
    | 1 => stmt1
    | _ => stmt2
  have hp0 : prog 0 = stmt0 := rfl
  have hp1 : prog 1 = stmt1 := rfl
  have hp2 : prog 2 = stmt2 := rfl
  have hdup : ∀ (m : ℕ) (tail acc : List (Option Bool)) (v : Option (Option Bool)),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some 0, v, stk3 (List.replicate m (some true) ++ none :: tail) acc []⟩
        (some ⟨some 1, some none,
          stk3 tail (none :: List.replicate (2 * m + cond odd 1 0) (some true) ++ acc) []⟩)
        (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro tail acc v
      have hst : TM2.step prog ⟨some 0, v, stk3 (none :: tail) acc []⟩ =
          some ⟨some 1, some none,
            stk3 tail (none :: List.replicate (cond odd 1 0) (some true) ++ acc) []⟩ := by
        cases odd
        · simp only [TM2.step, hp0, stmt0, TM2.stepAux, hs0, hs1, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.isSome_none, Option.getD_some, cond_true, cond_false,
            Bool.false_eq_true, ↓reduceIte, hu0, hu1]
          rfl
        · simp only [TM2.step, hp0, stmt0, TM2.stepAux, hs0, hs1, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.isSome_none, Option.getD_some, cond_true, cond_false,
            ↓reduceIte, hu0, hu1]
          rfl
      simpa using evals_one hst
    | succ m ih =>
      intro tail acc v
      have hst : TM2.step prog
          ⟨some 0, v, stk3 (List.replicate (m + 1) (some true) ++ none :: tail) acc []⟩ =
          some ⟨some 0, some (some true),
            stk3 (List.replicate m (some true) ++ none :: tail) (some true :: some true :: acc) []⟩ := by
        simp only [List.replicate_succ, List.cons_append, TM2.step, hp0, stmt0, TM2.stepAux, hs0, hs1,
          List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true,
          hu0, hu1]
      have hrest := ih tail (some true :: some true :: acc) (some (some true))
      have heq : none :: List.replicate (2 * m + cond odd 1 0) (some true) ++
            (some true :: some true :: acc) =
          none :: List.replicate (2 * (m + 1) + cond odd 1 0) (some true) ++ acc := by
        have hrep : List.replicate (2 * m + cond odd 1 0) (some true) ++ [some true, some true] =
            List.replicate (2 * (m + 1) + cond odd 1 0) (some true) := by
          change List.replicate (2 * m + cond odd 1 0) (some true) ++ List.replicate 2 (some true) = _
          rw [← List.replicate_add]
          congr 1; omega
        simpa [List.append_assoc] using congrArg (fun l => none :: l ++ acc) hrep
      rw [heq] at hrest
      exact evals_step_trans hst hrest
  have hcopy : ∀ (xs acc : List (Option Bool)) (v : Option (Option Bool)),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some 1, v, stk3 xs acc []⟩
        (some ⟨some 2, none, stk3 [] (xs.reverse ++ acc) []⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc v
      have hst : TM2.step prog ⟨some 1, v, stk3 [] acc []⟩ =
          some ⟨some 2, none, stk3 [] acc []⟩ := by
        simp only [TM2.step, hp1, stmt1, TM2.stepAux, hs0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, hu0]
      simpa using evals_one hst
    | cons x xs ih =>
      intro acc v
      have hst : TM2.step prog ⟨some 1, v, stk3 (x :: xs) acc []⟩ =
          some ⟨some 1, some x, stk3 xs (x :: acc) []⟩ := by
        simp only [TM2.step, hp1, stmt1, TM2.stepAux, hs0, hs1, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, cond_true, hu0, hu1]
      have hrest := ih (x :: acc) (some x)
      simpa [List.reverse_cons, List.append_assoc] using evals_step_trans hst hrest
  have hrev : ∀ (xs acc : List (Option Bool)) (v : Option (Option Bool)),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some 2, v, stk3 [] xs acc⟩
        (some ⟨none, none, stk3 [] [] (xs.reverse ++ acc)⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc v
      have hst : TM2.step prog ⟨some 2, v, stk3 [] [] acc⟩ =
          some ⟨none, none, stk3 [] [] acc⟩ := by
        simp only [TM2.step, hp2, stmt2, TM2.stepAux, hs1, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, hu1]
      simpa using evals_one hst
    | cons x xs ih =>
      intro acc v
      have hst : TM2.step prog ⟨some 2, v, stk3 [] (x :: xs) acc⟩ =
          some ⟨some 2, some x, stk3 [] xs (x :: acc)⟩ := by
        simp only [TM2.step, hp2, stmt2, TM2.stepAux, hs1, hs2, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, cond_true, hu1, hu2]
      have hrest := ih (x :: acc) (some x)
      simpa [List.reverse_cons, List.append_assoc] using evals_step_trans hst hrest
  let tmD : FinTM2 := {
    K := Fin 3
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := 0
    k₁ := 2
    Γ := fun _ => Option Bool
    Λ := Fin 3
    main := 0
    ΛFin := inferInstance
    σ := Option (Option Bool)
    initialState := none
    σFin := inferInstance
    Γk₀Fin := inferInstance
    m := prog
  }
  refine ⟨{
    tm := tmD
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨m, y, r⟩ => Classical.choice (by
      let tail := y.map some ++ [none] ++ r.map some
      have hinp : List.replicate m (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some =
          List.replicate m (some true) ++ none :: tail := by
        simp [tail, List.append_assoc]
      have h1 := hdup m tail [] none
      have h2 := hcopy tail (none :: List.replicate (2 * m + cond odd 1 0) (some true) ++ []) (some none)
      have h3 := hrev (tail.reverse ++ (none :: List.replicate (2 * m + cond odd 1 0) (some true) ++ [])) [] none
      have hout : (tail.reverse ++ (none :: List.replicate (2 * m + cond odd 1 0) (some true) ++ [])).reverse ++ [] =
          List.replicate (2 * m + cond odd 1 0) (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some := by
        simp [tail, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc]
      rw [hout] at h3
      have hchain := evals_trans (evals_trans h1 h2) h3
      have htime : m + 1 + (tail.length + 1) +
          ((tail.reverse ++ (none :: List.replicate (2 * m + cond odd 1 0) (some true) ++ [])).length + 1) ≤
          (Polynomial.C 3 * Polynomial.X + Polynomial.C 4).eval
            (List.replicate m (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          hinp, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
          List.length_reverse]
        cases odd <;> simp <;> omega
      have hinit : initList tmD (List.map (Equiv.refl _).invFun
          (List.replicate m (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some)) =
          ⟨some 0, none, stk3 (List.replicate m (some true) ++ none :: tail) [] []⟩ := by
        unfold initList; congr 1; funext i; fin_cases i <;> simp [tmD, stk3, tail, List.append_assoc]
      have hhalt : haltList tmD (List.map (Equiv.refl _).invFun
          (List.replicate (2 * m + cond odd 1 0) (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some)) =
          ⟨none, none, stk3 [] []
            (List.replicate (2 * m + cond odd 1 0) (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some)⟩ := by
        unfold haltList; congr 1; funext i; fin_cases i <;> simp [tmD, stk3]
      change Nonempty (EvalsToInTime (TM2.step prog)
        (initList tmD (List.map (Equiv.refl _).invFun
          (List.replicate m (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some)))
        (some (haltList tmD (List.map (Equiv.refl _).invFun
          (List.replicate (2 * m + cond odd 1 0) (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some))))
        ((Polynomial.C 3 * Polynomial.X + Polynomial.C 4).eval
          (List.replicate m (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some).length))
      rw [hinit, hhalt]
      exact evals_mono hchain htime)
  }⟩

private lemma tm2_firstHalf :
    Nonempty (TM2ComputableInPolyTime id id (fun w : List Bool => w.take (w.length / 2))) := by
  let stk4 : List Bool → List Bool → List Bool → List Bool → Fin 4 → List Bool :=
    fun a b c d i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d
  have hs0 : ∀ a b c d, stk4 a b c d 0 = a := fun _ _ _ _ => rfl
  have hs1 : ∀ a b c d, stk4 a b c d 1 = b := fun _ _ _ _ => rfl
  have hs2 : ∀ a b c d, stk4 a b c d 2 = c := fun _ _ _ _ => rfl
  have hs3 : ∀ a b c d, stk4 a b c d 3 = d := fun _ _ _ _ => rfl
  have hu0 : ∀ a b c d x, Function.update (stk4 a b c d) 0 x = stk4 x b c d := by
    intro a b c d x; funext i; fin_cases i <;> rfl
  have hu1 : ∀ a b c d x, Function.update (stk4 a b c d) 1 x = stk4 a x c d := by
    intro a b c d x; funext i; fin_cases i <;> rfl
  have hu2 : ∀ a b c d x, Function.update (stk4 a b c d) 2 x = stk4 a b x d := by
    intro a b c d x; funext i; fin_cases i <;> rfl
  have hu3 : ∀ a b c d x, Function.update (stk4 a b c d) 3 x = stk4 a b c x := by
    intro a b c d x; funext i; fin_cases i <;> rfl
  let stmt0 : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) :=
    pop 0 (fun _ o => o) <|
      branch (fun v => v.isSome)
        (push 1 (fun v => v.getD false) <| goto (fun _ => 1))
        (goto (fun _ => 2))
  let stmt1 : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) :=
    pop 0 (fun _ o => o) <|
      branch (fun v => v.isSome)
        (push 1 (fun v => v.getD false) <| push 2 (fun _ => true) <| goto (fun _ => 0))
        (goto (fun _ => 2))
  let stmt2 : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) :=
    pop 1 (fun _ o => o) <|
      branch (fun v => v.isSome)
        (push 0 (fun v => v.getD false) <| goto (fun _ => 2))
        (goto (fun _ => 3))
  let stmt3 : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) :=
    pop 2 (fun _ o => o) <|
      branch (fun v => v.isSome)
        (pop 0 (fun _ o => o) <| push 1 (fun v => v.getD false) <| goto (fun _ => 3))
        (goto (fun _ => 4))
  let stmt4 : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) :=
    pop 0 (fun _ o => o) <|
      branch (fun v => v.isSome)
        (goto (fun _ => 4))
        (goto (fun _ => 5))
  let stmt5 : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) :=
    pop 1 (fun _ o => o) <|
      branch (fun v => v.isSome)
        (push 3 (fun v => v.getD false) <| goto (fun _ => 5))
        halt
  let prog : Fin 6 → TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) :=
    fun l => match l.val with
    | 0 => stmt0
    | 1 => stmt1
    | 2 => stmt2
    | 3 => stmt3
    | 4 => stmt4
    | _ => stmt5
  have hp0 : prog 0 = stmt0 := rfl
  have hp1 : prog 1 = stmt1 := rfl
  have hp2 : prog 2 = stmt2 := rfl
  have hp3 : prog 3 = stmt3 := rfl
  have hp4 : prog 4 = stmt4 := rfl
  have hp5 : prog 5 = stmt5 := rfl
  have hscan : ∀ (n : ℕ) (w : List Bool), w.length = n →
      ∀ (acc : List Bool) (k : ℕ) (v : Option Bool),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some 0, v, stk4 w acc (List.replicate k true) []⟩
        (some ⟨some 2, none, stk4 [] (w.reverse ++ acc) (List.replicate (w.length / 2 + k) true) []⟩)
        (w.length + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen acc k v
      cases w with
      | nil =>
        have hst : TM2.step prog ⟨some 0, v, stk4 [] acc (List.replicate k true) []⟩ =
            some ⟨some 2, none, stk4 [] acc (List.replicate k true) []⟩ := by
          simp only [TM2.step, hp0, stmt0, TM2.stepAux, hs0, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hu0]
        simpa using evals_one hst
      | cons x xs =>
        cases xs with
        | nil =>
          have hst1 : TM2.step prog ⟨some 0, v, stk4 [x] acc (List.replicate k true) []⟩ =
              some ⟨some 1, some x, stk4 [] (x :: acc) (List.replicate k true) []⟩ := by
            simp only [TM2.step, hp0, stmt0, TM2.stepAux, hs0, hs1, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, cond_true, hu0, hu1]
          have hst2 : TM2.step prog ⟨some 1, some x, stk4 [] (x :: acc) (List.replicate k true) []⟩ =
              some ⟨some 2, none, stk4 [] (x :: acc) (List.replicate k true) []⟩ := by
            simp only [TM2.step, hp1, stmt1, TM2.stepAux, hs0, List.head?_nil, List.tail_nil,
              Option.isSome_none, cond_false, hu0]
          simpa using evals_step_trans hst1 (evals_one hst2)
        | cons y ys =>
          have hst1 : TM2.step prog ⟨some 0, v, stk4 (x :: y :: ys) acc (List.replicate k true) []⟩ =
              some ⟨some 1, some x, stk4 (y :: ys) (x :: acc) (List.replicate k true) []⟩ := by
            simp only [TM2.step, hp0, stmt0, TM2.stepAux, hs0, hs1, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, cond_true, hu0, hu1]
          have hst2 : TM2.step prog ⟨some 1, some x, stk4 (y :: ys) (x :: acc) (List.replicate k true) []⟩ =
              some ⟨some 0, some y, stk4 ys (y :: x :: acc) (List.replicate (k + 1) true) []⟩ := by
            simp only [TM2.step, hp1, stmt1, TM2.stepAux, hs0, hs1, hs2, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, cond_true, hu0, hu1, hu2, List.replicate_succ]
          have hrest := ih ys.length (by simp at hlen; omega) ys rfl (y :: x :: acc) (k + 1) (some y)
          have hdiv : ys.length / 2 + (k + 1) = (x :: y :: ys).length / 2 + k := by
            simp; omega
          have hrev_eq : ys.reverse ++ y :: x :: acc = (x :: y :: ys).reverse ++ acc := by
            simp [List.reverse_cons, List.append_assoc]
          rw [hdiv, hrev_eq] at hrest
          exact evals_step_trans hst1 (evals_step_trans hst2 hrest)
  have hrevW : ∀ (xs acc cnt : List Bool) (v : Option Bool),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some 2, v, stk4 acc xs cnt []⟩
        (some ⟨some 3, none, stk4 (xs.reverse ++ acc) [] cnt []⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc cnt v
      have hst : TM2.step prog ⟨some 2, v, stk4 acc [] cnt []⟩ =
          some ⟨some 3, none, stk4 acc [] cnt []⟩ := by
        simp only [TM2.step, hp2, stmt2, TM2.stepAux, hs1, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, hu1]
      simpa using evals_one hst
    | cons x xs ih =>
      intro acc cnt v
      have hst : TM2.step prog ⟨some 2, v, stk4 acc (x :: xs) cnt []⟩ =
          some ⟨some 2, some x, stk4 (x :: acc) xs cnt []⟩ := by
        simp only [TM2.step, hp2, stmt2, TM2.stepAux, hs0, hs1, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, cond_true, hu0, hu1]
      have hrest := ih (x :: acc) cnt (some x)
      simpa [List.reverse_cons, List.append_assoc] using evals_step_trans hst hrest
  have htake : ∀ (k : ℕ) (w acc : List Bool) (v : Option Bool), k ≤ w.length →
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some 3, v, stk4 w acc (List.replicate k true) []⟩
        (some ⟨some 4, none, stk4 (w.drop k) ((w.take k).reverse ++ acc) [] []⟩)
        (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro w acc v _
      have hst : TM2.step prog ⟨some 3, v, stk4 w acc [] []⟩ =
          some ⟨some 4, none, stk4 w acc [] []⟩ := by
        simp only [TM2.step, hp3, stmt3, TM2.stepAux, hs2, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, hu2]
      simpa using evals_one hst
    | succ k ih =>
      intro w acc v hk
      cases w with
      | nil => simp at hk
      | cons x xs =>
        have hst : TM2.step prog ⟨some 3, v, stk4 (x :: xs) acc (List.replicate (k + 1) true) []⟩ =
            some ⟨some 3, some x, stk4 xs (x :: acc) (List.replicate k true) []⟩ := by
          simp only [List.replicate_succ, TM2.step, hp3, stmt3, TM2.stepAux, hs0, hs1, hs2,
            List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true,
            hu2, hu0, hu1]
        have hrest := ih xs (x :: acc) (some x) (by simp at hk; omega)
        simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc]
          using evals_step_trans hst hrest
  have hdrain : ∀ (xs buf : List Bool) (v : Option Bool),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some 4, v, stk4 xs buf [] []⟩
        (some ⟨some 5, none, stk4 [] buf [] []⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro buf v
      have hst : TM2.step prog ⟨some 4, v, stk4 [] buf [] []⟩ =
          some ⟨some 5, none, stk4 [] buf [] []⟩ := by
        simp only [TM2.step, hp4, stmt4, TM2.stepAux, hs0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, hu0]
      simpa using evals_one hst
    | cons x xs ih =>
      intro buf v
      have hst : TM2.step prog ⟨some 4, v, stk4 (x :: xs) buf [] []⟩ =
          some ⟨some 4, some x, stk4 xs buf [] []⟩ := by
        simp only [TM2.step, hp4, stmt4, TM2.stepAux, hs0, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, hu0]
      exact evals_step_trans hst (ih buf (some x))
  have hrevOut : ∀ (xs acc : List Bool) (v : Option Bool),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some 5, v, stk4 [] xs [] acc⟩
        (some ⟨none, none, stk4 [] [] [] (xs.reverse ++ acc)⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc v
      have hst : TM2.step prog ⟨some 5, v, stk4 [] [] [] acc⟩ =
          some ⟨none, none, stk4 [] [] [] acc⟩ := by
        simp only [TM2.step, hp5, stmt5, TM2.stepAux, hs1, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, hu1]
      simpa using evals_one hst
    | cons x xs ih =>
      intro acc v
      have hst : TM2.step prog ⟨some 5, v, stk4 [] (x :: xs) [] acc⟩ =
          some ⟨some 5, some x, stk4 [] xs [] (x :: acc)⟩ := by
        simp only [TM2.step, hp5, stmt5, TM2.stepAux, hs1, hs3, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, cond_true, hu1, hu3]
      have hrest := ih (x :: acc) (some x)
      simpa [List.reverse_cons, List.append_assoc] using evals_step_trans hst hrest
  let tmF : FinTM2 := {
    K := Fin 4
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := 0
    k₁ := 3
    Γ := fun _ => Bool
    Λ := Fin 6
    main := 0
    ΛFin := inferInstance
    σ := Option Bool
    initialState := none
    σFin := inferInstance
    Γk₀Fin := inferInstance
    m := prog
  }
  refine ⟨{
    tm := tmF
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun w => Classical.choice (by
      have h1 := hscan w.length w rfl [] 0 none
      simp only [List.append_nil, add_zero, List.replicate_zero] at h1
      have h2 := hrevW w.reverse [] (List.replicate (w.length / 2) true) none
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
      have h3 := htake (w.length / 2) w [] none (Nat.div_le_self w.length 2)
      simp only [List.append_nil] at h3
      have h4 := hdrain (w.drop (w.length / 2)) (w.take (w.length / 2)).reverse none
      have h5 := hrevOut (w.take (w.length / 2)).reverse [] none
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h5
      have hchain := evals_trans (evals_trans (evals_trans (evals_trans h1 h2) h3) h4) h5
      have htime : w.length + 1 + (w.length + 1) + (w.length / 2 + 1) +
          ((w.drop (w.length / 2)).length + 1) + ((w.take (w.length / 2)).length + 1) ≤
          (Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval w.length := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          List.length_drop, List.length_take]
        omega
      have hinit : initList tmF (List.map (Equiv.refl _).invFun w) = ⟨some 0, none, stk4 w [] [] []⟩ := by
        unfold initList; congr 1; funext i; fin_cases i <;> simp [tmF, stk4]
      have hhalt : haltList tmF (List.map (Equiv.refl _).invFun (w.take (w.length / 2))) =
          ⟨none, none, stk4 [] [] [] (w.take (w.length / 2))⟩ := by
        unfold haltList; congr 1; funext i; fin_cases i <;> simp [tmF, stk4]
      change Nonempty (EvalsToInTime (TM2.step prog)
        (initList tmF (List.map (Equiv.refl _).invFun w))
        (some (haltList tmF (List.map (Equiv.refl _).invFun (w.take (w.length / 2)))))
        ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval w.length))
      rw [hinit, hhalt]
      exact evals_mono hchain htime)
  }⟩

/-- Balanced integer multiplication on bitstrings is polynomial-time computable on `TM2`. -/
def H1 : Prop :=
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  let fMult : List Bool → List Bool := fun x =>
    let m := x.length / 2
    let a := val (x.take m)
    let b := val ((x.drop m).take m)
    if 2 ≤ a ∧ 2 ≤ b then Computability.encodeNat (a * b) else []
  Nonempty (TM2ComputableInPolyTime id id fMult)

/-- Average-case hardness of factoring products of two uniform primes below `2^m`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ e : ℕ, ∀ (factor : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id factor) →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      1 / (m : ℚ) ^ e ≤
        (((P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter
          fun t =>
            let d := val (factor (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2))
            ¬ (1 < d ∧ d < t.1 * t.2.1 ∧ d ∣ t.1 * t.2.1)).card : ℚ) /
          ((P.card * P.card * 2 ^ coins.eval m : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H1 := by
  intro hmult hfac
  rcases hfac with ⟨e, hfac⟩
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  let fMult : List Bool → List Bool := fun x =>
    let m := x.length / 2
    let a := val (x.take m)
    let b := val ((x.drop m).take m)
    if 2 ≤ a ∧ 2 ≤ b then Computability.encodeNat (a * b) else []
  refine ⟨fMult, e + 2, hmult, fun invert coins ⟨hinv⟩ => ?_⟩
  obtain ⟨hfh⟩ := tm2_firstHalf
  obtain ⟨hd0⟩ := tm2_doublePrefix false
  obtain ⟨hd1⟩ := tm2_doublePrefix true
  let factor0 : ℕ × List Bool × List Bool → List Bool :=
    fun p => (invert (2 * p.1, p.2)).take ((invert (2 * p.1, p.2)).length / 2)
  let factor1 : ℕ × List Bool × List Bool → List Bool :=
    fun p => (invert (2 * p.1 + 1, p.2)).take ((invert (2 * p.1 + 1, p.2)).length / 2)
  have hf0_poly : Nonempty (TM2ComputableInPolyTime enc id factor0) := by
    obtain ⟨h1⟩ := tm2_comp_poly hd0 hinv
    exact tm2_comp_poly h1 hfh
  have hf1_poly : Nonempty (TM2ComputableInPolyTime enc id factor1) := by
    obtain ⟨h1⟩ := tm2_comp_poly hd1 hinv
    exact tm2_comp_poly h1 hfh
  let coins0 : Polynomial ℕ := coins.comp (Polynomial.C 2 * Polynomial.X)
  let coins1 : Polynomial ℕ := coins.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
  obtain ⟨M0, hM0⟩ := hfac factor0 coins0 hf0_poly
  obtain ⟨M1, hM1⟩ := hfac factor1 coins1 hf1_poly
  refine ⟨max (max (2 * M0 + 1) (2 * M1 + 1)) 8, fun n hn => ?_⟩
  set m : ℕ := n / 2
  have hm4 : 4 ≤ m := by omega
  have hm0 : M0 ≤ m := by omega
  have hm1 : M1 ≤ m := by omega
  have hcheb : 2 ^ m ≤ 2 * m * ((Finset.range (2 ^ m)).filter Nat.Prime).card :=
    chebyshev_prime_density m hm4
  set P : Finset ℕ := (Finset.range (2 ^ m)).filter Nat.Prime
  have hP_pos : 0 < P.card := by
    by_contra h0
    have hcard0 : P.card = 0 := by omega
    rw [hcard0, mul_zero] at hcheb
    have : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
    omega
  let mkIn (p q : ℕ) (extra : Bool) : Fin n → Bool := fun i =>
    if i.val < m then p.testBit i.val
    else if i.val < 2 * m then q.testBit (i.val - m)
    else extra
  have htake_mkIn : ∀ p q extra,
      (List.ofFn (mkIn p q extra)).take m = List.ofFn (fun i : Fin m => p.testBit i.val) := by
    intro p q extra
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_ofFn, mkIn]
      rw [if_pos (by simp at h2; omega)]
  have hdrop_mkIn : ∀ p q extra,
      ((List.ofFn (mkIn p q extra)).drop m).take m = List.ofFn (fun i : Fin m => q.testBit i.val) := by
    intro p q extra
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, mkIn]
      have hi : i < m := by simpa using h2
      rw [if_neg (by omega), if_pos (by omega)]
      simp
  have hfMult_mkIn : ∀ p q extra, p ∈ P → q ∈ P →
      fMult (List.ofFn (mkIn p q extra)) = Computability.encodeNat (p * q) := by
    intro p q extra hp hq
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    have hplt : p < 2 ^ m := Finset.mem_range.mp hp'.1
    have hqlt : q < 2 ^ m := Finset.mem_range.mp hq'.1
    dsimp only [fMult, val]
    have hlen : (List.ofFn (mkIn p q extra)).length / 2 = m := by simp [m]
    rw [hlen, htake_mkIn, hdrop_mkIn, val_ofFn_testBit m p hplt, val_ofFn_testBit m q hqlt]
    rw [if_pos ⟨hp'.2.two_le, hq'.2.two_le⟩]
  have hparity : n = 2 * m ∨ n = 2 * m + 1 := by omega
  have hm_pos_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hP_pos_q : (0 : ℚ) < (P.card : ℚ) := by exact_mod_cast hP_pos
  have h2m_pos_q : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have h2c_pos_q : (0 : ℚ) < (2 : ℚ) ^ coins.eval n := by positivity
  have hcheb_q : (2 : ℚ) ^ m ≤ 2 * (m : ℚ) * (P.card : ℚ) := by exact_mod_cast hcheb
  have hcore :
      (1 / (m : ℚ) ^ e) * ((P.card : ℚ) / (2 : ℚ) ^ m) ^ 2 ≤
        ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
          let y := fMult (List.ofFn z.1)
          fMult (invert (n, y, List.ofFn z.2)) ≠ y).card : ℚ) /
        (2 : ℚ) ^ (n + coins.eval n) := by
    rcases hparity with heven | hodd
    · have hcoins_eq : coins0.eval m = coins.eval n := by
        simp only [coins0, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, heven]
      have hfac0 := hM0 m hm0
      set F0 := (P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins0.eval m) → Bool))).filter
        fun t =>
          let d := val (factor0 (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2))
          ¬ (1 < d ∧ d < t.1 * t.2.1 ∧ d ∣ t.1 * t.2.1)
      let castR : (Fin (coins0.eval m) → Bool) → (Fin (coins.eval n) → Bool) :=
        fun r i => r (Fin.cast hcoins_eq.symm i)
      have hcastR_ofFn : ∀ r, List.ofFn (castR r) = List.ofFn r := by
        intro r
        apply List.ext_getElem
        · simp [hcoins_eq]
        · intro i h1 h2; simp [castR]
      have hcastR_inj : Function.Injective castR := by
        intro r₁ r₂ hr; funext i
        have := congrFun hr (Fin.cast hcoins_eq i)
        simpa [castR] using this
      have hinj : F0.card ≤
          (Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := fMult (List.ofFn z.1)
            fMult (invert (n, y, List.ofFn z.2)) ≠ y).card := by
        refine Finset.card_le_card_of_injOn (fun t => (mkIn t.1 t.2.1 false, castR t.2.2)) ?_ ?_
        · intro t ht
          rw [Finset.mem_coe] at ht ⊢
          simp only [F0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at ht
          rcases ht with ⟨⟨hp, hq⟩, hfail⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hfMult_mkIn t.1 t.2.1 false hp hq, hcastR_ofFn]
          have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          have hfail' : let d := val ((invert (n, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2)).take
              ((invert (n, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2)).length / 2))
            ¬ (1 < d ∧ d < t.1 * t.2.1 ∧ d ∣ t.1 * t.2.1) := by
            simpa [factor0, heven] using hfail
          exact factor_fail_imp_inv_fail t.1 t.2.1 hp' hq' _ hfail'
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_coe] at ht₁ ht₂
          simp only [F0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at ht₁ ht₂
          have h1 : mkIn t₁.1 t₁.2.1 false = mkIn t₂.1 t₂.2.1 false := congrArg Prod.fst heq
          have h2 : castR t₁.2.2 = castR t₂.2.2 := congrArg Prod.snd heq
          have hp1 : t₁.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp ht₁.1.1).1
          have hq1 : t₁.2.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp ht₁.1.2).1
          have hp2 : t₂.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp ht₂.1.1).1
          have hq2 : t₂.2.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp ht₂.1.2).1
          have hpeq : t₁.1 = t₂.1 := by
            have := congrArg (fun g => val ((List.ofFn g).take m)) h1
            dsimp only [val] at this
            rw [htake_mkIn, htake_mkIn, val_ofFn_testBit m t₁.1 hp1, val_ofFn_testBit m t₂.1 hp2] at this
            exact this
          have hqeq : t₁.2.1 = t₂.2.1 := by
            have := congrArg (fun g => val (((List.ofFn g).drop m).take m)) h1
            dsimp only [val] at this
            rw [hdrop_mkIn, hdrop_mkIn, val_ofFn_testBit m t₁.2.1 hq1, val_ofFn_testBit m t₂.2.1 hq2] at this
            exact this
          have hreq : t₁.2.2 = t₂.2.2 := hcastR_inj h2
          exact Prod.ext hpeq (Prod.ext hqeq hreq)
      have hden0 : (0 : ℚ) < ((P.card * P.card * 2 ^ coins0.eval m : ℕ) : ℚ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hP_pos hP_pos) (Nat.two_pow_pos _))
      have hF0_ge : (1 / (m : ℚ) ^ e) * ((P.card * P.card * 2 ^ coins.eval n : ℕ) : ℚ) ≤ (F0.card : ℚ) := by
        rw [← hcoins_eq]
        exact (le_div_iff₀ hden0).mp hfac0
      have hinj_q : (F0.card : ℚ) ≤
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := fMult (List.ofFn z.1)
            fMult (invert (n, y, List.ofFn z.2)) ≠ y).card : ℚ) := by exact_mod_cast hinj
      have hpow_eq : (2 : ℚ) ^ (n + coins.eval n) = (2 : ℚ) ^ m * (2 : ℚ) ^ m * (2 : ℚ) ^ coins.eval n := by
        rw [heven, pow_add, show 2 * m = m + m by omega, pow_add]
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (n + coins.eval n)), hpow_eq]
      have h2m_ne : (2 : ℚ) ^ m ≠ 0 := by positivity
      have hcast0 : ((P.card * P.card * 2 ^ coins.eval n : ℕ) : ℚ) =
          (P.card : ℚ) * (P.card : ℚ) * (2 : ℚ) ^ coins.eval n := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]; rfl
      have hcancel0 : ((P.card : ℚ) / (2 : ℚ) ^ m) ^ 2 * ((2 : ℚ) ^ m * (2 : ℚ) ^ m) =
          (P.card : ℚ) * (P.card : ℚ) := by
        rw [div_pow, sq, sq, div_mul_cancel₀ _ (mul_ne_zero h2m_ne h2m_ne)]
      calc (1 / (m : ℚ) ^ e) * ((P.card : ℚ) / (2 : ℚ) ^ m) ^ 2 *
            ((2 : ℚ) ^ m * (2 : ℚ) ^ m * (2 : ℚ) ^ coins.eval n)
          = (1 / (m : ℚ) ^ e) * (((P.card : ℚ) / (2 : ℚ) ^ m) ^ 2 * ((2 : ℚ) ^ m * (2 : ℚ) ^ m)) *
              (2 : ℚ) ^ coins.eval n := by ring
        _ = (1 / (m : ℚ) ^ e) * ((P.card * P.card * 2 ^ coins.eval n : ℕ) : ℚ) := by
            rw [hcancel0, hcast0]; ring
        _ ≤ (F0.card : ℚ) := hF0_ge
        _ ≤ _ := hinj_q
    · have hcoins_eq : coins1.eval m = coins.eval n := by
        simp only [coins1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, hodd]
      have hfac1 := hM1 m hm1
      set F1 := (P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins1.eval m) → Bool))).filter
        fun t =>
          let d := val (factor1 (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2))
          ¬ (1 < d ∧ d < t.1 * t.2.1 ∧ d ∣ t.1 * t.2.1)
      let castR : (Fin (coins1.eval m) → Bool) → (Fin (coins.eval n) → Bool) :=
        fun r i => r (Fin.cast hcoins_eq.symm i)
      have hcastR_ofFn : ∀ r, List.ofFn (castR r) = List.ofFn r := by
        intro r
        apply List.ext_getElem
        · simp [hcoins_eq]
        · intro i h1 h2; simp [castR]
      have hcastR_inj : Function.Injective castR := by
        intro r₁ r₂ hr; funext i
        have := congrFun hr (Fin.cast hcoins_eq i)
        simpa [castR] using this
      have hinj : (F1 ×ˢ (Finset.univ : Finset Bool)).card ≤
          (Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := fMult (List.ofFn z.1)
            fMult (invert (n, y, List.ofFn z.2)) ≠ y).card := by
        refine Finset.card_le_card_of_injOn (fun s => (mkIn s.1.1 s.1.2.1 s.2, castR s.1.2.2)) ?_ ?_
        · intro s hs
          rw [Finset.mem_coe] at hs ⊢
          simp only [Finset.mem_product, Finset.mem_univ, and_true, F1, Finset.mem_filter] at hs
          rcases hs with ⟨⟨hp, hq⟩, hfail⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hfMult_mkIn s.1.1 s.1.2.1 s.2 hp hq, hcastR_ofFn]
          have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          have hfail' : let d := val ((invert (n, Computability.encodeNat (s.1.1 * s.1.2.1), List.ofFn s.1.2.2)).take
              ((invert (n, Computability.encodeNat (s.1.1 * s.1.2.1), List.ofFn s.1.2.2)).length / 2))
            ¬ (1 < d ∧ d < s.1.1 * s.1.2.1 ∧ d ∣ s.1.1 * s.1.2.1) := by
            simpa [factor1, hodd] using hfail
          exact factor_fail_imp_inv_fail s.1.1 s.1.2.1 hp' hq' _ hfail'
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_coe] at hs₁ hs₂
          simp only [Finset.mem_product, Finset.mem_univ, and_true, F1, Finset.mem_filter] at hs₁ hs₂
          have h1 : mkIn s₁.1.1 s₁.1.2.1 s₁.2 = mkIn s₂.1.1 s₂.1.2.1 s₂.2 := congrArg Prod.fst heq
          have h2 : castR s₁.1.2.2 = castR s₂.1.2.2 := congrArg Prod.snd heq
          have hp1 : s₁.1.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hs₁.1.1).1
          have hq1 : s₁.1.2.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hs₁.1.2).1
          have hp2 : s₂.1.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hs₂.1.1).1
          have hq2 : s₂.1.2.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hs₂.1.2).1
          have hpeq : s₁.1.1 = s₂.1.1 := by
            have := congrArg (fun g => val ((List.ofFn g).take m)) h1
            dsimp only [val] at this
            rw [htake_mkIn, htake_mkIn, val_ofFn_testBit m s₁.1.1 hp1, val_ofFn_testBit m s₂.1.1 hp2] at this
            exact this
          have hqeq : s₁.1.2.1 = s₂.1.2.1 := by
            have := congrArg (fun g => val (((List.ofFn g).drop m).take m)) h1
            dsimp only [val] at this
            rw [hdrop_mkIn, hdrop_mkIn, val_ofFn_testBit m s₁.1.2.1 hq1, val_ofFn_testBit m s₂.1.2.1 hq2] at this
            exact this
          have hreq : s₁.1.2.2 = s₂.1.2.2 := hcastR_inj h2
          have hex : s₁.2 = s₂.2 := by
            have hlast := congrFun h1 ⟨2 * m, by omega⟩
            simpa [mkIn, show ¬ (2 * m < m) by omega] using hlast
          exact Prod.ext (Prod.ext hpeq (Prod.ext hqeq hreq)) hex
      have hcard_prod : (F1 ×ˢ (Finset.univ : Finset Bool)).card = 2 * F1.card := by
        rw [Finset.card_product]
        have : (Finset.univ : Finset Bool).card = 2 := by decide
        rw [this]; ring
      rw [hcard_prod] at hinj
      have hden1 : (0 : ℚ) < ((P.card * P.card * 2 ^ coins1.eval m : ℕ) : ℚ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hP_pos hP_pos) (Nat.two_pow_pos _))
      have hF1_ge : (1 / (m : ℚ) ^ e) * ((P.card * P.card * 2 ^ coins.eval n : ℕ) : ℚ) ≤ (F1.card : ℚ) := by
        rw [← hcoins_eq]
        exact (le_div_iff₀ hden1).mp hfac1
      have hinj_q : 2 * (F1.card : ℚ) ≤
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := fMult (List.ofFn z.1)
            fMult (invert (n, y, List.ofFn z.2)) ≠ y).card : ℚ) := by exact_mod_cast hinj
      have hpow_eq : (2 : ℚ) ^ (n + coins.eval n) = 2 * ((2 : ℚ) ^ m * (2 : ℚ) ^ m * (2 : ℚ) ^ coins.eval n) := by
        rw [hodd, pow_add, pow_add, pow_one, show 2 * m = m + m by omega, pow_add]; ring
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (n + coins.eval n)), hpow_eq]
      have h2m_ne : (2 : ℚ) ^ m ≠ 0 := by positivity
      have hcast1 : ((P.card * P.card * 2 ^ coins.eval n : ℕ) : ℚ) =
          (P.card : ℚ) * (P.card : ℚ) * (2 : ℚ) ^ coins.eval n := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]; rfl
      have hcancel1 : ((P.card : ℚ) / (2 : ℚ) ^ m) ^ 2 * ((2 : ℚ) ^ m * (2 : ℚ) ^ m) =
          (P.card : ℚ) * (P.card : ℚ) := by
        rw [div_pow, sq, sq, div_mul_cancel₀ _ (mul_ne_zero h2m_ne h2m_ne)]
      calc (1 / (m : ℚ) ^ e) * ((P.card : ℚ) / (2 : ℚ) ^ m) ^ 2 *
            (2 * ((2 : ℚ) ^ m * (2 : ℚ) ^ m * (2 : ℚ) ^ coins.eval n))
          = 2 * ((1 / (m : ℚ) ^ e) * (((P.card : ℚ) / (2 : ℚ) ^ m) ^ 2 * ((2 : ℚ) ^ m * (2 : ℚ) ^ m)) *
              (2 : ℚ) ^ coins.eval n) := by ring
        _ = 2 * ((1 / (m : ℚ) ^ e) * ((P.card * P.card * 2 ^ coins.eval n : ℕ) : ℚ)) := by
            rw [hcancel1, hcast1]; ring
        _ ≤ 2 * (F1.card : ℚ) := by linarith
        _ ≤ _ := hinj_q
  have hdens : 1 / (2 * (m : ℚ)) ≤ (P.card : ℚ) / (2 : ℚ) ^ m := by
    rw [div_le_div_iff₀ (by positivity) h2m_pos_q]
    linarith
  have hdens_sq : (1 / (2 * (m : ℚ))) ^ 2 ≤ ((P.card : ℚ) / (2 : ℚ) ^ m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdens 2
  have hmn : 2 * (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 2 * m ≤ n by omega)
  have hmn1 : (m : ℚ) ≤ (n : ℚ) := by linarith
  have hpow_mn : (m : ℚ) ^ e * (2 * (m : ℚ)) ^ 2 ≤ (n : ℚ) ^ (e + 2) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hmn1 e)
      (pow_le_pow_left₀ (by positivity) hmn 2) (by positivity) (by positivity)
  have hfrac : 1 / (n : ℚ) ^ (e + 2) ≤ (1 / (m : ℚ) ^ e) * (1 / (2 * (m : ℚ))) ^ 2 := by
    have hl : (1 / (m : ℚ) ^ e) * (1 / (2 * (m : ℚ))) ^ 2 = 1 / ((m : ℚ) ^ e * (2 * (m : ℚ)) ^ 2) := by
      ring
    rw [hl]
    exact one_div_le_one_div_of_le (by positivity) hpow_mn
  exact hfrac.trans ((mul_le_mul_of_nonneg_left hdens_sq (by positivity)).trans hcore)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2
