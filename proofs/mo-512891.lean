import OMAStatements.S_mo_512891
import Mathlib

-- Problem: mo-512891
-- Upstream: https://mathoverflow.net/questions/512891
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_512891
open OMA.S_mo_512891

lemma fs (n : ℕ) (f : Fin n → ℤ) :
    finSum n f = ∑ i, f i := by
  suffices ∀ k (h : k ≤ n), finSum.go n f k h =
      ∑ i : Fin k, f ⟨i.val, by omega⟩ from this n le_rfl
  intro k
  induction k with
  | zero => simp [finSum.go]
  | succ k ih =>
    intro h
    rw [finSum.go, ih, Fin.sum_univ_castSucc]
    rfl

lemma frob (d p : ℕ) (A : Fin d → Fin d → ℤ) (hp : IsPrimeNat p) :
    (p : ℤ) ∣ matTrace (matPow A p) - matTrace A := by
  let inst : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
  let M : Matrix (Fin d) (Fin d) (ZMod p) := Matrix.of fun i j => (A i j : ZMod p)
  have aux (k : ℕ) (i j : Fin d) : (matPow A k i j : ZMod p) = (M ^ k) i j := by
    induction k generalizing i j with
    | zero => simp [matPow, matId, Matrix.one_apply]
    | succ k ih =>
      simp [matPow, matMul, fs, pow_succ, Matrix.mul_apply, ih, M]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simp only [matTrace, fs, Int.cast_sum, aux]
  change (M ^ p).trace = M.trace
  rw [ZMod.trace_pow_card, ZMod.pow_card]

lemma vs (n : ℕ) (f : Fin (n+1) → Option ℕ) :
    valFinSum (n+1) f = valAdd (valFinSum n (fun i => f i.castSucc)) (f (Fin.last n)) := by
  have aux (k : ℕ) (h : k ≤ n) :
      valFinSum.go (n+1) f k (by omega) =
      valFinSum.go n (fun i => f i.castSucc) k h := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [valFinSum.go, valFinSum.go, ih (by omega)]
      rfl
  unfold valFinSum
  rw [valFinSum.go, aux n le_rfl]
  rfl

variable (R : ValuedCommRing) {d : ℕ} (x : Fin d → R.Carrier)

def pref (k : ℕ) (h : k ≤ d) :=
  valFinSum k (fun i => R.val (x ⟨i.val, by omega⟩))

lemma step (k : ℕ) (h : k+1 ≤ d) :
    pref R x (k+1) h = valAdd (pref R x k (by omega)) (R.val (x ⟨k,h⟩)) := by
  unfold pref
  rw [vs]
  rfl

lemma above (k : ℕ) (h : d < k) : elemSymm R d x k = R.zero := by
  induction d generalizing k with
  | zero => cases k with
    | zero => omega
    | succ => rfl
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [elemSymm, ih _ _ (by omega), ih _ k (by omega), R.mul_comm, R.zero_mul, R.zero_add]

lemma diag : R.val (elemSymm R d x d) = pref R x d le_rfl := by
  induction d with
  | zero => exact R.val_one
  | succ d ih =>
    rw [elemSymm, above _ _ _ (by omega), R.zero_add, R.mul_comm, R.val_mul, ih, step]
    rfl

lemma lowerAux {a b c e : Option ℕ} (h : valLe a b) (g : valLe c e) :
    valLe (valAdd a c) (valAdd e b) := by
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp_all [valLe, valAdd]; omega

lemma dominant (a b : R.Carrier) (h : valLt (R.val a) (R.val b)) :
    R.val (R.add a b) = R.val a := by
  have t : R.add (R.add a b) (R.neg b) = a := by
    rw [R.add_assoc, R.add_neg, R.add_comm, R.zero_add]
  have rev (m : Option ℕ) (u : valLe m (R.val (R.add a b))) (v : valLe m (R.val b)) :
      valLe m (R.val a) := by
    simpa only [t] using R.val_add_ge _ (R.neg b) m u (by rwa [R.val_neg])
  have fw := R.val_add_ge a b
  generalize R.val a = A at *
  generalize R.val b = B at *
  generalize R.val (R.add a b) = C at *
  cases A with
  | none => cases B <;> contradiction
  | some n =>
    have lo := fw (some n) (by exact le_rfl) (by cases B <;> simp_all [valLe,valLt]; omega)
    have hi := mt (fun u => rev (some (n+1)) u
      (by cases B <;> simp_all [valLe,valLt])) (by simp [valLe])
    cases C <;> simp_all [valLe]; omega

def sortedVals : Prop :=
  ∀ i j : Fin d, i.val ≤ j.val → valLe (R.val (x i)) (R.val (x j))

lemma lower (s : sortedVals R x) (k : ℕ) (h : k ≤ d) :
    valLe (pref R x k h) (R.val (elemSymm R d x k)) := by
  induction d generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [diag]
    exact Nat.le_refl 0
  | succ d ih =>
    let y := fun i : Fin d => x i.castSucc
    have sy : sortedVals R y := fun i j l => s i.castSucc j.castSucc l
    cases k with
    | zero =>
      rw [elemSymm, R.val_one]
      exact Nat.le_refl 0
    | succ k =>
      rw [elemSymm]
      apply R.val_add_ge
      · by_cases hk : k+1 ≤ d
        · exact ih y sy _ hk
        · rw [above _ _ _ (by omega), R.val_zero]
          cases pref R x (k+1) h <;> trivial
      · rw [step, R.val_mul]
        exact lowerAux (ih y sy k (by omega)) (s ⟨k,h⟩ (Fin.last d) (by exact Nat.le_of_succ_le_succ h))

lemma strictAux {a b c e f : Option ℕ} (h : valLe a b) (g : valLt c f) (j : valLe f e) :
    valAdd a c = none ∨ valLt (valAdd a c) (valAdd e b) := by
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;>
    simp_all [valLe, valAdd, valLt]; omega

lemma vertex (s : sortedVals R x) (k : ℕ) (h : k+1 < d)
    (g : valLt (R.val (x ⟨k,by omega⟩)) (R.val (x ⟨k+1,h⟩))) :
    R.val (elemSymm R d x (k+1)) = pref R x (k+1) h.le := by
  induction d with
  | zero => omega
  | succ d ih =>
    let y := fun i : Fin d => x i.castSucc
    have sy : sortedVals R y := fun i j l => s i.castSucc j.castSucc l
    have first : R.val (elemSymm R d y (k+1)) = pref R x (k+1) h.le := by
      by_cases hk : k+1 < d
      · exact ih y sy hk g
      · obtain rfl : d = k+1 := by omega
        exact diag R y
    have v := strictAux (lower R y sy k (by omega)) g
      (s ⟨k+1,h⟩ (Fin.last d) (Nat.le_of_succ_le_succ h))
    rw [step] at first ⊢
    rcases v with v | v
    · have lo := lower R x s (k+1) h.le
      rw [step] at lo
      change valAdd (pref R x k (by omega)) (R.val (x ⟨k,by omega⟩)) = none at v
      rw [v] at lo ⊢
      revert lo
      cases R.val (elemSymm R (d+1) x (k+1)) <;> simp [valLe]
    · rw [elemSymm, dominant, first]
      rw [first, R.val_mul]
      exact v

end OMA.Aux_mo_512891

open OMA.Aux_mo_512891
theorem OMA.solution : type_of% @OMA.S_mo_512891.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact frob
  · intro R d x s
    refine ⟨lower R x s, ?_⟩
    intro k hk h g
    cases k with
    | zero => omega
    | succ k => exact vertex R x s k h g
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' first | constructor | (funext i j; fin_cases i <;> fin_cases j <;> rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
