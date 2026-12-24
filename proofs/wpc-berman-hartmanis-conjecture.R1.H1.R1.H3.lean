import OMAReductions.R_wpc_berman_hartmanis_conjecture_R1_H1_R1
import Mathlib

-- Step wpc-berman-hartmanis-conjecture.R1.H1.R1.H3
-- Credit: @pankajarm

/-!
# A direct linear-time parser for the auxiliary string

The target uses the unary framing of @Dugongue's Berman–Hartmanis
statement and @zxcipo753's reduction (PR #285011). The finite-stack
machine style follows the projection example in @MatEE404's
`proofs/wpc-berman-hartmanis-conjecture.R1.H2.lean` (PR #259367),
derived from @tempico (PR #55372) and @mattdorman (PR #36041).

After two unary prefixes the suffix is t and the second count is k.
Encoding the parsed pair preserves t in full and replaces the length
field by min k t.length. To handle malformed inputs, the machine counts
one marker per bit while both the counter and the suffix last. It then
discards any excess counter, restores the suffix and prefixes its new
field. Missing separators give an empty suffix.
-/

-- Source example: https://github.com/lefttosolve2/open-math-agents/blob/aafbb57d8d63a18ad326f6f3b0ece98f79f11291/proofs/wpc-berman-hartmanis-conjecture.R1.H2.lean#L1176-L1306
namespace UnaryParser

open Turing OMA.S_wpc_berman_hartmanis_conjecture

private abbrev machine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 6
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.push 1 (fun _ => true) (.load (fun _ => none) (.goto (fun _ => 1))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 2 (fun v => v.getD false)
            (.pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 3 (fun _ => true) (.load (fun _ => none) (.goto (fun _ => 2))))
                (.goto (fun _ => 2)))))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 3)))
          (.goto (fun _ => 4)))
    | 4 =>
      .pop 2 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) (.load (fun _ => none) (.goto (fun _ => 4))))
          (.push 0 (fun _ => false) (.goto (fun _ => 5))))
    | 5 =>
      .pop 3 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun _ => true) (.load (fun _ => none) (.goto (fun _ => 5))))
          .halt)

private abbrev cfg (l : Option (Fin 6)) (x : Bits) (k : ℕ) (r : Bits) (m : ℕ) :
    machine.Cfg :=
  ⟨l, none, fun i => if i = 0 then x else if i = 1 then List.replicate k true
    else if i = 2 then r else List.replicate m true⟩

private lemma same {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : ∀ i, a.stk i = b.stk i) : some a = some b := by
  cases a
  cases b
  exact congrArg some (by congr 1; first | exact hl | exact hv | exact funext hs)

private def Run (a b : machine.Cfg) (n : ℕ) : Prop :=
  (flip bind machine.step)^[n] (some a) = some b

private lemma one {a b : machine.Cfg} (h : machine.step a = some b) : Run a b 1 := h

private lemma nextStep {a b c : machine.Cfg} {n : ℕ}
    (h : machine.step a = some b) (t : Run b c n) : Run a c (n+1) := by
  unfold Run
  rw [Function.iterate_succ_apply]
  change (flip bind machine.step)^[n] (machine.step a) = some c
  rw [h]
  exact t

private lemma joinRun {a b c : machine.Cfg} {n m : ℕ}
    (h : Run a b n) (t : Run b c m) : Run a c (m+n) := by
  unfold Run at *
  rw [Function.iterate_add_apply, h, t]

private def count (z : Bits) := (z.takeWhile id).length
private def rest (z : Bits) := (z.dropWhile id).tail

private lemma skip (z : Bits) :
    Run (cfg (some 0) z 0 [] 0) (cfg (some 1) (rest z) 0 [] 0) (count z + 1) := by
  induction z with
  | nil =>
    apply one
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
  | cons b z ih =>
    cases b
    · apply one
      apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
    · refine nextStep (b := cfg (some 0) z 0 [] 0) ?_ ih
      apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)

private lemma measure (s : Bits) (k : ℕ) :
    Run (cfg (some 1) s k [] 0) (cfg (some 2) (rest s) (k + count s) [] 0)
      (count s + 1) := by
  induction s generalizing k with
  | nil =>
    apply one
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
  | cons b s ih =>
    cases b
    · apply one
      apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
    · rw [show k + count (true :: s) = k + 1 + count s by
            change k + (count s + 1) = _
            omega]
      refine nextStep (b := cfg (some 1) s (k+1) [] 0) ?_ (ih (k+1))
      apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)

private lemma reverseCount (t : Bits) (k : ℕ) (r : Bits) (m : ℕ) :
    Run (cfg (some 2) t k r m)
      (cfg (some 3) [] (k - t.length) (t.reverse ++ r) (m + min k t.length))
      (t.length + 1) := by
  induction t generalizing k r m with
  | nil =>
    rw [List.length_nil, Nat.min_zero]
    apply one
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    cases k with
    | zero =>
      rw [Nat.zero_sub, Nat.zero_min, Nat.add_zero]
      have h := ih 0 (b :: r) m
      rw [Nat.zero_sub, Nat.zero_min, Nat.add_zero] at h
      refine nextStep ?_ h
      apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
    | succ k =>
      rw [show k.succ - (t.length+1) = k - t.length by omega,
          show m + min k.succ (t.length+1) = m+1 + min k t.length by omega]
      refine nextStep ?_ (ih k (b :: r) (m+1))
      apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)

private lemma clearCount (k : ℕ) (r : Bits) (m : ℕ) :
    Run (cfg (some 3) [] k r m) (cfg (some 4) [] 0 r m) (k+1) := by
  induction k with
  | zero =>
    apply one
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
  | succ k ih =>
    refine nextStep ?_ ih
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)

private lemma restore (r x : Bits) (m : ℕ) :
    Run (cfg (some 4) x 0 r m)
      (cfg (some 5) (false :: (r.reverse ++ x)) 0 [] m) (r.length+1) := by
  induction r generalizing x with
  | nil =>
    apply one
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
  | cons b r ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    refine nextStep ?_ (ih (b :: x))
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)

private lemma prefixCount (x : Bits) (m : ℕ) :
    Run (cfg (some 5) x 0 [] m)
      (cfg none (List.replicate m true ++ x) 0 [] 0) (m+1) := by
  induction m generalizing x with
  | zero =>
    apply one
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
  | succ m ih =>
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    refine nextStep ?_ (ih (true :: x))
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)

private lemma lengths (z : Bits) : count z + (rest z).length ≤ z.length := by
  induction z with
  | nil => exact le_rfl
  | cons b z ih =>
    cases b
    · change 0 + z.length ≤ z.length + 1
      omega
    · change count z + 1 + (rest z).length ≤ z.length + 1
      omega

private lemma encode (k : ℕ) (t : Bits) :
    framed (t.take k) ++ t.drop k = List.replicate (min k t.length) true ++ false :: t := by
  rw [framed, List.length_take, List.append_assoc, List.append_assoc,
    List.take_append_drop, List.singleton_append]

private noncomputable def time : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 6

private def parse (z : Bits) : Bits × Bits :=
  ((rest (rest z)).take (count (rest z)), (rest (rest z)).drop (count (rest z)))

private theorem computes : poly id (fun p : Bits × Bits => framed p.1 ++ p.2) parse := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := fun z => ?_
  }⟩
  let s := rest z
  let t := rest s
  let k := count s
  let m := min k t.length
  change TM2OutputsInTime machine (List.map (Equiv.refl Bool).invFun z)
    (some (List.map (Equiv.refl Bool).invFun (framed (t.take k) ++ t.drop k)))
    (time.eval z.length)
  simp only [Equiv.refl, List.map_id, encode]
  have a := skip z
  have b := measure s 0
  rw [Nat.zero_add] at b
  have c := reverseCount t k [] 0
  rw [List.append_nil, Nat.zero_add] at c
  have d := clearCount (k - t.length) t.reverse m
  have e := restore t.reverse [] m
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at e
  have f := prefixCount (false :: t) m
  have r := joinRun a (joinRun b (joinRun c (joinRun d (joinRun e f))))
  have hi : initList machine z = cfg (some 0) z 0 [] 0 := by
    apply Option.some.inj
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
  have ho (u : Bits) : cfg none u 0 [] 0 = haltList machine u := by
    apply Option.some.inj
    apply same <;> first | rfl | (intro i; fin_cases i <;> rfl)
  rw [← hi, ho] at r
  refine ⟨⟨_, r⟩, ?_⟩
  have hz := lengths z
  have hs := lengths s
  change count z + s.length ≤ z.length at hz
  change k + t.length ≤ s.length at hs
  simp only [time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  dsimp only [m, k, t, s] at *
  omega

end UnaryParser

theorem OMA.solution : OMA.R_wpc_berman_hartmanis_conjecture_R1_H1_R1.H3 :=
  UnaryParser.computes
