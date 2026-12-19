import OMAStatements.S_arxiv_2411_16307
import Mathlib
open OMA.S_arxiv_2411_16307
private abbrev P := Fin 19
private abbrev Tab := List (P × P × P)
private def idx (t : P × P × P) := (t.1.val * 19 + t.2.1.val) * 19 + t.2.2.val
private lemma inj : Function.Injective idx := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simp only [idx] at h
  congr 1 <;> (first | apply Fin.ext | congr 1 <;> apply Fin.ext) <;> omega
private def mask : Tab → Nat
  | [] => 0
  | t :: ts => (1 <<< idx t) ||| mask ts
private lemma test (T : Tab) (u) : (mask T).testBit (idx u) = true ↔ u ∈ T := by
  induction T with
  | nil => simp [mask]
  | cons t ts ih => simp only [mask, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
                    simp [inj.eq_iff, eq_comm] 
private instance dm (T : Tab) (t : P × P × P) : Decidable (t ∈ T) := decidable_of_iff _ (test T t)
private instance dt (T : Tab) (a b c : P) : Decidable (IsTriple T a b c) := by unfold IsTriple; infer_instance
private lemma reorder (T : Tab) (x : P) : IsVeblenPoint T x ↔ (∀ a b, IsTriple T x a b → ∀ c d, IsTriple T x c d → ∀ t, IsTriple T t a c → IsTriple T t b d) := by
  constructor
  · exact fun f a b p c d q t => f a b c d t p q
  · exact fun f a b c d t p q => f a b p c d q t
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16307.main := by
  intro T h
  simp at h
  simp only [reorder, IsSTS, ExistsUnique]
  rcases h with rfl | rfl | rfl <;> decide +kernel
