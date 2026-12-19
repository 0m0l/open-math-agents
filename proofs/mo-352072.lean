import OMAStatements.S_mo_352072
import Mathlib

-- Problem: mo-352072
-- Upstream: https://mathoverflow.net/questions/352072
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_352072
namespace OMA.Aux_mo_352072
variable {k : Type*} [CommRing k] {n : ℕ} (A : Fin n → Fin n → k)

lemma app (f : Word n → k) (x y : FreeComb k n) :
    evalComb f (x ++ y) = evalComb f x + evalComb f y := by
  induction x with
  | nil => simp [evalComb]
  | cons p xs ih => simp [evalComb, ih, add_assoc]

lemma scale (f : Word n → k) (c : k) (x : FreeComb k n) :
    evalComb f (scaleComb c x) = c * evalComb f x := by
  induction x with
  | nil => simp [evalComb, scaleComb]
  | cons p xs ih =>
    change _ * _ + evalComb f (scaleComb c xs) = _
    rw [ih, evalComb, mul_add, mul_assoc]

lemma prepend (f : Word n → k) (i : Fin n) (x : FreeComb k n) :
    evalComb f (consComb i x) = evalComb (fun w => f (i :: w)) x := by
  induction x with
  | nil => rfl
  | cons p xs ih => exact congrArg (p.1 * f (i :: p.2) + ·) ih

lemma van (f : Word n → k) (x : FreeComb k n)
    (h : ∀ p ∈ x, f p.2 = 0) : evalComb f x = 0 := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rw [evalComb, h p (by simp), ih (fun q hq => h q (by simp [hq]))]
    simp

lemma degree (i : Fin n) (w : Word n) :
    ∀ p ∈ lowerWord A i w, p.2.length + 1 = w.length := by
  induction w with
  | nil => simp [lowerWord]
  | cons j w ih =>
    match w with
    | [] => simp [lowerWord]
    | [a] => simp [lowerWord]; grind
    | a :: b :: t =>
      rw [lowerWord] <;> try exact fun h => List.cons_ne_nil _ _ h
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · split at h <;> simp_all
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        exact congrArg Nat.succ (ih q hq)

lemma grading (u w : Word n) (h : u.length ≠ w.length) : shapWord A u w = 0 := by
  induction u generalizing w with
  | nil => rfl
  | cons i u ih =>
    cases u with
    | nil =>
      match w with
      | [] => rfl
      | [_] => exact (h rfl).elim
      | _ :: _ :: _ => rfl
    | cons j t =>
      rw [shapWord]
      exact van _ _ fun p hp => ih _ fun e => h ((congrArg Nat.succ e).trans (degree A i w p hp))

lemma adj (i j : Fin n) (u : Word n) (x : FreeComb k n) :
    shapComb A (i :: j :: u) x = shapComb A (j :: u) (lower A i x) := by
  unfold shapComb
  induction x with
  | nil => rfl
  | cons p xs ih => rw [evalComb, lower, app, scale, ih, shapWord]

lemma criterion (x : FreeComb k n) (h : ∀ p ∈ x, 2 ≤ p.2.length) :
    InRadical A x ↔ ∀ i, InRadical A (lower A i x) := by
  constructor
  · intro hx i v
    cases v with
    | nil => exact van _ _ fun _ _ => rfl
    | cons j u => rw [← adj]; exact hx _
  · intro hx v
    match v with
    | [] => exact van _ _ fun _ _ => rfl
    | [i] => exact van _ _ fun p hp => grading A _ _ (by have := h p hp; simp; omega)
    | i :: j :: u => rw [adj]; exact hx i _

lemma gram {d : ℕ} (ws : Fin d → Word n) (c : Fin d → k) (v : Word n) :
    shapComb A v (finComb c ws) = finSum (fun r => c r * shapWord A v (ws r)) := by
  unfold shapComb finComb finSum
  induction List.finRange d with
  | nil => rfl
  | cons a l ih => exact congrArg (c a * shapWord A v (ws a) + ·) ih

lemma single (w : Word n) (hw : 2 ≤ w.length)
    (h : ∀ i u, evalComb (shapWord A u) (lowerWord A i w) = 0) :
    InRadical A [(1,w)] := by
  intro v
  simp only [shapComb, evalComb, one_mul, add_zero]
  match v with
  | [] => rfl
  | [_] => exact grading A _ _ (by simp; omega)
  | i :: j :: t => exact h i (j :: t)

lemma repeatLower (i a : Fin n) (r : ℕ) (f : Word n → k)
    (hf : r ≠ 0 → f (List.replicate (r+1) i) = 0) :
    evalComb f (lowerWord A a (List.replicate (r+2) i)) = 0 := by
  induction r generalizing f with
  | zero =>
    by_cases e : a = i <;> simp [List.replicate_succ, lowerWord, e, evalComb]
  | succ r ih =>
    simp only [List.replicate_succ] at hf ih ⊢
    rw [lowerWord, app, prepend] <;> try simp
    rw [ih (fun w => f (i :: w)) (fun _ => hf (by omega))]
    split <;> simp [evalComb, hf (by omega)]

lemma repeated (i : Fin n) (r : ℕ) : InRadical A [(1,List.replicate (r+2) i)] := by
  induction r with
  | zero => exact single A _ (by simp) fun a u => repeatLower A i a 0 _ (by simp)
  | succ r ih =>
    apply single A _ (by simp)
    intro a u
    apply repeatLower
    intro _
    simpa [shapComb, evalComb] using ih u

lemma power (r : ℕ) (i j : Fin n) :
    serrePower (r+1) i j = i :: serrePower r i j := by
  simp [serrePower, List.replicate_succ]

lemma pair (i j : Fin n) (r : ℕ) :
    rootPair A i (serrePower r i j) = r * A i i + A i j := by
  induction r with
  | zero => simp [serrePower, rootPair]
  | succ r ih => rw [power, rootPair, ih, Nat.cast_succ]; ring

lemma step (i j a : Fin n) (r : ℕ) (f : Word n → k) :
    evalComb f (lowerWord A a (serrePower (r+2) i j)) =
      (if a = i then -rootPair A i (serrePower (r+1) i j) * f (serrePower (r+1) i j) else 0) +
      evalComb (fun w => f (i :: w)) (lowerWord A a (serrePower (r+1) i j)) := by
  rw [power]
  have h : (serrePower r i j) ≠ [] := by simp [serrePower]
  rw [power r, lowerWord, app, prepend] <;> try assumption
  split <;> simp [evalComb]

lemma same (i j : Fin n) (m : ℕ) (hne : i ≠ j) (hd : A i i = 2)
    (ha : A i j = -(m : k)) (r : ℕ) (f : Word n → k) :
    evalComb f (lowerWord A i (serrePower (r+1) i j)) =
      ((r+1 : k) * ((m : k) - r)) * f (serrePower r i j) := by
  induction r generalizing f with
  | zero => simp [serrePower, lowerWord, hne, ha, evalComb]
  | succ r ih =>
    rw [step, if_pos rfl, pair, hd, ha, ih, power r, Nat.cast_succ]
    ring

lemma other (i j a : Fin n) (e : a ≠ i) (r : ℕ) (f : Word n → k) :
    evalComb f (lowerWord A a (serrePower (r+1) i j)) =
      if a = j then A j i * f (List.replicate (r+1) i) else 0 := by
  induction r generalizing f with
  | zero =>
    change evalComb f (lowerWord A a [i,j]) = if a = j then A j i * f [i] else 0
    rw [lowerWord, if_neg e, List.nil_append]
    split <;> simp [evalComb]
  | succ r ih => rw [step, if_neg e, zero_add, ih]; simp only [List.replicate_succ]

lemma serre (hs : ∀ p q, A p q = A q p) (i j : Fin n) (m : ℕ)
    (hne : i ≠ j) (hd : A i i = 2) (ha : A i j = -(m : k)) :
    InRadical A [(1,serrePower (m+1) i j)] := by
  apply single A _ (by simp [serrePower])
  intro a u
  by_cases e : a = i
  · subst a
    rw [same A i j m hne hd ha]
    simp
  rw [other A i j a e, hs j i, ha]
  cases m with
  | zero => simp
  | succ r =>
    have h := repeated A i r u
    simp only [shapComb, evalComb, one_mul, add_zero] at h
    simp [h]

lemma jac : InRadical (cartan2 (-3)) [(1,[0,1,0,1]),(-1,[1,0,0,1])] := by
  intro v
  simp only [shapComb, evalComb, one_mul, neg_one_mul, add_zero, ← sub_eq_add_neg, sub_eq_zero]
  by_cases h : v.length = 4
  · have eq : ∀ a b c d : Fin 2,
        shapWord (cartan2 (-3)) [a,b,c,d] [0,1,0,1] =
        shapWord (cartan2 (-3)) [a,b,c,d] [1,0,0,1] := by decide +kernel
    obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, v = [a,b,c,d] := by
      match v with
      | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
      | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    exact eq a b c d
  · exact (grading _ _ _ h).trans (grading _ _ _ h).symm

lemma rankSerre (m : ℕ) :
    InRadical (cartan2 (-(m : ℤ))) [(1,serrePower (m+1) 0 1)] := by
  apply serre _ _ _ _ _ (by decide) (by rfl) (by rfl)
  intro p q
  simp [cartan2, eq_comm]

end OMA.Aux_mo_352072
open OMA.Aux_mo_352072

theorem OMA.solution : type_of% @OMA.S_mo_352072.main := by
  refine ⟨fun _ _ _ A => ⟨grading A, adj A, criterion A⟩, ?_, ?_, ?_⟩
  · intro k inst n d A ws hk c hc
    apply hk c
    intro s
    rw [← gram]
    exact hc _
  · intro k inst n A
    refine ⟨repeated A, ?_⟩
    intro hs i j m hn hd ha
    exact ⟨fun r u => same A i j m hn hd ha r (shapWord A u), serre A hs i j m hn hd ha⟩
  · refine ⟨by decide +kernel, rankSerre 1, by decide +kernel, rankSerre 2,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, jac,
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals try decide +kernel
    intro c hc
    have x := hc [0,0,1,0,1]
    have y := hc [1,0,0,0,1]
    change c 0 * shapWord (cartan2 (-3)) [0,0,1,0,1] [0,0,1,0,1] +
      (c 1 * shapWord (cartan2 (-3)) [0,0,1,0,1] [1,0,0,0,1] + 0) = 0 at x
    change c 0 * shapWord (cartan2 (-3)) [1,0,0,0,1] [0,0,1,0,1] +
      (c 1 * shapWord (cartan2 (-3)) [1,0,0,0,1] [1,0,0,0,1] + 0) = 0 at y
    have a : shapWord (cartan2 (-3)) [0,0,1,0,1] [0,0,1,0,1] = 288 := by decide +kernel
    have b : shapWord (cartan2 (-3)) [0,0,1,0,1] [1,0,0,0,1] = 144 := by decide +kernel
    have d : shapWord (cartan2 (-3)) [1,0,0,0,1] [0,0,1,0,1] = 144 := by decide +kernel
    have e : shapWord (cartan2 (-3)) [1,0,0,0,1] [1,0,0,0,1] = 252 := by decide +kernel
    rw [a,b] at x
    rw [d,e] at y
    constructor <;> linarith
