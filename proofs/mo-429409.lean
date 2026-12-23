import OMAStatements.S_mo_429409
import Mathlib

namespace OMA.Mo429409

private def orbitWord (i : Fin 84) : List Bool :=
  -- A leading 1 records the word length. The remaining bits are read low to high.
  let codes : List Nat :=
    [3, 586, 329, 169, 52, 3221, 1, 660, 13, 18, 146, 4,
      5269, 26, 101, 405, 100, 3369, 1684, 1610, 1321, 25, 106, 74,
      2, 1621, 338, 341, 805, 3410, 9, 5, 841, 36, 1362, 404,
      2645, 84, 170, 53, 1618, 210, 148, 42, 50, 425, 149, 293,
      82, 842, 164, 2642, 1685, 809, 330, 2634, 202, 402, 20, 37,
      292, 594, 297, 41, 681, 213, 105, 298, 165, 6, 12, 1173,
      10, 850, 21, 661, 85, 73, 201, 658, 2345, 426, 597, 4690]
  let code := codes[i.val]!
  (List.range code.log2).map code.testBit

private theorem fromWitness {α β : Type} {P : α → β → Prop}
    (f : α → β) (h : ∀ a, P a (f a)) : ∀ a, ∃ b, P a b :=
  fun a => ⟨f a, h a⟩

private theorem vertexPeriod (step : Nat → Fin 8 → Fin 8)
    (h : ∀ v : Fin 8, step 8 v = v ∧
      ∀ k : Fin 8, 1 ≤ k.val → step k.val v ≠ v) :
    ∀ v : Fin 8, step 8 v = v ∧
      ∀ k : Nat, 1 ≤ k → k < 8 → step k v ≠ v :=
  fun v => ⟨(h v).1, fun k hk hlt => (h v).2 ⟨k, hlt⟩ hk⟩

private theorem vertexReach (step : Nat → Fin 8 → Fin 8)
    (h : ∀ v : Fin 8, ∃ k : Fin 8, step k.val 0 = v) :
    ∀ v : Fin 8, ∃ k : Nat, k < 8 ∧ step k 0 = v := by
  intro v
  obtain ⟨k, hk⟩ := h v
  exact ⟨k.val, k.isLt, hk⟩

private theorem trivialGenerators (A : Type) (e : A) (op : A → A → A)
    (ha : ∀ a b c, op (op a b) c = op a (op b c))
    (hc : ∀ a b, op a b = op b a) (he : ∀ a, op e a = a)
    (x y z : A) (hx : op x x = e) (hy : op (op y y) y = e)
    (hz : op (op (op (op (op (op z z) z) z) z) z) z = e)
    (hxyz : op (op x y) z = e) :
    x = e ∧ y = e ∧ z = e := by
  let : CommMonoid A :=
    { mul := op
      one := e
      mul_assoc := ha
      one_mul := he
      mul_one := fun a => (hc a e).trans (he a)
      mul_comm := hc }
  have hx' : x ^ 2 = 1 := by
    rw [pow_succ x 1, pow_one]
    exact hx
  have hy' : y ^ 3 = 1 := by
    rw [pow_succ y 2, pow_succ y 1, pow_one]
    exact hy
  have hz' : z ^ 7 = 1 := by
    rw [pow_succ z 6, pow_succ z 5, pow_succ z 4, pow_succ z 3,
      pow_succ z 2, pow_succ z 1, pow_one]
    exact hz
  have hxyz' : x * y * z = 1 := hxyz
  have prodPow (n : Nat) : x ^ n * y ^ n * z ^ n = 1 := by
    rw [← mul_pow, ← mul_pow, hxyz', one_pow]
  have multiple {a : A} {m : Nat} (h : a ^ m = 1) (k : Nat) :
      a ^ (m * k) = 1 := by rw [pow_mul, h, one_pow]
  have nextMultiple {a : A} {m : Nat} (h : a ^ m = 1) (k : Nat) :
      a ^ (m * k + 1) = a := by rw [pow_succ, multiple h, one_mul]
  have hx21 : x ^ 21 = x := nextMultiple hx' 10
  have hy21 : y ^ 21 = 1 := multiple hy' 7
  have hz21 : z ^ 21 = 1 := multiple hz' 3
  have hx28 : x ^ 28 = 1 := multiple hx' 14
  have hy28 : y ^ 28 = y := nextMultiple hy' 9
  have hz28 : z ^ 28 = 1 := multiple hz' 4
  have hx36 : x ^ 36 = 1 := multiple hx' 18
  have hy36 : y ^ 36 = 1 := multiple hy' 12
  have hz36 : z ^ 36 = z := nextMultiple hz' 5
  change x = (1 : A) ∧ y = 1 ∧ z = 1
  exact ⟨by simpa only [hx21, hy21, hz21, mul_one] using prodPow 21,
    by simpa only [hx28, hy28, hz28, one_mul, mul_one] using prodPow 28,
    by simpa only [hx36, hy36, hz36, one_mul] using prodPow 36⟩

end OMA.Mo429409

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_429409.main := by
  intro mulM detM idM negIdM powM decode84 encodeVec act84 applyWord pairEdge
    vertexStep iterStep
  refine ⟨?_, ?_, OMA.Mo429409.trivialGenerators, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(0, 12, 1, 0), (2, 2, 5, 12), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try decide +revert
    exact OMA.Mo429409.fromWitness OMA.Mo429409.orbitWord (by decide +revert)
  all_goals first
    | decide +revert
    | exact OMA.Mo429409.vertexPeriod iterStep (by decide +revert)
    | exact OMA.Mo429409.vertexReach iterStep (by decide +revert)
    | intro pi s; omega
