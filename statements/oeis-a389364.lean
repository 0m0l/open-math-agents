import Mathlib

/-! # Hofmann’s decimal-shift conjecture for Harshad chains

Source: https://oeis.org/A389364, with the stopping rule from A389235 and
A385105. Hofmann’s table of nontrivial chains lists the representatives
verified below: https://oeis.org/A389364/a389364.txt.
-/

namespace OMA.S_oeis_a389364

def ds (x : ℕ) : ℕ := (Nat.digits 10 x).sum

def digits (x : ℕ) : ℕ := (Nat.digits 10 x).length

end OMA.S_oeis_a389364

namespace OMA.S_oeis_a389364

/-- A division step is taken exactly when the sum of the digits exceeds one
and divides the current value. The forward algorithm returns (steps, endpoint).
Its starting value bounds the number of strictly decreasing steps. -/
def forward : ℕ → ℕ → ℕ × ℕ
  | 0,x => (0,x)
  | f+1,x => if 1 < ds x ∧ ds x ∣ x then
      let t := forward f (x/ds x)
      (t.1+1,t.2)
    else (0,x)

/-- A389235 and A385105 evaluated in the same forward orbit. -/
def trace (x : ℕ) := forward x x

/-- The original A389364 membership predicate. -/
def Qualifies (h : ℕ) : Prop :=
  0 < (trace h).1 ∧ digits h=(trace h).1+2 ∧
    10 ≤ (trace h).2 ∧ (trace h).2 < 100 ∧ ds (trace h).2=10

/-- A qualifying term introducing a new decimal-shift class. -/
def Primitive (h : ℕ) : Prop := Qualifies h ∧
  ¬ ∃ a e : ℕ, Qualifies a ∧ 0 < e ∧ h=a*10^e

/-- The least qualifying representative of each decimal-shift class. -/
def origins : List ℕ := [
  110,111,112,114,133,140,152,171,190,209,220,222,
  224,228,230,247,252,266,280,285,308,320,322,330,
  333,336,364,370,392,399,407,410,414,440,444,448,
  460,476,481,506,511,512,518,550,552,555,588,592,
  605,629,640,644,660,666,690,704,715,730,736,770,
  777,782,803,820,825,828,832,874,880,888,902,910,
  935,960,966,990,999,1008,1026,1260,1320,1344,1680,1980,
  2016,2052,2070,2223,2394,2640,2688,2736,2793,2997,3024,3078,
  3705,3762,3960,4032,4446,4536,4830,5187,5460,5544,5760,5928,
  5940,5994,6048,6132,6210,6552,6669,6720,6762,7056,7104,7182,
  7215,7326,7380,7452,7644,7695,7728,7920,8064,8694,8736,8991,
  9108,9216,9324,9408,9828,11340,15120,18144,20007,22680,23760,24192,
  35640,36288,37260,40014,43092,47520,50274,54432,55404,55890,60021,64638,
  71280,72576,73872,80028,80919,81648,96768,98496,102060,204120,272160,360126,
  408240,503010,540189,641520,653184,720252,962280,2755620,7348320,9723402,74401740]

/-- Hofmann's two last primitive terms, together with the complete classification. -/
theorem main :
    Primitive 9723402 ∧ Primitive 74401740 ∧
    (∀ h, Primitive h ↔ h∈origins) ∧
    (∀ h, Qualifies h ↔ ∃ a ∈ origins, ∃ e : ℕ, h=a*10^e) ∧
    (∀ h, Primitive h → h ≤ 9723402 ∨ h=74401740) ∧
    origins.length=179 := by
  sorry

end OMA.S_oeis_a389364
