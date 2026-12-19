import Mathlib
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace Klee
-- Descending lexicographic partitions, including the empty block.
def part : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _+1, _ => []
  | fuel+1, m+1, cap =>
    ((List.range (min (m+1) cap)).reverse).flatMap (fun k =>
      (part fuel (m-k) (k+1)).map (fun xs => (k+1)::xs))
def blocks (n : ℕ) := (List.range (n+1)).flatMap fun m => part m m m
def weight (n : ℕ) (p : List ℕ) : ℤ :=
  let d := n-p.sum
  let den := (p.eraseDups.map fun k => (p.count k).factorial).prod
  let num := (d+1) * ((List.range p.length).map fun j => 2*(n+2+2*j)).prod
  (-1:ℤ)^(d+p.length+1) * ↑(num / den)
def through (n : ℕ) := (List.range (n+1)).flatMap fun m => (blocks m).map (weight m)
theorem queries :
    ([25,37,44,43,49] : List ℕ).map (fun j => (through 6)[j]?) =
      [some (-3840), some 12012, some 36036, some (-24024), some (-64)] := by decide
-- Even part of (r+q)^{-2} with R=1/r^2 and s=q/(1-Rq^2).
theorem evenPart (r q : ℝ) (hr : 0 < r) (h : |q| < r) :
    ((r+q)⁻¹^2+(r-q)⁻¹^2)/2 =
    (1/r^2) * ((1+q^2/r^2)/(1-q^2/r^2)^2) := by
  have ha : 0 < r+q := by linarith [(abs_lt.mp h).1]
  have hb : 0 < r-q := by linarith [(abs_lt.mp h).2]
  have hc : r^2-q^2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero ha.ne' hb.ne'
  field_simp
  ring
#print axioms queries
#print axioms evenPart
end Klee

namespace LastOccurrence
def freq (xs : List ℕ) (k : ℕ) := xs.count k
def next (xs : List ℕ) := freq xs (xs.getD 0 0) + freq xs (xs.getD 1 0)
def history : ℕ → List ℕ
 | 0 => []
 | 1 => [0]
 | 2 => [1,0]
 | n+3 => let xs := history (n+2); next xs :: xs
def term (n : ℕ) := (history (n+1)).headD 0
def Last (f : ℕ → ℕ) (k j : ℕ) := f j = k ∧ ∀ i, j < i → f i ≠ k
def Through (f : ℕ → ℕ) (k j N : ℕ) := f j = k ∧ ∀ i, j < i → i < N → f i ≠ k
theorem split (f : ℕ → ℕ) (k j N : ℕ) (hj : j < N) :
    Last f k j ↔ Through f k j N ∧ ∀ i, N ≤ i → f i ≠ k := by
  exact ⟨fun h => ⟨⟨h.1,fun i hi _ => h.2 i hi⟩,fun i hi => h.2 i (lt_of_lt_of_le hj hi)⟩,
    fun h => ⟨h.1.1,fun i hi => (lt_or_ge i N).elim (h.1.2 i hi) (h.2 i)⟩⟩
theorem nonimplication (k j N : ℕ) (hj : j < N) :
    ∃ f, Through f k j N ∧ ¬ Last f k j := by
  refine ⟨fun i => if i = j ∨ i = N then k else k+1,⟨by simp,?_⟩,?_⟩
  · intro i hi hN
    simp [ne_of_gt hi,ne_of_lt hN]
  · intro h
    exact h.2 N hj (by simp)
theorem base : (List.range 8).map term = [0,1,2,2,4,3,2,4] := by decide
theorem unique (f : ℕ → ℕ) (k i j : ℕ) (hi : Last f k i) (hj : Last f k j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2 j h hj.1).elim
  · exact h
  · exact (hj.2 i h hi.1).elim
#print axioms split
#print axioms nonimplication
#print axioms base
#print axioms unique
end LastOccurrence

namespace Stairs
def top (k : ℕ) := k*(k+1)/2
def step (n d : ℕ) (openSteps : List ℕ) (k : ℕ) : List ℕ :=
  if top k+k*d ≤ n ∧ (n-top k)%k=0 then
    if k%2=1 then (n+1-top k-k*d)::openSteps else openSteps.tail
  else openSteps
def col (n d : ℕ) := ((List.range n).map (·+1) |>.foldl (step n d) []).sum
def area (n : ℕ) := col n 0 + 2*((List.range (n-1)).map (fun j => col n (j+1))).sum
theorem initial : [1,2,3,4,6,15].map area = [1,4,6,16,37,107] := by decide
theorem printedFalse : ¬ (∀ n : ℕ, 1 ≤ n → area (2^(n-1)) = n^2) := by
  intro h
  exact (by decide : area (2^(3-1)) ≠ 3^2) (h 3 (by decide))
def width (n k : ℕ) := 2*n/k-k
theorem twoWings (t u : ℕ) (h : u ≤ t) :
    ((2*t+1)-(2*u+1))/2 = t-u := by omega
#print axioms initial
#print axioms printedFalse
#print axioms twoWings
end Stairs

namespace LastOccurrence
theorem pair (n : ℕ) : ∃ a b xs, history (n+2) = a::b::xs := by
  induction n with
  | zero => exact ⟨1,0,[],rfl⟩
  | succ n ih =>
    obtain ⟨a,b,xs,h⟩ := ih
    rw [history,h]
    exact ⟨_,_,_,rfl⟩
theorem later (n : ℕ) : 2 ≤ term (n+2) := by
  obtain ⟨a,b,xs,h⟩ := pair n
  have ha : 0 < (a::b::xs).count a := List.count_pos_iff.mpr (by simp)
  have hb : 0 < (a::b::xs).count b := List.count_pos_iff.mpr (by simp)
  unfold term
  rw [history,h]
  change 2 ≤ (a::b::xs).count a + (a::b::xs).count b
  omega
theorem seeds : Last term 0 0 ∧ Last term 1 1 := by
  constructor
  · refine ⟨rfl, ?_⟩
    rintro (_|_|n) hi
    · omega
    · decide
    · exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (later n))
  · refine ⟨rfl, ?_⟩
    rintro (_|_|n) hi
    · omega
    · omega
    · exact ne_of_gt (lt_of_lt_of_le (by decide : 1 < 2) (later n))
#print axioms seeds
end LastOccurrence
