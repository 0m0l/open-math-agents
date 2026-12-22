/-
Ilakkuvaselvi Manoharan
Independent Researcher, Naperville, Illinois, USA
ORCID 0009-0008-8073-5416
-/
import Lean

namespace TernaryPhaseGaps

def evenPhase (c : Int) : Int := (5*c+3)%7
def oddPhase (c : Int) : Int := (2*c+3)%7

theorem phase_cycles :
    [0,3,4,2,6,5].map evenPhase = [3,4,2,6,5,0] ∧ evenPhase 1 = 1 ∧
    [0,3,2].map oddPhase = [3,2,0] ∧
    [1,5,6].map oddPhase = [5,6,1] ∧ oddPhase 4 = 4 := by decide

/-- In shifted coordinates this is the block of four residue-2 steps then a contraction. -/
def Block (x y : Int) : Prop := 243*y = 256*x+162

theorem block_exact (x y : Int) :
    Block x y ↔ ∃ u : Int, x = 81*u ∧ 3*y = 256*u+2 := by
  unfold Block
  constructor
  · intro h
    refine ⟨x/81, ?_, ?_⟩ <;> omega
  · rintro ⟨u, hx, hy⟩
    omega

/-- Intermediate shifted states of the four expanding steps and the final contraction. -/
theorem block_itinerary {x y : Int} (h : Block x y) (hx : 2 ≤ x) :
    ∃ a b c d : Int,
      x % 3 = 0 ∧ a % 3 = 0 ∧ b % 3 = 0 ∧ c % 3 = 0 ∧ d % 3 = 1 ∧
      3*a = 4*x ∧ 3*b = 4*a ∧ 3*c = 4*b ∧ 3*d = 4*c ∧ 3*y = d+2 ∧
      x < a ∧ a < b ∧ b < c ∧ c < d ∧ x < y := by
  obtain ⟨u, hx', hy⟩ := (block_exact x y).mp h
  refine ⟨108*u, 144*u, 192*u, 256*u, ?_⟩
  omega

theorem block_phase {x y : Int} (h : Block x y) :
    y % 7 = evenPhase (x % 7) := by
  unfold Block at h
  unfold evenPhase
  omega

theorem block_growth {x y : Int} (h : Block x y) (hx : 2 ≤ x) : x < y := by
  unfold Block at h
  omega

inductive Run : Nat → Int → Int → Prop where
  | nil (x : Int) : Run 0 x x
  | cons {m x y z} : Block x y → Run m y z → Run (m+1) x z

theorem shift {m x y} (h : Run m x y) (t : Int) :
    Run m (x + 243^m*t) (y + 256^m*t) := by
  induction h generalizing t with
  | nil x => simpa using Run.nil (x+t)
  | @cons m x y z hb hr ih =>
    rw [Int.pow_succ]
    apply Run.cons (y := y + 243^m*(256*t))
    · unfold Block at *
      rw [Int.mul_add, Int.mul_add]
      have assoc : 243*(243^m*(256*t)) = 256*(243^m*243*t) := by ac_rfl
      omega
    · rw [Int.pow_succ]
      simpa [Int.mul_assoc] using ih (256*t)

theorem append {m x y z} (h : Run m x y) (hb : Block y z) :
    Run (m+1) x z := by
  induction h with
  | nil => exact Run.cons hb (Run.nil z)
  | cons head tail ih => exact Run.cons head (ih hb)

theorem power_inverse (m : Nat) : (256^m*187^m : Int)%243 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have assoc : (256^m*256*(187^m*187) : Int) = (256^m*187^m)*(256*187) := by ac_rfl
    rw [assoc, Int.mul_emod, ih]
    decide

theorem arbitrary_five_step_blocks (m : Nat) (c B : Int) :
    ∃ x y : Int, B ≤ x ∧ x % 7 = c % 7 ∧ Run m x y := by
  induction m with
  | zero =>
    refine ⟨c+7*(max 0 (B-c)), c+7*(max 0 (B-c)), ?_, ?_, Run.nil _⟩
    · omega
    · omega
  | succ m ih =>
    obtain ⟨x,y,_,hc,hr⟩ := ih
    let t := 139*187^m*(81-y)
    have inv : (256^m*7*(139*187^m) : Int)%243 = 1 := by
      have assoc : (256^m*7*(139*187^m) : Int) = (256^m*187^m)*(7*139) := by ac_rfl
      rw [assoc, Int.mul_emod, power_inverse]
      decide
    have ht : (256^m*(7*t))%243 = (81-y)%243 := by
      dsimp [t]
      have assoc : (256^m*(7*(139*187^m*(81-y))) : Int) =
          (256^m*7*(139*187^m))*(81-y) := by ac_rfl
      rw [assoc, Int.mul_emod, inv, Int.one_mul, Int.emod_emod]
    let Y := y+256^m*(7*t)
    have hy : Y%243 = 81 := by dsimp [Y]; omega
    let X := x+243^m*(7*t)
    have hx : X%7 = c%7 := by
      dsimp [X]
      have assoc : (243^m*(7*t) : Int) = (243^m*t)*7 := by ac_rfl
      rw [assoc]
      omega
    have hblock : Block Y ((256*Y+162)/243) := by
      unfold Block
      omega
    have first : Run (m+1) X ((256*Y+162)/243) := append (shift hr (7*t)) hblock
    let u := 7*(max 0 (B-X))
    have up : 0 ≤ u := by dsimp [u]; omega
    have powpos : (1 : Int) ≤ 243^(m+1) := by
      exact Int.add_one_le_iff.mpr (Int.pow_pos (by decide))
    refine ⟨X+243^(m+1)*u, _, ?_, ?_, shift first u⟩
    · have hmul := Int.mul_le_mul_of_nonneg_right powpos up
      dsimp [u] at *
      omega
    · dsimp [u]
      have assoc : (243^(m+1)*(7*max 0 (B-X)) : Int) =
          (243^(m+1)*max 0 (B-X))*7 := by ac_rfl
      rw [assoc]
      omega

#print axioms phase_cycles
#print axioms block_exact
#print axioms block_itinerary
#print axioms block_phase
#print axioms block_growth
#print axioms shift
#print axioms append
#print axioms power_inverse
#print axioms arbitrary_five_step_blocks

end TernaryPhaseGaps
