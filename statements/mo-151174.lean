import Mathlib

/-!
# Periodic orbits of a spinning rough ball in a square

Source: https://mathoverflow.net/questions/151174
Credit: @dzako

Joseph O'Rourke asks about periodic motion of an elastic rough ball,
illustrating a solid ball incident at forty-five degrees. We use the
unit square for the center of the ball and positive counterclockwise
rim velocity. The inertia coefficient is the moment of inertia divided
by mass times radius squared. In the perfectly rough elastic collision
law the velocity of the point of contact is reversed and angular
momentum about that point is conserved. Free flight is straight.
Here a collision state comprises position, translational velocity and
spin; the orientation of a marking on the ball is not tracked.
Corner hits are excluded because they have no single collision normal.

The theorem characterizes every two-impact return and exhibits families
of periods two and four for positive inertia. For the solid ball it
checks the six flights illustrated by the author, starting two fifths
of the way along the bottom edge. A divisibility criterion excludes any
repeated spin along every finite sequence of valid impacts for these
initial data. No assumption about avoiding corners forever is needed.
For published results on rough billiards and periodic orbits, see
C. Cox, R. Feres and H.-K. Zhang, https://arxiv.org/abs/1612.03355 .
-/

noncomputable section
namespace OMA.S_mo_151174

inductive Wall where
  | bottom | right | top | left
  deriving DecidableEq

structure Vel where
  x : ℝ
  y : ℝ
  spin : ℝ

def rev (u : Vel) : Vel := ⟨-u.x,-u.y,-u.spin⟩

def tang (s : Wall) (x y : ℝ) : ℝ :=
  match s with | .bottom => x | .right => y | .top => -x | .left => -y

def normal (s : Wall) (x y : ℝ) : ℝ :=
  match s with | .bottom => y | .right => -x | .top => -y | .left => x

def frame (s : Wall) (u : Vel) : Vel := ⟨tang s u.x u.y,normal s u.x u.y,u.spin⟩

def fromFrame (s : Wall) (v : Vel) : Vel :=
  match s with
  | .bottom => v
  | .right => ⟨-v.y,v.x,v.spin⟩
  | .top => ⟨-v.x,-v.y,v.spin⟩
  | .left => ⟨v.y,-v.x,v.spin⟩

def localImpact (a : ℝ) (u : Vel) : Vel :=
  ⟨((1-a)*u.x-2*a*u.spin)/(1+a), -u.y, (-2*u.x+(a-1)*u.spin)/(1+a)⟩

def impact (a : ℝ) (s : Wall) (u : Vel) := fromFrame s (localImpact a (frame s u))

def energy (a : ℝ) (u : Vel) := u.x^2+u.y^2+a*u.spin^2

def law (a : ℝ) (s : Wall) (u v : Vel) : Prop :=
  normal s v.x v.y = -normal s u.x u.y ∧
  tang s v.x v.y+v.spin = -(tang s u.x u.y+u.spin) ∧
  a*v.spin-tang s v.x v.y = a*u.spin-tang s u.x u.y
end OMA.S_mo_151174
end

noncomputable section
namespace OMA.S_mo_151174

structure Hit where
  wall : Wall
  x : ℝ
  y : ℝ
  v : Vel

def onWall (s : Wall) (x y : ℝ) : Prop :=
  match s with
  | .bottom => y=0 ∧ 0<x ∧ x<1
  | .right => x=1 ∧ 0<y ∧ y<1
  | .top => y=1 ∧ 0<x ∧ x<1
  | .left => x=0 ∧ 0<y ∧ y<1

def inside (x y : ℝ) : Prop := 0<x ∧ x<1 ∧ 0<y ∧ y<1

def flight (a : ℝ) (P Q : Hit) (t : ℝ) : Prop :=
  onWall P.wall P.x P.y ∧ onWall Q.wall Q.x Q.y ∧ P.wall ≠ Q.wall ∧
  Q.v=impact a P.wall P.v ∧ 0<t ∧ Q.x=P.x+t*Q.v.x ∧ Q.y=P.y+t*Q.v.y

def step (a : ℝ) (P Q : Hit) : Prop := ∃ t, flight a P Q t
end OMA.S_mo_151174
end

noncomputable section
namespace OMA.S_mo_151174

def opposite (s : Wall) : Wall :=
  match s with | .bottom => .top | .top => .bottom | .left => .right | .right => .left

def adjacentA (a z : ℝ) : Hit := ⟨.bottom,z,0,⟨-1,-1,-1/a⟩⟩

def adjacentB (a z : ℝ) : Hit := ⟨.right,1,1-z,⟨1,1,1/a⟩⟩

def axialA (z : ℝ) : Hit := ⟨.bottom,z,0,⟨0,-1,0⟩⟩

def axialB (z : ℝ) : Hit := ⟨.top,z,1,⟨0,1,0⟩⟩

def diamond (i : ℕ) : Hit :=
  match i%4 with
  | 0 => ⟨.bottom,1/2,0,⟨1,-1,-1⟩⟩
  | 1 => ⟨.right,1,1/2,⟨1,1,-1⟩⟩
  | 2 => ⟨.top,1/2,1,⟨-1,1,-1⟩⟩
  | _ => ⟨.left,0,1/2,⟨-1,-1,-1⟩⟩
end OMA.S_mo_151174
end

noncomputable section
namespace OMA.S_mo_151174

structure IntVel where
  x : ℤ
  y : ℤ
  spin : ℤ

def contact (s : Wall) (u : IntVel) : ℤ :=
  (match s with | .bottom => u.x | .right => u.y | .top => -u.x | .left => -u.y) + u.spin

def decoded (n : ℕ) (u : IntVel) : Vel :=
  ⟨u.x/(7:ℝ)^n,u.y/(7:ℝ)^n,u.spin/(7:ℝ)^n⟩
end OMA.S_mo_151174
end

noncomputable section
namespace OMA.S_mo_151174

def exampleHit : ℕ → Hit
  | 0 => ⟨.bottom, 2/5, 0, ⟨1, -1, 0⟩⟩
  | 1 => ⟨.top, 29/35, 1, ⟨3/7, 1, -10/7⟩⟩
  | 2 => ⟨.bottom, 48/245, 0, ⟨-31/49, -1, 60/49⟩⟩
  | 3 => ⟨.left, 0, 112/555, ⟨-333/343, 1, 130/343⟩⟩
  | 4 => ⟨.right, 1, 10097/11655, ⟨333/343, 1549/2401, 3040/2401⟩⟩
  | 5 => ⟨.left, 0, 11038/27195, ⟨-333/343, -7513/16807, -24610/16807⟩⟩
  | 6 => ⟨.bottom, 231798/604895, 0, ⟨333/343, -120979/117649, -1300/117649⟩⟩
  | _ => ⟨.bottom, 231798/604895, 0, ⟨333/343, -120979/117649, -1300/117649⟩⟩

def exampleTime : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 112/555
  | 3 => 343/333
  | 4 => 343/333
  | 5 => 26502238/67143345
  | _ => 0
end OMA.S_mo_151174
end

noncomputable section
namespace OMA.S_mo_151174
theorem main :
    (∀ a : ℝ, 0<a →
      (∀ s u v, law a s u v ↔ v=impact a s u) ∧
      (∀ s u, energy a (impact a s u)=energy a u ∧ impact a s (impact a s u)=u) ∧
      (∀ P Q t, flight a P Q t → ∀ r : ℝ, 0<r → r<t →
        inside (P.x+r*Q.v.x) (P.y+r*Q.v.y)) ∧
      (∀ P Q R t u, flight a P Q t → flight a P R u → t=u ∧ Q=R) ∧
      (∀ P Q : Hit, (step a P Q ∧ step a Q P) ↔
        onWall P.wall P.x P.y ∧ onWall Q.wall Q.x Q.y ∧ P.wall ≠ Q.wall ∧
        Q.v=rev P.v ∧ tang P.wall P.v.x P.v.y=a*P.v.spin ∧
        tang Q.wall P.v.x P.v.y=a*P.v.spin ∧
        ∃ t : ℝ, 0<t ∧ P.x=Q.x+t*P.v.x ∧ P.y=Q.y+t*P.v.y) ∧
      (∀ P Q : Hit, step a P Q ∧ step a Q P →
        (Q.wall=opposite P.wall → P.v.spin=0 ∧ tang P.wall P.v.x P.v.y=0) ∧
        (Q.wall≠opposite P.wall → |P.v.x|=|P.v.y|)) ∧
      (∀ z : ℝ, 0<z → z<1 →
        (step a (adjacentA a z) (adjacentB a z) ∧ step a (adjacentB a z) (adjacentA a z)) ∧
        (step a (axialA z) (axialB z) ∧ step a (axialB z) (axialA z))) ∧
      (∀ i : ℕ, flight a (diamond i) (diamond (i+1)) (1/2) ∧ diamond (i+4)=diamond i)) ∧
    (∀ k : ℕ, k<6 → flight (2/5) (exampleHit k) (exampleHit (k+1)) (exampleTime k)) ∧
    (∀ h : ℕ → Hit, h 0=exampleHit 0 → (∀ i, i<6 → step (2/5) (h i) (h (i+1))) →
      (h 6).x=231798/604895 ∧ (h 6).v.spin= -1300/117649 ∧ h 6 ≠ h 0) ∧
    (∀ k : ℕ, ∀ h : ℕ → Hit, ∀ u : IntVel, (h 0).v=decoded 0 u → (¬7 ∣ contact (h 0).wall u) →
      (∀ i, i<k → step (2/5) (h i) (h (i+1))) →
      ∀ i j, i<j → j≤k → (h i).v.spin ≠ (h j).v.spin) ∧
    (∀ k : ℕ, ∀ h : ℕ → Hit, h 0=exampleHit 0 → (∀ i, i<k → step (2/5) (h i) (h (i+1))) →
      ∀ i j, i<j → j≤k → (h i).v.spin ≠ (h j).v.spin) := by
  sorry
end OMA.S_mo_151174
end
