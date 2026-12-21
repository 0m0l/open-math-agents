import OMAReductions.R_Rule30_centerColumn_frequency_half_R1

namespace OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1

private theorem light_cone (x y : Nat → Int → Bool) (ux : (∀ t i, x (t+1) i=(x t (i-1) ^^ (x t i || x t (i+1))))) (uy : (∀ t i, y (t+1) i=(y t (i-1) ^^ (y t i || y t (i+1)))))
    (a : Nat) (lo hi : Int) (agree : ∀z, lo≤z → z≤hi → x a z=y 0 z)
    (k : Nat) (z : Int) (left : lo+(k:Int)≤z) (right : z≤hi-(k:Int)) :
    x (a+k) z=y k z := by
  induction k generalizing z with
  | zero => exact agree z (by omega) (by omega)
  | succ k ih =>
    rw [show a+(k+1)=a+k+1 by omega,ux (a+k) z,uy k z,
      ih (z-1) (by omega) (by omega),ih z (by omega) (by omega),
      ih (z+1) (by omega) (by omega)]

private theorem cone (x y:Nat→Int→Bool) (ux:(∀ t i, x (t+1) i=(x t (i-1) ^^ (x t i || x t (i+1))))) (uy:(∀ t i, y (t+1) i=(y t (i-1) ^^ (y t i || y t (i+1)))))
    (k:Nat) (z:Int) (same:∀v:Int,z-(k:Int)≤v→v≤z+(k:Int)→x 0 v=y 0 v) :
    x k z=y k z := by
  simpa only [Nat.zero_add] using light_cone x y ux uy 0 (z-(k:Int)) (z+(k:Int)) same k z (by omega) (by omega)

private theorem left_xor (a b c d:Bool) (diff:a≠b) :
    (a ^^ (c || d)) ≠ (b ^^ (c || d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem right_xor (a b c d:Bool) :
    ((a ^^ (b || c)) ≠ (a ^^ (b || d))) ↔ b=false ∧ c≠d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Flipping only the far western endpoint of a backward cone always flips
its apex. -/
private theorem west_endpoint (x y:Nat→Int→Bool) (ux:(∀ t i, x (t+1) i=(x t (i-1) ^^ (x t i || x t (i+1))))) (uy:(∀ t i, y (t+1) i=(y t (i-1) ^^ (y t i || y t (i+1)))))
    (k:Nat) (z:Int) (edge:x 0 (z-(k:Int))≠y 0 (z-(k:Int)))
    (same:∀v:Int,z-(k:Int)<v→v≤z+(k:Int)→x 0 v=y 0 v) :
    x k z≠y k z := by
  induction k generalizing z with
  | zero=>simpa using edge
  | succ k ih=>
    have left:=ih (z-1) (by simpa only [show z-1-(k:Int)=z-((k+1:Nat):Int) by omega] using edge)
      (fun v lo hi=>same v (by omega) (by omega))
    have mid:=cone x y ux uy k z (fun v lo hi=>same v (by omega) (by omega))
    have right:=cone x y ux uy k (z+1) (fun v lo hi=>same v (by omega) (by omega))
    rw [ux k z,uy k z,mid,right]
    exact left_xor _ _ _ _ left

/-- A flip at the eastern endpoint reaches the apex exactly when every
center along its inward diagonal is white. -/
private theorem east_endpoint (x y:Nat→Int→Bool) (ux:(∀ t i, x (t+1) i=(x t (i-1) ^^ (x t i || x t (i+1))))) (uy:(∀ t i, y (t+1) i=(y t (i-1) ^^ (y t i || y t (i+1)))))
    (k:Nat) (z:Int) (edge:x 0 (z+(k:Int))≠y 0 (z+(k:Int)))
    (same:∀v:Int,z-(k:Int)≤v→v<z+(k:Int)→x 0 v=y 0 v) :
    (x k z≠y k z) ↔ ∀i:Nat,i<k→x i (z+(k:Int)-1-(i:Int))=false := by
  induction k generalizing z with
  | zero=>
    constructor
    · intro _ _ bad;omega
    · intro _;simpa using edge
  | succ k ih=>
    have right:=ih (z+1) (by simpa only [show z+1+(k:Int)=z+((k+1:Nat):Int) by omega] using edge)
      (fun v lo hi=>same v (by omega) (by omega))
    have left:=cone x y ux uy k (z-1) (fun v lo hi=>same v (by omega) (by omega))
    have mid:=cone x y ux uy k z (fun v lo hi=>same v (by omega) (by omega))
    rw [ux k z,uy k z,←left,←mid,right_xor,right]
    constructor
    · rintro ⟨last,prev⟩ i hi
      by_cases lt:i<k
      · simpa only [show z+((k+1:Nat):Int)-1-(i:Int)=z+1+(k:Int)-1-(i:Int) by omega] using prev i lt
      · rw [show z+((k+1:Nat):Int)-1-(i:Int)=z by omega,show i=k by omega]
        exact last
    · intro all_
      refine ⟨?_,?_⟩
      · simpa only [show z+((k+1:Nat):Int)-1-(k:Int)=z by omega] using all_ k (by omega)
      · intro i hi
        simpa only [show z+((k+1:Nat):Int)-1-(i:Int)=z+1+(k:Int)-1-(i:Int) by omega] using all_ i (by omega)

private theorem alternates {a b c:Bool} (different:b≠c) : (a=c ↔ a≠b) := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The first time the nonzero copies of the singleton can reach the origin.
All cells on the deciding ray belong to the genuine unwrapped orbit. -/
private theorem compare_cone (x y:Nat→Int→Bool) (ux:(∀ t i, x (t+1) i=(x t (i-1) ^^ (x t i || x t (i+1))))) (uy:(∀ t i, y (t+1) i=(y t (i-1) ^^ (y t i || y t (i+1))))) (n:Nat)
    (pos:0<n) (single:∀z:Int,x 0 z=decide (z=0))
    (wrap:∀z:Int,-(n:Int)≤z→z≤(n:Int)→y 0 z=decide (z=0 ∨ z= -(n:Int) ∨ z=(n:Int))) :
    (x n 0=y n 0) ↔ ∀i:Nat,i<n→x i ((n:Int)-1-(i:Int))=false := by
  let u : Nat→Int→Bool := fun t => Nat.rec (motive := fun _ => Int→Bool) (fun z:Int=>decide (z=0 ∨ z=(n:Int))) (fun _ row => Rule30.step row) t
  have lu:(∀ t i, u (t+1) i=(u t (i-1) ^^ (u t i || u t (i+1)))):=fun _ _=>rfl
  have left:=west_endpoint u y lu uy n 0 (by
    change decide (0-(n:Int)=0 ∨ 0-(n:Int)=(n:Int))≠y 0 (0-(n:Int))
    rw [wrap _ (by omega) (by omega)]
    simp <;> omega)
    (by
      intro v lo hi
      change decide (v=0 ∨ v=(n:Int))=y 0 v
      rw [wrap v (by omega) (by omega)]
      simp [show v≠ -(n:Int) by omega])
  have right:=east_endpoint x u ux lu n 0 (by
    change x 0 (0+(n:Int))≠decide (0+(n:Int)=0 ∨ 0+(n:Int)=(n:Int))
    rw [single];simp <;> omega)
    (by
      intro v lo hi
      change x 0 v=decide (v=0 ∨ v=(n:Int))
      rw [single];simp [show v≠(n:Int) by omega])
  simpa only [Int.zero_add] using (alternates (a:=x n 0) left).trans right


private theorem ring_seed (n : Nat) (np : 0<n) (z : ℤ) (lo : -(n:ℤ)≤z) (hi : z≤(n:ℤ)) :
    decide ((-z) % (n:ℤ)=0)=decide (z=0 ∨ z= -(n:ℤ) ∨ z=(n:ℤ)) := by
  by_cases zero:z=0
  · subst z; simp
  by_cases west:z= -(n:ℤ)
  · subst z; simp
  by_cases east:z=(n:ℤ)
  · subst z
    rw [show -(n:ℤ)=0-(n:ℤ) by omega,Int.sub_emod_right]
    simp
  by_cases neg:z<0
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp [zero,west,east]
  · rw [show -z=((n:ℤ)-z)-(n:ℤ) by omega,Int.sub_emod_right,
       Int.emod_eq_of_lt (by omega) (by omega)]
    simp [show (n:ℤ)-z≠0 by omega,zero,west,east]

private theorem first_wrap (n : ℕ) :
    (Rule30.centerColumn n=(Nat.rec (motive := fun _ => ℤ → Bool) (fun z : ℤ => decide ((-z) % (n : ℤ) = 0)) (fun _ row => Rule30.step row) n) 0) ↔ (List.range n).all (fun t => !(Rule30.state t ((n : ℤ) - 1 - (t : ℤ))))=true := by
  by_cases zero : n=0
  · subst n; decide
  let y : Nat→Int→Bool := fun t =>
    Nat.rec (motive := fun _ => ℤ→Bool) (fun z : ℤ => decide ((-z) % (n : ℤ) = 0))
      (fun _ row => Rule30.step row) t
  have criterion := compare_cone Rule30.state y (fun _ _=>rfl) (fun _ _=>rfl) n
    (by omega) (fun _=>rfl) (fun z lo hi=>ring_seed n (by omega) z lo hi)
  change (Rule30.state n 0=y n 0) ↔ _
  rw [criterion]
  simp


private theorem sum_comparison (s r e : ℕ → ℤ)
    (localBound : ∀ n, |s n+r n|≤2*e n) (N : ℕ) :
    |∑ n ∈ Finset.range N, s n| ≤ |∑ n ∈ Finset.range N, r n|+2*∑ n ∈ Finset.range N, e n := by
  have paired (M : ℕ) : |∑ n ∈ Finset.range M, (s n+r n)| ≤ 2*∑ n ∈ Finset.range M, e n := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      exact (abs_add_le _ _).trans (add_le_add ih (localBound M))
  let S := ∑ n ∈ Finset.range N, s n
  let R := ∑ n ∈ Finset.range N, r n
  have tri := abs_add_le (S+R) (-R)
  rw [show S+R+ -R=S by ring, abs_neg] at tri
  have upper := paired N
  rw [Finset.sum_add_distrib] at upper
  change |S+R|≤_ at upper
  change |S|≤|R|+_
  linarith

/-- Signed balance on rings whose circumference equals the observation time. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * |∑ n ∈ Finset.range N,
      if (Nat.rec (motive := fun _ => ℤ → Bool) (fun z : ℤ => decide ((-z) % (n : ℤ) = 0)) (fun _ row => Rule30.step row) n) 0 then (1 : ℤ) else -1| ≤ (N : ℤ)

/-- Zero upper density of singleton cones with an all-white east boundary test. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * (∑ n ∈ Finset.range N,
      if (List.range n).all (fun t => !(Rule30.state t ((n : ℤ) - 1 - (t : ℤ)))) then (1 : ℤ) else 0) ≤ (N : ℤ)

theorem main : H1 → H2 → OMA.R_Rule30_centerColumn_frequency_half_R1.H2 := by
  intro balanced sparse k hk
  let diag (n : ℕ) : Bool := (Nat.rec (motive := fun _ => ℤ → Bool) (fun z : ℤ => decide ((-z) % (n : ℤ) = 0)) (fun _ row => Rule30.step row) n) 0
  let clear (n : ℕ) : Bool := (List.range n).all (fun t => !(Rule30.state t ((n : ℤ) - 1 - (t : ℤ))))
  let s (n : ℕ) : ℤ := if Rule30.centerColumn n then 1 else -1
  let r (n : ℕ) : ℤ := if diag n then 1 else -1
  let e (n : ℕ) : ℤ := if clear n then 1 else 0
  have identity (n : ℕ) : (Rule30.centerColumn n=diag n) ↔ clear n=true := first_wrap n
  have bound (n : ℕ) : |s n+r n|≤2*e n := by
    dsimp only [s,r,e]
    cases c : Rule30.centerColumn n <;> cases v : diag n <;> cases w : clear n <;>
      have h := identity n <;> simp_all
  obtain ⟨a,ha⟩ := balanced (2*k) (by omega)
  obtain ⟨b,hb⟩ := sparse (4*k) (by omega)
  refine ⟨max a b, ?_⟩
  intro N hN
  have hR := ha N (le_trans (le_max_left _ _) hN)
  have hE := hb N (le_trans (le_max_right _ _) hN)
  change ((2*k : ℕ) : ℤ)*|∑ n ∈ Finset.range N, r n| ≤ (N:ℤ) at hR
  change ((4*k : ℕ) : ℤ)*(∑ n ∈ Finset.range N, e n) ≤ (N:ℤ) at hE
  change (k:ℤ)*|∑ n ∈ Finset.range N, s n| ≤ (N:ℤ)
  have hcmp := mul_le_mul_of_nonneg_left (sum_comparison s r e bound N) (Int.natCast_nonneg k)
  push_cast at hR hE
  nlinarith

end OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1
