import OMAStatements.S_mo_113936
import Mathlib

-- Problem: mo-113936
-- Upstream: https://mathoverflow.net/questions/113936
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_113936
namespace OMA.Aux_mo_113936

variable {K : Type} (R : RingData K)

lemma az (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma cancel (a b : K) (h : R.add a (R.neg b) = R.zero) : a = b := by
  have e := congrArg (fun x => R.add x b) h
  change R.add (R.add a (R.neg b)) b = R.add R.zero b at e
  rwa [R.add_assoc, R.add_comm (R.neg b), R.add_neg, az, R.zero_add] at e

lemma gap {F : IdealFiltration R} (t : AdicTower R F) (n m : Nat) (h : n ≤ m) :
    F.mem n (R.add (t.seq m) (R.neg (t.seq n))) := by
  induction m, h using Nat.le_induction with
  | base => rw [R.add_neg]; exact F.mem_zero _
  | succ m hm ih =>
    have e := F.mem_add n _ _ (F.antitone n m _ hm (t.compat m)) ih
    rwa [R.add_assoc, ← R.add_assoc (R.neg (t.seq m)), R.add_comm (R.neg (t.seq m)),
      R.add_neg, R.zero_add] at e

lemma zm (a : K) : R.mul R.zero a = R.zero := by
  have h := R.right_distrib R.zero R.zero a
  rw [R.zero_add] at h
  have e := congrArg (fun x => R.add x (R.neg (R.mul R.zero a))) h
  rw [R.add_neg, R.add_assoc, R.add_neg, az] at e
  exact e.symm

lemma sumX (g : Nat → K) (n : Nat) :
    fpsSum R (n+1) (fun i => R.mul (fpsX R i) (g i)) = g 1 := by
  induction n with
  | zero => simp [fpsSum, fpsX, zm, R.one_mul, R.zero_add]
  | succ n ih =>
    rw [fpsSum, ih]
    exact (congrArg (R.add (g 1)) (zm R (g (n+2)))).trans (az R _)

lemma shift (f : FPS K) : fpsMul R (fpsX R) f = fpsShift R f := by
  funext n
  cases n with
  | zero => exact zm R (f 0)
  | succ n => exact sumX R (fun i => f (n+1-i)) n

lemma dual (a : F2Dual) : f2DualMul f2DualX a = ⟨false, a.c0⟩ := by
  rcases a with ⟨c,d⟩
  cases c <;> cases d <;> rfl

lemma kernel (a : F2Dual) : f2DualMul f2DualX a = f2DualZero ↔ f2DualEps a = false := by
  simp [dual, f2DualZero, f2DualEps]

lemma exactDual (a : F2Dual) :
    f2DualEps a = false ↔ ∃ b, f2DualMul f2DualX b = a := by
  constructor
  · intro h
    exact ⟨⟨a.c1,false⟩, (dual _).trans (congrArg (fun c => F2Dual.mk c a.c1) h.symm)⟩
  · rintro ⟨b,rfl⟩
    rfl

end OMA.Aux_mo_113936
open OMA.Aux_mo_113936

theorem OMA.solution : type_of% @OMA.S_mo_113936.main := by
  refine ⟨⟨?_, ?_⟩, ?_, rfl, fun a => (kernel a).trans (exactDual a), exactDual,
    fun c => ⟨⟨c,false⟩,rfl⟩, fun _ => rfl, ?_⟩
  · intro K R F G N hn fg gf
    have le (n : Nat) : n ≤ N * n := Nat.le_mul_of_pos_left n hn
    refine ⟨fun t => ⟨t.seq, fun n => fg n _ (t.compat n)⟩,
      fun u => ⟨fun n => u.seq (N*n), fun n => gf n _ (gap R u _ _
        (Nat.mul_le_mul_left N (Nat.le_succ n)))⟩, ?_, ?_⟩
    · exact fun t n => gap R t n _ (le n)
    · exact fun u n => gap R u n _ (le n)
  · intro K R t n
    exact cancel R _ _ (gap R t 0 n (Nat.zero_le n))
  · intro K R
    refine ⟨shift R, ?_, ?_, fun c => ⟨fun _ => c,rfl⟩⟩
    · intro f g h
      rw [shift, shift] at h
      funext n
      exact congrFun h (n+1)
    · intro f
      constructor
      · intro h
        refine ⟨fun n => f (n+1), ?_⟩
        refine (shift R (fun n => f (n+1))).trans ?_
        funext n
        cases n
        · exact h.symm
        · rfl
      · rintro ⟨g,rfl⟩
        rw [shift]
        rfl
  · intro m s r hs hr
    let v := fun i => F2Dual.mk (s true i).c1 false
    have e : (fun i => f2DualMul f2DualX (v i)) = s true := by
      funext i
      have h : f2DualMul f2DualX (s true i) = f2DualZero := by
        rw [hs, show (f2DualEps f2DualX && true) = (f2DualEps f2DualZero && true) from rfl,
          ← hs f2DualZero true i]
        rfl
      exact (dual _).trans (congrArg (fun c => F2Dual.mk c (s true i).c1)
        ((kernel _).mp h).symm)
    have h := hr f2DualX v
    rw [e] at h
    exact fun ht => Bool.false_ne_true (h.symm.trans ht)
