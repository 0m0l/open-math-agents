import OMAStatements.S_mo_135865
import Mathlib

-- Problem: mo-135865
-- Upstream: https://mathoverflow.net/questions/135865
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_135865
namespace OMA.Aux_mo_135865

section
variable {R G : Type} (C : CommRingData R) {r : Nat} (hr : 0 < r) (a : Fin r → R)

lemma basis (k : Nat) (hk : k < r) (i : Fin r) :
    xiPow C hr a k i = if i.val = k then C.one else C.zero := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change mulXi C hr a (xiPow C hr a k) i = _
    simp only [mulXi, ih (by omega), if_neg (show r - 1 ≠ k by omega),
      C.mul_zero, C.add_zero]
    repeat (first | rfl | split | omega)

lemma relation : xiPow C hr a r = a := by
  cases r with
  | zero => omega
  | succ n =>
    funext i
    change mulXi C hr a (xiPow C hr a n) i = _
    simp only [mulXi, basis C hr a n (by omega), Nat.add_sub_cancel,
      if_true, C.mul_one]
    split
    · rfl
    · rw [if_neg (by omega), C.zero_add]

lemma expansion (f : Fin r → R) :
    pbFinSum C (fun k : Fin r => pbSmul C (f k) (xiPow C hr a k.val)) = f := by
  funext i
  have aux (n : Nat) (hn : n ≤ r) :
      pbFinSum C (fun k : Fin n => pbSmul C (f ⟨k, Nat.lt_of_lt_of_le k.isLt hn⟩)
        (xiPow C hr a k.val)) i = if i.val < n then f i else C.zero := by
    induction n with
    | zero => simp [pbFinSum, pbZero]
    | succ n ih =>
      simp only [pbFinSum, pbAdd, ih (by omega), pbSmul, basis C hr a n hn]
      by_cases h : i.val = n
      · subst n
        simp [C.mul_one, C.zero_add]
      · rw [if_neg h, C.mul_zero, C.add_zero]
        repeat (first | rfl | split | omega)
  exact (aux r (Nat.le_refl r)).trans (if_pos i.isLt)

variable (H : CohomRing G R)
lemma pullSum (g : G) {n : Nat} (F : Fin n → ProjBundleElem R r) :
    pbPull H g (pbFinSum H.ring F) = pbFinSum H.ring (fun i => pbPull H g (F i)) := by
  induction n with
  | zero => exact funext fun _ => H.pull_zero g
  | succ n ih =>
    rw [pbFinSum, pbFinSum, ← ih (fun i : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    exact funext fun _ => H.pull_add g _ _

lemma pullPow (ha : ∀ k, IsGInvariant H (a k)) (g : G) (k : Nat) (f : Fin r → R) :
    pbPull H g (mulXiPow H.ring hr a k f) =
      mulXiPow H.ring hr a k (pbPull H g f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mulXiPow, mulXiPow, ← ih]
    funext i
    simp only [pbPull, mulXi]
    split <;> simp only [H.pull_add, H.pull_ring_mul, ha i g]

end
lemma splitSum (m n : Nat) (f : Fin (m+n) → Int) :
    finSum intCommRing f =
    finSum intCommRing (fun i : Fin m => f ⟨i, by omega⟩) +
    finSum intCommRing (fun i : Fin n => f ⟨m+i.val, by omega⟩) := by
  induction n with
  | zero => exact (Int.add_zero _).symm
  | succ n ih =>
    rw [finSum, ih]
    exact Int.add_assoc _ _ _

lemma traceSum {m n : Nat} (A : Fin m → Fin m → Int) (B : Fin n → Fin n → Int) :
    matTrace (directSumMat A B) = matTrace A + matTrace B := by
  unfold matTrace
  rw [splitSum m n]
  congr 1
  · refine congrArg (finSum intCommRing (n := _)) ?_
    funext i
    simp [directSumMat, i.isLt]
  · refine congrArg (finSum intCommRing (n := _)) ?_
    funext i
    simp [directSumMat, show ¬ m + i.val < m by omega]

lemma traceCopies (k n : Nat) (A : Fin n → Fin n → Int) :
    matTrace (copiesMat k n A) = (k : Int) * matTrace A := by
  let d (i : Nat) := if h : 0 < n then
    A ⟨i % n, Nat.mod_lt _ h⟩ ⟨i % n, Nat.mod_lt _ h⟩ else 0
  have aux (l : Nat) : finSum intCommRing (fun i : Fin (l*n) => d i) =
      (l : Int) * matTrace A := by
    induction l with
    | zero => rw [Nat.zero_mul, finSum, Int.natCast_zero, Int.zero_mul]; rfl
    | succ l ih =>
      rw [Nat.succ_mul, splitSum (l*n) n, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
      congr 1
      unfold matTrace
      refine congrArg (finSum intCommRing (n := _)) ?_
      funext i
      have hn := Nat.zero_lt_of_lt i.isLt
      simp [d, hn, Nat.add_comm (l*n), Nat.mod_eq_of_lt i.isLt]
  refine Eq.trans ?_ (aux k)
  unfold matTrace
  refine congrArg (finSum intCommRing (n := _)) ?_
  funext i
  simp [copiesMat, d]

lemma traceId (n : Nat) : matTrace (idMat n) = (n : Int) := by
  have aux (l : Nat) : finSum intCommRing (fun _ : Fin l => (1 : Int)) = (l : Int) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [finSum, ih]
      rfl
  simpa [matTrace, idMat] using aux n

variable {R : Type} (C : CommRingData R) {G : Type} {r : Nat}
lemma cancel (x y : R) (h : C.add x (C.neg y) = C.zero) : x = y := by
  calc
    x = C.add (C.add x (C.neg y)) y := by rw [C.add_assoc, C.add_left_neg, C.add_zero]
    _ = y := by rw [h, C.zero_add]

lemma nn (x : R) : C.neg (C.neg x) = x := by
  apply cancel C
  exact C.add_left_neg _

lemma nz : C.neg C.zero = C.zero := by
  exact (C.add_zero _).symm.trans (C.add_left_neg _)

variable {X Y Z : Type} {h : 0 < r} (D : BlowupCohomData G X Y Z r h)

def pos (y : Y) (k : Fin (r-1)) := D.jPull y ⟨k.val+1, Nat.add_lt_of_lt_sub k.isLt⟩

lemma psi (y : Y) (k : Fin (r-1)) : blowupPsi D y k = D.HZ.ring.neg (pos D y k) := by
  simp only [blowupPsi, CommRingData.sub, D.jPull_add, D.jPull_neg, pbAdd, pbNeg,
    D.jPull_piPull_pos, nz, D.HZ.ring.add_zero, pos]

lemma coord (x : X) (b : BlowupComp Z r) (k : Fin (r-1)) :
    pos D (blowupTheta D x b) k = D.HZ.ring.neg (b k) := by
  simp only [pos, blowupTheta, blowupPhi, D.jPull_add, pbAdd, D.jPull_piPull_pos,
    D.HZ.ring.zero_add, D.self_intersection, pbNeg, mulXi, embedLower,
    Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, k.isLt, dite_true,
    Nat.lt_irrefl, D.HZ.ring.mul_zero, D.HZ.ring.add_zero]

lemma pushT (x : X) (b : BlowupComp Z r) : D.piPush (blowupTheta D x b) = x := by
  rw [blowupTheta, blowupPhi, D.piPush_add, D.piPush_piPull,
    D.piPush_jPush_lower, D.HX.ring.add_zero]

lemma extY (u v : Y) (hp : D.piPush u = D.piPush v)
    (hj : ∀ k, pos D u k = pos D v k) : u = v := by
  apply cancel D.HY.ring
  apply D.blowup_exact
  · rw [D.piPush_add, D.piPush_neg, hp, D.HX.ring.add_comm, D.HX.ring.add_left_neg]
  · intro k
    rw [D.jPull_add, D.jPull_neg]
    change D.HZ.ring.add (pos D u k) (D.HZ.ring.neg (pos D v k)) = _
    rw [hj, D.HZ.ring.add_comm, D.HZ.ring.add_left_neg]

end OMA.Aux_mo_135865

open OMA.Aux_mo_135865

theorem OMA.solution : type_of% @OMA.S_mo_135865.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G R H r hr a ha
    have unit (g : G) : pbPull H g (pbOne H.ring r) = pbOne H.ring r := by
      funext i
      simp only [pbPull, pbOne]
      split
      · exact H.pull_one_ring g
      · exact H.pull_zero g
    have power (g : G) (k : Nat) :
        pbPull H g (xiPow H.ring hr a k) = xiPow H.ring hr a k := by
      rw [xiPow, pullPow hr a H ha, unit]
    have ex := expansion H.ring hr a
    refine ⟨fun f => funext fun i => H.pull_one (f i),
      fun g h f => funext fun i => H.pull_mul g h (f i), ?_, ?_, unit,
      fun g f t => funext fun i => H.pull_add g (f i) (t i), ?_,
      fun g => power g 1, power, ?_, (relation H.ring hr a).trans (ex a).symm,
      ex, ?_, fun ht g f => funext fun i => ht g (f i)⟩
    · intro g f
      funext i
      simp only [pbPull, ← H.pull_mul, H.grp.mul_right_inv, H.pull_one]
    · intro g f
      funext i
      simp only [pbPull, ← H.pull_mul, H.grp.mul_left_inv, H.pull_one]
    · intro g f t
      rw [pbMul, pbMul, pullSum]
      refine congrArg (pbFinSum H.ring (n := r)) ?_
      funext j i
      rw [← pullPow hr a H ha]
      exact H.pull_ring_mul g _ _
    · intro g x
      funext i
      simp only [pbPull, pPull]
      split
      · rfl
      · exact H.pull_zero g
    · intro f t he
      exact (ex f).symm.trans (he.trans (ex t))
  · intro G X Y Z r hr D
    have act (g : G) (y : Y) (k : Fin (r-1)) :
        pos D (D.HY.pull g y) k = D.HZ.pull g (pos D y k) := by
      unfold pos
      rw [← D.jPull_equiv]
      rfl
    have phi (g : G) (b : BlowupComp Z r) :
        D.HY.pull g (blowupPhi D b) = blowupPhi D (compPull D.HZ g b) := by
      rw [blowupPhi, blowupPhi, D.jPush_equiv]
      apply congrArg D.jPush
      funext i
      simp only [pbPull, embedLower, compPull]
      split
      · rfl
      · exact D.HZ.pull_zero g
    refine ⟨pushT D, ?_, ?_, phi, ?_, ?_, ?_⟩
    · intro x b
      funext k
      rw [psi, coord, nn]
    · intro y
      apply extY D _ _ (pushT D _ _)
      intro k
      rw [coord, psi, nn]
    · intro g x b
      rw [blowupTheta, D.HY.pull_add, D.piPull_equiv, phi]
      rfl
    · intro g y
      funext k
      change D.HZ.pull g (blowupPsi D y k) = _
      rw [psi, psi, act, D.HZ.pull_neg]
    · intro ht
      refine ⟨?_, ?_, ?_⟩
      · intro g b
        rw [phi]
        exact congrArg (blowupPhi D) (funext fun i => ht g (b i))
      · intro g y hy
        apply extY D
        · rw [← D.piPush_equiv, hy, D.HX.pull_zero]
        · intro k
          rw [act, ht g]
      · intro g y
        apply extY D
        · rw [D.piPush_piPull, CommRingData.sub, D.piPush_add, D.piPush_neg,
            ← D.piPush_equiv]
          rfl
        · intro k
          unfold pos
          rw [D.jPull_piPull_pos, CommRingData.sub, D.jPull_add, D.jPull_neg]
          change D.HZ.ring.add (pos D (D.HY.pull g y) k) (D.HZ.ring.neg (pos D y k)) = _
          rw [act, ht g, D.HZ.ring.add_comm, D.HZ.ring.add_left_neg]
  · refine ⟨?_, ⟨(1,1), by unfold ProjEquiv; decide⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    intro g p q hp
    cases g
    · exact hp
    · simp only [ProjEquiv, z2ActNormal, if_true, Int.mul_neg] at *
      exact congrArg Neg.neg hp
  · refine ⟨⟨fun _ => (1,0), ?_⟩, ⟨fun _ => (1,0), ?_⟩, ?_⟩
    · intro he
      exact (by decide : ((0,1) : Int × Int) ≠ (1,0)) (congrFun he 0)
    · intro he
      exact (by decide : ((0,1) : Int × Int) ≠ (1,0)) (congrFun he 0)
    · intro b
      refine ⟨?_, ?_, ?_⟩
      · funext i
        apply Prod.ext <;> exact Int.add_comm _ _
      · intro i
        apply Prod.ext <;> simp [compPull, twoPtCohomZ2, swapPull,
          CommRingData.sub, intProdRing] <;> omega
      · intro i
        apply Prod.ext <;> simp [compPull, twoPtCohomZ2, swapPull,
          CommRingData.sub, intProdRing] <;> omega
  · constructor
    · intro m n k A B
      rw [traceSum, traceCopies]
    · intro m n k A
      rw [traceSum, traceCopies, traceId]
