import OMAStatements.S_mo_193604
import Mathlib

-- Problem: mo-193604
-- Upstream: https://mathoverflow.net/questions/193604
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_193604
namespace OMA.Aux_mo_193604

lemma addSum {m : ℕ} (v w : Fin m → ℤ) :
    sumFin m (vecAdd v w) = sumFin m v + sumFin m w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold vecAdd at ih ⊢
    rw [sumFin, sumFin, sumFin]
    rw [ih (fun i => v i.castSucc) (fun i => w i.castSucc)]
    ring

lemma parity {m : ℕ} (v : Fin m → ℤ) (a : ℤ) (h : ∀ i, v i % 2 = a % 2) :
    sumFin m v % 2 = (m * a) % 2 := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have e := ih (fun i => v i.castSucc) (fun i => h _)
    have f := h (Fin.last m)
    rw [sumFin, Nat.cast_succ, add_mul, one_mul]
    omega

variable {n : ℕ} {v : Fin (2*n) → ℤ}

lemma evenSum (hn : 1 ≤ n) (h : InWeightLattice n v) : sumFin (2*n) v % 2 = 0 := by
  rw [parity v (v ⟨0, by omega⟩) (fun i => h i _), Nat.cast_mul, Nat.cast_ofNat,
    mul_assoc]
  omega

lemma modifyLast {m : ℕ} (v : Fin m → ℤ) (hm : 0 < m) (g : ℤ → ℤ) :
    sumFin m (fun i => if i.val + 1 = m then g (v i) else v i) =
      sumFin m v - v ⟨m-1, by omega⟩ + g (v ⟨m-1, by omega⟩) := by
  cases m with
  | zero => omega
  | succ m =>
    have h : ∀ i : Fin m, i.val ≠ m := fun i => i.isLt.ne
    simp [sumFin, h, Fin.last]

lemma constantSum (m : ℕ) (a : ℤ) : sumFin m (fun _ => a) = m * a := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => rw [sumFin, ih, Nat.cast_succ, add_mul, one_mul]

lemma onto (hn : 1 ≤ n) (a b : ℤ) (hb : b % 2 = 0) :
    ∃ w, InWeightLattice n w ∧ centerMap hn w = (decide (a % 2 ≠ 0), decide (b % 4 ≠ 0)) := by
  let d := b - 2 * ((n : ℤ) * a)
  let w : Fin (2*n) → ℤ := fun i => if i.val + 1 = 2*n then a + d else a
  have hw (i) : w i % 2 = a % 2 := by
    unfold w d
    split <;> omega
  have hs : sumFin (2*n) w = b := by
    unfold w
    rw [modifyLast (m := 2*n) (fun _ => a) (by omega) (fun x => x + d), constantSum]
    unfold d
    push_cast
    ring
  exact ⟨w, fun i j => (hw i).trans (hw j).symm, by simp [centerMap, phi1, phi2, hw, hs]⟩

lemma squareMod (x : ℤ) (hx : x % 2 = 0) : x*x % 8 = 2*x % 8 := by
  let k := x / 4
  rcases show x = 4*k ∨ x = 4*k+2 by unfold k; omega with h|h
  · rw [h, show 4*k*(4*k) = 8*(2*k*k) by ring]
    omega
  · rw [h, show (4*k+2)*(4*k+2) = 8*(2*k*k+2*k)+4 by ring]
    omega

lemma rootMod {m : ℕ} (w : Fin m → ℤ) (h : ∀ i, w i % 2 = 0) :
    normSq w % 8 = 2 * sumFin m w % 8 := by
  unfold normSq dotInt
  induction m with
  | zero => rfl
  | succ m ih =>
    have e := ih (fun i => w i.castSucc) (fun i => h _)
    have f := squareMod _ (h (Fin.last m))
    simp only [sumFin]
    omega

lemma oddBound {m : ℕ} (w : Fin m → ℤ) (h : ∀ i, w i % 2 ≠ 0) :
    (m : ℤ) ≤ normSq w := by
  unfold normSq dotInt
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have e := ih (fun i => w i.castSucc) (fun i => h _)
    have f := h (Fin.last m)
    have g : 0 < w (Fin.last m) * w (Fin.last m) := mul_self_pos.mpr (by omega)
    rw [sumFin, Nat.cast_succ]
    omega

lemma sum4 (x : Fin 4 → ℤ) : sumFin 4 x = x 0 + x 1 + x 2 + x 3 := by
  simp only [sumFin, zero_add]
  rfl

lemma equations (x : Fin 4 → ℤ) (hx : InWeightLattice 2 x) :
    2 * triality4 x 0 = x 0 + x 1 + x 2 + x 3 ∧
    2 * triality4 x 1 = x 0 + x 1 - x 2 - x 3 ∧
    2 * triality4 x 2 = x 0 - x 1 + x 2 - x 3 ∧
    2 * triality4 x 3 = x 0 - x 1 - x 2 + x 3 := by
  have e := evenSum (by decide) hx
  change sumFin 4 x % 2 = 0 at e
  rw [sum4] at e
  change 2 * ((x 0 + x 1 + x 2 + x 3) / 2) = _ ∧
    2 * ((x 0 + x 1 - x 2 - x 3) / 2) = _ ∧
    2 * ((x 0 - x 1 + x 2 - x 3) / 2) = _ ∧
    2 * ((x 0 - x 1 - x 2 + x 3) / 2) = _
  omega

lemma tWeight (x : Fin 4 → ℤ) (hx : InWeightLattice 2 x) :
    InWeightLattice 2 (triality4 x) := by
  have e := equations x hx
  have a : x 0 % 2 = x 1 % 2 := hx 0 1
  have b : x 0 % 2 = x 2 % 2 := hx 0 2
  have c : x 0 % 2 = x 3 % 2 := hx 0 3
  have p (i : Fin 4) : triality4 x i % 2 = triality4 x 0 % 2 := by
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl|rfl|rfl|rfl <;> omega
  exact fun i j => (p i).trans (p j).symm

lemma tSum (x : Fin 4 → ℤ) (hx : InWeightLattice 2 x) :
    sumFin 4 (triality4 x) = 2 * x 0 := by
  rw [sum4]
  have e := equations x hx
  omega

lemma tTwice (x : Fin 4 → ℤ) (hx : InWeightLattice 2 x) :
    triality4 (triality4 x) = x := by
  have e := equations x hx
  have f := equations _ (tWeight x hx)
  funext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl|rfl|rfl|rfl <;> omega

lemma tDot (x y : Fin 4 → ℤ) (hx : InWeightLattice 2 x) (hy : InWeightLattice 2 y) :
    dotInt (triality4 x) (triality4 y) = dotInt x y := by
  obtain ⟨a,b,c,d⟩ := equations x hx
  obtain ⟨e,f,g,h⟩ := equations y hy
  unfold dotInt
  rw [sum4, sum4]
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  simp only [mul_add, show ∀ u v : ℤ, 4 * (u*v) = (2*u)*(2*v) from fun u v => by ring,
    a,b,c,d,e,f,g,h]
  ring

lemma flipParity (w : Fin (2*n) → ℤ) (i) : outerFlip w i % 2 = w i % 2 := by
  unfold outerFlip
  split <;> omega

lemma noFour (hn : 3 ≤ n) (hv : InWeightLattice n v)
    (hs : v ⟨0, by omega⟩ % 2 = 0 → sumFin (2*n) v % 4 = 0) : normSq v ≠ 4 := by
  by_cases h : v ⟨0, by omega⟩ % 2 = 0
  · have e := rootMod v (fun i => (hv i _).trans h)
    specialize hs h
    omega
  · have e := oddBound v (fun i => (hv i _).trans_ne h)
    omega

lemma witness (hn : 1 ≤ n) : ∃ w, InSO n hn w ∧ normSq w = 4 := by
  let w : Fin (2*n) → ℤ := fun i => if i.val + 1 = 2*n then 2 else 0
  have hw (i) : w i % 2 = 0 := by unfold w; split <;> decide
  refine ⟨w, ⟨fun i j => (hw i).trans (hw j).symm, by simp [phi1, hw]⟩, ?_⟩
  have e (i) : w i * w i = if i.val + 1 = 2*n then 4 else 0 := by
    unfold w
    split <;> decide
  unfold normSq dotInt
  simp only [e]
  rw [modifyLast (m := 2*n) (fun _ => 0) (by omega) (fun _ => 4), constantSum]
  simp

lemma xorTwo (a b : ℤ) :
    decide ((a+b) % 2 ≠ 0) = xor (decide (a % 2 ≠ 0)) (decide (b % 2 ≠ 0)) := by
  by_cases h : a % 2 = 0 <;> by_cases k : b % 2 = 0 <;> simp [h,k] <;> omega

lemma xorMod (a b : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    decide ((a+b) % 4 ≠ 0) = xor (decide (a % 4 ≠ 0)) (decide (b % 4 ≠ 0)) := by
  by_cases h : a % 4 = 0 <;> by_cases k : b % 4 = 0 <;> simp [h,k] <;> omega

end OMA.Aux_mo_193604
open OMA.Aux_mo_193604

theorem OMA.solution : type_of% @OMA.S_mo_193604.main := by
  refine ⟨?_, ?_, ⟨tTwice, tDot, tWeight, ?_, ?_⟩, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v w hv hw
      constructor
      · intro i j
        have a := hv i j
        have b := hw i j
        unfold vecAdd
        omega
      · apply Prod.ext
        · simp only [centerMap, z2Add, phi1, vecAdd]
          exact xorTwo _ _
        · simp only [centerMap, z2Add, phi2, addSum]
          exact xorMod _ _ (evenSum hn hv) (evenSum hn hw)
    · intro v hv
      simp only [centerMap, phi1, phi2, InRootLattice, Prod.mk.injEq, decide_eq_false_iff_not, ne_eq, not_not]
      constructor
      · exact fun ⟨h,s⟩ => ⟨fun i => (hv i _).trans h, s⟩
      · exact fun ⟨h,s⟩ => ⟨h _,s⟩
    · rintro ⟨a,b⟩
      cases a <;> cases b
      · exact onto hn 0 0 rfl
      · exact onto hn 0 2 rfl
      · exact onto hn 1 0 rfl
      · exact onto hn 1 2 rfl
    · intro S h hc
      have a : S (false,true) → S (true,false) → S (true,true) := hc (false,true) (true,false)
      have b : S (false,true) → S (true,true) → S (true,false) := hc (false,true) (true,true)
      have c : S (true,false) → S (true,true) → S (false,true) := hc (true,false) (true,true)
      simp [Prod.forall, Bool.forall_bool, h]
      tauto
  · intro n hn
    let l : Fin (2*n) := ⟨2*n-1, by omega⟩
    have sf (v : Fin (2*n) → ℤ) : sumFin (2*n) (outerFlip v) =
        sumFin (2*n) v - v l + -v l := modifyLast v (by omega) Neg.neg
    have wf (v : Fin (2*n) → ℤ) : InWeightLattice n v ↔ InWeightLattice n (outerFlip v) := by
      simp only [InWeightLattice, flipParity]
    refine ⟨?_, ?_, wf, ?_, ?_, ?_⟩
    · intro v
      funext i
      unfold outerFlip
      split <;> simp
    · intro v w
      unfold dotInt
      apply congrArg (sumFin (2*n))
      funext i
      unfold outerFlip
      split <;> simp
    · intro v
      simp only [InRootLattice, flipParity, sf]
      apply and_congr_right
      intro h
      specialize h l
      omega
    · intro v
      simp only [InSO, ← wf, phi1, flipParity]
    · intro v
      simp only [InSemiSpinPlus, InSemiSpinMinus, ← wf, phi1, phi2, flipParity, sf,
        decide_eq_false_iff_not, ne_eq, not_not, decide_eq_decide]
      apply and_congr_right
      intro hv
      have e := evenSum hn hv
      have a := hv ⟨0, by omega⟩ l
      omega
  · intro v hv
    have w : InWeightLattice 2 v := fun i j => (hv.1 i).trans (hv.1 j).symm
    have a : sumFin 4 v % 4 = 0 := hv.2
    rw [sum4] at a
    have b := (equations v w).1
    have c : v (0 : Fin 4) % 2 = 0 := hv.1 _
    constructor
    · intro i
      have e : triality4 v i % 2 = triality4 v (0 : Fin 4) % 2 := tWeight v w i _
      rw [e]
      omega
    · change sumFin 4 (triality4 v) % 4 = 0
      rw [tSum v w]
      omega
  · intro v hv
    simp only [InSO, InSemiSpinPlus, hv, tWeight v hv, true_and, phi1, phi2,
      decide_eq_false_iff_not, ne_eq, not_not]
    change v (0 : Fin 4) % 2 = 0 ↔ sumFin 4 (triality4 v) % 4 = 0
    rw [tSum v hv]
    omega
  · intro n hn
    have p (v) (h : InSemiSpinPlus n v) : normSq v ≠ 4 := by
      apply noFour hn h.1
      intro _
      simpa only [phi2, decide_eq_false_iff_not, ne_eq, not_not] using h.2
    have m (v) (h : InSemiSpinMinus n (by omega) v) : normSq v ≠ 4 := by
      apply noFour hn h.1
      intro e
      have a := h.2
      simpa only [phi1, phi2, e, ne_eq, not_true_eq_false, decide_false,
        false_eq_decide_iff, not_not] using a
    have s := witness (n := n) (by omega)
    refine ⟨s, p, m, ?_, ?_⟩
    · obtain ⟨v,hv,e⟩ := s
      rintro ⟨f,h,g⟩
      exact p _ (g v hv) ((h v).trans e)
    · obtain ⟨v,hv,e⟩ := s
      rintro ⟨f,h,g⟩
      exact m _ (g v hv) ((h v).trans e)
