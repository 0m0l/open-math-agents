import OMAStatements.S_mo_41414
import Mathlib

-- Problem: mo-41414
-- Upstream: https://mathoverflow.net/questions/41414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_41414

namespace OMA.Aux_mo_41414

lemma step (n t : Nat) :
    hilbPn (n+1) (t+1) - hilbPn (n+1) t = hilbPn n (t+1) := by
  unfold hilbPn
  rw [show t+1+(n+1) = (t+(n+1))+1 by omega, binomNat,
    show t+1+n = t+(n+1) by omega]
  omega

lemma diffs (k n d t : Nat) (h : d ≤ t) :
    OMA.S_mo_41414.fwdDiff k (hilbHyp (n+k) d) t = hilbHyp n d (t+k) := by
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    rw [OMA.S_mo_41414.fwdDiff, show n+(k+1) = n+1+k by omega, ih _ _ (by omega), ih _ _ h]
    unfold hilbHyp
    rw [← Nat.add_assoc t k 1]
    rw [show t+1+k = t+k+1 by omega, show t+k+1-d = t+k-d+1 by omega]
    have a := step n (t+k)
    have b := step n (t+k-d)
    omega

lemma linearPn (t : Nat) : hilbPn 1 t = (t : Int) + 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := step 0 t
    change hilbPn 1 (t+1) - hilbPn 1 t = hilbPn 0 (t+1) at h
    have e : hilbPn 0 (t+1) = 1 := by simp [hilbPn, binomNat]
    omega

lemma degree (k d t : Nat) (h : d ≤ t) :
    OMA.S_mo_41414.fwdDiff k (hilbHyp (k+1) d) t = (d : Int) := by
  rw [Nat.add_comm k 1, diffs _ _ _ _ h, hilbHyp, linearPn, linearPn]
  omega

end OMA.Aux_mo_41414

open OMA.Aux_mo_41414

theorem OMA.solution : type_of% @OMA.S_mo_41414.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨degree k, ?_, ?_⟩
    · intro a b
      constructor
      · intro e
        have h := degree k a (a+b) (by omega)
        rw [e, degree k b _ (by omega)] at h
        omega
      · exact congrArg _
    · rintro N ⟨f, hf, inj⟩
      apply not_injective_infinite_finite (fun i => (⟨f i, Nat.lt_succ_of_le (hf i)⟩ : Fin (N+1)))
      intro i j e
      exact inj i j (congrArg (hilbHyp (k+1)) (congrArg Fin.val e))
  · intro NS I H K C m N hp hodge dom
    let B : Int := 2 * I H H + (N : Int) * N + (m : Int) * N * I H H
    have bound (Y : NS) (g : Int) (hc : C Y) (hl : 1 ≤ I H Y) (hu : I H Y ≤ N)
        (adj : 2*g-2 = I Y Y + I K Y) : 2 * I H H * g ≤ B := by
      have a := (hodge Y).trans (mul_self_le_mul_self (by omega) hu)
      have b := mul_le_mul_of_nonneg_right
        ((dom Y hc).trans (mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg m))) hp.le
      unfold B
      linarith only [a, b, congrArg (fun x => x * I H H) adj]
    refine ⟨fun Y g hc hl hu _ adj => bound Y g hc hl hu adj, ?_⟩
    rintro ⟨Y, g, hc, hd, hg, ha, inj⟩
    have bg (i : Nat) : g i ≤ B := by
      have h := bound (Y i) (g i) (hc i) (hd i).1 (hd i).2 (ha i)
      exact le_trans (le_mul_of_one_le_left (hg i) (by omega)) h
    let f (i : Nat) : Fin (N+1) × Fin (B.toNat+1) :=
      (⟨(I H (Y i)).toNat, by have := hd i; omega⟩, ⟨(g i).toNat, by have := bg i; omega⟩)
    apply not_injective_infinite_finite f
    intro i j e
    have a : (I H (Y i)).toNat = (I H (Y j)).toNat := congrArg (fun x => x.1.val) e
    have b : (g i).toNat = (g j).toNat := congrArg (fun x => x.2.val) e
    have := hd i
    have := hd j
    have := hg i
    have := hg j
    apply inj i j
    rw [show I H (Y i) = I H (Y j) by omega, show g i = g j by omega]
  · intro p q hp hq
    simp only [quadInter, quadCanonical, zero_mul]
    refine ⟨by positivity, ?_, ?_⟩
    · rintro ⟨a,b⟩
      dsimp
      linarith only [sq_nonneg (p*b-q*a)]
    · intro D ha hb
      omega
  · refine ⟨fun k => ((k : Int)+1, -(k : Int)), fun k => -(k : Int)*(k+1), ?_, ?_, ?_⟩
    · intro k
      simp [quadInter]
    · intro k
      simp only [quadInter, quadCanonical]
      ring
    · intro i j e
      have h := congrFun e 0
      simp only [surfHilb, mul_zero, zero_add] at h
      have eq : ((i : Int) - j) * ((i : Int) + j + 1) = 0 := by linarith
      rcases mul_eq_zero.mp eq with h1 | h2 <;> omega
