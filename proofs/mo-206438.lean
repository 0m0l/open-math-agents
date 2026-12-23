import OMAStatements.S_mo_206438
import Mathlib

open OMA.S_mo_206438
open Finset

namespace OMA.P_mo_206438

variable {G K V W : Type} {GG : GroupData G} {KF : FieldData K}

theorem scalar_zero (M : GModule GG KF V) {a : K} {v : V}
    (ha : a ≠ KF.zero) (h : M.smul a v = M.vzero) : v = M.vzero := by
  have e := congrArg (M.smul (KF.inv a)) h
  rwa [← M.smul_assoc, KF.mul_comm, KF.mul_inv_cancel a ha, M.smul_one, M.smul_zero_vec] at e

theorem cancel_add (M : GModule GG KF V) {a b : V}
    (h : M.vadd a b = a) : b = M.vzero := by
  have e := congrArg (M.vadd (M.vneg a)) h
  rwa [← M.vadd_assoc, M.vadd_left_neg, M.vzero_add] at e

theorem hom_zero (M : GModule GG KF V) (N : GModule GG KF W)
    (Z : G → Prop) (χ ψ : G → K) (hM : HasCentralCharOn M Z χ)
    (hN : HasCentralCharOn N Z ψ) (hd : ∃ z, Z z ∧ χ z ≠ ψ z)
    (f : GHom M N) (v : V) : f.toFun v = N.vzero := by
  obtain ⟨z, hz, hd⟩ := hd
  have e := f.map_act z v
  rw [hM z hz, f.map_smul, hN z hz] at e
  apply scalar_zero N (a := KF.add (KF.neg (ψ z)) (χ z))
  · intro h
    apply hd
    have q := congrArg (KF.add (ψ z)) h
    rwa [← KF.add_assoc, KF.add_comm (ψ z) (KF.neg (ψ z)), KF.add_left_neg,
      KF.zero_add, KF.add_zero] at q
  · rw [N.add_smul, e, ← N.add_smul, KF.add_left_neg, N.smul_zero_scalar]

abbrev coeffRing (F : FieldData K) : CommRing K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add F.add_left_neg
    F.mul_assoc F.mul_comm F.one_mul F.left_distrib

theorem castK (F : FieldData K) (a : Int) :
    letI := coeffRing F
    intCastK F a = (a : K) := by
  letI := coeffRing F
  have h (n : Nat) : natCastK F n = (n : K) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [natCastK, Nat.cast_succ]
      exact congrArg (fun t : K => t + 1) ih
  cases a with
  | ofNat n => exact h n
  | negSucc n => rw [intCastK, Int.cast_negSucc, h (n+1)]; rfl

theorem sumK (F : FieldData K) {n : Nat} (f : Fin n → K) :
    letI := coeffRing F
    kFinSum F f = ∑ j, f j := by
  letI := coeffRing F
  induction n with
  | zero => simp [kFinSum]; rfl
  | succ n ih =>
    rw [kFinSum, Fin.sum_univ_castSucc]
    exact congrArg (fun t : K => t + f (Fin.last n)) (ih _)

theorem sumIncl (f : Nat → Nat) (m : Nat) :
    natSumIncl f m = ∑ j ∈ range (m+1), f j := by
  induction m <;> simp_all [natSumIncl, sum_range_succ]

theorem dimAnti (d : Nat → Nat) (n m : Nat) :
    kunnethDim d n m = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, binom n p.1 * d p.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun q p => binom n q * d p), kunnethDim, sumIncl]

theorem dimZero (d : Nat → Nat) (n : Nat) : kunnethDim d n 0 = d 0 := by
  simp [kunnethDim, natSumIncl, binom]

theorem dimBase (d : Nat → Nat) (m : Nat) : kunnethDim d 0 m = d m := by
  rw [kunnethDim, sumIncl, sum_range_succ']
  simp [binom]

theorem dimStep (d : Nat → Nat) (n m : Nat) :
    kunnethDim d (n+1) (m+1) = kunnethDim d n (m+1) + kunnethDim d n m := by
  simp only [dimAnti]
  rw [Finset.Nat.sum_antidiagonal_succ (f := fun p => binom (n+1) p.1 * d p.2),
    Finset.Nat.sum_antidiagonal_succ (f := fun p => binom n p.1 * d p.2)]
  simp only [binom, one_mul, add_mul, sum_add_distrib]
  ac_rfl

theorem dimSupport (d : Nat → Nat) (D : Nat) (hd : ∀ p, D < p → d p = 0)
    (n m : Nat) (hm : D+n < m) : kunnethDim d n m = 0 := by
  induction n generalizing m with
  | zero => rw [dimBase, hd m (by omega)]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => rw [dimStep, ih (m+1) (by omega), ih m (by omega)]

def weighted (x : Int) (d : Nat → Nat) (D : Nat) : Int :=
  ∑ m ∈ range (D+1), x^m * (d m : Int)

theorem weightedStep (x : Int) (f g : Nat → Nat) (D : Nat)
    (h0 : g 0 = f 0) (hg : ∀ m, g (m+1) = f (m+1) + f m) (hz : f (D+1) = 0) :
    weighted x g (D+1) = (1+x) * weighted x f D := by
  have hpad : weighted x f (D+1) = weighted x f D := by
    simp [weighted, sum_range_succ _ (D+1), hz]
  rw [← hpad, weighted, sum_range_succ']
  simp only [h0, hg, Int.natCast_add, mul_add, sum_add_distrib]
  rw [add_right_comm, ← sum_range_succ' (fun m => x^m * (f m : Int))]
  simp only [pow_succ', mul_assoc, ← mul_sum]
  change weighted x f (D+1) + x * weighted x f D = (1+x) * weighted x f (D+1)
  rw [hpad]
  ring

theorem weightedDim (x : Int) (d : Nat → Nat) (D : Nat)
    (hd : ∀ p, D < p → d p = 0) (n : Nat) :
    weighted x (kunnethDim d n) (D+n) = (1+x)^n * weighted x d D := by
  induction n with
  | zero => simp [weighted, dimBase]
  | succ n ih =>
    rw [show D+(n+1) = D+n+1 by omega,
      weightedStep x (kunnethDim d n) (kunnethDim d (n+1)) (D+n)
        ((dimZero d (n+1)).trans (dimZero d n).symm) (dimStep d n)
        (dimSupport d D hd n _ (by omega)),
      ih, pow_succ']
    ring

theorem weightedOne (d : Nat → Nat) (D : Nat) :
    weighted 1 d D = (natSumIncl d D : Int) := by
  simp [weighted, sumIncl, Nat.cast_sum]

theorem weightedAlt (d : Nat → Nat) (D : Nat) :
    weighted (-1) d D = intAltSum d D := by
  have hs (m : Nat) : (-1 : Int)^m = altSign m := by
    rw [neg_one_pow_eq_pow_mod_two, altSign]
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h <;> simp [h]
  induction D with
  | zero => simp [weighted, intAltSum]
  | succ D ih =>
    simpa only [weighted, sum_range_succ _ (D+1), intAltSum, hs] using
      congrArg (fun a => a + (-1 : Int)^(D+1) * (d (D+1) : Int)) ih

end OMA.P_mo_206438

open OMA.P_mo_206438

theorem OMA.solution : type_of% @OMA.S_mo_206438.main := by
  refine ⟨⟨@hom_zero, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨dimZero, ?_, ?_, ?_⟩⟩
  · intro G K V GG KF P M Z χ ψ hP hM hd i
    exact hom_zero (P.mod i) M Z χ ψ (hP i) hM hd
  · intro G K V GG KF M η Z χ h z hz v
    change M.smul (η.toFun z) (M.act z v) = M.smul (KF.mul (η.toFun z) (χ z)) v
    rw [h z hz, M.smul_assoc]
  · intros
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro G K V GG KF M φ
    exact ⟨fun _ => rfl, fun _ _ h => congrArg Prod.fst h, fun v => ⟨(M.vzero, v), rfl⟩⟩
  · intro G K V GG KF M φ Z χ hM hχ hV
    obtain ⟨v, hv⟩ := hV
    constructor
    · intro hE z hz
      by_contra hφ
      have h := congrArg Prod.fst (hE z hz (M.vzero, v))
      change M.vadd (M.act z M.vzero) (M.smul (φ.toFun z) (M.act z v)) =
        M.smul (χ z) M.vzero at h
      rw [← hM z hz M.vzero, hM z hz v] at h
      exact hv (scalar_zero M (hχ z hz) (scalar_zero M hφ (cancel_add M h)))
    · intro hφ z hz a
      apply Prod.ext
      · change M.vadd (M.act z a.1) (M.smul (φ.toFun z) (M.act z a.2)) = M.smul (χ z) a.1
        rw [hφ z hz, M.smul_zero_scalar, M.vadd_zero, hM z hz]
      · exact hM z hz a.2
  · intro G K V GG KF M φ Z χ hM hV hz hs
    obtain ⟨v, hv⟩ := hV
    obtain ⟨z, hz, hχ, hφ⟩ := hz
    obtain ⟨s, hs⟩ := hs
    have e := congrArg Prod.fst (s.map_act z v)
    rw [hM z hz, s.map_smul] at e
    change M.smul (χ z) (s.toFun v).1 =
      M.vadd (M.act z (s.toFun v).1) (M.smul (φ.toFun z) (M.act z (s.toFun v).2)) at e
    have h : (s.toFun v).2 = v := hs v
    rw [h, hM z hz (s.toFun v).1, hM z hz v] at e
    exact hv (scalar_zero M hχ (scalar_zero M hφ (cancel_add M e.symm)))
  · intro K F n
    letI := coeffRing F
    have hb (j k : Fin n) : znCoordChar F j (znBasis k) =
        if j.val = k.val then F.one else F.zero := by
      simp only [znCoordChar, znBasis, castK]
      split <;> simp <;> rfl
    refine ⟨fun j => ⟨rfl, ?_, hb j⟩, ?_⟩
    · intro a b
      change intCastK F (a j + b j) = intCastK F (a j) + intCastK F (b j)
      simp only [castK, Int.cast_add]
    · intro c hc j
      have h := hc (znBasis j)
      rw [sumK] at h
      have e : (∑ i, F.mul (c i) (znCoordChar F i (znBasis j))) = c j := by
        change (∑ i, c i * znCoordChar F i (znBasis j)) = c j
        rw [Fintype.sum_eq_single j]
        · rw [hb, if_pos rfl]
          exact F.mul_one _
        · intro i hi
          rw [hb, if_neg (fun he => hi (Fin.ext he))]
          exact F.mul_zero _
      exact e.symm.trans h
  · intro d n
    induction n with
    | zero => simp [dimBase]
    | succ n ih => rw [dimStep, ih, dimZero]; ring
  · intro d n D hd
    have h := weightedDim 1 d D hd n
    simp only [weightedOne, show (1 : Int) + 1 = 2 by decide] at h
    exact_mod_cast h
  · intro d n D hn hd
    have h := weightedDim (-1) d D hd n
    simpa [weightedAlt, zero_pow (Nat.ne_of_gt hn)] using h
