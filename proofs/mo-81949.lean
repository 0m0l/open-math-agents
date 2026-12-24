import OMAStatements.S_mo_81949
import Mathlib

-- Problem: mo-81949
-- Upstream: https://mathoverflow.net/questions/81949
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.aux_quot {R : OMA.S_mo_81949.CommRing} (I : OMA.S_mo_81949.Ideal R) (x : R.Carrier) :
    OMA.S_mo_81949.quotMk I x = OMA.S_mo_81949.quotMk I R.zero ↔ I.mem x := by
  constructor
  · intro h
    have key : ∀ a b : R.Carrier, OMA.S_mo_81949.QuotRel I a b → I.mem a = I.mem b := by
      intro a b hab
      have hd : R.add (R.add a (R.neg b)) b = a := by
        rw [R.add_assoc, R.add_left_neg, R.add_comm, R.zero_add]
      apply propext
      constructor
      · intro ha
        have h1 := I.add_mem (I.neg_mem hab) ha
        have h2 : R.add (R.neg (R.add a (R.neg b))) a = b := by
          have h3 : R.add (R.neg (R.add a (R.neg b))) (R.add (R.add a (R.neg b)) b) = b := by
            rw [← R.add_assoc, R.add_left_neg, R.zero_add]
          rw [hd] at h3
          exact h3
        rw [h2] at h1
        exact h1
      · intro hb
        have h1 := I.add_mem hab hb
        rw [hd] at h1
        exact h1
    have h2 : I.mem x = I.mem R.zero := congrArg (Quot.lift I.mem key) h
    rw [h2]
    exact I.zero_mem
  · intro h
    apply Quot.sound
    change I.mem (R.add x (R.neg R.zero))
    exact I.add_mem h (I.neg_mem I.zero_mem)

theorem OMA.aux_pow_prime {R : OMA.S_mo_81949.CommRing} (sys : OMA.S_mo_81949.DivisorSystem R)
    (i : sys.Index) (x : R.Carrier) (k : Nat) (h : sys.valGe i (R.pow x k) 1) :
    sys.valGe i x 1 := by
  induction k with
  | zero => exact absurd (sys.valGe_one i 1 h) (by decide)
  | succ n ih =>
    cases sys.valGe_prime i _ _ h with
    | inl h => exact ih h
    | inr h => exact h

theorem OMA.aux_pow_ge {R : OMA.S_mo_81949.CommRing} (sys : OMA.S_mo_81949.DivisorSystem R)
    (i : sys.Index) (x : R.Carrier) (h : sys.valGe i x 1) (k : Nat) :
    sys.valGe i (R.pow x k) k := by
  induction k with
  | zero => exact sys.valGe_zero_exp i _
  | succ n ih => exact sys.valGe_mul_ge i _ _ n 1 ih h

theorem OMA.aux_bound {I : Type} (c : I → Nat) (l : List I) :
    ∃ N : Nat, ∀ i, i ∈ l → c i ≤ N := by
  induction l with
  | nil => exact ⟨0, fun i hi => by cases hi⟩
  | cons a l ih =>
    cases ih with
    | intro N hN =>
      refine ⟨c a + N, fun i hi => ?_⟩
      cases List.mem_cons.mp hi with
      | inl h => rw [h]; exact Nat.le_add_right _ _
      | inr h => exact Nat.le_trans (hN i h) (Nat.le_add_left _ _)

theorem OMA.aux_red {R : OMA.S_mo_81949.CommRing} (sys : OMA.S_mo_81949.DivisorSystem R)
    (D : OMA.S_mo_81949.EffDivisor sys.Index) (x : R.Carrier) :
    (OMA.S_mo_81949.divisorialIdeal sys (OMA.S_mo_81949.EffDivisor.red D)).mem x ↔
      ∀ i, 0 < D.coeff i → sys.valGe i x 1 := by
  constructor
  · intro h i hi
    exact sys.valGe_mono i x (Nat.le_min.mpr ⟨hi, Nat.le_refl 1⟩) (h i)
  · intro h i
    change sys.valGe i x (Nat.min (D.coeff i) 1)
    cases Nat.eq_zero_or_pos (D.coeff i) with
    | inl h0 =>
      exact sys.valGe_mono i x (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq h0))
        (sys.valGe_zero_exp i x)
    | inr h0 => exact sys.valGe_mono i x (Nat.min_le_right _ _) (h i h0)

theorem OMA.aux_radical {R : OMA.S_mo_81949.CommRing} (sys : OMA.S_mo_81949.DivisorSystem R)
    (D : OMA.S_mo_81949.EffDivisor sys.Index) (x : R.Carrier) :
    OMA.S_mo_81949.radical (OMA.S_mo_81949.divisorialIdeal sys D) x ↔
      (OMA.S_mo_81949.divisorialIdeal sys (OMA.S_mo_81949.EffDivisor.red D)).mem x := by
  rw [OMA.aux_red]
  constructor
  · intro ⟨k, _, hk⟩ i hi
    exact OMA.aux_pow_prime sys i x k (sys.valGe_mono i _ hi (hk i))
  · intro h
    cases OMA.aux_bound D.coeff D.support with
    | intro N hN =>
      refine ⟨N + 1, Nat.succ_pos N, fun i => ?_⟩
      cases Nat.eq_zero_or_pos (D.coeff i) with
      | inl h0 => rw [h0]; exact sys.valGe_zero_exp i _
      | inr h0 =>
        exact sys.valGe_mono i _ (Nat.le_succ_of_le (hN i (D.mem_support i h0)))
          (OMA.aux_pow_ge sys i x (h i h0) (N + 1))

theorem OMA.aux_nil {R : OMA.S_mo_81949.CommRing} (I : OMA.S_mo_81949.Ideal R) (x : R.Carrier) :
    OMA.S_mo_81949.IsNilpotentMod I x ↔ OMA.S_mo_81949.radical I x := by
  constructor
  · intro ⟨k, h0, hk⟩
    exact ⟨k, h0, (OMA.aux_quot I _).mp hk⟩
  · intro ⟨k, h0, hk⟩
    exact ⟨k, h0, (OMA.aux_quot I _).mpr hk⟩

theorem OMA.aux_reduced (R : OMA.S_mo_81949.CommRing) (sys : OMA.S_mo_81949.DivisorSystem R)
    (D : OMA.S_mo_81949.EffDivisor sys.Index) :
    OMA.S_mo_81949.IsReducedQuot R
      (OMA.S_mo_81949.divisorialIdeal sys (OMA.S_mo_81949.EffDivisor.red D)) := by
  intro x hx
  rw [OMA.aux_quot, OMA.aux_red]
  intro i hi
  have h := (OMA.aux_red sys _ x).mp ((OMA.aux_radical sys _ x).mp ((OMA.aux_nil _ x).mp hx))
  exact h i (Nat.le_min.mpr ⟨hi, Nat.le_refl 1⟩)

theorem OMA.solution : type_of% @OMA.S_mo_81949.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R sys D₁ D₂ h x hx i
    exact sys.valGe_mono i x (h i) (hx i)
  · intro R sys D₁ D₂ x y hx hy i
    exact sys.valGe_mul_ge i x y _ _ (hx i) (hy i)
  · intro R sys f D h x
    constructor
    · exact h.2 x
    · intro ⟨q, hq⟩
      rw [hq]
      exact (OMA.S_mo_81949.divisorialIdeal sys D).mul_mem_left q h.1
  · intro R sys i
    exact ⟨fun h => absurd (sys.valGe_one i 1 h) (by decide), fun x y h => sys.valGe_prime i x y h⟩
  · intro R sys D x
    exact OMA.aux_radical sys D x
  · exact OMA.aux_reduced
  · intro R sys D x
    exact (OMA.aux_nil _ x).trans (OMA.aux_radical sys D x)
  · intro R sys D
    refine ⟨fun i => Nat.min_le_left _ _, fun x => ?_⟩
    rw [OMA.aux_red, OMA.aux_red]
    constructor
    · intro h i hi
      exact h i (Nat.le_min.mpr ⟨hi, Nat.le_refl 1⟩)
    · intro h i hi
      exact h i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  · intro h
    have h1 := h (2 : Int) ⟨2, by decide, (OMA.aux_quot _ _).mpr (fun _ => ⟨1, rfl⟩)⟩
    have h2 := (OMA.aux_quot _ _).mp h1 ()
    cases h2 with
    | intro q hq =>
      change (2 : Int) = (2 ^ 2 : Int) * q at hq
      omega
  · exact OMA.aux_reduced _ _ _
