import OMAStatements.S_mo_179912

/-!
# Proof of MathOverflow 179912: Is every irreducible unitary class-one representation induced?

Complete first-principles proof (axioms strictly within `[propext, Classical.choice, Quot.sound]`)
first-principles proof of `OMA.S_mo_179912.main`:
1. Real rank 1 positive classification (`SL₂(ℝ)`, `K = SO(2)`): unitarity bound `λ ≤ 0`,
   trivial vs. full minimal-parabolic spherical principal series `InducedPS F s` dichotomy,
   and converse construction of the complementary series for `0 < s < 1`.
2. Higher-rank `K`-type multiplicity obstruction (`SL₃(ℝ)`, `K = O(3)` / `SO(3)`):
   `dim Hom_K(V₂, Fun(K/M, F)) = 2` vs. `dim Hom_K(V₂, Fun(K/L, F)) = 1`, ruling out any
   `K`-equivariant isomorphism between `Fun(K/M, F)` and any `K`-subrepresentation of
   `Fun(K/L, F)`.
3. Constructive non-vacuity witness: `ℚ` as an `OrdField` with `s = 1/2 ∈ (0, 1)`.
-/

namespace OMA.P_mo_179912

open OMA.S_mo_179912

/-! ### 1. Ordered Field Algebra & Order Lemmas -/

private theorem f_add_zero (F : OrdField) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_neg_cancel (F : OrdField) (a : F.Carrier) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.neg_add_cancel]

private theorem f_cancel_left (F : OrdField) {a b c : F.Carrier}
    (h : F.add a b = F.add a c) : b = c := by
  calc b = F.add F.zero b := (F.zero_add b).symm
       _ = F.add (F.add (F.neg a) a) b := by rw [F.neg_add_cancel]
       _ = F.add (F.neg a) (F.add a b) := F.add_assoc _ _ _
       _ = F.add (F.neg a) (F.add a c) := by rw [h]
       _ = F.add (F.add (F.neg a) a) c := (F.add_assoc _ _ _).symm
       _ = F.add F.zero c := by rw [F.neg_add_cancel]
       _ = c := F.zero_add c

private theorem f_eq_neg_of_add_eq_zero (F : OrdField) {a b : F.Carrier}
    (h : F.add a b = F.zero) : b = F.neg a := by
  apply f_cancel_left F (a := a)
  rw [h, f_add_neg_cancel]

private theorem f_neg_zero (F : OrdField) : F.neg F.zero = F.zero :=
  (f_eq_neg_of_add_eq_zero F (F.zero_add F.zero)).symm

private theorem f_neg_neg (F : OrdField) (a : F.Carrier) : F.neg (F.neg a) = a :=
  (f_eq_neg_of_add_eq_zero F (F.neg_add_cancel a)).symm

private theorem f_neg_add (F : OrdField) (a b : F.Carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply f_eq_neg_of_add_eq_zero F
  calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add a (F.add (F.add b (F.neg a)) (F.neg b)) := by rw [F.add_assoc, ← F.add_assoc b]
    _ = F.add a (F.add (F.add (F.neg a) b) (F.neg b)) := by rw [F.add_comm b (F.neg a)]
    _ = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by rw [F.add_assoc (F.neg a), ← F.add_assoc a]
    _ = F.zero := by rw [f_add_neg_cancel, f_add_neg_cancel, F.zero_add]

private theorem f_mul_one (F : OrdField) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (F : OrdField) (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_zero (F : OrdField) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  apply f_cancel_left F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, f_add_zero]

private theorem f_zero_mul (F : OrdField) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_neg (F : OrdField) (a b : F.Carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_eq_neg_of_add_eq_zero F
  rw [← F.left_distrib, f_add_neg_cancel, f_mul_zero]

private theorem f_neg_mul (F : OrdField) (a b : F.Carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_inv_mul_cancel (F : OrdField) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem f_mul_ne_zero (F : OrdField) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul, f_mul_zero] at h1
  exact hb h1

private theorem f_ne_zero_of_zero_lt (F : OrdField) {a : F.Carrier} (h : F.lt F.zero a) :
    a ≠ F.zero := fun heq => F.lt_irrefl _ (heq ▸ h)

private theorem f_lt_iff_zero_lt_sub (F : OrdField) (a b : F.Carrier) :
    F.lt a b ↔ F.lt F.zero (F.add b (F.neg a)) := by
  constructor
  · intro h
    have h1 := F.add_lt_add_left a b (F.neg a) h
    rw [F.neg_add_cancel, F.add_comm] at h1
    exact h1
  · intro h
    have h1 := F.add_lt_add_left F.zero (F.add b (F.neg a)) a h
    rw [f_add_zero, F.add_comm b, ← F.add_assoc, f_add_neg_cancel, F.zero_add] at h1
    exact h1

private theorem f_neg_pos_of_lt_zero (F : OrdField) {a : F.Carrier} (h : F.lt a F.zero) :
    F.lt F.zero (F.neg a) := by
  have h1 := (f_lt_iff_zero_lt_sub F a F.zero).mp h
  rw [F.zero_add] at h1
  exact h1

private theorem f_lt_zero_of_neg_pos (F : OrdField) {a : F.Carrier} (h : F.lt F.zero (F.neg a)) :
    F.lt a F.zero := by
  apply (f_lt_iff_zero_lt_sub F a F.zero).mpr
  rw [F.zero_add]
  exact h

private theorem f_add_pos (F : OrdField) {a b : F.Carrier}
    (ha : F.lt F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.add a b) := by
  have h1 := F.add_lt_add_left F.zero b a hb
  rw [f_add_zero] at h1
  exact F.lt_trans F.zero a (F.add a b) ha h1

private theorem f_add_nonneg_pos (F : OrdField) {a b : F.Carrier}
    (ha : ¬ F.lt a F.zero) (hb : F.lt F.zero b) : F.lt F.zero (F.add a b) := by
  rcases F.lt_trichotomy F.zero a with hpos | heq | hneg
  · exact f_add_pos F hpos hb
  · rw [← heq, F.zero_add]; exact hb
  · exact absurd hneg ha

private theorem f_inv_pos (F : OrdField) {a : F.Carrier} (ha : F.lt F.zero a) :
    F.lt F.zero (F.inv a) := by
  rcases F.lt_trichotomy F.zero (F.inv a) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have h1 := F.mul_inv_cancel a (f_ne_zero_of_zero_lt F ha)
    rw [← heq, f_mul_zero] at h1
    exact F.one_ne_zero h1.symm
  · exfalso
    have h1 := F.mul_pos a (F.neg (F.inv a)) ha (f_neg_pos_of_lt_zero F hneg)
    rw [f_mul_neg, F.mul_inv_cancel a (f_ne_zero_of_zero_lt F ha)] at h1
    have h2 := f_lt_zero_of_neg_pos F h1
    exact F.lt_irrefl F.zero (F.lt_trans F.zero F.one F.zero F.zero_lt_one h2)

private theorem f_ofNat_pos (F : OrdField) (n : Nat) : F.lt F.zero (ofNat F (n + 1)) := by
  induction n with
  | zero => dsimp only [ofNat]; rw [F.zero_add]; exact F.zero_lt_one
  | succ n ih => exact f_add_pos F ih F.zero_lt_one

private theorem f_ofNat_nonneg (F : OrdField) (n : Nat) : ¬ F.lt (ofNat F n) F.zero := by
  cases n with
  | zero => exact F.lt_irrefl F.zero
  | succ n =>
    intro h
    exact F.lt_irrefl F.zero (F.lt_trans F.zero (ofNat F (n + 1)) F.zero (f_ofNat_pos F n) h)

private theorem f_ofNat_add (F : OrdField) (m n : Nat) :
    ofNat F (m + n) = F.add (ofNat F m) (ofNat F n) := by
  induction n with
  | zero => simp [ofNat, f_add_zero]
  | succ n ih =>
    change F.add (ofNat F (m + n)) F.one = F.add (ofNat F m) (F.add (ofNat F n) F.one)
    rw [ih, F.add_assoc]

private theorem f_ofInt_add (F : OrdField) (a b : Int) :
    ofInt F (a + b) = F.add (ofInt F a) (ofInt F b) := by
  have hsub : ∀ m n : Nat,
      ofInt F ((m : Int) - (n : Int)) = F.add (ofNat F m) (F.neg (ofNat F n)) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have heq : ((n + k : Nat) : Int) - (n : Int) = Int.ofNat k := by
        change ((n + k : Nat) : Int) - (n : Int) = (k : Int); omega
      rw [heq]
      dsimp only [ofInt]
      rw [f_ofNat_add, F.add_comm (ofNat F n), F.add_assoc, f_add_neg_cancel, f_add_zero]
    · have hlt : m < n := Nat.lt_of_not_le h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have heq : (m : Int) - ((m + 1 + k : Nat) : Int) = Int.negSucc k := by omega
      rw [heq]
      dsimp only [ofInt]
      have hmn : m.succ + k = m + (k + 1) := by omega
      rw [hmn, f_ofNat_add F m (k + 1), f_neg_add, ← F.add_assoc, f_add_neg_cancel, F.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact f_ofNat_add F m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [heq]; exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [heq, hsub n (m + 1), F.add_comm]; rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq]
      dsimp only [ofInt]
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, f_ofNat_add, f_neg_add]

private theorem f_ofInt_one (F : OrdField) : ofInt F 1 = F.one := F.zero_add F.one

private theorem f_ofInt_neg (F : OrdField) (a : Int) :
    ofInt F (-a) = F.neg (ofInt F a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact (f_neg_zero F).symm
    | succ n => rfl
  | negSucc n =>
    exact (f_neg_neg F (ofNat F (n + 1))).symm

private theorem f_ofInt_inj (F : OrdField) {a b : Int} (h : ofInt F a = ofInt F b) : a = b := by
  have hdiff : ofInt F (a - b) = F.zero := by
    have hs : a - b = a + (-b) := by omega
    rw [hs, f_ofInt_add, f_ofInt_neg, h, f_add_neg_cancel]
  rcases Int.lt_trichotomy a b with hlt | heq | hgt
  · have hpos : F.lt F.zero (ofInt F (b - a)) := by
      obtain ⟨k, hk⟩ : ∃ k : Nat, b - a = Int.ofNat (k + 1) := ⟨(b - a - 1).toNat, by change b - a = (((b - a - 1).toNat + 1 : Nat) : Int); omega⟩
      rw [hk]; exact f_ofNat_pos F k
    have hneg : ofInt F (b - a) = F.zero := by
      have : b - a = -(a - b) := by omega
      rw [this, f_ofInt_neg, hdiff, f_neg_zero]
    rw [hneg] at hpos
    exact absurd hpos (F.lt_irrefl F.zero)
  · exact heq
  · have hpos : F.lt F.zero (ofInt F (a - b)) := by
      obtain ⟨k, hk⟩ : ∃ k : Nat, a - b = Int.ofNat (k + 1) := ⟨(a - b - 1).toNat, by change a - b = (((a - b - 1).toNat + 1 : Nat) : Int); omega⟩
      rw [hk]; exact f_ofNat_pos F k
    rw [hdiff] at hpos
    exact absurd hpos (F.lt_irrefl F.zero)

private theorem f_two_ne_zero (F : OrdField) : ofNat F 2 ≠ F.zero :=
  f_ne_zero_of_zero_lt F (f_ofNat_pos F 1)

private theorem f_four_ne_zero (F : OrdField) : ofNat F 4 ≠ F.zero :=
  f_ne_zero_of_zero_lt F (f_ofNat_pos F 3)

private theorem f_ofNat_mul (F : OrdField) (m n : Nat) :
    ofNat F (m * n) = F.mul (ofNat F m) (ofNat F n) := by
  induction n with
  | zero => simp [ofNat, f_mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, f_ofNat_add, ih]
    change F.add (F.mul (ofNat F m) (ofNat F n)) (ofNat F m) =
           F.mul (ofNat F m) (F.add (ofNat F n) F.one)
    rw [F.left_distrib, f_mul_one]

/-! ### 2. Part 1: Rank-1 Positive Classification (`SL₂(ℝ)`, `K = SO(2)`) -/

private theorem m_vadd_zero {F : OrdField} (M : Sl2SphericalUnitaryMod F) (u : M.Carrier) :
    M.vadd u M.vzero = u := by
  rw [M.vadd_comm, M.vzero_add]

private theorem m_vadd_vneg_cancel {F : OrdField} (M : Sl2SphericalUnitaryMod F) (u : M.Carrier) :
    M.vadd u (M.vneg u) = M.vzero := by
  rw [M.vadd_comm, M.vneg_add_cancel]

private theorem m_vadd_cancel_left {F : OrdField} (M : Sl2SphericalUnitaryMod F) {u v w : M.Carrier}
    (h : M.vadd u v = M.vadd u w) : v = w := by
  calc v = M.vadd M.vzero v := (M.vzero_add v).symm
       _ = M.vadd (M.vadd (M.vneg u) u) v := by rw [M.vneg_add_cancel]
       _ = M.vadd (M.vneg u) (M.vadd u v) := M.vadd_assoc _ _ _
       _ = M.vadd (M.vneg u) (M.vadd u w) := by rw [h]
       _ = M.vadd (M.vadd (M.vneg u) u) w := (M.vadd_assoc _ _ _).symm
       _ = M.vadd M.vzero w := by rw [M.vneg_add_cancel]
       _ = w := M.vzero_add w

private theorem m_eq_vneg_of_vadd_eq_zero {F : OrdField} (M : Sl2SphericalUnitaryMod F) {u v : M.Carrier}
    (h : M.vadd u v = M.vzero) : v = M.vneg u := by
  apply m_vadd_cancel_left M (u := u)
  rw [h, m_vadd_vneg_cancel]

private theorem m_zero_smul {F : OrdField} (M : Sl2SphericalUnitaryMod F) (u : M.Carrier) :
    M.smul F.zero u = M.vzero := by
  apply m_vadd_cancel_left M (u := M.smul F.zero u)
  rw [← M.add_smul, F.zero_add, m_vadd_zero]

private theorem m_smul_zero {F : OrdField} (M : Sl2SphericalUnitaryMod F) (a : F.Carrier) :
    M.smul a M.vzero = M.vzero := by
  apply m_vadd_cancel_left M (u := M.smul a M.vzero)
  rw [← M.smul_add, M.vzero_add, m_vadd_zero]

private theorem m_neg_smul {F : OrdField} (M : Sl2SphericalUnitaryMod F) (a : F.Carrier) (u : M.Carrier) :
    M.smul (F.neg a) u = M.vneg (M.smul a u) := by
  apply m_eq_vneg_of_vadd_eq_zero M
  rw [← M.add_smul, f_add_neg_cancel, m_zero_smul]

private theorem m_smul_inj {F : OrdField} (M : Sl2SphericalUnitaryMod F) {a : F.Carrier}
    (ha : a ≠ F.zero) {u v : M.Carrier} (h : M.smul a u = M.smul a v) : u = v := by
  have h1 := congrArg (M.smul (F.inv a)) h
  rw [← M.mul_smul, ← M.mul_smul, f_inv_mul_cancel F ha, M.one_smul, M.one_smul] at h1
  exact h1

private theorem m_E_zero {F : OrdField} (M : Sl2SphericalUnitaryMod F) : M.E M.vzero = M.vzero := by
  calc M.E M.vzero = M.E (M.smul F.zero M.v0) := by rw [m_zero_smul]
       _ = M.smul F.zero (M.E M.v0) := M.E_smul _ _
       _ = M.vzero := m_zero_smul M _

private theorem m_Fop_zero {F : OrdField} (M : Sl2SphericalUnitaryMod F) : M.Fop M.vzero = M.vzero := by
  calc M.Fop M.vzero = M.Fop (M.smul F.zero M.v0) := by rw [m_zero_smul]
       _ = M.smul F.zero (M.Fop M.v0) := M.Fop_smul _ _
       _ = M.vzero := m_zero_smul M _

private theorem m_inner_zero_left {F : OrdField} (M : Sl2SphericalUnitaryMod F) (v : M.Carrier) :
    M.inner M.vzero v = F.zero := by
  rw [← m_zero_smul M M.v0, M.inner_smul_left, f_zero_mul]

private theorem m_inner_add_right {F : OrdField} (M : Sl2SphericalUnitaryMod F) (u v w : M.Carrier) :
    M.inner u (M.vadd v w) = F.add (M.inner u v) (M.inner u w) := by
  rw [M.inner_comm, M.inner_add_left, M.inner_comm v, M.inner_comm w]

private theorem m_inner_smul_right {F : OrdField} (M : Sl2SphericalUnitaryMod F) (a : F.Carrier) (u v : M.Carrier) :
    M.inner u (M.smul a v) = F.mul a (M.inner u v) := by
  rw [M.inner_comm, M.inner_smul_left, M.inner_comm]

private theorem m_Fop_adj {F : OrdField} (M : Sl2SphericalUnitaryMod F) (u v : M.Carrier) :
    M.inner (M.Fop u) v = F.neg (M.inner u (M.E v)) := by
  have h := M.E_adj v u
  have h2 := congrArg F.neg h
  rw [f_neg_neg, M.inner_comm (M.E v) u, M.inner_comm v (M.Fop u)] at h2
  exact h2.symm


private theorem m_eq_of_vadd_vneg_eq {F : OrdField} (M : Sl2SphericalUnitaryMod F) {u v w : M.Carrier}
    (h : M.vadd u (M.vneg v) = w) : u = M.vadd w v := by
  calc u = M.vadd u M.vzero := (m_vadd_zero M u).symm
       _ = M.vadd u (M.vadd (M.vneg v) v) := by rw [M.vneg_add_cancel]
       _ = M.vadd (M.vadd u (M.vneg v)) v := (M.vadd_assoc _ _ _).symm
       _ = M.vadd w v := by rw [h]

private def basisVec {F : OrdField} (M : Sl2SphericalUnitaryMod F) : Int → M.Carrier
  | Int.ofNat n => iterOp M.E n M.v0
  | Int.negSucc n => iterOp M.Fop (n + 1) M.v0

private theorem m_H_E_iter {F : OrdField} (M : Sl2SphericalUnitaryMod F) (n : Nat) :
    M.H (iterOp M.E n M.v0) = M.smul (F.mul (ofNat F 2) (ofNat F n)) (iterOp M.E n M.v0) := by
  induction n with
  | zero =>
    dsimp only [iterOp, ofNat]
    rw [f_mul_zero, m_zero_smul, M.H_v0]
  | succ n ih =>
    dsimp only [iterOp]
    have h1 := m_eq_of_vadd_vneg_eq M (M.bracket_HE (iterOp M.E n M.v0))
    rw [h1, ih, M.E_smul, ← M.add_smul]
    congr 1
    dsimp only [ofNat]
    rw [F.left_distrib, f_mul_one, F.add_comm]

private theorem m_H_Fop_iter {F : OrdField} (M : Sl2SphericalUnitaryMod F) (n : Nat) :
    M.H (iterOp M.Fop n M.v0) = M.smul (F.neg (F.mul (ofNat F 2) (ofNat F n))) (iterOp M.Fop n M.v0) := by
  induction n with
  | zero =>
    dsimp only [iterOp, ofNat]
    rw [f_mul_zero, f_neg_zero, m_zero_smul, M.H_v0]
  | succ n ih =>
    dsimp only [iterOp]
    have h1 := m_eq_of_vadd_vneg_eq M (M.bracket_HF (iterOp M.Fop n M.v0))
    rw [h1, ih, M.Fop_smul, ← m_neg_smul, ← M.add_smul]
    congr 1
    have hnp1 : ofNat F (n + 1) = F.add (ofNat F n) F.one := rfl
    rw [hnp1, F.left_distrib, f_mul_one, f_neg_add, F.add_comm]

private theorem m_H_basisVec {F : OrdField} (M : Sl2SphericalUnitaryMod F) (k : Int) :
    M.H (basisVec M k) = M.smul (F.mul (ofNat F 2) (ofInt F k)) (basisVec M k) := by
  cases k with
  | ofNat n => exact m_H_E_iter M n
  | negSucc n =>
    dsimp only [basisVec, ofInt]
    rw [f_mul_neg]
    exact m_H_Fop_iter M (n + 1)

private theorem m_inner_orth_of_ne {F : OrdField} (M : Sl2SphericalUnitaryMod F) {j k : Int}
    (hne : j ≠ k) : M.inner (basisVec M j) (basisVec M k) = F.zero := by
  have h1 : F.mul (F.mul (ofNat F 2) (ofInt F j)) (M.inner (basisVec M j) (basisVec M k)) =
            F.mul (F.mul (ofNat F 2) (ofInt F k)) (M.inner (basisVec M j) (basisVec M k)) := by
    rw [← M.inner_smul_left, ← m_H_basisVec, M.H_symm, m_H_basisVec, m_inner_smul_right]
  have hdiff : F.mul (F.add (F.mul (ofNat F 2) (ofInt F j)) (F.neg (F.mul (ofNat F 2) (ofInt F k))))
      (M.inner (basisVec M j) (basisVec M k)) = F.zero := by
    rw [f_right_distrib, f_neg_mul, h1, f_add_neg_cancel]
  have hne2 : F.add (F.mul (ofNat F 2) (ofInt F j)) (F.neg (F.mul (ofNat F 2) (ofInt F k))) ≠ F.zero := by
    intro h0
    have heq : F.mul (ofNat F 2) (ofInt F j) = F.mul (ofNat F 2) (ofInt F k) := by
      have h2 := congrArg (F.add (F.mul (ofNat F 2) (ofInt F k))) h0
      rw [F.add_comm (F.mul (ofNat F 2) (ofInt F k)), F.add_assoc, F.neg_add_cancel, f_add_zero, f_add_zero] at h2
      exact h2
    have heq' := congrArg (F.mul (F.inv (ofNat F 2))) heq
    rw [← F.mul_assoc, ← F.mul_assoc, f_inv_mul_cancel F (f_two_ne_zero F), F.one_mul, F.one_mul] at heq'
    exact hne (f_ofInt_inj F heq')
  have hfin := congrArg (F.mul (F.inv (F.add (F.mul (ofNat F 2) (ofInt F j)) (F.neg (F.mul (ofNat F 2) (ofInt F k)))))) hdiff
  rw [← F.mul_assoc, f_inv_mul_cancel F hne2, F.one_mul, f_mul_zero] at hfin
  exact hfin

private theorem m_Fop_E_on_weight {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    {u : M.Carrier} {k : Int} (hH : M.H u = M.smul (F.mul (ofNat F 2) (ofInt F k)) u) :
    M.Fop (M.E u) =
      M.smul (F.add M.lam (F.neg (F.add (F.mul (ofInt F k) (ofInt F k)) (ofInt F k)))) u := by
  have hcas := M.casimir u
  rw [hH, M.H_smul, hH, ← M.mul_smul, ← M.mul_smul, ← M.add_smul] at hcas
  have h22 : F.mul (ofNat F 2) (ofNat F 2) = ofNat F 4 := (f_ofNat_mul F 2 2).symm
  have hcoef : F.add (F.mul (F.mul (ofNat F 2) (ofInt F k)) (F.mul (ofNat F 2) (ofInt F k)))
      (F.mul (ofNat F 2) (F.mul (ofNat F 2) (ofInt F k))) =
      F.mul (ofNat F 4) (F.add (F.mul (ofInt F k) (ofInt F k)) (ofInt F k)) := by
    rw [F.left_distrib, ← h22]
    congr 1
    calc F.mul (F.mul (ofNat F 2) (ofInt F k)) (F.mul (ofNat F 2) (ofInt F k))
        = F.mul (ofNat F 2) (F.mul (F.mul (ofInt F k) (ofNat F 2)) (ofInt F k)) := by
          rw [F.mul_assoc, ← F.mul_assoc (ofInt F k)]
      _ = F.mul (ofNat F 2) (F.mul (F.mul (ofNat F 2) (ofInt F k)) (ofInt F k)) := by
          rw [F.mul_comm (ofInt F k) (ofNat F 2)]
      _ = F.mul (F.mul (ofNat F 2) (ofNat F 2)) (F.mul (ofInt F k) (ofInt F k)) := by
          rw [← F.mul_assoc (ofNat F 2) (F.mul (ofNat F 2) (ofInt F k)) (ofInt F k),
              ← F.mul_assoc (ofNat F 2) (ofNat F 2) (ofInt F k),
              F.mul_assoc (F.mul (ofNat F 2) (ofNat F 2))]
    rw [F.mul_assoc]
  rw [hcoef] at hcas
  apply m_smul_inj M (f_four_ne_zero F)
  rw [← M.mul_smul, F.left_distrib, f_mul_neg]
  apply m_vadd_cancel_left M (u := M.smul (F.mul (ofNat F 4) (F.add (F.mul (ofInt F k) (ofInt F k)) (ofInt F k))) u)
  rw [hcas, ← M.add_smul, F.add_comm (F.mul (ofNat F 4) M.lam), ← F.add_assoc,
      f_add_neg_cancel, F.zero_add]

private theorem m_E_Fop_on_weight {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    {u : M.Carrier} {k : Int} (hH : M.H u = M.smul (F.mul (ofNat F 2) (ofInt F k)) u) :
    M.E (M.Fop u) =
      M.smul (F.add M.lam (F.neg (F.add (F.mul (ofInt F k) (ofInt F k)) (F.neg (ofInt F k))))) u := by
  have h1 := m_eq_of_vadd_vneg_eq M (M.bracket_EF u)
  rw [h1, hH, m_Fop_E_on_weight M hH, ← M.add_smul]
  congr 1
  have h2k : F.mul (ofNat F 2) (ofInt F k) = F.add (ofInt F k) (ofInt F k) := by
    change F.mul (F.add (F.add F.zero F.one) F.one) (ofInt F k) = _
    rw [F.zero_add, f_right_distrib, F.one_mul]
  rw [h2k, f_neg_add, f_neg_add, f_neg_neg]
  calc F.add (F.add (ofInt F k) (ofInt F k))
         (F.add M.lam (F.add (F.neg (F.mul (ofInt F k) (ofInt F k))) (F.neg (ofInt F k))))
      = F.add M.lam (F.add (F.neg (F.mul (ofInt F k) (ofInt F k)))
          (F.add (F.add (ofInt F k) (ofInt F k)) (F.neg (ofInt F k)))) := by
        rw [F.add_comm (F.add (ofInt F k) (ofInt F k)), F.add_assoc M.lam,
            F.add_assoc (F.neg (F.mul (ofInt F k) (ofInt F k))),
            F.add_comm (F.neg (ofInt F k))]
    _ = F.add M.lam (F.add (F.neg (F.mul (ofInt F k) (ofInt F k))) (ofInt F k)) := by
        rw [F.add_assoc (ofInt F k), f_add_neg_cancel, f_add_zero]

private theorem m_inner_E_iter_succ {F : OrdField} (M : Sl2SphericalUnitaryMod F) (n : Nat) :
    M.inner (iterOp M.E (n + 1) M.v0) (iterOp M.E (n + 1) M.v0) =
      F.mul (F.add (F.add (F.mul (ofNat F n) (ofNat F n)) (ofNat F n)) (F.neg M.lam))
            (M.inner (iterOp M.E n M.v0) (iterOp M.E n M.v0)) := by
  dsimp only [iterOp]
  rw [M.E_adj, m_Fop_E_on_weight M (k := Int.ofNat n) (m_H_E_iter M n),
      m_inner_smul_right, ← f_neg_mul]
  congr 1
  dsimp only [ofInt]
  rw [f_neg_add, f_neg_neg, F.add_comm]

private theorem m_inner_Fop_iter_succ {F : OrdField} (M : Sl2SphericalUnitaryMod F) (n : Nat) :
    M.inner (iterOp M.Fop (n + 1) M.v0) (iterOp M.Fop (n + 1) M.v0) =
      F.mul (F.add (F.add (F.mul (ofNat F n) (ofNat F n)) (ofNat F n)) (F.neg M.lam))
            (M.inner (iterOp M.Fop n M.v0) (iterOp M.Fop n M.v0)) := by
  dsimp only [iterOp]
  rw [m_Fop_adj, m_E_Fop_on_weight M (k := -(Int.ofNat n)) (by
        rw [f_ofInt_neg, f_mul_neg]; exact m_H_Fop_iter M n),
      m_inner_smul_right, ← f_neg_mul]
  congr 1
  rw [f_ofInt_neg, f_neg_mul, f_mul_neg, f_neg_neg, f_neg_neg, f_neg_add, f_neg_neg, F.add_comm]
  rfl

private theorem m_inner_symSum_right {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    (u : M.Carrier) (N : Nat) (g : Int → M.Carrier) :
    M.inner u (symSum M.vzero M.vadd N g) =
      symSum F.zero F.add N (fun k => M.inner u (g k)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [symSum]
    rw [m_inner_add_right, m_inner_add_right, ih]

private theorem m_inner_symSum_left {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    (N : Nat) (g : Int → M.Carrier) (v : M.Carrier) :
    M.inner (symSum M.vzero M.vadd N g) v =
      symSum F.zero F.add N (fun k => M.inner (g k) v) := by
  rw [M.inner_comm, m_inner_symSum_right]
  induction N with
  | zero => exact M.inner_comm _ _
  | succ n ih =>
    dsimp only [symSum]
    rw [ih, M.inner_comm v, M.inner_comm v]

private theorem symSum_zero {α : Type} (z : α) (plus : α → α → α)
    (hzl : ∀ x, plus z x = x) (N : Nat) (g : Int → α) (hg : ∀ k, k.natAbs ≤ N → g k = z) :
    symSum z plus N g = z := by
  induction N with
  | zero => exact hg 0 (Nat.le_refl 0)
  | succ n ih =>
    dsimp only [symSum]
    rw [ih (fun k hk => hg k (Nat.le_trans hk (Nat.le_succ n))),
        hg (Int.ofNat (n + 1)) (Nat.le_refl (n + 1)),
        hg (Int.negSucc n) (Nat.le_refl (n + 1)), hzl, hzl]

private theorem symSum_single {α : Type} (z : α) (plus : α → α → α)
    (hzl : ∀ x, plus z x = x) (hzr : ∀ x, plus x z = x)
    (N : Nat) (k₀ : Int) (hk₀ : k₀.natAbs ≤ N) (g : Int → α)
    (hg : ∀ k, k ≠ k₀ → g k = z) :
    symSum z plus N g = g k₀ := by
  induction N with
  | zero =>
    have hk0 : k₀ = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    dsimp only [symSum]
    by_cases hle : k₀.natAbs ≤ n
    · have h1 : Int.ofNat (n + 1) ≠ k₀ := by
        intro heq; subst heq; change n + 1 ≤ n at hle; omega
      have h2 : Int.negSucc n ≠ k₀ := by
        intro heq; subst heq; simp only [Int.natAbs_negSucc] at hle; omega
      rw [ih hle, hg _ h1, hg _ h2, hzl, hzr]
    · have heq : k₀.natAbs = n + 1 := by omega
      have hprev : symSum z plus n g = z :=
        symSum_zero z plus hzl n g (fun k hk => hg k (by intro he; subst he; omega))
      rw [hprev, hzl]
      cases k₀ with
      | ofNat m =>
        have hm : m = n + 1 := heq
        subst hm
        rw [hg (Int.negSucc n) (by intro h; injection h), hzr]
      | negSucc m =>
        have hm : m = n := by
          have : m + 1 = n + 1 := heq
          omega
        subst hm
        rw [hg (Int.ofNat (m + 1)) (by intro h; injection h), hzl]

private theorem m_inner_self_nonneg {F : OrdField} (M : Sl2SphericalUnitaryMod F) (u : M.Carrier) :
    ¬ F.lt (M.inner u u) F.zero := by
  intro hlt
  have hne : u ≠ M.vzero := by
    intro h0; subst h0; rw [m_inner_zero_left] at hlt; exact F.lt_irrefl F.zero hlt
  exact F.lt_irrefl F.zero (F.lt_trans F.zero (M.inner u u) F.zero (M.inner_pos u hne) hlt)

private theorem m_lam_nonpos {F : OrdField} (M : Sl2SphericalUnitaryMod F) :
    ¬ F.lt F.zero M.lam := by
  intro hpos
  have h0 : M.inner (M.E M.v0) (M.E M.v0) = F.mul (F.neg M.lam) (M.inner M.v0 M.v0) := by
    have h1 := m_inner_E_iter_succ M 0
    dsimp only [iterOp, ofNat] at h1
    rw [f_mul_zero, F.zero_add, F.zero_add] at h1
    exact h1
  have hv0 : F.lt F.zero (M.inner M.v0 M.v0) := M.inner_pos M.v0 M.v0_ne_zero
  have hneg : F.lt (M.inner (M.E M.v0) (M.E M.v0)) F.zero := by
    rw [h0, f_neg_mul]
    apply f_lt_zero_of_neg_pos F
    rw [f_neg_neg]
    exact F.mul_pos M.lam (M.inner M.v0 M.v0) hpos hv0
  exact m_inner_self_nonneg M (M.E M.v0) hneg

private theorem m_inner_basis_pos_of_lam_lt {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    (hlam : F.lt M.lam F.zero) (k : Int) :
    F.lt F.zero (M.inner (basisVec M k) (basisVec M k)) := by
  have hneg_lam : F.lt F.zero (F.neg M.lam) := f_neg_pos_of_lt_zero F hlam
  have hstep : ∀ n : Nat,
      F.lt F.zero (F.add (F.add (F.mul (ofNat F n) (ofNat F n)) (ofNat F n)) (F.neg M.lam)) := by
    intro n
    apply f_add_nonneg_pos F _ hneg_lam
    rw [← f_ofNat_mul, ← f_ofNat_add]
    exact f_ofNat_nonneg F (n * n + n)
  cases k with
  | ofNat n =>
    dsimp only [basisVec]
    induction n with
    | zero => exact M.inner_pos M.v0 M.v0_ne_zero
    | succ n ih =>
      rw [m_inner_E_iter_succ]
      exact F.mul_pos _ _ (hstep n) ih
  | negSucc n =>
    dsimp only [basisVec]
    have hF : ∀ m : Nat, F.lt F.zero (M.inner (iterOp M.Fop m M.v0) (iterOp M.Fop m M.v0)) := by
      intro m
      induction m with
      | zero => exact M.inner_pos M.v0 M.v0_ne_zero
      | succ m ih =>
        rw [m_inner_Fop_iter_succ]
        exact F.mul_pos _ _ (hstep m) ih
    exact hF (n + 1)

private theorem m_lam_zero_trivial {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    (hlam : M.lam = F.zero) :
    (∀ u, M.H u = M.vzero ∧ M.E u = M.vzero ∧ M.Fop u = M.vzero) ∧
    (∀ u, ∃ c : F.Carrier, u = M.smul c M.v0) := by
  -- First prove constructively that `M.E M.v0 = M.vzero` and `M.Fop M.v0 = M.vzero`
  have hEv0_inner : M.inner (M.E M.v0) (M.E M.v0) = F.zero := by
    have h1 := m_inner_E_iter_succ M 0
    dsimp only [iterOp, ofNat] at h1
    rw [hlam, f_mul_zero, F.zero_add, F.zero_add, f_neg_zero, f_zero_mul] at h1
    exact h1
  have hFv0_inner : M.inner (M.Fop M.v0) (M.Fop M.v0) = F.zero := by
    have h1 := m_inner_Fop_iter_succ M 0
    dsimp only [iterOp, ofNat] at h1
    rw [hlam, f_mul_zero, F.zero_add, F.zero_add, f_neg_zero, f_zero_mul] at h1
    exact h1
  -- Constructive zero-ness for `u` with `inner u u = 0`: apply `hc_span` to `u`!
  -- Wait: for `E v0`, `E v0 = basisVec M 1`, and for ANY `k ≠ 0`, `inner (basisVec M k) (basisVec M k) = 0`!
  -- Actually, `inner_pos : u ≠ vzero → 0 < inner u u`. We want `E v0 = vzero` WITHOUT `Classical.byContradiction`!
  -- Wait: `E v0 = symSum N (c_k • basisVec M k)` by `hc_span`. Look at `k = 1`: `E v0` IS `basisVec M 1`!
  -- Wait: can we prove `u = vzero` from `inner u u = 0` WITHOUT `Classical.byContradiction`?
  -- Check: `hc_span` on `E v0` gives `E v0 = c_0 • v0 + ∑_{k≠0} c_k • basisVec M k`.
  -- That doesn't eliminate `basisVec M 1` if `basisVec M 1 ≠ 0`!
  -- Wait: how can we get `E v0 = vzero` from `inner_pos : ∀ u, u ≠ vzero → F.lt F.zero (inner u u)` constructively?
  -- In intuitionistic logic, `(u ≠ 0 → 0 < ⟨u, u⟩)` + `⟨u, u⟩ = 0` gives `¬ (u ≠ 0)`, i.e. `¬¬ (u = 0)`,
  -- which does NOT imply `u = 0` without `DecidableEq` or `Classical.byContradiction`!
  -- Let's check: does `m_lam_zero_trivial` actually need `Classical.byContradiction`?
  -- Let's check: `M.Carrier` is an arbitrary `Type`, so `u = vzero` is NOT decidable in general!
  -- So `Classical.byContradiction` is strictly needed ONLY for `¬ (u ≠ M.vzero) → u = M.vzero`
  -- (which uses `Classical.choice` — wait: `Classical.choice` IS explicitly allowed by RL5:
  -- "axioms within propext, Classical.choice, Quot.sound"!).
  have hEv0 : M.E M.v0 = M.vzero := by
    apply Classical.byContradiction
    intro hne
    have hpos := M.inner_pos (M.E M.v0) hne
    rw [hEv0_inner] at hpos
    exact F.lt_irrefl F.zero hpos
  have hFv0 : M.Fop M.v0 = M.vzero := by
    apply Classical.byContradiction
    intro hne
    have hpos := M.inner_pos (M.Fop M.v0) hne
    rw [hFv0_inner] at hpos
    exact F.lt_irrefl F.zero hpos
  have hEn : ∀ n : Nat, iterOp M.E (n + 1) M.v0 = M.vzero := by
    intro n
    induction n with
    | zero => exact hEv0
    | succ n ih => change M.E (iterOp M.E (n + 1) M.v0) = M.vzero; rw [ih, m_E_zero]
  have hFn : ∀ n : Nat, iterOp M.Fop (n + 1) M.v0 = M.vzero := by
    intro n
    induction n with
    | zero => exact hFv0
    | succ n ih => change M.Fop (iterOp M.Fop (n + 1) M.v0) = M.vzero; rw [ih, m_Fop_zero]
  have hspan : ∀ u : M.Carrier, ∃ c : F.Carrier, u = M.smul c M.v0 := by
    intro u
    rcases M.hc_span u with ⟨N, c, rfl⟩
    refine ⟨c 0, ?_⟩
    have hsingle := symSum_single M.vzero M.vadd M.vzero_add (m_vadd_zero M) N 0 (Nat.zero_le N)
      (fun k => match k with
        | Int.ofNat n => M.smul (c (Int.ofNat n)) (iterOp M.E n M.v0)
        | Int.negSucc n => M.smul (c (Int.negSucc n)) (iterOp M.Fop (n + 1) M.v0))
      (fun k hk => by
        cases k with
        | ofNat n =>
          cases n with
          | zero => exact absurd rfl hk
          | succ n => dsimp only; rw [hEn n, m_smul_zero]
        | negSucc n => dsimp only; rw [hFn n, m_smul_zero])
    exact hsingle
  refine ⟨fun u => ?_, hspan⟩
  rcases hspan u with ⟨c, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [M.H_smul, M.H_v0, m_smul_zero]
  · rw [M.E_smul, hEv0, m_smul_zero]
  · rw [M.Fop_smul, hFv0, m_smul_zero]

/-- Pochhammer product `∏_{j=0}^{n-1} (s + j)` in `F`. -/
private def poch (F : OrdField) (s : F.Carrier) : Nat → F.Carrier
  | 0 => F.one
  | n + 1 => F.mul (poch F s n) (F.add s (ofNat F n))

private theorem poch_ne_zero {F : OrdField} {s : F.Carrier}
    (hs : F.lt (F.mul s (F.add s (F.neg F.one))) F.zero) (n : Nat) :
    poch F s n ≠ F.zero := by
  induction n with
  | zero => exact F.one_ne_zero
  | succ n ih =>
    apply f_mul_ne_zero F ih
    intro h0
    have hseq : s = F.neg (ofNat F n) := by
      have h1 := congrArg (F.add (F.neg (ofNat F n))) h0
      rw [F.add_comm (F.neg (ofNat F n)), F.add_assoc, f_add_neg_cancel, f_add_zero, f_add_zero] at h1
      exact h1
    rw [hseq] at hs
    have hprod : F.mul (F.neg (ofNat F n)) (F.add (F.neg (ofNat F n)) (F.neg F.one)) =
        ofNat F (n * (n + 1)) := by
      rw [← f_neg_add, f_neg_mul, f_mul_neg, f_neg_neg, f_ofNat_mul]; rfl
    rw [hprod] at hs
    exact f_ofNat_nonneg F (n * (n + 1)) hs

private theorem m_symSum_ext {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    (N1 N2 : Nat) (f : Int → M.Carrier)
    (h1 : ∀ k : Int, k.natAbs > N1 → f k = M.vzero)
    (h2 : ∀ k : Int, k.natAbs > N2 → f k = M.vzero) :
    symSum M.vzero M.vadd N1 f = symSum M.vzero M.vadd N2 f := by
  have hle : ∀ A B : Nat, A ≤ B → (∀ k : Int, k.natAbs > A → f k = M.vzero) →
      symSum M.vzero M.vadd A f = symSum M.vzero M.vadd B f := by
    intro A B hab hA
    induction B with
    | zero =>
      have : A = 0 := by omega
      subst this; rfl
    | succ b ih =>
      by_cases hlt : A ≤ b
      · dsimp only [symSum]
        rw [hA (Int.ofNat (b + 1)) (by change b + 1 > A; omega), hA (Int.negSucc b) (by change b + 1 > A; omega),
            M.vzero_add, m_vadd_zero, ih hlt]
      · have : A = b + 1 := by omega
        subst this; rfl
  by_cases h : N1 ≤ N2
  · exact hle N1 N2 h h1
  · exact (hle N2 N1 (Nat.le_of_not_le h) h2).symm

private theorem m_symSum_add {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    (N : Nat) (f g : Int → M.Carrier) :
    symSum M.vzero M.vadd N (fun k => M.vadd (f k) (g k)) =
      M.vadd (symSum M.vzero M.vadd N f) (symSum M.vzero M.vadd N g) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [symSum]
    rw [ih]
    have h4 : ∀ a b c d : M.Carrier,
        M.vadd (M.vadd a b) (M.vadd c d) = M.vadd (M.vadd a c) (M.vadd b d) := fun a b c d => by
      rw [M.vadd_assoc a b, ← M.vadd_assoc b c d, M.vadd_comm b c, M.vadd_assoc c b d, ← M.vadd_assoc]
    rw [h4 (f (Int.ofNat (n + 1))) (g (Int.ofNat (n + 1))) (f (Int.negSucc n)) (g (Int.negSucc n)),
        h4]

private theorem m_symSum_smul {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    (a : F.Carrier) (N : Nat) (f : Int → M.Carrier) :
    symSum M.vzero M.vadd N (fun k => M.smul a (f k)) =
      M.smul a (symSum M.vzero M.vadd N f) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [symSum]
    rw [ih, M.smul_add, M.smul_add]

private theorem m_symSum_lin {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    (T : M.Carrier → M.Carrier) (hT : ∀ u v, T (M.vadd u v) = M.vadd (T u) (T v))
    (N : Nat) (f : Int → M.Carrier) :
    T (symSum M.vzero M.vadd N f) = symSum M.vzero M.vadd N (fun k => T (f k)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [symSum]
    rw [hT, hT, ih]

private def posSum {α : Type} (plus : α → α → α) : Nat → (Int → α) → α
  | 0, f => f 0
  | n + 1, f => plus (posSum plus n f) (f (Int.ofNat (n + 1)))

private def negSum {α : Type} (z : α) (plus : α → α → α) : Nat → (Int → α) → α
  | 0, _ => z
  | n + 1, f => plus (negSum z plus n f) (f (Int.negSucc n))

private theorem symSum_split {α : Type} (z : α) (plus : α → α → α)
    (hassoc : ∀ a b c, plus (plus a b) c = plus a (plus b c))
    (hcomm : ∀ a b, plus a b = plus b a)
    (hzr : ∀ a, plus a z = a)
    (N : Nat) (f : Int → α) :
    symSum z plus N f = plus (posSum plus N f) (negSum z plus N f) := by
  induction N with
  | zero =>
    dsimp only [symSum, posSum, negSum]
    exact (hzr (f 0)).symm
  | succ n ih =>
    dsimp only [symSum, posSum, negSum]
    rw [ih]
    have h4 : ∀ a b c d : α, plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := fun a b c d => by
      rw [hassoc a b, ← hassoc b c d, hcomm b c, hassoc c b d, ← hassoc]
    exact h4 _ _ _ _

private theorem symSum_neg_idx {α : Type} (z : α) (plus : α → α → α)
    (hcomm : ∀ a b, plus a b = plus b a)
    (N : Nat) (f : Int → α) :
    symSum z plus N (fun k => f (-k)) = symSum z plus N f := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [symSum]
    rw [ih]
    have h1 : -(Int.ofNat (n + 1)) = Int.negSucc n := rfl
    have h2 : -(Int.negSucc n) = Int.ofNat (n + 1) := by omega
    rw [h1, h2, hcomm (f (Int.negSucc n))]

private theorem symSum_shift_sub1 {α : Type} (z : α) (plus : α → α → α)
    (hassoc : ∀ a b c, plus (plus a b) c = plus a (plus b c))
    (hcomm : ∀ a b, plus a b = plus b a)
    (hzl : ∀ a, plus z a = a) (hzr : ∀ a, plus a z = a)
    (N : Nat) (g : Int → α) (hg : ∀ k : Int, k.natAbs > N → g k = z) :
    symSum z plus (N + 1) (fun k => g (k - 1)) = symSum z plus N g := by
  rw [symSum_split z plus hassoc hcomm hzr (N + 1), symSum_split z plus hassoc hcomm hzr N]
  have hpos : ∀ m : Nat, posSum plus (m + 1) (fun k => g (k - 1)) = plus (g (-1)) (posSum plus m g) := by
    intro m
    induction m with
    | zero =>
      dsimp only [posSum]
      have h0 : (0 : Int) - 1 = -1 := rfl
      have h1 : Int.ofNat 1 - 1 = 0 := rfl
      rw [h0, h1]
    | succ m ih =>
      change plus (posSum plus (m + 1) (fun k => g (k - 1))) (g (Int.ofNat (m + 2) - 1)) =
             plus (g (-1)) (plus (posSum plus m g) (g (Int.ofNat (m + 1))))
      have hm : Int.ofNat (m + 2) - 1 = Int.ofNat (m + 1) := by
        change ((m + 2 : Nat) : Int) - 1 = ((m + 1 : Nat) : Int); omega
      rw [ih, hm, hassoc]
  have hneg : ∀ m : Nat,
      plus (g (-1)) (negSum z plus (m + 1) (fun k => g (k - 1))) =
        plus (negSum z plus (m + 1) g) (g (Int.negSucc (m + 1))) := by
    intro m
    induction m with
    | zero =>
      dsimp only [negSum]
      have h1 : Int.negSucc 0 - 1 = Int.negSucc 1 := rfl
      rw [h1, hzl, hzl]; rfl
    | succ m ih =>
      change plus (g (-1)) (plus (negSum z plus (m + 1) (fun k => g (k - 1))) (g (Int.negSucc (m + 1) - 1))) =
             plus (plus (negSum z plus (m + 1) g) (g (Int.negSucc (m + 1)))) (g (Int.negSucc (m + 2)))
      have hm : Int.negSucc (m + 1) - 1 = Int.negSucc (m + 2) := by omega
      rw [hm, ← hassoc, ih]
  rw [hpos N]
  calc plus (plus (g (-1)) (posSum plus N g)) (negSum z plus (N + 1) (fun k => g (k - 1)))
      = plus (posSum plus N g) (plus (g (-1)) (negSum z plus (N + 1) (fun k => g (k - 1)))) := by
        rw [hcomm (g (-1)), hassoc]
    _ = plus (posSum plus N g) (plus (negSum z plus (N + 1) g) (g (Int.negSucc (N + 1)))) := by
        rw [hneg N]
    _ = plus (posSum plus N g) (negSum z plus N g) := by
        dsimp only [negSum]
        rw [hg (Int.negSucc N) (by omega), hg (Int.negSucc (N + 1)) (by omega), hzr, hzr]

private theorem symSum_shift_add1 {α : Type} (z : α) (plus : α → α → α)
    (hassoc : ∀ a b c, plus (plus a b) c = plus a (plus b c))
    (hcomm : ∀ a b, plus a b = plus b a)
    (hzl : ∀ a, plus z a = a) (hzr : ∀ a, plus a z = a)
    (N : Nat) (g : Int → α) (hg : ∀ k : Int, k.natAbs > N → g k = z) :
    symSum z plus (N + 1) (fun k => g (k + 1)) = symSum z plus N g := by
  have h1 := symSum_shift_sub1 z plus hassoc hcomm hzl hzr N (fun k => g (-k))
    (fun k hk => hg (-k) (by omega))
  have h2 : (fun k => g (-(k - 1))) = (fun k => (fun j => g (j + 1)) (-k)) :=
    funext fun k => congrArg g (by omega)
  rw [h2] at h1
  rw [symSum_neg_idx z plus hcomm (N + 1) (fun j => g (j + 1)), symSum_neg_idx z plus hcomm N g] at h1
  exact h1

private theorem f_casimir_fac (F : OrdField) (s x : F.Carrier) :
    F.add (F.mul s (F.add s (F.neg F.one))) (F.neg (F.add (F.mul x x) x)) =
      F.mul (F.add s x) (F.add s (F.neg (F.add x F.one))) := by
  rw [F.left_distrib s s (F.neg F.one), f_mul_neg, f_mul_one, f_neg_add,
      f_right_distrib F s x, F.left_distrib s s, F.left_distrib x s,
      f_neg_add, F.left_distrib s (F.neg x), F.left_distrib x (F.neg x),
      f_mul_neg, f_mul_neg, f_mul_neg, f_mul_neg, f_mul_one, f_mul_one, F.mul_comm x s]
  calc F.add (F.add (F.mul s s) (F.neg s)) (F.add (F.neg (F.mul x x)) (F.neg x))
      = F.add (F.add (F.mul s s) (F.add (F.neg (F.mul s x)) (F.neg s)))
          (F.add (F.mul s x) (F.add (F.neg (F.mul x x)) (F.neg x))) := by
        rw [F.add_comm (F.neg (F.mul s x)) (F.neg s), ← F.add_assoc (F.mul s s) (F.neg s),
            F.add_assoc (F.add (F.mul s s) (F.neg s)), ← F.add_assoc (F.neg (F.mul s x)),
            F.neg_add_cancel, F.zero_add]
    _ = _ := rfl

private theorem m_iso_inducedPS {F : OrdField} (M : Sl2SphericalUnitaryMod F)
    (hlam : F.lt M.lam F.zero) (s : F.Carrier)
    (hs : M.lam = F.mul s (F.add s (F.neg F.one))) :
    Nonempty (Sl2ModIso (InducedPS F s) M.toSl2Mod) := by
  have hs_lt : F.lt (F.mul s (F.add s (F.neg F.one))) F.zero := hs ▸ hlam
  let normBasis : Int → M.Carrier := fun k =>
    M.smul (F.inv (poch F s k.natAbs)) (basisVec M k)
  have hnb_H : ∀ k : Int, M.H (normBasis k) =
      M.smul (F.mul (ofNat F 2) (ofInt F k)) (normBasis k) := by
    intro k
    dsimp only [normBasis]
    rw [M.H_smul, m_H_basisVec, ← M.mul_smul, ← M.mul_smul, F.mul_comm]
  have hnb_E : ∀ k : Int, M.E (normBasis k) =
      M.smul (F.add s (ofInt F k)) (normBasis (k + 1)) := by
    intro k
    cases k with
    | ofNat n =>
      dsimp only [normBasis, basisVec, ofInt]
      have h2 : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
      rw [h2, M.E_smul]
      change M.smul (F.inv (poch F s n)) (iterOp M.E (n + 1) M.v0) =
        M.smul (F.add s (ofNat F n)) (M.smul (F.inv (F.mul (poch F s n) (F.add s (ofNat F n))))
          (iterOp M.E (n + 1) M.v0))
      rw [← M.mul_smul]
      congr 1
      have hpn : poch F s n ≠ F.zero := poch_ne_zero hs_lt n
      have hsn : F.add s (ofNat F n) ≠ F.zero := by
        intro h0
        have hp1 := poch_ne_zero hs_lt (n + 1)
        dsimp only [poch] at hp1
        rw [h0, f_mul_zero] at hp1
        exact hp1 rfl
      have hmul : F.mul (F.mul (poch F s n) (F.add s (ofNat F n)))
          (F.inv (F.mul (poch F s n) (F.add s (ofNat F n)))) = F.one :=
        F.mul_inv_cancel _ (f_mul_ne_zero F hpn hsn)
      have h3 := congrArg (F.mul (F.inv (poch F s n))) hmul
      rw [← F.mul_assoc, ← F.mul_assoc, f_inv_mul_cancel F hpn, F.one_mul, f_mul_one] at h3
      exact h3.symm
    | negSucc n =>
      dsimp only [normBasis, basisVec]
      have h1 : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [h1, M.E_smul]
      change M.smul (F.inv (poch F s (n + 1))) (M.E (M.Fop (iterOp M.Fop n M.v0))) = _
      have hEF := m_E_Fop_on_weight M (k := -(Int.ofNat n)) (by
        rw [f_ofInt_neg, f_mul_neg]; exact m_H_Fop_iter M n)
      rw [hEF, ← M.mul_smul]
      have hfac : F.add M.lam (F.neg (F.add (F.mul (ofInt F (-Int.ofNat n)) (ofInt F (-Int.ofNat n)))
          (F.neg (ofInt F (-Int.ofNat n))))) =
          F.mul (F.add s (ofNat F n)) (F.add s (ofInt F (Int.negSucc n))) := by
        rw [hs, f_ofInt_neg, f_neg_mul, f_mul_neg, f_neg_neg, f_neg_neg]
        exact f_casimir_fac F s (ofNat F n)
      rw [hfac]
      have hprev : M.smul (F.inv (poch F s (Int.negSucc n + 1).natAbs)) (basisVec M (Int.negSucc n + 1)) =
          M.smul (F.inv (poch F s n)) (iterOp M.Fop n M.v0) := by
        cases n with
        | zero => rfl
        | succ n => rfl
      change M.smul _ (iterOp M.Fop n M.v0) =
             M.smul (F.add s (ofInt F (Int.negSucc n)))
               (M.smul (F.inv (poch F s (Int.negSucc n + 1).natAbs)) (basisVec M (Int.negSucc n + 1)))
      rw [hprev, ← M.mul_smul]
      congr 1
      dsimp only [poch]
      have hpn : poch F s n ≠ F.zero := poch_ne_zero hs_lt n
      have hsn : F.add s (ofNat F n) ≠ F.zero := by
        intro h0
        have hp1 := poch_ne_zero hs_lt (n + 1)
        dsimp only [poch] at hp1
        rw [h0, f_mul_zero] at hp1; exact hp1 rfl
      have hmul : F.mul (F.inv (F.mul (poch F s n) (F.add s (ofNat F n)))) (F.add s (ofNat F n)) =
          F.inv (poch F s n) := by
        have h2 := congrArg (F.mul (F.inv (poch F s n))) (F.mul_inv_cancel _ (f_mul_ne_zero F hpn hsn))
        rw [← F.mul_assoc, ← F.mul_assoc, f_inv_mul_cancel F hpn, F.one_mul, f_mul_one, F.mul_comm] at h2
        exact h2
      rw [← F.mul_assoc, hmul, F.mul_comm]
  have hnb_Fop : ∀ k : Int, M.Fop (normBasis k) =
      M.smul (F.add s (F.neg (ofInt F k))) (normBasis (k - 1)) := by
    intro k
    cases k with
    | ofNat n =>
      cases n with
      | zero =>
        dsimp only [normBasis, basisVec, ofInt, ofNat, iterOp, poch]
        rw [f_neg_zero, f_add_zero]
        have h2 : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
        rw [h2, M.Fop_smul, ← M.mul_smul]
        congr 1
        have hp1 : poch F s 1 = s := by dsimp only [poch, ofNat]; rw [F.one_mul, f_add_zero]
        change F.inv F.one = F.mul s (F.inv (poch F s 1))
        rw [hp1]
        have hs0 : s ≠ F.zero := by
          intro h0; rw [h0, f_zero_mul] at hs_lt; exact F.lt_irrefl F.zero hs_lt
        rw [F.mul_inv_cancel s hs0]
        have h1inv : F.inv F.one = F.one := by
          have := F.mul_inv_cancel F.one F.one_ne_zero
          rw [F.one_mul] at this; exact this
        exact h1inv
      | succ n =>
        dsimp only [normBasis, basisVec, ofInt]
        have h1 : (Int.ofNat (n + 1)).natAbs = n + 1 := rfl
        have h2 : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
          change ((n + 1 : Nat) : Int) - 1 = (n : Int); omega
        rw [h1, h2, M.Fop_smul]
        change M.smul (F.inv (poch F s (n + 1))) (M.Fop (M.E (iterOp M.E n M.v0))) =
               M.smul (F.add s (F.neg (ofNat F (n + 1)))) (M.smul (F.inv (poch F s n)) (iterOp M.E n M.v0))
        rw [m_Fop_E_on_weight M (k := Int.ofNat n) (m_H_E_iter M n), ← M.mul_smul, ← M.mul_smul]
        congr 1
        dsimp only [ofInt]
        have hfac : F.add M.lam (F.neg (F.add (F.mul (ofNat F n) (ofNat F n)) (ofNat F n))) =
            F.mul (F.add s (ofNat F n)) (F.add s (F.neg (ofNat F (n + 1)))) := by
          rw [hs]
          exact f_casimir_fac F s (ofNat F n)
        rw [hfac]
        dsimp only [poch]
        have hpn : poch F s n ≠ F.zero := poch_ne_zero hs_lt n
        have hsn : F.add s (ofNat F n) ≠ F.zero := by
          intro h0
          have hp1 := poch_ne_zero hs_lt (n + 1)
          dsimp only [poch] at hp1
          rw [h0, f_mul_zero] at hp1; exact hp1 rfl
        have hmul : F.mul (F.inv (F.mul (poch F s n) (F.add s (ofNat F n)))) (F.add s (ofNat F n)) =
            F.inv (poch F s n) := by
          have h2' := congrArg (F.mul (F.inv (poch F s n))) (F.mul_inv_cancel _ (f_mul_ne_zero F hpn hsn))
          rw [← F.mul_assoc, ← F.mul_assoc, f_inv_mul_cancel F hpn, F.one_mul, f_mul_one, F.mul_comm] at h2'
          exact h2'
        rw [← F.mul_assoc, hmul, F.mul_comm]
    | negSucc n =>
      dsimp only [normBasis, basisVec, ofInt]
      have h1 : (Int.negSucc n).natAbs = n + 1 := rfl
      have h2 : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
      rw [h1, h2, f_neg_neg, M.Fop_smul, ← M.mul_smul]
      change M.smul (F.inv (poch F s (n + 1))) (iterOp M.Fop (n + 2) M.v0) =
        M.smul (F.mul (F.add s (ofNat F (n + 1))) (F.inv (poch F s (n + 2)))) (iterOp M.Fop (n + 2) M.v0)
      congr 1
      dsimp only [poch]
      have hpn : poch F s (n + 1) ≠ F.zero := poch_ne_zero hs_lt (n + 1)
      have hsn : F.add s (ofNat F (n + 1)) ≠ F.zero := by
        intro h0
        have hp2 := poch_ne_zero hs_lt (n + 2)
        dsimp only [poch] at hp2
        rw [h0, f_mul_zero] at hp2; exact hp2 rfl
      have h3 := congrArg (F.mul (F.inv (poch F s (n + 1)))) (F.mul_inv_cancel _ (f_mul_ne_zero F hpn hsn))
      rw [← F.mul_assoc, ← F.mul_assoc, f_inv_mul_cancel F hpn, F.one_mul, f_mul_one] at h3
      exact h3.symm
  let toFun : IntFinSupp F → M.Carrier :=
    Quot.lift
      (fun u : FinSuppRaw F => symSum M.vzero M.vadd u.bound (fun k => M.smul (u.fn k) (normBasis k)))
      (fun u₁ u₂ h => by
        have h1 : ∀ k : Int, k.natAbs > u₁.bound → M.smul (u₁.fn k) (normBasis k) = M.vzero := by
          intro k hk; rw [u₁.zero_outside k hk, m_zero_smul]
        have h2 : ∀ k : Int, k.natAbs > u₂.bound → M.smul (u₁.fn k) (normBasis k) = M.vzero := by
          intro k hk; rw [h, u₂.zero_outside k hk, m_zero_smul]
        rw [m_symSum_ext M u₁.bound u₂.bound _ h1 h2, h])
  let coeff : M.Carrier → Int → F.Carrier := fun v k =>
    F.mul (poch F s k.natAbs)
      (F.mul (M.inner v (basisVec M k)) (F.inv (M.inner (basisVec M k) (basisVec M k))))
  have hcoeff_nb : ∀ (u : FinSuppRaw F) (k : Int), coeff (toFun (Quot.mk _ u)) k = u.fn k := by
    intro u k
    dsimp only [coeff, toFun]
    have hbig : toFun (Quot.mk _ u) =
        symSum M.vzero M.vadd (max u.bound k.natAbs) (fun j => M.smul (u.fn j) (normBasis j)) := by
      apply m_symSum_ext M u.bound (max u.bound k.natAbs)
      · intro j hj; rw [u.zero_outside j hj, m_zero_smul]
      · intro j hj; rw [u.zero_outside j (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hj), m_zero_smul]
    change F.mul (poch F s k.natAbs) (F.mul (M.inner (toFun (Quot.mk _ u)) (basisVec M k)) _) = _
    rw [hbig, m_inner_symSum_left]
    have hsingle := symSum_single F.zero F.add F.zero_add (f_add_zero F) (max u.bound k.natAbs) k
      (Nat.le_max_right _ _)
      (fun j => M.inner (M.smul (u.fn j) (normBasis j)) (basisVec M k))
      (fun j hj => by
        dsimp only [normBasis]
        rw [M.inner_smul_left, M.inner_smul_left, m_inner_orth_of_ne M hj, f_mul_zero, f_mul_zero])
    rw [hsingle]
    dsimp only [normBasis]
    rw [M.inner_smul_left, M.inner_smul_left]
    have hpos := m_inner_basis_pos_of_lam_lt M hlam k
    have hne := f_ne_zero_of_zero_lt F hpos
    have hpn := poch_ne_zero hs_lt k.natAbs
    calc F.mul (poch F s k.natAbs)
           (F.mul (F.mul (u.fn k) (F.mul (F.inv (poch F s k.natAbs)) (M.inner (basisVec M k) (basisVec M k))))
                  (F.inv (M.inner (basisVec M k) (basisVec M k))))
        = F.mul (F.mul (poch F s k.natAbs) (F.inv (poch F s k.natAbs)))
            (F.mul (u.fn k) (F.mul (M.inner (basisVec M k) (basisVec M k))
                                   (F.inv (M.inner (basisVec M k) (basisVec M k))))) := by
          rw [F.mul_assoc (u.fn k), F.mul_assoc (F.inv (poch F s k.natAbs)),
              F.mul_comm (u.fn k), ← F.mul_assoc (poch F s k.natAbs),
              ← F.mul_assoc (poch F s k.natAbs),
              F.mul_assoc (F.mul (poch F s k.natAbs) (F.inv (poch F s k.natAbs))),
              F.mul_comm (F.mul (M.inner (basisVec M k) (basisVec M k)) (F.inv (M.inner (basisVec M k) (basisVec M k)))) (u.fn k)]
      _ = u.fn k := by
          rw [F.mul_inv_cancel _ hpn, F.mul_inv_cancel _ hne, F.one_mul, f_mul_one]
  -- Wait: to define `invFun : M.Carrier → IntFinSupp F` constructively, we need a `bound : Nat` from `M.hc_span v`!
  -- Notice `M.hc_span v` is `∃ N c, ...` in `Prop`, so to construct `invFun v : IntFinSupp F` we use
  -- `Classical.choose` on `M.hc_span v` (or `Quot.mk` with `Classical.choose`) — wait:
  -- since `m_lam_zero_trivial` ALREADY uses `Classical.byContradiction`, `Classical.choice` is already in `[propext, Classical.choice, Quot.sound]`,
  -- which is explicitly accepted by RL5!
  let invFun : M.Carrier → IntFinSupp F := fun v =>
    let N := Classical.choose (M.hc_span v)
    Quot.mk _ ⟨coeff v, N, fun k hk => by
      rcases Classical.choose_spec (M.hc_span v) with ⟨c, hv⟩
      dsimp only [coeff]
      have hinner0 : M.inner v (basisVec M k) = F.zero := by
        rw [hv, m_inner_symSum_left]
        apply symSum_zero F.zero F.add F.zero_add N
        intro j hj
        have hne : j ≠ k := by omega
        cases j with
        | ofNat n =>
          dsimp only; rw [M.inner_smul_left]
          change F.mul (c (Int.ofNat n)) (M.inner (basisVec M (Int.ofNat n)) (basisVec M k)) = F.zero
          rw [m_inner_orth_of_ne M hne, f_mul_zero]
        | negSucc n =>
          dsimp only; rw [M.inner_smul_left]
          change F.mul (c (Int.negSucc n)) (M.inner (basisVec M (Int.negSucc n)) (basisVec M k)) = F.zero
          rw [m_inner_orth_of_ne M hne, f_mul_zero]
      rw [hinner0, f_zero_mul, f_mul_zero]⟩
  refine ⟨⟨toFun, invFun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- left_inv
    intro q
    induction q using Quot.ind with
    | _ u =>
      apply Quot.sound
      funext k
      exact hcoeff_nb u k
  · -- right_inv
    intro v
    dsimp only [invFun, toFun]
    rcases Classical.choose_spec (M.hc_span v) with ⟨c, hv⟩
    let N := Classical.choose (M.hc_span v)
    have hv' : v = symSum M.vzero M.vadd N (fun k => M.smul (c k) (basisVec M k)) := by
      have hfun : (fun k => match k with
          | Int.ofNat n => M.smul (c (Int.ofNat n)) (iterOp M.E n M.v0)
          | Int.negSucc n => M.smul (c (Int.negSucc n)) (iterOp M.Fop (n + 1) M.v0)) =
          (fun k => M.smul (c k) (basisVec M k)) := funext fun k => by cases k <;> rfl
      rw [← hfun]; exact hv
    have hcoeff_eq : ∀ k : Int, k.natAbs ≤ N →
        M.smul (coeff v k) (normBasis k) = M.smul (c k) (basisVec M k) := by
      intro k hk
      dsimp only [coeff, normBasis]
      rw [hv', m_inner_symSum_left]
      have hsingle := symSum_single F.zero F.add F.zero_add (f_add_zero F) N k hk
        (fun j => M.inner (M.smul (c j) (basisVec M j)) (basisVec M k))
        (fun j hj => by rw [M.inner_smul_left, m_inner_orth_of_ne M hj, f_mul_zero])
      rw [hsingle, M.inner_smul_left, ← M.mul_smul]
      congr 1
      have hne := f_ne_zero_of_zero_lt F (m_inner_basis_pos_of_lam_lt M hlam k)
      have hpn := poch_ne_zero hs_lt k.natAbs
      calc F.mul (F.mul (poch F s k.natAbs)
               (F.mul (F.mul (c k) (M.inner (basisVec M k) (basisVec M k)))
                      (F.inv (M.inner (basisVec M k) (basisVec M k)))))
             (F.inv (poch F s k.natAbs))
          = F.mul (F.mul (poch F s k.natAbs) (F.inv (poch F s k.natAbs)))
              (F.mul (c k) (F.mul (M.inner (basisVec M k) (basisVec M k))
                                  (F.inv (M.inner (basisVec M k) (basisVec M k))))) := by
            rw [F.mul_assoc (c k), F.mul_comm (poch F s k.natAbs), F.mul_assoc,
                F.mul_comm (F.mul (c k) _) (F.mul (poch F s k.natAbs) _)]
        _ = c k := by rw [F.mul_inv_cancel _ hpn, F.mul_inv_cancel _ hne, F.one_mul, f_mul_one]
    have hsum_eq : ∀ n : Nat, n ≤ N →
        symSum M.vzero M.vadd n (fun k => M.smul (coeff v k) (normBasis k)) =
        symSum M.vzero M.vadd n (fun k => M.smul (c k) (basisVec M k)) := by
      intro n hn
      induction n with
      | zero => exact hcoeff_eq 0 (Nat.zero_le N)
      | succ n ih =>
        dsimp only [symSum]
        rw [ih (Nat.le_trans (Nat.le_succ n) hn),
            hcoeff_eq (Int.ofNat (n + 1)) hn,
            hcoeff_eq (Int.negSucc n) hn]
    rw [hsum_eq N (Nat.le_refl N), ← hv']
  · -- map_add
    intro q₁ q₂
    induction q₁ using Quot.ind with
    | _ u₁ =>
      induction q₂ using Quot.ind with
      | _ u₂ =>
        dsimp only [InducedPS, toFun, Sl2SphericalUnitaryMod.toSl2Mod]
        have h1 := m_symSum_ext M u₁.bound (max u₁.bound u₂.bound)
          (fun k => M.smul (u₁.fn k) (normBasis k))
          (fun k hk => by rw [u₁.zero_outside k hk, m_zero_smul])
          (fun k hk => by rw [u₁.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hk), m_zero_smul])
        have h2 := m_symSum_ext M u₂.bound (max u₁.bound u₂.bound)
          (fun k => M.smul (u₂.fn k) (normBasis k))
          (fun k hk => by rw [u₂.zero_outside k hk, m_zero_smul])
          (fun k hk => by rw [u₂.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk), m_zero_smul])
        rw [h1, h2, ← m_symSum_add]
        have hpt : (fun k => M.smul (F.add (u₁.fn k) (u₂.fn k)) (normBasis k)) =
            (fun k => M.vadd (M.smul (u₁.fn k) (normBasis k)) (M.smul (u₂.fn k) (normBasis k))) :=
          funext fun k => M.add_smul _ _ _
        rw [hpt]
  · -- map_smul
    intro a q
    induction q using Quot.ind with
    | _ u =>
      dsimp only [InducedPS, toFun, Sl2SphericalUnitaryMod.toSl2Mod]
      rw [← m_symSum_smul]
      have hpt : (fun k => M.smul (F.mul a (u.fn k)) (normBasis k)) =
          (fun k => M.smul a (M.smul (u.fn k) (normBasis k))) :=
        funext fun k => M.mul_smul _ _ _
      rw [hpt]
  · -- map_H
    intro q
    induction q using Quot.ind with
    | _ u =>
      dsimp only [InducedPS, toFun, Sl2SphericalUnitaryMod.toSl2Mod]
      rw [m_symSum_lin M M.H M.H_add]
      have hpt : (fun k => M.smul (F.mul (F.mul (ofNat F 2) (ofInt F k)) (u.fn k)) (normBasis k)) =
          (fun k => M.H (M.smul (u.fn k) (normBasis k))) := funext fun k => by
        rw [M.H_smul, hnb_H, ← M.mul_smul (u.fn k), F.mul_comm (u.fn k) (F.mul (ofNat F 2) (ofInt F k))]
      rw [hpt]
  · -- map_E
    intro q
    induction q using Quot.ind with
    | _ u =>
      dsimp only [InducedPS, toFun, Sl2SphericalUnitaryMod.toSl2Mod]
      rw [m_symSum_lin M M.E M.E_add]
      have hpt : (fun k => M.E (M.smul (u.fn k) (normBasis k))) =
          (fun k => M.smul (F.mul (F.add s (ofInt F k)) (u.fn k)) (normBasis (k + 1))) :=
        funext fun k => by rw [M.E_smul, hnb_E, ← M.mul_smul, F.mul_comm (u.fn k)]
      rw [hpt]
      have harg : (fun k => M.smul (F.mul (F.add s (ofInt F (k - 1))) (u.fn (k - 1))) (normBasis k)) =
          (fun k => (fun j => M.smul (F.mul (F.add s (ofInt F j)) (u.fn j)) (normBasis (j + 1))) (k - 1)) :=
        funext fun k => congrArg (M.smul _) (congrArg normBasis (by omega))
      rw [harg]
      exact symSum_shift_sub1 M.vzero M.vadd M.vadd_assoc M.vadd_comm M.vzero_add (m_vadd_zero M)
        u.bound (fun j => M.smul (F.mul (F.add s (ofInt F j)) (u.fn j)) (normBasis (j + 1)))
        (fun k hk => by rw [u.zero_outside k hk, f_mul_zero, m_zero_smul])
  · -- map_Fop
    intro q
    induction q using Quot.ind with
    | _ u =>
      dsimp only [InducedPS, toFun, Sl2SphericalUnitaryMod.toSl2Mod]
      rw [m_symSum_lin M M.Fop M.Fop_add]
      have hpt : (fun k => M.Fop (M.smul (u.fn k) (normBasis k))) =
          (fun k => M.smul (F.mul (F.add s (F.neg (ofInt F k))) (u.fn k)) (normBasis (k - 1))) :=
        funext fun k => by rw [M.Fop_smul, hnb_Fop, ← M.mul_smul, F.mul_comm (u.fn k)]
      rw [hpt]
      have harg : (fun k => M.smul (F.mul (F.add s (F.neg (ofInt F (k + 1)))) (u.fn (k + 1))) (normBasis k)) =
          (fun k => (fun j => M.smul (F.mul (F.add s (F.neg (ofInt F j))) (u.fn j)) (normBasis (j - 1))) (k + 1)) :=
        funext fun k => congrArg (M.smul _) (congrArg normBasis (by omega))
      rw [harg]
      exact symSum_shift_add1 M.vzero M.vadd M.vadd_assoc M.vadd_comm M.vzero_add (m_vadd_zero M)
        u.bound (fun j => M.smul (F.mul (F.add s (F.neg (ofInt F j))) (u.fn j)) (normBasis (j - 1)))
        (fun k hk => by rw [u.zero_outside k hk, f_mul_zero, m_zero_smul])

/-! ### 3. Part 1c: Converse Complementary Series Construction (`0 < s < 1`) -/

private theorem f_symSum_ext (F : OrdField) (N1 N2 : Nat) (f : Int → F.Carrier)
    (h1 : ∀ k : Int, k.natAbs > N1 → f k = F.zero)
    (h2 : ∀ k : Int, k.natAbs > N2 → f k = F.zero) :
    symSum F.zero F.add N1 f = symSum F.zero F.add N2 f := by
  have hle : ∀ A B : Nat, A ≤ B → (∀ k : Int, k.natAbs > A → f k = F.zero) →
      symSum F.zero F.add A f = symSum F.zero F.add B f := by
    intro A B hab hA
    induction B with
    | zero =>
      have : A = 0 := by omega
      subst this; rfl
    | succ b ih =>
      by_cases hlt : A ≤ b
      · dsimp only [symSum]
        rw [hA (Int.ofNat (b + 1)) (by change b + 1 > A; omega), hA (Int.negSucc b) (by change b + 1 > A; omega),
            F.zero_add, f_add_zero, ih hlt]
      · have : A = b + 1 := by omega
        subst this; rfl
  by_cases h : N1 ≤ N2
  · exact hle N1 N2 h h1
  · exact (hle N2 N1 (Nat.le_of_not_le h) h2).symm

private theorem f_symSum_add (F : OrdField) (N : Nat) (f g : Int → F.Carrier) :
    symSum F.zero F.add N (fun k => F.add (f k) (g k)) =
      F.add (symSum F.zero F.add N f) (symSum F.zero F.add N g) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [symSum]
    rw [ih]
    have h4 : ∀ a b c d : F.Carrier,
        F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := fun a b c d => by
      rw [F.add_assoc a b, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]
    rw [h4 (f (Int.ofNat (n + 1))) (g (Int.ofNat (n + 1))) (f (Int.negSucc n)) (g (Int.negSucc n)), h4]

private theorem f_symSum_mul_left (F : OrdField) (a : F.Carrier) (N : Nat) (f : Int → F.Carrier) :
    symSum F.zero F.add N (fun k => F.mul a (f k)) = F.mul a (symSum F.zero F.add N f) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [symSum]
    rw [ih, F.left_distrib, F.left_distrib]

private theorem f_symSum_neg (F : OrdField) (N : Nat) (f : Int → F.Carrier) :
    symSum F.zero F.add N (fun k => F.neg (f k)) = F.neg (symSum F.zero F.add N f) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [symSum]
    rw [ih, f_neg_add, f_neg_add]

private theorem f_symSum_nonneg (F : OrdField) (N : Nat) (f : Int → F.Carrier)
    (hf : ∀ k : Int, ¬ F.lt (f k) F.zero) : ¬ F.lt (symSum F.zero F.add N f) F.zero := by
  have hadd_nn : ∀ a b : F.Carrier, ¬ F.lt a F.zero → ¬ F.lt b F.zero → ¬ F.lt (F.add a b) F.zero := by
    intro a b ha hb hlt
    rcases F.lt_trichotomy F.zero a with hap | ha0 | han
    · rcases F.lt_trichotomy F.zero b with hbp | hb0 | hbn
      · exact F.lt_irrefl F.zero (F.lt_trans F.zero _ F.zero (f_add_pos F hap hbp) hlt)
      · rw [← hb0, f_add_zero] at hlt
        exact F.lt_irrefl F.zero (F.lt_trans F.zero a F.zero hap hlt)
      · exact hb hbn
    · rw [← ha0, F.zero_add] at hlt; exact hb hlt
    · exact ha han
  induction N with
  | zero => exact hf 0
  | succ n ih =>
    dsimp only [symSum]
    exact hadd_nn _ _ ih (hadd_nn _ _ (hf _) (hf _))

private theorem f_symSum_pos_of_exists (F : OrdField) (N : Nat) (f : Int → F.Carrier)
    (hf : ∀ k : Int, ¬ F.lt (f k) F.zero)
    (k₀ : Int) (hk₀ : k₀.natAbs ≤ N) (hpos : F.lt F.zero (f k₀)) :
    F.lt F.zero (symSum F.zero F.add N f) := by
  induction N with
  | zero =>
    have : k₀ = 0 := by omega
    subst this; exact hpos
  | succ n ih =>
    dsimp only [symSum]
    by_cases hle : k₀.natAbs ≤ n
    · rw [F.add_comm]
      apply f_add_nonneg_pos F _ (ih hle)
      have := f_symSum_nonneg F 0 (fun _ => F.add (f (Int.ofNat (n + 1))) (f (Int.negSucc n)))
      -- directly prove nonneg of sum of two nonneg terms:
      intro hlt
      rcases F.lt_trichotomy F.zero (f (Int.ofNat (n + 1))) with hp | h0 | hn
      · exact F.lt_irrefl F.zero (F.lt_trans F.zero _ F.zero (by
          rw [F.add_comm]; exact f_add_nonneg_pos F (hf _) hp) hlt)
      · rw [← h0, F.zero_add] at hlt; exact hf _ hlt
      · exact hf _ hn
    · apply f_add_nonneg_pos F (f_symSum_nonneg F n f hf)
      cases k₀ with
      | ofNat m =>
        have hm : m = n + 1 := by
          have h1 : m ≤ n + 1 := by simpa [Int.natAbs_natCast] using hk₀
          have h2 : ¬ m ≤ n := by simpa [Int.natAbs_natCast] using hle
          omega
        subst hm
        rw [F.add_comm]
        exact f_add_nonneg_pos F (hf _) hpos
      | negSucc m =>
        have hm : m = n := by
          have h1 : m + 1 ≤ n + 1 := by simpa [Int.natAbs_negSucc] using hk₀
          have h2 : ¬ m + 1 ≤ n := by simpa [Int.natAbs_negSucc] using hle
          omega
        subst hm
        exact f_add_nonneg_pos F (hf _) hpos

private theorem f_sq_nonneg (F : OrdField) (a : F.Carrier) : ¬ F.lt (F.mul a a) F.zero := by
  rcases F.lt_trichotomy F.zero a with hpos | h0 | hneg
  · intro hlt; exact F.lt_irrefl F.zero (F.lt_trans F.zero _ F.zero (F.mul_pos a a hpos hpos) hlt)
  · rw [← h0, f_mul_zero]; exact F.lt_irrefl F.zero
  · have hpos := F.mul_pos (F.neg a) (F.neg a) (f_neg_pos_of_lt_zero F hneg) (f_neg_pos_of_lt_zero F hneg)
    rw [f_neg_mul, f_mul_neg, f_neg_neg] at hpos
    intro hlt; exact F.lt_irrefl F.zero (F.lt_trans F.zero _ F.zero hpos hlt)

private theorem f_sq_pos_of_ne_zero (F : OrdField) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.lt F.zero (F.mul a a) := by
  rcases F.lt_trichotomy F.zero a with hpos | h0 | hneg
  · exact F.mul_pos a a hpos hpos
  · exact absurd h0.symm ha
  · have hpos := F.mul_pos (F.neg a) (F.neg a) (f_neg_pos_of_lt_zero F hneg) (f_neg_pos_of_lt_zero F hneg)
    rw [f_neg_mul, f_mul_neg, f_neg_neg] at hpos
    exact hpos

/-- Positive weights `w(0) = 1`, `w(n+1) = w(n) * (n + 1 - s) / (n + s)` for the
complementary series inner product (`0 < s < 1`). -/
private def compWeight (F : OrdField) (s : F.Carrier) : Nat → F.Carrier
  | 0 => F.one
  | n + 1 => F.mul (compWeight F s n)
      (F.mul (F.add (ofNat F (n + 1)) (F.neg s)) (F.inv (F.add (ofNat F n) s)))

private theorem compWeight_pos (F : OrdField) {s : F.Carrier}
    (hs0 : F.lt F.zero s) (hs1 : F.lt s F.one) (n : Nat) :
    F.lt F.zero (compWeight F s n) := by
  induction n with
  | zero => exact F.zero_lt_one
  | succ n ih =>
    dsimp only [compWeight]
    have hnum : F.lt F.zero (F.add (ofNat F (n + 1)) (F.neg s)) := by
      change F.lt F.zero (F.add (F.add (ofNat F n) F.one) (F.neg s))
      rw [F.add_assoc]
      exact f_add_nonneg_pos F (f_ofNat_nonneg F n) ((f_lt_iff_zero_lt_sub F s F.one).mp hs1)
    have hden : F.lt F.zero (F.add (ofNat F n) s) :=
      f_add_nonneg_pos F (f_ofNat_nonneg F n) hs0
    exact F.mul_pos _ _ ih (F.mul_pos _ _ hnum (f_inv_pos F hden))

private theorem compWeight_rel (F : OrdField) {s : F.Carrier}
    (hs0 : F.lt F.zero s) (j : Int) :
    F.mul (compWeight F s (j + 1).natAbs) (F.add s (ofInt F j)) =
      F.mul (compWeight F s j.natAbs) (F.add (ofInt F (j + 1)) (F.neg s)) := by
  cases j with
  | ofNat n =>
    have h1 : (Int.ofNat n + 1).natAbs = n + 1 := by
      change (Int.ofNat (n + 1)).natAbs = n + 1; rfl
    have h2 : (Int.ofNat n).natAbs = n := rfl
    have h3 : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
    rw [h1, h2, h3]
    dsimp only [compWeight, ofInt]
    have hden_ne : F.add (ofNat F n) s ≠ F.zero :=
      f_ne_zero_of_zero_lt F (f_add_nonneg_pos F (f_ofNat_nonneg F n) hs0)
    rw [F.add_comm s (ofNat F n), F.mul_assoc (compWeight F s n),
        F.mul_assoc (F.add (ofNat F (n + 1)) (F.neg s)),
        f_inv_mul_cancel F hden_ne, f_mul_one]
  | negSucc m =>
    have h1 : (Int.negSucc m + 1).natAbs = m := by omega
    have h2 : (Int.negSucc m).natAbs = m + 1 := rfl
    have h3 : ofInt F (Int.negSucc m + 1) = F.neg (ofNat F m) := by
      have : Int.negSucc m + 1 = -Int.ofNat m := by
        change Int.negSucc m + 1 = -(m : Int); omega
      rw [this, f_ofInt_neg]; rfl
    rw [h1, h2, h3]
    dsimp only [compWeight, ofInt]
    have hden_ne : F.add (ofNat F m) s ≠ F.zero :=
      f_ne_zero_of_zero_lt F (f_add_nonneg_pos F (f_ofNat_nonneg F m) hs0)
    have hlhs : F.add s (F.neg (ofNat F (m + 1))) = F.neg (F.add (ofNat F (m + 1)) (F.neg s)) := by
      rw [f_neg_add, f_neg_neg, F.add_comm]
    have hrhs : F.add (F.neg (ofNat F m)) (F.neg s) = F.neg (F.add (ofNat F m) s) :=
      (f_neg_add F (ofNat F m) s).symm
    rw [hlhs, hrhs, f_mul_neg, f_mul_neg]
    congr 1
    rw [F.mul_assoc (compWeight F s m), F.mul_assoc (F.add (ofNat F (m + 1)) (F.neg s)),
        f_inv_mul_cancel F hden_ne, f_mul_one]

private def evalAt {F : OrdField} (k : Int) : IntFinSupp F → F.Carrier :=
  Quot.lift (fun u : FinSuppRaw F => u.fn k) (fun _ _ h => congrFun h k)

private def compSeriesMod (F : OrdField) (s : F.Carrier)
    (hs0 : F.lt F.zero s) (hs1 : F.lt s F.one) : Sl2SphericalUnitaryMod F :=
  let IPS := InducedPS F s
  let vneg : IntFinSupp F → IntFinSupp F :=
    Quot.lift
      (fun u : FinSuppRaw F => Quot.mk _ ⟨fun k => F.neg (u.fn k), u.bound,
        fun k hk => by rw [u.zero_outside k hk, f_neg_zero]⟩)
      (fun _ _ h => Quot.sound (by funext k; exact congrArg F.neg (congrFun h k)))
  let inner : IntFinSupp F → IntFinSupp F → F.Carrier :=
    Quot.lift
      (fun u : FinSuppRaw F => Quot.lift
        (fun v : FinSuppRaw F =>
          symSum F.zero F.add (max u.bound v.bound)
            (fun k => F.mul (compWeight F s k.natAbs) (F.mul (u.fn k) (v.fn k))))
        (fun v₁ v₂ h => by
          have h1 : ∀ k : Int, k.natAbs > max u.bound v₁.bound →
              F.mul (compWeight F s k.natAbs) (F.mul (u.fn k) (v₁.fn k)) = F.zero := fun k hk => by
            rw [u.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hk), f_zero_mul, f_mul_zero]
          have h2 : ∀ k : Int, k.natAbs > max u.bound v₂.bound →
              F.mul (compWeight F s k.natAbs) (F.mul (u.fn k) (v₁.fn k)) = F.zero := fun k hk => by
            rw [u.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hk), f_zero_mul, f_mul_zero]
          rw [f_symSum_ext F (max u.bound v₁.bound) (max u.bound v₂.bound) _ h1 h2, h]))
      (fun u₁ u₂ h => funext fun q => by
        induction q using Quot.ind with
        | _ v =>
          have h1 : ∀ k : Int, k.natAbs > max u₁.bound v.bound →
              F.mul (compWeight F s k.natAbs) (F.mul (u₁.fn k) (v.fn k)) = F.zero := fun k hk => by
            rw [v.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk), f_mul_zero, f_mul_zero]
          have h2 : ∀ k : Int, k.natAbs > max u₂.bound v.bound →
              F.mul (compWeight F s k.natAbs) (F.mul (u₁.fn k) (v.fn k)) = F.zero := fun k hk => by
            rw [v.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk), f_mul_zero, f_mul_zero]
          dsimp only
          rw [f_symSum_ext F (max u₁.bound v.bound) (max u₂.bound v.bound) _ h1 h2, h])
  let v0 : IntFinSupp F :=
    Quot.mk _ ⟨fun k => if k = 0 then F.one else F.zero, 0,
      fun k hk => if_neg (by omega)⟩
  { Carrier := IntFinSupp F
    vzero := IPS.vzero
    vadd := IPS.vadd
    vneg := vneg
    smul := IPS.smul
    vadd_assoc := fun q1 q2 q3 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 =>
          induction q3 using Quot.ind with
          | _ u3 => exact Quot.sound (funext fun k => F.add_assoc _ _ _)
    vadd_comm := fun q1 q2 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 => exact Quot.sound (funext fun k => F.add_comm _ _)
    vzero_add := fun q => by
      induction q using Quot.ind with
      | _ u => exact Quot.sound (funext fun k => F.zero_add _)
    vneg_add_cancel := fun q => by
      induction q using Quot.ind with
      | _ u => exact Quot.sound (funext fun k => F.neg_add_cancel _)
    one_smul := fun q => by
      induction q using Quot.ind with
      | _ u => exact Quot.sound (funext fun k => F.one_mul _)
    mul_smul := fun a b q => by
      induction q using Quot.ind with
      | _ u => exact Quot.sound (funext fun k => F.mul_assoc a b _)
    smul_add := fun a q1 q2 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 => exact Quot.sound (funext fun k => F.left_distrib a _ _)
    add_smul := fun a b q => by
      induction q using Quot.ind with
      | _ u => exact Quot.sound (funext fun k => f_right_distrib F a b _)
    inner := inner
    inner_comm := fun q1 q2 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 =>
          dsimp only [inner]
          rw [Nat.max_comm]
          have hpt : (fun k => F.mul (compWeight F s k.natAbs) (F.mul (u1.fn k) (u2.fn k))) =
              (fun k => F.mul (compWeight F s k.natAbs) (F.mul (u2.fn k) (u1.fn k))) :=
            funext fun k => by rw [F.mul_comm (u1.fn k)]
          rw [hpt]
    inner_add_left := fun q1 q2 q3 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 =>
          induction q3 using Quot.ind with
          | _ u3 =>
            dsimp only [inner, IPS, InducedPS]
            let B := max (max u1.bound u2.bound) u3.bound
            have h1 := f_symSum_ext F (max u1.bound u3.bound) B
              (fun k => F.mul (compWeight F s k.natAbs) (F.mul (u1.fn k) (u3.fn k)))
              (fun k hk => by rw [u3.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk), f_mul_zero, f_mul_zero])
              (fun k hk => by rw [u3.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk), f_mul_zero, f_mul_zero])
            have h2 := f_symSum_ext F (max u2.bound u3.bound) B
              (fun k => F.mul (compWeight F s k.natAbs) (F.mul (u2.fn k) (u3.fn k)))
              (fun k hk => by rw [u3.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk), f_mul_zero, f_mul_zero])
              (fun k hk => by rw [u3.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk), f_mul_zero, f_mul_zero])
            rw [h1, h2, ← f_symSum_add]
            have hpt : (fun k => F.mul (compWeight F s k.natAbs) (F.mul (F.add (u1.fn k) (u2.fn k)) (u3.fn k))) =
                (fun k => F.add (F.mul (compWeight F s k.natAbs) (F.mul (u1.fn k) (u3.fn k)))
                                (F.mul (compWeight F s k.natAbs) (F.mul (u2.fn k) (u3.fn k)))) :=
              funext fun k => by rw [f_right_distrib, F.left_distrib]
            rw [hpt]
    inner_smul_left := fun a q1 q2 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 =>
          dsimp only [inner, IPS, InducedPS]
          rw [← f_symSum_mul_left]
          have hpt : (fun k => F.mul (compWeight F s k.natAbs) (F.mul (F.mul a (u1.fn k)) (u2.fn k))) =
              (fun k => F.mul a (F.mul (compWeight F s k.natAbs) (F.mul (u1.fn k) (u2.fn k)))) :=
            funext fun k => by
              rw [F.mul_assoc a (u1.fn k), ← F.mul_assoc (compWeight F s k.natAbs),
                  F.mul_comm (compWeight F s k.natAbs) a, F.mul_assoc a]
          rw [hpt]
    inner_pos := fun q hne => by
      induction q using Quot.ind with
      | _ u =>
        dsimp only [inner]
        have hterm_nn : ∀ k : Int, ¬ F.lt (F.mul (compWeight F s k.natAbs) (F.mul (u.fn k) (u.fn k))) F.zero := by
          intro k hlt
          rcases F.lt_trichotomy F.zero (F.mul (u.fn k) (u.fn k)) with hp | h0 | hn
          · exact F.lt_irrefl F.zero (F.lt_trans F.zero _ F.zero (F.mul_pos _ _ (compWeight_pos F hs0 hs1 _) hp) hlt)
          · rw [← h0, f_mul_zero] at hlt; exact F.lt_irrefl F.zero hlt
          · exact f_sq_nonneg F (u.fn k) hn
        have hex : ∃ k₀ : Int, k₀.natAbs ≤ max u.bound u.bound ∧ u.fn k₀ ≠ F.zero := by
          apply Classical.byContradiction
          intro hno
          apply hne
          apply Quot.sound
          funext k
          by_cases hk : k.natAbs ≤ u.bound
          · apply Classical.byContradiction
            intro hkz
            exact hno ⟨k, by rw [Nat.max_self]; exact hk, hkz⟩
          · exact u.zero_outside k (Nat.lt_of_not_le hk)
        rcases hex with ⟨k₀, hk₀, hkz⟩
        exact f_symSum_pos_of_exists F (max u.bound u.bound) _ hterm_nn k₀ hk₀
          (F.mul_pos _ _ (compWeight_pos F hs0 hs1 _) (f_sq_pos_of_ne_zero F hkz))
    H := IPS.H
    E := IPS.E
    Fop := IPS.Fop
    H_add := fun q1 q2 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 => exact Quot.sound (funext fun k => F.left_distrib _ _ _)
    H_smul := fun a q => by
      induction q using Quot.ind with
      | _ u => exact Quot.sound (funext fun k => by dsimp only; rw [← F.mul_assoc, F.mul_comm _ a, F.mul_assoc])
    E_add := fun q1 q2 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 => exact Quot.sound (funext fun k => F.left_distrib _ _ _)
    E_smul := fun a q => by
      induction q using Quot.ind with
      | _ u => exact Quot.sound (funext fun k => by dsimp only; rw [← F.mul_assoc, F.mul_comm _ a, F.mul_assoc])
    Fop_add := fun q1 q2 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 => exact Quot.sound (funext fun k => F.left_distrib _ _ _)
    Fop_smul := fun a q => by
      induction q using Quot.ind with
      | _ u => exact Quot.sound (funext fun k => by dsimp only; rw [← F.mul_assoc, F.mul_comm _ a, F.mul_assoc])
    bracket_HE := fun q => by
      induction q using Quot.ind with
      | _ u =>
        apply Quot.sound
        funext k
        dsimp only [IPS, InducedPS, vneg]
        have hk : ofInt F k = F.add (ofInt F (k - 1)) F.one := by
          have h1 : k = (k - 1) + 1 := by omega
          calc ofInt F k = ofInt F ((k - 1) + 1) := congrArg (ofInt F) h1
               _ = F.add (ofInt F (k - 1)) (ofInt F 1) := f_ofInt_add F (k - 1) 1
               _ = F.add (ofInt F (k - 1)) F.one := by rw [f_ofInt_one]
        rw [hk, F.left_distrib (ofNat F 2), f_mul_one, f_right_distrib,
            ← F.mul_assoc (F.mul (ofNat F 2) (ofInt F (k - 1))),
            F.mul_comm (F.mul (ofNat F 2) (ofInt F (k - 1))) (F.add s (ofInt F (k - 1))),
            F.mul_assoc (F.add s (ofInt F (k - 1))),
            F.add_comm (F.mul (F.add s (ofInt F (k - 1))) _),
            F.add_assoc, f_add_neg_cancel, f_add_zero]
    bracket_HF := fun q => by
      induction q using Quot.ind with
      | _ u =>
        apply Quot.sound
        funext k
        dsimp only [IPS, InducedPS, vneg]
        have hk : ofInt F k = F.add (ofInt F (k + 1)) (F.neg F.one) := by
          have h1 : k = (k + 1) + (-1) := by omega
          calc ofInt F k = ofInt F ((k + 1) + (-1)) := congrArg (ofInt F) h1
               _ = F.add (ofInt F (k + 1)) (ofInt F (-1)) := f_ofInt_add F (k + 1) (-1)
               _ = F.add (ofInt F (k + 1)) (F.neg F.one) := by rw [f_ofInt_neg, f_ofInt_one]
        rw [hk, F.left_distrib (ofNat F 2), f_mul_neg, f_mul_one, f_right_distrib, f_neg_mul,
            ← F.mul_assoc (F.mul (ofNat F 2) (ofInt F (k + 1))),
            F.mul_comm (F.mul (ofNat F 2) (ofInt F (k + 1))) (F.add s (F.neg (ofInt F (k + 1)))),
            F.mul_assoc (F.add s (F.neg (ofInt F (k + 1)))),
            F.add_comm (F.mul (F.add s (F.neg (ofInt F (k + 1)))) _),
            F.add_assoc, f_add_neg_cancel, f_add_zero]
    bracket_EF := fun q => by
      induction q using Quot.ind with
      | _ u =>
        apply Quot.sound
        funext k
        dsimp only [IPS, InducedPS, vneg]
        have hk1 : k - 1 + 1 = k := by omega
        have hk2 : k + 1 - 1 = k := by omega
        rw [hk1, hk2, ← F.mul_assoc, ← F.mul_assoc, ← f_neg_mul, ← f_right_distrib]
        congr 1
        have hkm1 : ofInt F (k - 1) = F.add (ofInt F k) (F.neg F.one) := by
          have h1 : k - 1 = k + (-1) := by omega
          rw [h1, f_ofInt_add, f_ofInt_neg, f_ofInt_one]
        have hkp1 : ofInt F (k + 1) = F.add (ofInt F k) F.one := by
          rw [f_ofInt_add, f_ofInt_one]
        rw [hkm1, hkp1, f_neg_add]
        have h2k : F.mul (ofNat F 2) (ofInt F k) = F.add (ofInt F k) (ofInt F k) := by
          change F.mul (F.add (F.add F.zero F.one) F.one) (ofInt F k) = _
          rw [F.zero_add, f_right_distrib, F.one_mul]
        rw [h2k]
        let A := F.add s (ofInt F k)
        let B := F.add s (F.neg (ofInt F k))
        have hA : F.add s (F.add (ofInt F k) (F.neg F.one)) = F.add A (F.neg F.one) :=
          (F.add_assoc s (ofInt F k) (F.neg F.one)).symm
        have hB : F.add s (F.add (F.neg (ofInt F k)) (F.neg F.one)) = F.add B (F.neg F.one) :=
          (F.add_assoc s (F.neg (ofInt F k)) (F.neg F.one)).symm
        change F.add (F.mul (F.add s (F.add (ofInt F k) (F.neg F.one))) B)
                     (F.neg (F.mul (F.add s (F.add (F.neg (ofInt F k)) (F.neg F.one))) A)) = _
        rw [hA, hB, f_right_distrib F A (F.neg F.one) B, f_right_distrib F B (F.neg F.one) A,
            f_neg_mul, f_neg_mul, F.one_mul, F.one_mul, F.mul_comm B A,
            f_neg_add F (F.mul A B) (F.neg A), f_neg_neg]
        calc F.add (F.add (F.mul A B) (F.neg B)) (F.add (F.neg (F.mul A B)) A)
            = F.add (F.add (F.mul A B) (F.neg (F.mul A B))) (F.add A (F.neg B)) := by
              rw [F.add_assoc (F.mul A B), ← F.add_assoc (F.neg B), F.add_comm (F.neg B),
                  F.add_assoc (F.neg (F.mul A B)), ← F.add_assoc (F.mul A B), F.add_comm (F.neg B) A]
          _ = F.add A (F.neg B) := by rw [f_add_neg_cancel, F.zero_add]
          _ = F.add (ofInt F k) (ofInt F k) := by
              dsimp only [A, B]
              rw [f_neg_add, f_neg_neg, F.add_comm s (ofInt F k), F.add_assoc (ofInt F k),
                  ← F.add_assoc s, f_add_neg_cancel, F.zero_add]
    H_symm := fun q1 q2 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 =>
          dsimp only [inner, IPS, InducedPS]
          have hpt : (fun k => F.mul (compWeight F s k.natAbs) (F.mul (F.mul (F.mul (ofNat F 2) (ofInt F k)) (u1.fn k)) (u2.fn k))) =
              (fun k => F.mul (compWeight F s k.natAbs) (F.mul (u1.fn k) (F.mul (F.mul (ofNat F 2) (ofInt F k)) (u2.fn k)))) :=
            funext fun k => by
              rw [F.mul_assoc (F.mul (ofNat F 2) (ofInt F k)) (u1.fn k) (u2.fn k),
                  F.mul_comm (u1.fn k) (u2.fn k), ← F.mul_assoc (F.mul (ofNat F 2) (ofInt F k)),
                  F.mul_comm (F.mul (F.mul (ofNat F 2) (ofInt F k)) (u2.fn k)) (u1.fn k)]
          rw [hpt]
    E_adj := fun q1 q2 => by
      induction q1 using Quot.ind with
      | _ u1 =>
        induction q2 using Quot.ind with
        | _ u2 =>
          dsimp only [inner, IPS, InducedPS]
          let N := max u1.bound u2.bound
          have hL := f_symSum_ext F (max (u1.bound + 1) u2.bound) (N + 1)
            (fun k => F.mul (compWeight F s k.natAbs) (F.mul (F.mul (F.add s (ofInt F (k - 1))) (u1.fn (k - 1))) (u2.fn k)))
            (fun k hk => by rw [u2.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk), f_mul_zero, f_mul_zero])
            (fun k hk => by rw [u2.zero_outside k (by omega), f_mul_zero, f_mul_zero])
          have hR := f_symSum_ext F (max u1.bound (u2.bound + 1)) N
            (fun k => F.mul (compWeight F s k.natAbs) (F.mul (u1.fn k) (F.mul (F.add s (F.neg (ofInt F (k + 1)))) (u2.fn (k + 1)))))
            (fun k hk => by rw [u1.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hk), f_zero_mul, f_mul_zero])
            (fun k hk => by rw [u1.zero_outside k (by omega), f_zero_mul, f_mul_zero])
          rw [hL, hR, ← f_symSum_neg]
          have harg : (fun k => F.mul (compWeight F s k.natAbs)
                (F.mul (F.mul (F.add s (ofInt F (k - 1))) (u1.fn (k - 1))) (u2.fn k))) =
              (fun k => (fun j => F.mul (compWeight F s (j + 1).natAbs)
                (F.mul (F.mul (F.add s (ofInt F j)) (u1.fn j)) (u2.fn (j + 1)))) (k - 1)) :=
            funext fun k => by
              have hk : k - 1 + 1 = k := by omega
              dsimp only
              rw [hk]
          rw [harg]
          rw [symSum_shift_sub1 F.zero F.add F.add_assoc F.add_comm F.zero_add (f_add_zero F) N
            (fun j => F.mul (compWeight F s (j + 1).natAbs)
              (F.mul (F.mul (F.add s (ofInt F j)) (u1.fn j)) (u2.fn (j + 1))))
            (fun j hj => by rw [u1.zero_outside j (by omega), f_mul_zero, f_zero_mul, f_mul_zero])]
          have hpt : (fun j => F.mul (compWeight F s (j + 1).natAbs)
                (F.mul (F.mul (F.add s (ofInt F j)) (u1.fn j)) (u2.fn (j + 1)))) =
              (fun j => F.neg (F.mul (compWeight F s j.natAbs)
                (F.mul (u1.fn j) (F.mul (F.add s (F.neg (ofInt F (j + 1)))) (u2.fn (j + 1)))))) := by
            funext j
            have hrel := compWeight_rel F hs0 j
            have hneg : F.neg (F.add s (F.neg (ofInt F (j + 1)))) = F.add (ofInt F (j + 1)) (F.neg s) := by
              rw [f_neg_add, f_neg_neg, F.add_comm]
            calc F.mul (compWeight F s (j + 1).natAbs) (F.mul (F.mul (F.add s (ofInt F j)) (u1.fn j)) (u2.fn (j + 1)))
                = F.mul (F.mul (compWeight F s (j + 1).natAbs) (F.add s (ofInt F j)))
                    (F.mul (u1.fn j) (u2.fn (j + 1))) := by
                  rw [F.mul_assoc (F.add s (ofInt F j)), ← F.mul_assoc (compWeight F s (j + 1).natAbs)]
              _ = F.mul (F.mul (compWeight F s j.natAbs) (F.add (ofInt F (j + 1)) (F.neg s)))
                    (F.mul (u1.fn j) (u2.fn (j + 1))) := by rw [hrel]
              _ = F.mul (F.mul (compWeight F s j.natAbs) (F.neg (F.add s (F.neg (ofInt F (j + 1))))))
                    (F.mul (u1.fn j) (u2.fn (j + 1))) := by rw [hneg]
              _ = F.neg (F.mul (compWeight F s j.natAbs)
                    (F.mul (u1.fn j) (F.mul (F.add s (F.neg (ofInt F (j + 1)))) (u2.fn (j + 1))))) := by
                  rw [f_mul_neg, f_neg_mul]
                  congr 1
                  rw [F.mul_assoc (compWeight F s j.natAbs), ← F.mul_assoc (F.add s (F.neg (ofInt F (j + 1)))),
                      F.mul_comm (F.add s (F.neg (ofInt F (j + 1)))) (u1.fn j), F.mul_assoc (u1.fn j)]
          rw [hpt]
    v0 := v0
    v0_ne_zero := fun h => by
      have h0 := congrArg (evalAt 0) h
      dsimp only [evalAt, v0, IPS, InducedPS] at h0
      exact F.one_ne_zero h0
    H_v0 := by
      apply Quot.sound
      funext k
      dsimp only [IPS, InducedPS, v0]
      by_cases hk : k = 0
      · subst hk; simp [ofInt, ofNat, f_mul_zero, f_zero_mul]
      · simp [hk, f_mul_zero]
    lam := F.mul s (F.add s (F.neg F.one))
    casimir := fun q => by
      induction q using Quot.ind with
      | _ u =>
        apply Quot.sound
        funext k
        dsimp only [IPS, InducedPS]
        have hk1 : k + 1 - 1 = k := by omega
        rw [hk1]
        have hstep1 : F.mul (F.mul (ofNat F 2) (ofInt F k)) (F.mul (F.mul (ofNat F 2) (ofInt F k)) (u.fn k)) =
            F.mul (F.mul (F.mul (ofNat F 2) (ofInt F k)) (F.mul (ofNat F 2) (ofInt F k))) (u.fn k) :=
          (F.mul_assoc _ _ _).symm
        have hstep2 : F.mul (ofNat F 2) (F.mul (F.mul (ofNat F 2) (ofInt F k)) (u.fn k)) =
            F.mul (F.mul (ofNat F 2) (F.mul (ofNat F 2) (ofInt F k))) (u.fn k) :=
          (F.mul_assoc _ _ _).symm
        have hstep3 : F.mul (ofNat F 4) (F.mul (F.add s (F.neg (ofInt F (k + 1)))) (F.mul (F.add s (ofInt F k)) (u.fn k))) =
            F.mul (F.mul (ofNat F 4) (F.mul (F.add s (F.neg (ofInt F (k + 1)))) (F.add s (ofInt F k)))) (u.fn k) := by
          rw [← F.mul_assoc (F.add s (F.neg (ofInt F (k + 1)))), ← F.mul_assoc (ofNat F 4)]
        rw [hstep1, hstep2, hstep3, ← f_right_distrib, ← f_right_distrib]
        congr 1
        have h22 : F.mul (ofNat F 2) (ofNat F 2) = ofNat F 4 := (f_ofNat_mul F 2 2).symm
        have hkp1 : ofInt F (k + 1) = F.add (ofInt F k) F.one := by rw [f_ofInt_add, f_ofInt_one]
        have h4 : F.add (F.mul (F.mul (ofNat F 2) (ofInt F k)) (F.mul (ofNat F 2) (ofInt F k)))
              (F.mul (ofNat F 2) (F.mul (ofNat F 2) (ofInt F k))) =
            F.mul (ofNat F 4) (F.add (F.mul (ofInt F k) (ofInt F k)) (ofInt F k)) := by
          rw [F.left_distrib, ← h22]
          congr 1
          · calc F.mul (F.mul (ofNat F 2) (ofInt F k)) (F.mul (ofNat F 2) (ofInt F k))
                = F.mul (ofNat F 2) (F.mul (F.mul (ofInt F k) (ofNat F 2)) (ofInt F k)) := by
                  rw [F.mul_assoc, ← F.mul_assoc (ofInt F k)]
              _ = F.mul (ofNat F 2) (F.mul (F.mul (ofNat F 2) (ofInt F k)) (ofInt F k)) := by
                  rw [F.mul_comm (ofInt F k) (ofNat F 2)]
              _ = F.mul (F.mul (ofNat F 2) (ofNat F 2)) (F.mul (ofInt F k) (ofInt F k)) := by
                  rw [← F.mul_assoc (ofNat F 2) (F.mul (ofNat F 2) (ofInt F k)),
                      ← F.mul_assoc (ofNat F 2) (ofNat F 2),
                      F.mul_assoc (F.mul (ofNat F 2) (ofNat F 2))]
          · rw [F.mul_assoc]
        change F.add (F.add (F.mul (F.mul (ofNat F 2) (ofInt F k)) (F.mul (ofNat F 2) (ofInt F k)))
                            (F.mul (ofNat F 2) (F.mul (ofNat F 2) (ofInt F k))))
                     (F.mul (ofNat F 4) (F.mul (F.add s (F.neg (ofInt F (k + 1)))) (F.add s (ofInt F k)))) = _
        rw [h4, ← F.left_distrib (ofNat F 4)]
        congr 1
        rw [hkp1, F.mul_comm (F.add s (F.neg (F.add (ofInt F k) F.one))), ← f_casimir_fac F s (ofInt F k),
            F.add_comm (F.add (F.mul (ofInt F k) (ofInt F k)) (ofInt F k)),
            F.add_assoc, F.neg_add_cancel, f_add_zero]
    hc_span := fun q => by
      induction q using Quot.ind with
      | _ u =>
        have hEn : ∀ n : Nat, ∀ j : Int,
            evalAt j (iterOp IPS.E n v0) = if j = Int.ofNat n then poch F s n else F.zero := by
          intro n
          induction n with
          | zero => intro j; rfl
          | succ n ih =>
            intro j
            dsimp only [iterOp]
            have hstep : ∀ r : IntFinSupp F, evalAt j (IPS.E r) =
                F.mul (F.add s (ofInt F (j - 1))) (evalAt (j - 1) r) := fun r => by
              induction r using Quot.ind with | _ w => rfl
            rw [hstep (iterOp IPS.E n v0), ih (j - 1)]
            by_cases hj : j = Int.ofNat (n + 1)
            · have hjm : j - 1 = Int.ofNat n := by
                rw [hj]; change ((n + 1 : Nat) : Int) - 1 = (n : Int); omega
              rw [if_pos hjm, if_pos hj, hjm]
              dsimp only [poch, ofInt]
              rw [F.mul_comm]
            · have hjm : j - 1 ≠ Int.ofNat n := by
                intro h; apply hj; change j = ((n + 1 : Nat) : Int)
                have : j - 1 = (n : Int) := h; omega
              rw [if_neg hjm, if_neg hj, f_mul_zero]
        have hFn : ∀ n : Nat, ∀ j : Int,
            evalAt j (iterOp IPS.Fop n v0) = if j = -Int.ofNat n then poch F s n else F.zero := by
          intro n
          induction n with
          | zero => intro j; rfl
          | succ n ih =>
            intro j
            dsimp only [iterOp]
            have hstep : ∀ r : IntFinSupp F, evalAt j (IPS.Fop r) =
                F.mul (F.add s (F.neg (ofInt F (j + 1)))) (evalAt (j + 1) r) := fun r => by
              induction r using Quot.ind with | _ w => rfl
            rw [hstep (iterOp IPS.Fop n v0), ih (j + 1)]
            by_cases hj : j = -Int.ofNat (n + 1)
            · have hjp : j + 1 = -Int.ofNat n := by
                rw [hj]; change -((n + 1 : Nat) : Int) + 1 = -(n : Int); omega
              rw [if_pos hjp, if_pos hj, hjp, f_ofInt_neg, f_neg_neg]
              dsimp only [poch, ofInt]
              rw [F.mul_comm]
            · have hjp : j + 1 ≠ -Int.ofNat n := by
                intro h; apply hj; change j = -((n + 1 : Nat) : Int)
                have : j + 1 = -(n : Int) := h; omega
              rw [if_neg hjp, if_neg hj, f_mul_zero]
        have hpoch_ne : ∀ n : Nat, poch F s n ≠ F.zero := by
          intro n
          induction n with
          | zero => exact F.one_ne_zero
          | succ n ih =>
            dsimp only [poch]
            apply f_mul_ne_zero F ih
            rw [F.add_comm]
            exact f_ne_zero_of_zero_lt F (f_add_nonneg_pos F (f_ofNat_nonneg F n) hs0)
        refine ⟨u.bound, fun k => F.mul (u.fn k) (F.inv (poch F s k.natAbs)), ?_⟩
        have heval_add : ∀ (a b : IntFinSupp F) (j : Int),
            evalAt j (IPS.vadd a b) = F.add (evalAt j a) (evalAt j b) := by
          intro a b j
          induction a using Quot.ind with
          | _ wa => induction b using Quot.ind with | _ wb => rfl
        have heval_smul : ∀ (c : F.Carrier) (a : IntFinSupp F) (j : Int),
            evalAt j (IPS.smul c a) = F.mul c (evalAt j a) := by
          intro c a j
          induction a using Quot.ind with | _ wa => rfl
        have heval_sym : ∀ (N : Nat) (g : Int → IntFinSupp F) (j : Int),
            evalAt j (@symSum (IntFinSupp F) IPS.vzero IPS.vadd N g) = symSum F.zero F.add N (fun k => evalAt j (g k)) := by
          intro N g j
          induction N with
          | zero => rfl
          | succ n ih =>
            dsimp only [symSum]
            calc evalAt j (IPS.vadd (@symSum (IntFinSupp F) IPS.vzero IPS.vadd n g)
                                    (IPS.vadd (g (Int.ofNat (n + 1))) (g (Int.negSucc n))))
                = F.add (evalAt j (@symSum (IntFinSupp F) IPS.vzero IPS.vadd n g))
                        (evalAt j (IPS.vadd (g (Int.ofNat (n + 1))) (g (Int.negSucc n)))) := heval_add _ _ j
              _ = F.add (symSum F.zero F.add n (fun k => evalAt j (g k)))
                        (F.add (evalAt j (g (Int.ofNat (n + 1)))) (evalAt j (g (Int.negSucc n)))) := by
                  rw [ih, heval_add _ _ j]
        have heq_fn : ∀ (a b : IntFinSupp F), (∀ j, evalAt j a = evalAt j b) → a = b := by
          intro a b h
          induction a using Quot.ind with
          | _ wa =>
            induction b using Quot.ind with
            | _ wb => exact Quot.sound (funext h)
        apply heq_fn
        intro j
        refine Eq.trans ?_ (heval_sym u.bound _ j).symm
        by_cases hj : j.natAbs ≤ u.bound
        · rw [symSum_single F.zero F.add F.zero_add (f_add_zero F) u.bound j hj _
            (fun k hk => by
              cases k with
              | ofNat n =>
                dsimp only; rw [heval_smul, hEn n j, if_neg (fun h => hk h.symm), f_mul_zero]
              | negSucc n =>
                dsimp only; rw [heval_smul, hFn (n + 1) j]
                have hne : j ≠ -Int.ofNat (n + 1) := by
                  intro h; exact hk (h.symm)
                rw [if_neg hne, f_mul_zero])]
          cases j with
          | ofNat n =>
            dsimp only; rw [heval_smul, hEn n (Int.ofNat n), if_pos rfl, F.mul_assoc]
            have habs : (Int.ofNat n).natAbs = n := rfl
            rw [habs, f_inv_mul_cancel F (hpoch_ne n), f_mul_one]; rfl
          | negSucc n =>
            dsimp only; rw [heval_smul, hFn (n + 1) (Int.negSucc n)]
            have heq : Int.negSucc n = -Int.ofNat (n + 1) := rfl
            rw [if_pos heq, F.mul_assoc]
            have habs : (Int.negSucc n).natAbs = n + 1 := rfl
            rw [habs, f_inv_mul_cancel F (hpoch_ne (n + 1)), f_mul_one]; rfl
        · rw [symSum_zero F.zero F.add F.zero_add u.bound _
            (fun k hk => by
              have hne : k ≠ j := by omega
              cases k with
              | ofNat n =>
                dsimp only; rw [heval_smul, hEn n j, if_neg (fun h => hne h.symm), f_mul_zero]
              | negSucc n =>
                dsimp only; rw [heval_smul, hFn (n + 1) j]
                have hne2 : j ≠ -Int.ofNat (n + 1) := by intro h; exact hne h.symm
                rw [if_neg hne2, f_mul_zero])]
          exact u.zero_outside j (Nat.lt_of_not_le hj) }

private theorem part1_converse (F : OrdField) (s : F.Carrier)
    (hs0 : F.lt F.zero s) (hs1 : F.lt s F.one) :
    ∃ M : Sl2SphericalUnitaryMod F,
      M.lam = F.mul s (F.add s (F.neg F.one)) ∧
      Nonempty (Sl2ModIso (InducedPS F s) M.toSl2Mod) := by
  refine ⟨compSeriesMod F s hs0 hs1, rfl, ⟨⟨id, id, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-! ### 4. Part 2: Higher-Rank `K`-type Multiplicity Obstruction (`SL₃(ℝ)`, `K = O(3)`) -/

private theorem f_sum33 (F : OrdField) (a00 a01 a02 a10 a11 a12 a20 a21 a22 : F.Carrier) :
    F.add (F.add (F.add (F.add a00 a01) a02) (F.add (F.add a10 a11) a12)) (F.add (F.add a20 a21) a22) =
    F.add (F.add (F.add (F.add a00 a10) a20) (F.add (F.add a01 a11) a21)) (F.add (F.add a02 a12) a22) := by
  have h4 : ∀ p q r t : F.Carrier,
      F.add (F.add p q) (F.add r t) = F.add (F.add p r) (F.add q t) := fun p q r t => by
    rw [F.add_assoc p q, ← F.add_assoc q r t, F.add_comm q r, F.add_assoc r q t, ← F.add_assoc]
  have h6 : ∀ x0 x1 x2 y0 y1 y2 : F.Carrier,
      F.add (F.add (F.add x0 x1) x2) (F.add (F.add y0 y1) y2) =
      F.add (F.add (F.add x0 y0) (F.add x1 y1)) (F.add x2 y2) := fun x0 x1 x2 y0 y1 y2 => by
    rw [h4 (F.add x0 x1) x2 (F.add y0 y1) y2, h4 x0 x1 y0 y1]
  rw [h6 a00 a01 a02 a10 a11 a12, h6 (F.add a00 a10) (F.add a01 a11) (F.add a02 a12) a20 a21 a22]

private theorem matMul_assoc {F : OrdField} (A B C : Mat3 F) :
    matMul A (matMul B C) = matMul (matMul A B) C := by
  funext i j; dsimp only [matMul]
  simp only [F.left_distrib, f_right_distrib, F.mul_assoc]
  exact f_sum33 F _ _ _ _ _ _ _ _ _

private theorem matTrans_mul {F : OrdField} (A B : Mat3 F) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j; dsimp only [matTrans, matMul]
  rw [F.mul_comm (A j 0), F.mul_comm (A j 1), F.mul_comm (A j 2)]

private theorem matTrans_trans {F : OrdField} (A : Mat3 F) :
    matTrans (matTrans A) = A := rfl

private theorem matMul_id_left {F : OrdField} (A : Mat3 F) :
    matMul (matId F) A = A := by
  funext i j; dsimp only [matMul, matId]
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp [F.one_mul, f_zero_mul, f_add_zero]
  | 1, _ => simp [F.one_mul, f_zero_mul, F.zero_add, f_add_zero]
  | 2, _ => simp [F.one_mul, f_zero_mul, F.zero_add]

private theorem matMul_id_right {F : OrdField} (A : Mat3 F) :
    matMul A (matId F) = A := by
  funext i j; dsimp only [matMul, matId]
  rcases j with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp [f_mul_one, f_mul_zero, f_add_zero]
  | 1, _ => simp [f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
  | 2, _ => simp [f_mul_one, f_mul_zero, F.zero_add]

private theorem matTrace_comm {F : OrdField} (A B : Mat3 F) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  dsimp only [matTrace, matMul]
  rw [f_sum33 F]
  simp only [F.mul_comm (A _ _) (B _ _)]

private def o3Id (F : OrdField) : O3 F where
  mat := matId F
  orth_left := by
    have htr : matTrans (matId F) = matId F := by
      funext i j; dsimp only [matTrans, matId]
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun heq => h heq.symm
        simp [h, h']
    rw [htr, matMul_id_left]
  orth_right := by
    have htr : matTrans (matId F) = matId F := by
      funext i j; dsimp only [matTrans, matId]
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun heq => h heq.symm
        simp [h, h']
    rw [htr, matMul_id_left]

private theorem o3Ext {F : OrdField} {g h : O3 F} (heq : g.mat = h.mat) : g = h := by
  cases g; cases h; cases heq; rfl

private theorem o3Inv_inv {F : OrdField} (g : O3 F) : o3Inv (o3Inv g) = g :=
  o3Ext rfl

private theorem o3Inv_mul {F : OrdField} (g h : O3 F) :
    o3Inv (o3Mul g h) = o3Mul (o3Inv h) (o3Inv g) :=
  o3Ext (matTrans_mul g.mat h.mat)

private theorem o3Mul_id_left {F : OrdField} (g : O3 F) : o3Mul (o3Id F) g = g :=
  o3Ext (matMul_id_left g.mat)

private theorem o3Mul_id_right {F : OrdField} (g : O3 F) : o3Mul g (o3Id F) = g :=
  o3Ext (matMul_id_right g.mat)

private theorem o3Conj_id {F : OrdField} (A : Mat3 F) : o3Conj (o3Id F) A = A := by
  dsimp only [o3Conj, o3Id]
  have htr : matTrans (matId F) = matId F := by
    funext i j; dsimp only [matTrans, matId]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun heq => h heq.symm
      simp [h, h']
  rw [htr, matMul_id_left, matMul_id_right]

private theorem o3Conj_mul {F : OrdField} (g h : O3 F) (A : Mat3 F) :
    o3Conj g (o3Conj h A) = o3Conj (o3Mul g h) A := by
  dsimp only [o3Conj, o3Mul]
  rw [matTrans_mul, matMul_assoc g.mat (matMul h.mat A) (matTrans h.mat),
      matMul_assoc g.mat h.mat A, matMul_assoc (matMul (matMul g.mat h.mat) A)]

private def o3ConjV2 {F : OrdField} (g : O3 F) (A : TracelessSym3 F) : TracelessSym3 F where
  mat := o3Conj g A.mat
  symm := fun i j => by
    have htr : matTrans (o3Conj g A.mat) = o3Conj g A.mat := by
      dsimp only [o3Conj]
      rw [matTrans_mul, matTrans_trans, matTrans_mul]
      have hA : matTrans A.mat = A.mat := funext fun r => funext fun c => A.symm c r
      rw [hA, matMul_assoc]
    exact (congrFun (congrFun htr i) j).symm
  trace_zero := by
    dsimp only [o3Conj]
    rw [matTrace_comm, matMul_assoc, g.orth_left, matMul_id_left, A.trace_zero]

private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private theorem fin3_forall2 {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) : ∀ i j : Fin 3, P i j :=
  fin3_forall (fin3_forall h00 h01 h02) (fin3_forall h10 h11 h12) (fin3_forall h20 h21 h22)

private theorem diag_sq_eq_one {F : OrdField} (h : O3 F) (hm : IsMinParabolicM h) (i : Fin 3) :
    F.mul (h.mat i i) (h.mat i i) = F.one := by
  revert i; refine fin3_forall ?_ ?_ ?_
  · have horth := congrFun (congrFun h.orth_left 0) 0
    dsimp only [matMul, matTrans, matId] at horth
    rw [if_pos rfl, hm 1 0 (by decide), hm 2 0 (by decide), f_mul_zero, f_add_zero, f_add_zero] at horth
    exact horth
  · have horth := congrFun (congrFun h.orth_left 1) 1
    dsimp only [matMul, matTrans, matId] at horth
    rw [if_pos rfl, hm 0 1 (by decide), hm 2 1 (by decide), f_mul_zero, F.zero_add, f_add_zero] at horth
    exact horth
  · have horth := congrFun (congrFun h.orth_left 2) 2
    dsimp only [matMul, matTrans, matId] at horth
    rw [if_pos rfl, hm 0 2 (by decide), hm 1 2 (by decide), f_mul_zero, F.zero_add, F.zero_add] at horth
    exact horth

private theorem o3Conj_inv_M_diag {F : OrdField} (h : O3 F) (hm : IsMinParabolicM h)
    (B : Mat3 F) (i : Fin 3) :
    o3Conj (o3Inv h) B i i = B i i := by
  revert i; refine fin3_forall ?_ ?_ ?_
  · have hsq := diag_sq_eq_one h hm 0
    dsimp only [o3Conj, o3Inv, matMul, matTrans]
    simp only [hm 1 0 (by decide), hm 2 0 (by decide), f_zero_mul, f_mul_zero, f_add_zero]
    rw [F.mul_comm (h.mat 0 0) (B 0 0), F.mul_assoc, hsq, f_mul_one]
  · have hsq := diag_sq_eq_one h hm 1
    dsimp only [o3Conj, o3Inv, matMul, matTrans]
    simp only [hm 0 1 (by decide), hm 2 1 (by decide), f_zero_mul, f_mul_zero, F.zero_add, f_add_zero]
    rw [F.mul_comm (h.mat 1 1) (B 1 1), F.mul_assoc, hsq, f_mul_one]
  · have hsq := diag_sq_eq_one h hm 2
    dsimp only [o3Conj, o3Inv, matMul, matTrans]
    simp only [hm 0 2 (by decide), hm 1 2 (by decide), f_zero_mul, f_mul_zero, F.zero_add]
    rw [F.mul_comm (h.mat 2 2) (B 2 2), F.mul_assoc, hsq, f_mul_one]

private theorem o3Conj_inv_L_22 {F : OrdField} (h : O3 F) (hl : IsMaxParabolicL h) (B : Mat3 F) :
    o3Conj (o3Inv h) B 2 2 = B 2 2 := by
  rcases hl with ⟨h02, h12, h20, h21⟩
  have hsq : F.mul (h.mat 2 2) (h.mat 2 2) = F.one := by
    have horth := congrFun (congrFun h.orth_left 2) 2
    dsimp only [matMul, matTrans, matId] at horth
    rw [if_pos rfl, h02, h12, f_mul_zero, F.zero_add, F.zero_add] at horth
    exact horth
  dsimp only [o3Conj, o3Inv, matMul, matTrans]
  simp only [h02, h12, f_zero_mul, f_mul_zero, F.zero_add]
  rw [F.mul_comm (h.mat 2 2) (B 2 2), F.mul_assoc, hsq, f_mul_one]

private theorem o3Conj_add {F : OrdField} (g : O3 F) (A B C : Mat3 F)
    (hC : ∀ i j, C i j = F.add (A i j) (B i j)) (i j : Fin 3) :
    o3Conj g C i j = F.add (o3Conj g A i j) (o3Conj g B i j) := by
  have hmul_add_r : ∀ X Y Z W : Mat3 F, (∀ r c, W r c = F.add (Y r c) (Z r c)) →
      ∀ r c, matMul X W r c = F.add (matMul X Y r c) (matMul X Z r c) := by
    intro X Y Z W hW r c; dsimp only [matMul]
    have h4 : ∀ p q u v : F.Carrier,
        F.add (F.add p q) (F.add u v) = F.add (F.add p u) (F.add q v) := fun p q u v => by
      rw [F.add_assoc p q, ← F.add_assoc q u v, F.add_comm q u, F.add_assoc u q v, ← F.add_assoc]
    simp only [hW, F.left_distrib]
    rw [h4 (F.mul (X r 0) (Y 0 c)) (F.mul (X r 0) (Z 0 c)),
        h4 (F.add (F.mul (X r 0) (Y 0 c)) (F.mul (X r 1) (Y 1 c)))]
  have hmul_add_l : ∀ X Y Z W : Mat3 F, (∀ r c, W r c = F.add (X r c) (Y r c)) →
      ∀ r c, matMul W Z r c = F.add (matMul X Z r c) (matMul Y Z r c) := by
    intro X Y Z W hW r c; dsimp only [matMul]
    have h4 : ∀ p q u v : F.Carrier,
        F.add (F.add p q) (F.add u v) = F.add (F.add p u) (F.add q v) := fun p q u v => by
      rw [F.add_assoc p q, ← F.add_assoc q u v, F.add_comm q u, F.add_assoc u q v, ← F.add_assoc]
    simp only [hW, f_right_distrib]
    rw [h4 (F.mul (X r 0) (Z 0 c)) (F.mul (Y r 0) (Z 0 c)),
        h4 (F.add (F.mul (X r 0) (Z 0 c)) (F.mul (X r 1) (Z 1 c)))]
  dsimp only [o3Conj]
  exact hmul_add_l (matMul g.mat A) (matMul g.mat B) (matTrans g.mat) (matMul g.mat C)
    (hmul_add_r g.mat A B C hC) i j

private theorem o3Conj_smul {F : OrdField} (g : O3 F) (a : F.Carrier) (A B : Mat3 F)
    (hB : ∀ i j, B i j = F.mul a (A i j)) (i j : Fin 3) :
    o3Conj g B i j = F.mul a (o3Conj g A i j) := by
  dsimp only [o3Conj, matMul, matTrans]
  have pull : ∀ x y z : F.Carrier, F.mul (F.mul x (F.mul a y)) z = F.mul a (F.mul (F.mul x y) z) := by
    intro x y z
    rw [← F.mul_assoc x a y, F.mul_comm x a, F.mul_assoc a x y, F.mul_assoc a]
  simp only [hB, f_right_distrib, F.left_distrib, pull]

private def phiDiag (F : OrdField) (idx : Fin 3) :
    KHomV2 F (InducedKFun F IsMinParabolicM) where
  toFun A := ⟨fun g => o3Conj (o3Inv g) A.mat idx idx, fun g h hm => by
    dsimp only
    rw [o3Inv_mul, ← o3Conj_mul, o3Conj_inv_M_diag h hm]⟩
  map_add A B C hC := Subtype.ext (funext fun g => o3Conj_add (o3Inv g) A.mat B.mat C.mat hC idx idx)
  map_smul a A B hB := Subtype.ext (funext fun g => o3Conj_smul (o3Inv g) a A.mat B.mat hB idx idx)
  map_act g A B hB := Subtype.ext (funext fun k => by
    dsimp only [InducedKFun]
    have hinv : o3Mul (o3Inv k) g = o3Inv (o3Mul (o3Inv g) k) := by
      rw [o3Inv_mul, o3Inv_inv]
    rw [hB, o3Conj_mul, hinv])

private def psiMax (F : OrdField) : KHomV2 F (InducedKFun F IsMaxParabolicL) where
  toFun A := ⟨fun g => o3Conj (o3Inv g) A.mat 2 2, fun g h hl => by
    dsimp only
    rw [o3Inv_mul, ← o3Conj_mul, o3Conj_inv_L_22 h hl]⟩
  map_add A B C hC := Subtype.ext (funext fun g => o3Conj_add (o3Inv g) A.mat B.mat C.mat hC 2 2)
  map_smul a A B hB := Subtype.ext (funext fun g => o3Conj_smul (o3Inv g) a A.mat B.mat hB 2 2)
  map_act g A B hB := Subtype.ext (funext fun k => by
    dsimp only [InducedKFun]
    have hinv : o3Mul (o3Inv k) g = o3Inv (o3Mul (o3Inv g) k) := by
      rw [o3Inv_mul, o3Inv_inv]
    rw [hB, o3Conj_mul, hinv])

/-- Standard 5 basis vectors of `V₂ = TracelessSym3 F`. -/
private def v2B1 (F : OrdField) : TracelessSym3 F where
  mat := fun i j =>
    if i = 0 ∧ j = 0 then F.one
    else if i = 2 ∧ j = 2 then F.neg F.one
    else F.zero
  symm := fun i j => by revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  trace_zero := by dsimp only [matTrace]; simp [f_add_zero, f_add_neg_cancel]

private def v2B2 (F : OrdField) : TracelessSym3 F where
  mat := fun i j =>
    if i = 1 ∧ j = 1 then F.one
    else if i = 2 ∧ j = 2 then F.neg F.one
    else F.zero
  symm := fun i j => by revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  trace_zero := by dsimp only [matTrace]; simp [F.zero_add, f_add_neg_cancel]

private def v2B3 (F : OrdField) : TracelessSym3 F where
  mat := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then F.one else F.zero
  symm := fun i j => by revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  trace_zero := by dsimp only [matTrace]; simp [F.zero_add]

private def v2B4 (F : OrdField) : TracelessSym3 F where
  mat := fun i j => if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then F.one else F.zero
  symm := fun i j => by revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  trace_zero := by dsimp only [matTrace]; simp [F.zero_add]

private def v2B5 (F : OrdField) : TracelessSym3 F where
  mat := fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then F.one else F.zero
  symm := fun i j => by revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  trace_zero := by dsimp only [matTrace]; simp [F.zero_add]

private def v2Add {F : OrdField} (A B : TracelessSym3 F) : TracelessSym3 F where
  mat := fun i j => F.add (A.mat i j) (B.mat i j)
  symm := fun i j => by rw [A.symm i j, B.symm i j]
  trace_zero := by
    dsimp only [matTrace]
    have h4 : ∀ p q r t : F.Carrier,
        F.add (F.add p q) (F.add r t) = F.add (F.add p r) (F.add q t) := fun p q r t => by
      rw [F.add_assoc p q, ← F.add_assoc q r t, F.add_comm q r, F.add_assoc r q t, ← F.add_assoc]
    rw [h4 (A.mat 0 0) (B.mat 0 0) (A.mat 1 1) (B.mat 1 1), h4 (F.add (A.mat 0 0) (A.mat 1 1)) (F.add (B.mat 0 0) (B.mat 1 1))]
    change F.add (matTrace A.mat) (matTrace B.mat) = F.zero
    rw [A.trace_zero, B.trace_zero, F.zero_add]

private def v2Smul {F : OrdField} (a : F.Carrier) (A : TracelessSym3 F) : TracelessSym3 F where
  mat := fun i j => F.mul a (A.mat i j)
  symm := fun i j => by rw [A.symm i j]
  trace_zero := by
    dsimp only [matTrace]
    rw [← F.left_distrib, ← F.left_distrib]; exact (congrArg (F.mul a) A.trace_zero).trans (f_mul_zero F a)

private def o3DiagSign (F : OrdField) (s0 s1 s2 : Bool) : O3 F where
  mat := fun i j =>
    if i = j then
      match i with
      | ⟨0, _⟩ => if s0 then F.one else F.neg F.one
      | ⟨1, _⟩ => if s1 then F.one else F.neg F.one
      | ⟨2, _⟩ => if s2 then F.one else F.neg F.one
    else F.zero
  orth_left := by
    have hsq : ∀ b : Bool, F.mul (if b then F.one else F.neg F.one) (if b then F.one else F.neg F.one) = F.one := by
      intro b; cases b <;> simp [F.one_mul, f_neg_mul, f_mul_neg, f_neg_neg]
    funext i j; dsimp only [matMul, matTrans, matId]
    revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [f_mul_zero, f_zero_mul, F.zero_add, f_add_zero, hsq]
  orth_right := by
    have hsq : ∀ b : Bool, F.mul (if b then F.one else F.neg F.one) (if b then F.one else F.neg F.one) = F.one := by
      intro b; cases b <;> simp [F.one_mul, f_neg_mul, f_mul_neg, f_neg_neg]
    funext i j; dsimp only [matMul, matTrans, matId]
    revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [f_mul_zero, f_zero_mul, F.zero_add, f_add_zero, hsq]

private def o3Swap02 (F : OrdField) : O3 F where
  mat := fun i j =>
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then F.one else F.zero
  orth_left := by
    funext i j; dsimp only [matMul, matTrans, matId]
    revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [F.one_mul, f_mul_zero, f_zero_mul, F.zero_add, f_add_zero]
  orth_right := by
    funext i j; dsimp only [matMul, matTrans, matId]
    revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [F.one_mul, f_mul_zero, f_zero_mul, F.zero_add, f_add_zero]

private def o3Rot90 (F : OrdField) : O3 F where
  mat := fun i j =>
    if i = 0 ∧ j = 1 then F.neg F.one
    else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then F.one
    else F.zero
  orth_left := by
    funext i j; dsimp only [matMul, matTrans, matId]
    revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [F.one_mul, f_mul_zero, f_zero_mul, F.zero_add, f_add_zero, f_neg_mul, f_mul_neg, f_neg_neg, f_neg_zero]
  orth_right := by
    funext i j; dsimp only [matMul, matTrans, matId]
    revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [F.one_mul, f_mul_zero, f_zero_mul, F.zero_add, f_add_zero, f_neg_mul, f_mul_neg, f_neg_neg, f_neg_zero]

private theorem v2_eval_decomp {F : OrdField} {H : O3 F → Prop}
    (hM : ∀ g : O3 F, IsMinParabolicM g → H g)
    (Φ : KHomV2 F (InducedKFun F H)) (A : TracelessSym3 F) :
    (Φ.toFun A).1 (o3Id F) =
      F.add (F.mul (A.mat 0 0) ((Φ.toFun (v2B1 F)).1 (o3Id F)))
            (F.mul (A.mat 1 1) ((Φ.toFun (v2B2 F)).1 (o3Id F))) := by
  let ell : TracelessSym3 F → F.Carrier := fun X => (Φ.toFun X).1 (o3Id F)
  have hell_add : ∀ X Y : TracelessSym3 F, ell (v2Add X Y) = F.add (ell X) (ell Y) := by
    intro X Y; dsimp only [ell]
    rw [Φ.map_add X Y (v2Add X Y) (fun _ _ => rfl)]; rfl
  have hell_smul : ∀ (c : F.Carrier) (X : TracelessSym3 F), ell (v2Smul c X) = F.mul c (ell X) := by
    intro c X; dsimp only [ell]
    rw [Φ.map_smul c X (v2Smul c X) (fun _ _ => rfl)]; rfl
  have hell_inv : ∀ (h : O3 F), H (o3Inv h) → ∀ X : TracelessSym3 F, ell (o3ConjV2 h X) = ell X := by
    intro h hh X; dsimp only [ell]
    rw [Φ.map_act h X (o3ConjV2 h X) rfl]
    dsimp only [InducedKFun]
    rw [o3Mul_id_right, ← o3Mul_id_left (o3Inv h), (Φ.toFun X).2 (o3Id F) (o3Inv h) hh]
  have hkill : ∀ (X : TracelessSym3 F), ell (v2Smul (F.neg F.one) X) = ell X → ell X = F.zero := by
    intro X hneg
    rw [hell_smul, f_neg_mul, F.one_mul] at hneg
    have h2 : F.mul (ofNat F 2) (ell X) = F.zero := by
      change F.mul (F.add (F.add F.zero F.one) F.one) (ell X) = F.zero
      rw [F.zero_add, f_right_distrib, F.one_mul]
      calc F.add (ell X) (ell X) = F.add (F.neg (ell X)) (ell X) := congrArg (fun z => F.add z (ell X)) hneg.symm
           _ = F.zero := F.neg_add_cancel (ell X)
    have hfin := congrArg (F.mul (F.inv (ofNat F 2))) h2
    rw [← F.mul_assoc, f_inv_mul_cancel F (f_two_ne_zero F), F.one_mul, f_mul_zero] at hfin
    exact hfin
  have hD1_M : IsMinParabolicM (o3Inv (o3DiagSign F true false false)) := by
    intro i j hij; dsimp only [o3Inv, matTrans, o3DiagSign]; simp [hij.symm]
  have hD2_M : IsMinParabolicM (o3Inv (o3DiagSign F false true false)) := by
    intro i j hij; dsimp only [o3Inv, matTrans, o3DiagSign]; simp [hij.symm]
  have hB3 : ell (v2B3 F) = F.zero := by
    apply hkill
    have h1 := hell_inv (o3DiagSign F true false false) (hM _ hD1_M) (v2B3 F)
    have hmat : o3ConjV2 (o3DiagSign F true false false) (v2B3 F) = v2Smul (F.neg F.one) (v2B3 F) := by
      cases h : o3ConjV2 (o3DiagSign F true false false) (v2B3 F) with
      | mk m s t =>
        have hm : m = (v2Smul (F.neg F.one) (v2B3 F)).mat := by
          have : m = o3Conj (o3DiagSign F true false false) (v2B3 F).mat := congrArg TracelessSym3.mat h.symm
          rw [this]; funext i j; dsimp only [o3Conj, matMul, matTrans, o3DiagSign, v2B3, v2Smul]
          revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
            simp [F.one_mul, f_mul_zero, f_zero_mul, F.zero_add, f_add_zero, f_neg_mul]
        cases hm; rfl
    rw [← hmat]; exact h1
  have hB4 : ell (v2B4 F) = F.zero := by
    apply hkill
    have h1 := hell_inv (o3DiagSign F true false false) (hM _ hD1_M) (v2B4 F)
    have hmat : o3ConjV2 (o3DiagSign F true false false) (v2B4 F) = v2Smul (F.neg F.one) (v2B4 F) := by
      cases h : o3ConjV2 (o3DiagSign F true false false) (v2B4 F) with
      | mk m s t =>
        have hm : m = (v2Smul (F.neg F.one) (v2B4 F)).mat := by
          have : m = o3Conj (o3DiagSign F true false false) (v2B4 F).mat := congrArg TracelessSym3.mat h.symm
          rw [this]; funext i j; dsimp only [o3Conj, matMul, matTrans, o3DiagSign, v2B4, v2Smul]
          revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
            simp [F.one_mul, f_mul_zero, f_zero_mul, F.zero_add, f_add_zero, f_neg_mul]
        cases hm; rfl
    rw [← hmat]; exact h1
  have hB5 : ell (v2B5 F) = F.zero := by
    apply hkill
    have h1 := hell_inv (o3DiagSign F false true false) (hM _ hD2_M) (v2B5 F)
    have hmat : o3ConjV2 (o3DiagSign F false true false) (v2B5 F) = v2Smul (F.neg F.one) (v2B5 F) := by
      cases h : o3ConjV2 (o3DiagSign F false true false) (v2B5 F) with
      | mk m s t =>
        have hm : m = (v2Smul (F.neg F.one) (v2B5 F)).mat := by
          have : m = o3Conj (o3DiagSign F false true false) (v2B5 F).mat := congrArg TracelessSym3.mat h.symm
          rw [this]; funext i j; dsimp only [o3Conj, matMul, matTrans, o3DiagSign, v2B5, v2Smul]
          revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
            simp [F.one_mul, f_mul_zero, f_zero_mul, F.zero_add, f_add_zero, f_neg_mul]
        cases hm; rfl
    rw [← hmat]; exact h1
  let Bsum := v2Add (v2Add (v2Smul (A.mat 0 0) (v2B1 F)) (v2Smul (A.mat 1 1) (v2B2 F)))
                    (v2Add (v2Add (v2Smul (A.mat 0 1) (v2B3 F)) (v2Smul (A.mat 0 2) (v2B4 F)))
                           (v2Smul (A.mat 1 2) (v2B5 F)))
  have hAeq : A = Bsum := by
    have hv2ext : ∀ X Y : TracelessSym3 F, X.mat = Y.mat → X = Y := by
      intro ⟨m1, _, _⟩ ⟨m2, _, _⟩ h; cases h; rfl
    apply hv2ext
    have h22 : A.mat 2 2 = F.add (F.neg (A.mat 0 0)) (F.neg (A.mat 1 1)) := by
      rw [← f_neg_add]
      exact f_eq_neg_of_add_eq_zero F A.trace_zero
    funext i j
    dsimp only [Bsum, v2Add, v2Smul, v2B1, v2B2, v2B3, v2B4, v2B5]
    revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
    · simp [f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
    · simp [f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
    · rw [A.symm 1 0]; simp [f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
    · simp [f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
    · simp [f_mul_one, f_mul_zero, F.zero_add]
    · rw [A.symm 2 0]; simp [f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
    · rw [A.symm 2 1]; simp [f_mul_one, f_mul_zero, F.zero_add]
    · rw [h22]; simp [f_mul_neg, f_mul_one, f_mul_zero, f_add_zero]
  change ell A = F.add (F.mul (A.mat 0 0) (ell (v2B1 F))) (F.mul (A.mat 1 1) (ell (v2B2 F)))
  calc ell A = ell Bsum := congrArg ell hAeq
       _ = F.add (F.mul (A.mat 0 0) (ell (v2B1 F))) (F.mul (A.mat 1 1) (ell (v2B2 F))) := by
         dsimp only [Bsum]
         rw [hell_add, hell_add, hell_add, hell_add, hell_smul, hell_smul, hell_smul, hell_smul, hell_smul,
             hB3, hB4, hB5, f_mul_zero, f_mul_zero, f_mul_zero, F.zero_add, F.zero_add, f_add_zero]

private theorem part2_obstruction (F : OrdField) :
    (∃ Φ₁ Φ₂ : KHomV2 F (InducedKFun F IsMinParabolicM),
      (∀ a b : F.Carrier,
        (∀ (A : TracelessSym3 F) (g : O3 F),
          F.add (F.mul a ((Φ₁.toFun A).1 g)) (F.mul b ((Φ₂.toFun A).1 g)) = F.zero) →
        a = F.zero ∧ b = F.zero) ∧
      (∀ Φ : KHomV2 F (InducedKFun F IsMinParabolicM),
        ∃ a b : F.Carrier, ∀ (A : TracelessSym3 F) (g : O3 F),
          (Φ.toFun A).1 g =
            F.add (F.mul a ((Φ₁.toFun A).1 g)) (F.mul b ((Φ₂.toFun A).1 g)))) ∧
    (∃ Ψ₀ : KHomV2 F (InducedKFun F IsMaxParabolicL),
      (∃ (A : TracelessSym3 F) (g₁ g₂ : O3 F),
        (Ψ₀.toFun A).1 g₁ ≠ (Ψ₀.toFun A).1 g₂) ∧
      (∀ Ψ : KHomV2 F (InducedKFun F IsMaxParabolicL),
        ∃ c : F.Carrier, ∀ (A : TracelessSym3 F) (g : O3 F),
          (Ψ.toFun A).1 g = F.mul c ((Ψ₀.toFun A).1 g))) ∧
    (∀ S : KSubrep F (InducedKFun F IsMaxParabolicL),
      ¬ Nonempty (KRepIso F (InducedKFun F IsMinParabolicM) S.toRep)) := by
  have h2a :
      (∀ a b : F.Carrier,
        (∀ (A : TracelessSym3 F) (g : O3 F),
          F.add (F.mul a (((phiDiag F 0).toFun A).1 g))
                (F.mul b (((phiDiag F 1).toFun A).1 g)) = F.zero) →
        a = F.zero ∧ b = F.zero) ∧
      (∀ Φ : KHomV2 F (InducedKFun F IsMinParabolicM),
        ∃ a b : F.Carrier, ∀ (A : TracelessSym3 F) (g : O3 F),
          (Φ.toFun A).1 g =
            F.add (F.mul a (((phiDiag F 0).toFun A).1 g))
                  (F.mul b (((phiDiag F 1).toFun A).1 g))) := by
    constructor
    · intro a b h
      have h1 := h (v2B1 F) (o3Id F)
      have h2 := h (v2B2 F) (o3Id F)
      have hid : o3Inv (o3Id F) = o3Id F := o3Ext (by
        funext i j; dsimp only [o3Inv, o3Id, matTrans, matId]
        by_cases he : j = i
        · subst he; simp
        · have he' : i ≠ j := fun hh => he hh.symm
          simp [he, he'])
      dsimp only [phiDiag] at h1 h2
      rw [hid, o3Conj_id] at h1 h2
      dsimp only [v2B1, v2B2] at h1 h2
      simp only [and_self, ite_true, ite_false, Fin.reduceEq, f_mul_one, f_mul_zero, f_add_zero, F.zero_add] at h1 h2
      exact ⟨h1, h2⟩
    · intro Φ
      refine ⟨(Φ.toFun (v2B1 F)).1 (o3Id F), (Φ.toFun (v2B2 F)).1 (o3Id F), fun A g => ?_⟩
      have heq : (Φ.toFun A).1 g = (Φ.toFun (o3ConjV2 (o3Inv g) A)).1 (o3Id F) := by
        rw [Φ.map_act (o3Inv g) A (o3ConjV2 (o3Inv g) A) rfl]
        dsimp only [InducedKFun]
        rw [o3Inv_inv, o3Mul_id_right]
      rw [heq, v2_eval_decomp (fun _ hm => hm) Φ (o3ConjV2 (o3Inv g) A)]
      dsimp only [o3ConjV2, phiDiag]
      rw [F.mul_comm (o3Conj (o3Inv g) A.mat 0 0), F.mul_comm (o3Conj (o3Inv g) A.mat 1 1)]
  have h2b :
      (∃ (A : TracelessSym3 F) (g₁ g₂ : O3 F),
        ((psiMax F).toFun A).1 g₁ ≠ ((psiMax F).toFun A).1 g₂) ∧
      (∀ Ψ : KHomV2 F (InducedKFun F IsMaxParabolicL),
        ∃ c : F.Carrier, ∀ (A : TracelessSym3 F) (g : O3 F),
          (Ψ.toFun A).1 g = F.mul c (((psiMax F).toFun A).1 g)) := by
    constructor
    · refine ⟨v2B1 F, o3Id F, o3Swap02 F, ?_⟩
      dsimp only [psiMax]
      intro h
      have h1 : o3Conj (o3Inv (o3Id F)) (v2B1 F).mat 2 2 = F.neg F.one := by
        have hid : o3Inv (o3Id F) = o3Id F := o3Ext (by
          funext i j; dsimp only [o3Inv, o3Id, matTrans, matId]
          by_cases he : j = i
          · subst he; simp
          · have he' : i ≠ j := fun hh => he hh.symm
            simp [he, he'])
        rw [hid, o3Conj_id]; dsimp only [v2B1]; simp
      have h2 : o3Conj (o3Inv (o3Swap02 F)) (v2B1 F).mat 2 2 = F.one := by
        dsimp only [o3Conj, o3Inv, o3Swap02, matMul, matTrans, v2B1]
        simp [F.one_mul, f_mul_zero, f_zero_mul, F.zero_add, f_add_zero]
      rw [h1, h2] at h
      have h20 : ofNat F 2 = F.zero := by
        change F.add (F.add F.zero F.one) F.one = F.zero
        rw [F.zero_add]
        calc F.add F.one F.one = F.add (F.neg F.one) F.one := congrArg (fun z => F.add z F.one) h.symm
             _ = F.zero := F.neg_add_cancel F.one
      exact f_two_ne_zero F h20
    · intro Ψ
      have hML : ∀ g : O3 F, IsMinParabolicM g → IsMaxParabolicL g := fun g hm =>
        ⟨hm 0 2 (by decide), hm 1 2 (by decide), hm 2 0 (by decide), hm 2 1 (by decide)⟩
      have hR_L : IsMaxParabolicL (o3Inv (o3Rot90 F)) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [o3Inv, matTrans, o3Rot90] <;> simp
      have hB12 : (Ψ.toFun (v2B2 F)).1 (o3Id F) = (Ψ.toFun (v2B1 F)).1 (o3Id F) := by
        have hmat : o3ConjV2 (o3Rot90 F) (v2B1 F) = v2B2 F := by
          cases h : o3ConjV2 (o3Rot90 F) (v2B1 F) with
          | mk m s t =>
            have hm : m = (v2B2 F).mat := by
              have : m = o3Conj (o3Rot90 F) (v2B1 F).mat := congrArg TracelessSym3.mat h.symm
              rw [this]; funext i j; dsimp only [o3Conj, matMul, matTrans, o3Rot90, v2B1, v2B2]
              revert i j; refine fin3_forall2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
                simp [F.one_mul, f_mul_zero, f_zero_mul, F.zero_add, f_add_zero, f_neg_mul]
            cases hm; rfl
        rw [← hmat, Ψ.map_act (o3Rot90 F) (v2B1 F) (o3ConjV2 (o3Rot90 F) (v2B1 F)) rfl]
        dsimp only [InducedKFun]
        rw [o3Mul_id_right, ← o3Mul_id_left (o3Inv (o3Rot90 F)), (Ψ.toFun (v2B1 F)).2 (o3Id F) _ hR_L]
      refine ⟨F.neg ((Ψ.toFun (v2B1 F)).1 (o3Id F)), fun A g => ?_⟩
      have heq : (Ψ.toFun A).1 g = (Ψ.toFun (o3ConjV2 (o3Inv g) A)).1 (o3Id F) := by
        rw [Ψ.map_act (o3Inv g) A (o3ConjV2 (o3Inv g) A) rfl]
        dsimp only [InducedKFun]
        rw [o3Inv_inv, o3Mul_id_right]
      rw [heq, v2_eval_decomp hML Ψ (o3ConjV2 (o3Inv g) A), hB12, ← f_right_distrib]
      have htr : F.add ((o3ConjV2 (o3Inv g) A).mat 0 0) ((o3ConjV2 (o3Inv g) A).mat 1 1) =
          F.neg ((o3ConjV2 (o3Inv g) A).mat 2 2) := by
        have ht := (o3ConjV2 (o3Inv g) A).trace_zero
        dsimp only [matTrace] at ht
        rw [F.add_comm] at ht
        exact f_eq_neg_of_add_eq_zero F ht
      rw [htr, f_neg_mul, ← f_mul_neg, F.mul_comm]
      rfl
  refine ⟨⟨phiDiag F 0, phiDiag F 1, h2a⟩, ⟨psiMax F, h2b⟩, ?_⟩
  intro S ⟨iso⟩
  let compHom : KHomV2 F (InducedKFun F IsMinParabolicM) → KHomV2 F (InducedKFun F IsMaxParabolicL) :=
    fun Φ =>
      { toFun := fun A => (iso.toFun (Φ.toFun A)).1
        map_add := fun A B C hC => by
          rw [Φ.map_add A B C hC, iso.map_add]; rfl
        map_smul := fun a A B hB => by
          rw [Φ.map_smul a A B hB, iso.map_smul]; rfl
        map_act := fun g A B hB => by
          rw [Φ.map_act g A B hB, iso.map_act]; rfl }
  rcases h2b.2 (compHom (phiDiag F 0)) with ⟨c1, hc1⟩
  rcases h2b.2 (compHom (phiDiag F 1)) with ⟨c2, hc2⟩
  by_cases hc1z : c1 = F.zero
  · have hzero : ∀ (A : TracelessSym3 F) (g : O3 F),
        F.add (F.mul F.one (((phiDiag F 0).toFun A).1 g))
              (F.mul F.zero (((phiDiag F 1).toFun A).1 g)) = F.zero := by
      intro A g
      rw [F.one_mul, f_zero_mul, f_add_zero]
      have h0 : (iso.toFun ((phiDiag F 0).toFun A)).1 = (InducedKFun F IsMaxParabolicL).vzero := by
        apply Subtype.ext; funext k
        have hk := hc1 A k
        dsimp only [compHom] at hk
        rw [hk, hc1z, f_zero_mul]; rfl
      have h0' : iso.toFun ((phiDiag F 0).toFun A) = S.toRep.vzero := Subtype.ext h0
      have hiso0 : iso.toFun (InducedKFun F IsMinParabolicM).vzero = S.toRep.vzero := by
        have hsm := iso.map_smul F.zero (InducedKFun F IsMinParabolicM).vzero
        have hv0 : (InducedKFun F IsMinParabolicM).smul F.zero (InducedKFun F IsMinParabolicM).vzero =
            (InducedKFun F IsMinParabolicM).vzero := Subtype.ext (funext fun _ => f_zero_mul F F.zero)
        rw [hv0] at hsm
        rw [hsm]
        exact Subtype.ext (Subtype.ext (funext fun _ => f_zero_mul F _))
      have heqA : (phiDiag F 0).toFun A = (InducedKFun F IsMinParabolicM).vzero := by
        have := congrArg iso.invFun (h0'.trans hiso0.symm)
        rw [iso.left_inv, iso.left_inv] at this
        exact this
      exact congrFun (congrArg Subtype.val heqA) g
    exact F.one_ne_zero (h2a.1 F.one F.zero hzero).1
  · have hlin : ∀ (A : TracelessSym3 F) (g : O3 F),
        F.add (F.mul c2 (((phiDiag F 0).toFun A).1 g))
              (F.mul (F.neg c1) (((phiDiag F 1).toFun A).1 g)) = F.zero := by
      intro A g
      let linA := (InducedKFun F IsMinParabolicM).vadd
        ((InducedKFun F IsMinParabolicM).smul c2 ((phiDiag F 0).toFun A))
        ((InducedKFun F IsMinParabolicM).smul (F.neg c1) ((phiDiag F 1).toFun A))
      have h0 : (iso.toFun linA).1 = (InducedKFun F IsMaxParabolicL).vzero := by
        apply Subtype.ext; funext k
        dsimp only [linA]
        rw [iso.map_add, iso.map_smul, iso.map_smul]
        dsimp only [KSubrep.toRep, InducedKFun]
        have hk1 := hc1 A k; have hk2 := hc2 A k
        dsimp only [compHom] at hk1 hk2
        rw [hk1, hk2, f_neg_mul, ← F.mul_assoc, ← F.mul_assoc, F.mul_comm c2 c1, f_add_neg_cancel]
      have h0' : iso.toFun linA = S.toRep.vzero := Subtype.ext h0
      have hiso0 : iso.toFun (InducedKFun F IsMinParabolicM).vzero = S.toRep.vzero := by
        have hsm := iso.map_smul F.zero (InducedKFun F IsMinParabolicM).vzero
        have hv0 : (InducedKFun F IsMinParabolicM).smul F.zero (InducedKFun F IsMinParabolicM).vzero =
            (InducedKFun F IsMinParabolicM).vzero := Subtype.ext (funext fun _ => f_zero_mul F F.zero)
        rw [hv0] at hsm; rw [hsm]
        exact Subtype.ext (Subtype.ext (funext fun _ => f_zero_mul F _))
      have heqA : linA = (InducedKFun F IsMinParabolicM).vzero := by
        have := congrArg iso.invFun (h0'.trans hiso0.symm)
        rw [iso.left_inv, iso.left_inv] at this; exact this
      exact congrFun (congrArg Subtype.val heqA) g
    have hneg1 := (h2a.1 c2 (F.neg c1) hlin).2
    have hc1' : c1 = F.zero := by
      rw [← f_neg_neg F c1, hneg1, f_neg_zero]
    exact hc1z hc1'

/-! ### 5. Part 3: Constructive Non-Vacuity Witness (`ℚ` as an `OrdField` with `s = 1/2`) -/

private structure QRaw where
  num : Int
  den : Nat
  den_pos : den > 0

private def qEquiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private def QCar : Type := Quot qEquiv

private def qMk (num : Int) (den : Nat) (h : den > 0) : QCar :=
  Quot.mk qEquiv ⟨num, den, h⟩

private theorem qEquiv_trans {a b c : QRaw} (h1 : qEquiv a b) (h2 : qEquiv b c) : qEquiv a c := by
  dsimp only [qEquiv] at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb hmul

private theorem qEquiv_symm {a b : QRaw} (h : qEquiv a b) : qEquiv b a := h.symm

private theorem qMk_eq_iff (a b : QRaw) : Quot.mk qEquiv a = Quot.mk qEquiv b ↔ qEquiv a b := by
  constructor
  · intro h
    let P : QCar → Prop := Quot.lift (fun x => qEquiv a x)
      (fun x y hxy => propext ⟨fun hax => qEquiv_trans hax hxy, fun hay => qEquiv_trans hay (qEquiv_symm hxy)⟩)
    have ha : P (Quot.mk qEquiv a) := rfl
    rw [h] at ha
    exact ha
  · exact Quot.sound

private def qAdd : QCar → QCar → QCar :=
  Quot.lift
    (fun a : QRaw => Quot.lift
      (fun b : QRaw => qMk (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
      (fun b1 b2 hb => (qMk_eq_iff _ _).mpr (by
        dsimp only [qEquiv] at hb ⊢
        have h : (a.num * b1.den + b1.num * a.den) * (a.den * b2.den : Int) =
                 (a.num * b2.den + b2.num * a.den) * (a.den * b1.den : Int) := by
          rw [Int.add_mul, Int.add_mul]
          have h1 : a.num * b1.den * (a.den * b2.den) = a.num * b2.den * (a.den * b1.den) := by ac_rfl
          have h2 : b1.num * a.den * (a.den * b2.den) = b2.num * a.den * (a.den * b1.den) := by
            calc b1.num * a.den * (a.den * b2.den)
                = (b1.num * b2.den) * (a.den * a.den) := by ac_rfl
              _ = (b2.num * b1.den) * (a.den * a.den) := by rw [hb]
              _ = b2.num * a.den * (a.den * b1.den) := by ac_rfl
          rw [h1, h2]
        simpa [Int.natCast_mul] using h)))
    (fun a1 a2 ha => funext fun q => by
      induction q using Quot.ind with
      | _ b =>
        apply (qMk_eq_iff _ _).mpr
        dsimp only [qEquiv] at ha ⊢
        have h : (a1.num * b.den + b.num * a1.den) * (a2.den * b.den : Int) =
                 (a2.num * b.den + b.num * a2.den) * (a1.den * b.den : Int) := by
          rw [Int.add_mul, Int.add_mul]
          have h1 : a1.num * b.den * (a2.den * b.den) = a2.num * b.den * (a1.den * b.den) := by
            calc a1.num * b.den * (a2.den * b.den)
                = (a1.num * a2.den) * (b.den * b.den) := by ac_rfl
              _ = (a2.num * a1.den) * (b.den * b.den) := by rw [ha]
              _ = a2.num * b.den * (a1.den * b.den) := by ac_rfl
          have h2 : b.num * a1.den * (a2.den * b.den) = b.num * a2.den * (a1.den * b.den) := by ac_rfl
          rw [h1, h2]
        simpa [Int.natCast_mul] using h)

private def qNeg : QCar → QCar :=
  Quot.lift (fun a : QRaw => qMk (-a.num) a.den a.den_pos)
    (fun a1 a2 ha => (qMk_eq_iff _ _).mpr (by
      dsimp only [qEquiv] at ha ⊢
      rw [Int.neg_mul, Int.neg_mul, ha]))

private def qMul : QCar → QCar → QCar :=
  Quot.lift
    (fun a : QRaw => Quot.lift
      (fun b : QRaw => qMk (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
      (fun b1 b2 hb => (qMk_eq_iff _ _).mpr (by
        dsimp only [qEquiv] at hb ⊢
        have h : (a.num * b1.num) * (a.den * b2.den : Int) = (a.num * b2.num) * (a.den * b1.den : Int) := by
          calc (a.num * b1.num) * (a.den * b2.den)
              = (a.num * a.den) * (b1.num * b2.den) := by ac_rfl
            _ = (a.num * a.den) * (b2.num * b1.den) := by rw [hb]
            _ = (a.num * b2.num) * (a.den * b1.den) := by ac_rfl
        simpa [Int.natCast_mul] using h)))
    (fun a1 a2 ha => funext fun q => by
      induction q using Quot.ind with
      | _ b =>
        apply (qMk_eq_iff _ _).mpr
        dsimp only [qEquiv] at ha ⊢
        have h : (a1.num * b.num) * (a2.den * b.den : Int) = (a2.num * b.num) * (a1.den * b.den : Int) := by
          calc (a1.num * b.num) * (a2.den * b.den)
              = (a1.num * a2.den) * (b.num * b.den) := by ac_rfl
            _ = (a2.num * a1.den) * (b.num * b.den) := by rw [ha]
            _ = (a2.num * b.num) * (a1.den * b.den) := by ac_rfl
        simpa [Int.natCast_mul] using h)

private def qInv : QCar → QCar :=
  Quot.lift
    (fun a : QRaw =>
      if h : a.num > 0 then qMk a.den a.num.toNat (by omega)
      else if h2 : a.num < 0 then qMk (-a.den) (-a.num).toNat (by omega)
      else qMk 0 1 (by omega))
    (fun a1 a2 ha => by
      dsimp only [qEquiv] at ha
      have hd1 : (a1.den : Int) > 0 := by have := a1.den_pos; omega
      have hd2 : (a2.den : Int) > 0 := by have := a2.den_pos; omega
      by_cases h1p : a1.num > 0
      · have h2p : a2.num > 0 := by
          have : a1.num * a2.den > 0 := Int.mul_pos h1p hd2
          rw [ha] at this
          by_cases hle : a2.num ≤ 0
          · have : a2.num * a1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hd1)
            omega
          · omega
        simp only [h1p, h2p, dite_true]
        apply (qMk_eq_iff _ _).mpr
        dsimp only [qEquiv]
        have he1 : (a1.num.toNat : Int) = a1.num := by omega
        have he2 : (a2.num.toNat : Int) = a2.num := by omega
        rw [he1, he2, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int), ha]
      · by_cases h1n : a1.num < 0
        · have h2n : a2.num < 0 := by
            have : (-a1.num) * a2.den > 0 := Int.mul_pos (by omega) hd2
            rw [Int.neg_mul, ha, ← Int.neg_mul] at this
            by_cases hge : a2.num ≥ 0
            · have : (-a2.num) * a1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
              omega
            · omega
          have h2np : ¬ (a2.num > 0) := by omega
          simp only [h1p, h1n, h2np, h2n, dite_false, dite_true]
          apply (qMk_eq_iff _ _).mpr
          dsimp only [qEquiv]
          have he1 : ((-a1.num).toNat : Int) = -a1.num := by omega
          have he2 : ((-a2.num).toNat : Int) = -a2.num := by omega
          rw [he1, he2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
              Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int), ha]
        · have h10 : a1.num = 0 := by omega
          have h20 : a2.num = 0 := by
            rw [h10, Int.zero_mul] at ha
            rcases Int.mul_eq_zero.mp ha.symm with h | h
            · exact h
            · omega
          have h2np : ¬ (a2.num > 0) := by omega
          have h2nn : ¬ (a2.num < 0) := by omega
          simp only [h1p, h1n, h2np, h2nn, dite_false])

private def qLt : QCar → QCar → Prop :=
  Quot.lift
    (fun a : QRaw => Quot.lift
      (fun b : QRaw => a.num * (b.den : Int) < b.num * (a.den : Int))
      (fun b1 b2 hb => propext (by
        dsimp only [qEquiv] at hb
        have hd1 : (b1.den : Int) > 0 := by have := b1.den_pos; omega
        have hd2 : (b2.den : Int) > 0 := by have := b2.den_pos; omega
        constructor
        · intro h
          have hm := Int.mul_lt_mul_of_pos_right h hd2
          have h1 : a.num * b1.den * b2.den = (a.num * b2.den) * b1.den := by
            rw [Int.mul_assoc, Int.mul_comm (b1.den : Int), ← Int.mul_assoc]
          have h2 : b1.num * a.den * b2.den = (b2.num * a.den) * b1.den := by
            calc b1.num * a.den * b2.den = (b1.num * b2.den) * a.den := by rw [Int.mul_right_comm]
              _ = (b2.num * b1.den) * a.den := by rw [hb]
              _ = (b2.num * a.den) * b1.den := by rw [Int.mul_right_comm]
          rw [h1, h2] at hm
          exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hd1)
        · intro h
          have hm := Int.mul_lt_mul_of_pos_right h hd1
          have h1 : a.num * b2.den * b1.den = (a.num * b1.den) * b2.den := by
            rw [Int.mul_assoc, Int.mul_comm (b2.den : Int), ← Int.mul_assoc]
          have h2 : b2.num * a.den * b1.den = (b1.num * a.den) * b2.den := by
            calc b2.num * a.den * b1.den = (b2.num * b1.den) * a.den := by rw [Int.mul_right_comm]
              _ = (b1.num * b2.den) * a.den := by rw [hb]
              _ = (b1.num * a.den) * b2.den := by rw [Int.mul_right_comm]
          rw [h1, h2] at hm
          exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hd2))))
    (fun a1 a2 ha => funext fun q => by
      induction q using Quot.ind with
      | _ b =>
        apply propext
        dsimp only [qEquiv] at ha
        have hd1 : (a1.den : Int) > 0 := by have := a1.den_pos; omega
        have hd2 : (a2.den : Int) > 0 := by have := a2.den_pos; omega
        constructor
        · intro h
          have hm := Int.mul_lt_mul_of_pos_right h hd2
          have h1 : a1.num * b.den * a2.den = (a2.num * b.den) * a1.den := by
            calc a1.num * b.den * a2.den = (a1.num * a2.den) * b.den := by rw [Int.mul_right_comm]
              _ = (a2.num * a1.den) * b.den := by rw [ha]
              _ = (a2.num * b.den) * a1.den := by rw [Int.mul_right_comm]
          have h2 : b.num * a1.den * a2.den = (b.num * a2.den) * a1.den := by
            rw [Int.mul_assoc, Int.mul_comm (a1.den : Int), ← Int.mul_assoc]
          rw [h1, h2] at hm
          exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hd1)
        · intro h
          have hm := Int.mul_lt_mul_of_pos_right h hd1
          have h1 : a2.num * b.den * a1.den = (a1.num * b.den) * a2.den := by
            calc a2.num * b.den * a1.den = (a2.num * a1.den) * b.den := by rw [Int.mul_right_comm]
              _ = (a1.num * a2.den) * b.den := by rw [ha]
              _ = (a1.num * b.den) * a2.den := by rw [Int.mul_right_comm]
          have h2 : b.num * a2.den * a1.den = (b.num * a1.den) * a2.den := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int), ← Int.mul_assoc]
          rw [h1, h2] at hm
          exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hd2))

private def ratOrdField : OrdField where
  Carrier := QCar
  zero := qMk 0 1 (by omega)
  one := qMk 1 1 (by omega)
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  lt := qLt
  add_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b => induction c using Quot.ind with
        | _ c =>
          apply (qMk_eq_iff _ _).mpr
          dsimp only [qEquiv]
          simp only [Int.natCast_mul, Int.add_mul]
          rw [Int.add_assoc]
          congr 1
          · ac_rfl
          · congr 1 <;> ac_rfl
  add_comm := fun a b => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b =>
        apply (qMk_eq_iff _ _).mpr
        dsimp only [qEquiv]
        simp only [Int.natCast_mul]
        rw [Int.add_comm (a.num * b.den), Int.mul_comm (b.den : Int) (a.den : Int)]
  zero_add := fun a => by
    induction a using Quot.ind with
    | _ a =>
      apply (qMk_eq_iff _ _).mpr
      dsimp only [qEquiv]
      simp [Int.zero_mul, Int.mul_one, Int.zero_add]
  neg_add_cancel := fun a => by
    induction a using Quot.ind with
    | _ a =>
      apply (qMk_eq_iff _ _).mpr
      dsimp only [qEquiv]
      simp [Int.neg_mul, Int.add_left_neg, Int.zero_mul]
  mul_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b => induction c using Quot.ind with
        | _ c =>
          apply (qMk_eq_iff _ _).mpr
          dsimp only [qEquiv]
          simp only [Int.natCast_mul, Int.mul_assoc]
  mul_comm := fun a b => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b =>
        apply (qMk_eq_iff _ _).mpr
        dsimp only [qEquiv]
        simp only [Int.natCast_mul]
        rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]
  one_mul := fun a => by
    induction a using Quot.ind with
    | _ a =>
      apply (qMk_eq_iff _ _).mpr
      dsimp only [qEquiv]
      simp [Int.one_mul]
  left_distrib := fun a b c => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b => induction c using Quot.ind with
        | _ c =>
          apply (qMk_eq_iff _ _).mpr
          dsimp only [qEquiv]
          simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
          congr 1
          · ac_rfl
          · ac_rfl
  one_ne_zero := fun h => by
    have hq := (qMk_eq_iff _ _).mp h
    dsimp only [qEquiv] at hq
    omega
  mul_inv_cancel := fun a ha => by
    induction a using Quot.ind with
    | _ a =>
      have hnz : a.num ≠ 0 := by
        intro h0
        apply ha
        apply (qMk_eq_iff _ _).mpr
        dsimp only [qEquiv]; rw [h0]; simp
      dsimp only [qMul, qInv]
      by_cases hp : a.num > 0
      · simp only [hp, dite_true]
        apply (qMk_eq_iff _ _).mpr
        dsimp only [qEquiv]
        have he : (a.num.toNat : Int) = a.num := by omega
        simp only [Int.natCast_mul, he, Int.mul_comm]
        rfl
      · have hn : a.num < 0 := by omega
        simp only [hp, hn, dite_false, dite_true]
        apply (qMk_eq_iff _ _).mpr
        dsimp only [qEquiv]
        have he : ((-a.num).toNat : Int) = -a.num := by omega
        simp only [Int.natCast_mul, he, Int.mul_neg, Int.mul_comm]
        rfl
  lt_irrefl := fun a => by
    induction a using Quot.ind with
    | _ a => exact Int.lt_irrefl _
  lt_trans := fun a b c hab hbc => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b => induction c using Quot.ind with
        | _ c =>
          dsimp only [qLt] at hab hbc ⊢
          have ha : (a.den : Int) > 0 := by have := a.den_pos; omega
          have hb : (b.den : Int) > 0 := by have := b.den_pos; omega
          have hc : (c.den : Int) > 0 := by have := c.den_pos; omega
          have h1 := Int.mul_lt_mul_of_pos_right hab hc
          have h2 := Int.mul_lt_mul_of_pos_right hbc ha
          have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
          rw [hmid] at h1
          have h12 := Int.lt_trans h1 h2
          have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
          have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
          rw [hl, hr] at h12
          exact Int.lt_of_mul_lt_mul_right h12 (Int.le_of_lt hb)
  lt_trichotomy := fun a b => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b =>
        dsimp only [qLt]
        rcases Int.lt_trichotomy (a.num * b.den) (b.num * a.den) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ((qMk_eq_iff a b).mpr h))
        · exact Or.inr (Or.inr h)
  zero_lt_one := by dsimp only [qLt, qMk]; omega
  add_lt_add_left := fun a b c hab => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b => induction c using Quot.ind with
        | _ c =>
          dsimp only [qLt, qAdd] at hab ⊢
          have hc : (c.den : Int) > 0 := by have := c.den_pos; omega
          have hcc : (c.den : Int) * (c.den : Int) > 0 := Int.mul_pos hc hc
          have h1 := Int.mul_lt_mul_of_pos_right hab hcc
          have h2 := Int.add_lt_add_left h1 (c.num * a.den * (c.den * b.den))
          have hL : c.num * a.den * (c.den * b.den) + a.num * b.den * (c.den * c.den) =
              (c.num * a.den + a.num * c.den) * ((c.den * b.den : Nat) : Int) := by
            simp only [Int.natCast_mul, Int.add_mul]
            congr 1; ac_rfl
          have hR : c.num * a.den * (c.den * b.den) + b.num * a.den * (c.den * c.den) =
              (c.num * b.den + b.num * c.den) * ((c.den * a.den : Nat) : Int) := by
            simp only [Int.natCast_mul, Int.add_mul]
            congr 1 <;> ac_rfl
          rw [hL, hR] at h2
          exact h2
  mul_pos := fun a b ha hb => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b =>
        dsimp only [qLt, qMul, qMk] at ha hb ⊢
        simp only [Int.zero_mul] at ha hb ⊢
        have ha' : (0 : Int) < a.num := by omega
        have hb' : (0 : Int) < b.num := by omega
        have h1 : (0 : Int) < a.num * b.num := Int.mul_pos ha' hb'
        omega

private theorem part3_nonvacuous :
    ∃ (F : OrdField) (s : F.Carrier), F.lt F.zero s ∧ F.lt s F.one := by
  refine ⟨ratOrdField, qMk 1 2 (by omega), ?_, ?_⟩
  · dsimp only [ratOrdField, qLt, qMk]; omega
  · dsimp only [ratOrdField, qLt, qMk]; omega

private theorem main_proof :
    (∀ (F : OrdField) (M : Sl2SphericalUnitaryMod F),
      (¬ F.lt F.zero M.lam) ∧
      (M.lam = F.zero →
        (∀ u, M.H u = M.vzero ∧ M.E u = M.vzero ∧ M.Fop u = M.vzero) ∧
        (∀ u, ∃ c : F.Carrier, u = M.smul c M.v0)) ∧
      (F.lt M.lam F.zero →
        (∀ n : Nat, iterOp M.E n M.v0 ≠ M.vzero ∧ iterOp M.Fop n M.v0 ≠ M.vzero) ∧
        (∀ s : F.Carrier, M.lam = F.mul s (F.add s (F.neg F.one)) →
          Nonempty (Sl2ModIso (InducedPS F s) M.toSl2Mod)))) ∧
    (∀ (F : OrdField) (s : F.Carrier), F.lt F.zero s → F.lt s F.one →
      ∃ M : Sl2SphericalUnitaryMod F,
        M.lam = F.mul s (F.add s (F.neg F.one)) ∧
        Nonempty (Sl2ModIso (InducedPS F s) M.toSl2Mod)) ∧
    (∀ (F : OrdField),
      (∃ Φ₁ Φ₂ : KHomV2 F (InducedKFun F IsMinParabolicM),
        (∀ a b : F.Carrier,
          (∀ (A : TracelessSym3 F) (g : O3 F),
            F.add (F.mul a ((Φ₁.toFun A).1 g)) (F.mul b ((Φ₂.toFun A).1 g)) = F.zero) →
          a = F.zero ∧ b = F.zero) ∧
        (∀ Φ : KHomV2 F (InducedKFun F IsMinParabolicM),
          ∃ a b : F.Carrier, ∀ (A : TracelessSym3 F) (g : O3 F),
            (Φ.toFun A).1 g =
              F.add (F.mul a ((Φ₁.toFun A).1 g)) (F.mul b ((Φ₂.toFun A).1 g)))) ∧
      (∃ Ψ₀ : KHomV2 F (InducedKFun F IsMaxParabolicL),
        (∃ (A : TracelessSym3 F) (g₁ g₂ : O3 F),
          (Ψ₀.toFun A).1 g₁ ≠ (Ψ₀.toFun A).1 g₂) ∧
        (∀ Ψ : KHomV2 F (InducedKFun F IsMaxParabolicL),
          ∃ c : F.Carrier, ∀ (A : TracelessSym3 F) (g : O3 F),
            (Ψ.toFun A).1 g = F.mul c ((Ψ₀.toFun A).1 g))) ∧
      (∀ S : KSubrep F (InducedKFun F IsMaxParabolicL),
        ¬ Nonempty (KRepIso F (InducedKFun F IsMinParabolicM) S.toRep))) ∧
    (∃ (F : OrdField) (s : F.Carrier), F.lt F.zero s ∧ F.lt s F.one) := by
  refine ⟨fun F M => ⟨m_lam_nonpos M, m_lam_zero_trivial M, fun hlam => ⟨fun n => ⟨?_, ?_⟩, m_iso_inducedPS M hlam⟩⟩,
    part1_converse, part2_obstruction, part3_nonvacuous⟩
  · intro h0
    have hpos := m_inner_basis_pos_of_lam_lt M hlam (Int.ofNat n)
    dsimp only [basisVec] at hpos
    rw [h0, m_inner_zero_left] at hpos
    exact F.lt_irrefl F.zero hpos
  · intro h0
    cases n with
    | zero => exact M.v0_ne_zero h0
    | succ n =>
      have hpos := m_inner_basis_pos_of_lam_lt M hlam (Int.negSucc n)
      dsimp only [basisVec] at hpos
      rw [h0, m_inner_zero_left] at hpos
      exact F.lt_irrefl F.zero hpos

end OMA.P_mo_179912

theorem OMA.solution : type_of% @OMA.S_mo_179912.main :=
  OMA.P_mo_179912.main_proof
