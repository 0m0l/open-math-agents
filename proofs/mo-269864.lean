import OMAStatements.S_mo_269864
import Mathlib
-- Credit: @pankajarm
-- Proof: faithful representation of A_1(F) on functions Z -> F (x u(n) = n u(n-1), d u(n) = u(n+1)),
-- graded symbols, leading-term analysis of b-functions, and the transposition via the opposite ring.
namespace OMA.S_mo_269864

theorem fmul_zero (F : CharZeroField.{u}) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h
  have h' := congrArg (F.add (F.neg (F.mul a F.zero))) h
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h'
  exact h'.symm

open Classical in
noncomputable instance fieldInst (F : CharZeroField.{u}) : Field F.Carrier where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  inv := fun a => if a = F.zero then F.zero else F.inv a
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun a => by
    show F.add a F.zero = a
    rw [F.add_comm]; exact F.zero_add a
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  nsmul := @nsmulRec _ ⟨F.zero⟩ ⟨F.add⟩
  zsmul := @zsmulRec _ ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec _ ⟨F.zero⟩ ⟨F.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun a => by
    show F.mul a F.one = a
    rw [F.mul_comm]; exact F.one_mul a
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => by
    show F.mul F.zero a = F.zero
    rw [F.mul_comm]; exact fmul_zero F a
  mul_zero := fmul_zero F
  mul_comm := F.mul_comm
  natCast := F.castNat
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := F.castInt
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl
  npow := @npowRec _ ⟨F.one⟩ ⟨F.mul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  exists_pair_ne := ⟨F.zero, F.one, fun h => F.one_ne_zero h.symm⟩
  mul_inv_cancel := fun a ha => by
    show F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
    have ha' : ¬ a = F.zero := ha
    rw [if_neg ha']; exact F.mul_inv_cancel a ha'
  inv_zero := by
    show (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
    rw [if_pos rfl]
  nnqsmul := _
  qsmul := _

@[simp] theorem f_add (F : CharZeroField.{u}) (a b : F.Carrier) : F.add a b = a + b := rfl
@[simp] theorem f_mul (F : CharZeroField.{u}) (a b : F.Carrier) : F.mul a b = a * b := rfl
@[simp] theorem f_neg (F : CharZeroField.{u}) (a : F.Carrier) : F.neg a = -a := rfl
@[simp] theorem f_zero (F : CharZeroField.{u}) : F.zero = (0 : F.Carrier) := rfl
@[simp] theorem f_one (F : CharZeroField.{u}) : F.one = (1 : F.Carrier) := rfl
@[simp] theorem f_castNat (F : CharZeroField.{u}) (n : Nat) : F.castNat n = (n : F.Carrier) := rfl
@[simp] theorem f_castInt (F : CharZeroField.{u}) (n : Int) : F.castInt n = (n : F.Carrier) := rfl
@[simp] theorem f_natCast' (F : CharZeroField.{u}) (n : Nat) : natCast F.zero F.one F.add n = (n : F.Carrier) := rfl

instance charZeroInst (F : CharZeroField.{u}) : CharZero F.Carrier := by
  refine ⟨fun m n h => ?_⟩
  by_contra hmn
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hlt
  · have := F.char_zero (n - m) (by omega)
    apply this
    show ((n - m : Nat) : F.Carrier) = 0
    rw [Nat.cast_sub hlt.le, h, sub_self]
  · have := F.char_zero (m - n) (by omega)
    apply this
    show ((m - n : Nat) : F.Carrier) = 0
    rw [Nat.cast_sub hlt.le, h, sub_self]

@[simp] theorem f_negOnePow (F : CharZeroField.{u}) (n : Nat) : F.negOnePow n = (-1 : F.Carrier) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => show F.neg (F.negOnePow k) = _; rw [ih, pow_succ]; simp

@[simp] theorem f_fieldSum (F : CharZeroField.{u}) (n : Nat) (f : Nat → F.Carrier) :
    fieldSum F n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ k ih => show F.add (fieldSum F k f) (f k) = _; rw [ih, Finset.sum_range_succ]; rfl

@[simp] theorem f_fieldPow (F : CharZeroField.{u}) (c : F.Carrier) (n : Nat) : fieldPow F c n = c ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => show F.mul c (fieldPow F c k) = _; rw [ih, pow_succ, mul_comm]; rfl

section ringlemmas
variable {R : Type*} [Ring R] (x d : R) (hxd : d * x = x * d + 1)
include hxd

theorem d_xpow (n : Nat) : d * x ^ (n + 1) = x ^ (n + 1) * d + ((n + 1 : Nat) : R) * x ^ n := by
  induction n with
  | zero => simp [hxd]
  | succ k ih =>
    rw [pow_succ x (k + 1), ← mul_assoc, ih, add_mul, mul_assoc, hxd]
    have hc : ((k + 1 : Nat) : R) * x ^ k * x = ((k + 1 : Nat) : R) * x ^ (k + 1) := by
      rw [mul_assoc, ← pow_succ]
    rw [hc]
    push_cast
    noncomm_ring

omit [Ring R] hxd in
theorem choose_identity (B A r : Nat) :
    r.factorial * (B + 1).choose r * A.choose r = r.factorial * B.choose r * A.choose r +
      (if r = 0 then 0 else (r - 1).factorial * B.choose (r - 1) * A.choose (r - 1) * (A - (r - 1))) := by
  rcases r with _ | k
  · simp
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ', Nat.factorial_succ]
    have h := Nat.choose_succ_right_eq A k
    have : (k + 1) * k.factorial * (B.choose k + B.choose (k + 1)) * A.choose (k + 1) =
        (k + 1) * k.factorial * B.choose (k + 1) * A.choose (k + 1) +
          k.factorial * B.choose k * (A.choose (k + 1) * (k + 1)) := by ring
    rw [this, h]
    ring

theorem normal_order (B A : Nat) :
    d ^ B * x ^ A = ∑ r ∈ Finset.range (B + 1),
      ((r.factorial * B.choose r * A.choose r : Nat) : R) * (x ^ (A - r) * d ^ (B - r)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have step : ∀ r ∈ Finset.range (B + 1),
        d * (((r.factorial * B.choose r * A.choose r : Nat) : R) * (x ^ (A - r) * d ^ (B - r))) =
          ((r.factorial * B.choose r * A.choose r : Nat) : R) * (x ^ (A - r) * d ^ (B + 1 - r)) +
          ((r.factorial * B.choose r * A.choose r * (A - r) : Nat) : R) *
            (x ^ (A - (r + 1)) * d ^ (B + 1 - (r + 1))) := by
      intro r hr
      have hrB : r ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hcomm : d * ((r.factorial * B.choose r * A.choose r : Nat) : R) =
          ((r.factorial * B.choose r * A.choose r : Nat) : R) * d := (Nat.cast_commute _ _).symm.eq
      have hd : d * d ^ (B - r) = d ^ (B + 1 - r) := by
        rw [← pow_succ']; congr 1; omega
      have e3 : B + 1 - (r + 1) = B - r := by omega
      rw [← mul_assoc, hcomm, mul_assoc, ← mul_assoc d, e3]
      rcases Nat.eq_zero_or_pos (A - r) with h0 | hpos
      · rw [h0, pow_zero, one_mul, mul_one, hd, Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero]
      · obtain ⟨n, hn⟩ : ∃ n, A - r = n + 1 := ⟨A - r - 1, by omega⟩
        have e2 : A - (r + 1) = n := by omega
        rw [hn, e2, d_xpow x d hxd n, add_mul, mul_add, mul_assoc (x ^ (n + 1)), hd]
        push_cast
        simp only [mul_assoc]
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib]
    set t : Nat → R := fun r => x ^ (A - r) * d ^ (B + 1 - r) with ht
    set g : Nat → Nat := fun r => if r = 0 then 0 else
      (r - 1).factorial * B.choose (r - 1) * A.choose (r - 1) * (A - (r - 1)) with hg
    have h1 : ∑ r ∈ Finset.range (B + 1),
        ((r.factorial * B.choose r * A.choose r : Nat) : R) * (x ^ (A - r) * d ^ (B + 1 - r)) =
        ∑ r ∈ Finset.range (B + 1 + 1), ((r.factorial * B.choose r * A.choose r : Nat) : R) * t r := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp [ht, Nat.choose_succ_self]
    have h2 : ∑ r ∈ Finset.range (B + 1),
        ((r.factorial * B.choose r * A.choose r * (A - r) : Nat) : R) *
          (x ^ (A - (r + 1)) * d ^ (B + 1 - (r + 1))) =
        ∑ r ∈ Finset.range (B + 1 + 1), ((g r : Nat) : R) * t r := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp [hg, ht]
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← add_mul, ← Nat.cast_add, ← choose_identity B A r]

end ringlemmas

section evsec
variable (F : CharZeroField.{u}) {R : Type*} [Ring R] [Algebra F.Carrier R]

/-- evaluation of a normal-ordered Weyl element at `x, d` in an `F`-algebra -/
noncomputable def ev (x d : R) (P : Weyl1 F) : R :=
  ∑ a ∈ Finset.range P.bound, ∑ b ∈ Finset.range P.bound,
    algebraMap F.Carrier R (P.coeff a b) * (x ^ a * d ^ b)

theorem ev_eq_N (x d : R) (P : Weyl1 F) (N : Nat) (hN : P.bound ≤ N) :
    ev F x d P = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      algebraMap F.Carrier R (P.coeff a b) * (x ^ a * d ^ b) := by
  unfold ev
  have hsub : Finset.range P.bound ⊆ Finset.range N := Finset.range_subset_range.mpr hN
  rw [Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_subset hsub
    intro b _ hb
    rw [P.zero_above a b (Or.inr (by simpa using hb))]
    simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    rw [P.zero_above a b (Or.inl (by simpa using ha))]
    simp

theorem ev_equiv (x d : R) (P Q : Weyl1 F) (h : P.equiv Q) : ev F x d P = ev F x d Q := by
  rw [ev_eq_N F x d P (max P.bound Q.bound) (le_max_left _ _),
    ev_eq_N F x d Q (max P.bound Q.bound) (le_max_right _ _)]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [h a b]

theorem ev_add (x d : R) (P Q : Weyl1 F) : ev F x d (Weyl1.add P Q) = ev F x d P + ev F x d Q := by
  rw [ev_eq_N F x d P (max P.bound Q.bound) (le_max_left _ _),
    ev_eq_N F x d Q (max P.bound Q.bound) (le_max_right _ _),
    ev_eq_N F x d (Weyl1.add P Q) (max P.bound Q.bound) le_rfl, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  show algebraMap F.Carrier R (P.coeff a b + Q.coeff a b) * _ = _
  rw [map_add, add_mul]

theorem ev_neg (x d : R) (P : Weyl1 F) : ev F x d (Weyl1.neg P) = - ev F x d P := by
  unfold ev
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro b _
  show algebraMap F.Carrier R (-P.coeff a b) * _ = _
  rw [map_neg, neg_mul]

theorem ev_scale (x d : R) (c : F.Carrier) (P : Weyl1 F) :
    ev F x d (Weyl1.scale c P) = algebraMap F.Carrier R c * ev F x d P := by
  unfold ev
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  show algebraMap F.Carrier R (c * P.coeff a b) * _ = _
  rw [map_mul, mul_assoc]

end evsec

section evmul
variable (F : CharZeroField.{u}) {R : Type*} [Ring R] [Algebra F.Carrier R]

theorem coeff_ne_zero_lt (P : Weyl1 F) (a b : Nat) (h : P.coeff a b ≠ 0) : a < P.bound ∧ b < P.bound := by
  constructor
  · by_contra hc; exact h (P.zero_above a b (Or.inl (by omega)))
  · by_contra hc; exact h (P.zero_above a b (Or.inr (by omega)))

theorem ev_mul_rhs (x d : R) (hxd : d * x = x * d + 1) (P Q : Weyl1 F) :
    ev F x d P * ev F x d Q =
      ∑ t ∈ Finset.range P.bound ×ˢ (Finset.range P.bound ×ˢ (Finset.range Q.bound ×ˢ
          (Finset.range Q.bound ×ˢ Finset.range P.bound))),
        if t.2.2.2.2 ≤ t.2.1 then
          algebraMap F.Carrier R (P.coeff t.1 t.2.1 * Q.coeff t.2.2.1 t.2.2.2.1 *
            ((t.2.2.2.2.factorial * t.2.1.choose t.2.2.2.2 * t.2.2.1.choose t.2.2.2.2 : Nat) : F.Carrier)) *
          (x ^ (t.1 + (t.2.2.1 - t.2.2.2.2)) * d ^ (t.2.1 - t.2.2.2.2 + t.2.2.2.1))
        else 0 := by
  simp only [Finset.sum_product]
  unfold ev
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a1 _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro B hB
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  have hBlt : B < P.bound := Finset.mem_range.mp hB
  -- expand d^B x^c
  have key : algebraMap F.Carrier R (P.coeff a1 B) * (x ^ a1 * d ^ B) *
      (algebraMap F.Carrier R (Q.coeff c e) * (x ^ c * d ^ e)) =
      algebraMap F.Carrier R (P.coeff a1 B * Q.coeff c e) * (x ^ a1 * (d ^ B * x ^ c) * d ^ e) := by
    rw [map_mul]
    have hc : (x ^ a1 * d ^ B) * algebraMap F.Carrier R (Q.coeff c e) =
        algebraMap F.Carrier R (Q.coeff c e) * (x ^ a1 * d ^ B) := (Algebra.commutes _ _).symm
    calc algebraMap F.Carrier R (P.coeff a1 B) * (x ^ a1 * d ^ B) *
          (algebraMap F.Carrier R (Q.coeff c e) * (x ^ c * d ^ e))
        = algebraMap F.Carrier R (P.coeff a1 B) * ((x ^ a1 * d ^ B) *
          algebraMap F.Carrier R (Q.coeff c e)) * (x ^ c * d ^ e) := by noncomm_ring
      _ = _ := by rw [hc]; noncomm_ring
  rw [key, normal_order x d hxd B c, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  have hsub : Finset.range (B + 1) ⊆ Finset.range P.bound := Finset.range_subset_range.mpr hBlt
  symm
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl; intro r hr
    have hrB : r ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [if_pos hrB, map_mul, map_mul, map_natCast, pow_add, pow_add]
    have hcm : ((r.factorial * B.choose r * c.choose r : Nat) : R) * x ^ a1 =
        x ^ a1 * ((r.factorial * B.choose r * c.choose r : Nat) : R) := (Nat.cast_commute _ _).eq
    generalize ((r.factorial * B.choose r * c.choose r : Nat) : R) = w at hcm ⊢
    simp only [mul_assoc]
    rw [← mul_assoc (x ^ a1) w, ← hcm, mul_assoc]
  · intro r _ hr
    have : ¬ r ≤ B := by simp at hr; omega
    rw [if_neg this]

theorem fact_eq (n : Nat) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ k ih => show (k + 1) * fact k = _; rw [ih, Nat.factorial_succ]

theorem choose_eq (n k : Nat) : choose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ j => show choose m j + choose m (j + 1) = _; rw [ih, ih, Nat.choose_succ_succ]

theorem ite_ne_zero_cond {R : Type*} [Ring R] [Algebra F.Carrier R] {c : Prop} [Decidable c]
    {v : F.Carrier} {m : R} (h : (if c then algebraMap F.Carrier R v * m else 0) ≠ 0) : c ∧ v ≠ 0 := by
  by_cases hc : c
  · rw [if_pos hc] at h
    refine ⟨hc, fun hv => h (by rw [hv, map_zero, zero_mul])⟩
  · rw [if_neg hc] at h; exact absurd rfl h

theorem ev_mul_lhs {R : Type*} [Ring R] [Algebra F.Carrier R] (x d : R) (P Q : Weyl1 F) :
    ev F x d (Weyl1.mul P Q) =
      ∑ t ∈ Finset.range (P.bound + Q.bound) ×ˢ (Finset.range (P.bound + Q.bound) ×ˢ
          (Finset.range (P.bound + 1) ×ˢ (Finset.range (P.bound + Q.bound) ×ˢ
            Finset.range (P.bound + Q.bound)))),
        if t.2.2.2.1 ≤ t.1 ∧ t.2.2.2.2 ≤ t.2.1 then
          algebraMap F.Carrier R
            (((t.2.2.1.factorial * (t.2.2.2.2 + t.2.2.1).choose t.2.2.1 *
              (t.1 - t.2.2.2.1 + t.2.2.1).choose t.2.2.1 : Nat) : F.Carrier) *
              (P.coeff t.2.2.2.1 (t.2.2.2.2 + t.2.2.1) * Q.coeff (t.1 - t.2.2.2.1 + t.2.2.1) (t.2.1 - t.2.2.2.2))) *
          (x ^ t.1 * d ^ t.2.1)
        else 0 := by
  simp only [Finset.sum_product]
  unfold ev
  apply Finset.sum_congr rfl; intro a ha
  apply Finset.sum_congr rfl; intro b hb
  show algebraMap F.Carrier R (fieldSum F (P.bound + 1) _) * _ = _
  rw [f_fieldSum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r _
  rw [f_fieldSum, map_sum, Finset.sum_mul]
  have hsa : Finset.range (a + 1) ⊆ Finset.range (P.bound + Q.bound) :=
    Finset.range_subset_range.mpr (Finset.mem_range.mp ha)
  have hsb : Finset.range (b + 1) ⊆ Finset.range (P.bound + Q.bound) :=
    Finset.range_subset_range.mpr (Finset.mem_range.mp hb)
  rw [← Finset.sum_subset hsa]
  · apply Finset.sum_congr rfl; intro a1 ha1
    have ha1' : a1 ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
    rw [f_fieldSum, map_sum, Finset.sum_mul]
    rw [← Finset.sum_subset hsb]
    · apply Finset.sum_congr rfl; intro b1 hb1
      have hb1' : b1 ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)
      rw [if_pos ⟨ha1', hb1'⟩]
      simp only [f_castNat, fact_eq, choose_eq, f_mul]

    · intro b1 _ hb1
      have : ¬ (a1 ≤ a ∧ b1 ≤ b) := by simp at hb1; omega
      rw [if_neg this]
  · intro a1 _ ha1
    apply Finset.sum_eq_zero
    intro b1 _
    have : ¬ (a1 ≤ a ∧ b1 ≤ b) := by simp at ha1; omega
    rw [if_neg this]

theorem ev_mul {R : Type*} [Ring R] [Algebra F.Carrier R] (x d : R) (hxd : d * x = x * d + 1)
    (P Q : Weyl1 F) : ev F x d (Weyl1.mul P Q) = ev F x d P * ev F x d Q := by
  rw [ev_mul_lhs, ev_mul_rhs F x d hxd]
  apply Finset.sum_bij_ne_zero (fun t _ _ => (t.2.2.2.1, t.2.2.2.2 + t.2.2.1, t.1 - t.2.2.2.1 + t.2.2.1,
    t.2.1 - t.2.2.2.2, t.2.2.1))
  · rintro ⟨a, b, r, a1, b1⟩ _ hne
    obtain ⟨⟨h1, h2⟩, hv⟩ := ite_ne_zero_cond F hne
    dsimp only at h1 h2 hv
    have hPQ := right_ne_zero_of_mul hv
    have hP := coeff_ne_zero_lt F P _ _ (left_ne_zero_of_mul hPQ)
    have hQ := coeff_ne_zero_lt F Q _ _ (right_ne_zero_of_mul hPQ)
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨a, b, r, a1, b1⟩ _ hne ⟨a', b', r', a1', b1'⟩ _ hne' heq
    obtain ⟨⟨h1, h2⟩, _⟩ := ite_ne_zero_cond F hne
    obtain ⟨⟨h1', h2'⟩, _⟩ := ite_ne_zero_cond F hne'
    dsimp only at h1 h2 h1' h2'
    simp only [Prod.mk.injEq] at heq ⊢
    omega
  · rintro ⟨a1, B, c, e, r⟩ hmem hne
    obtain ⟨hrB, hv⟩ := ite_ne_zero_cond F hne
    dsimp only at hrB hv
    have hw : ((r.factorial * B.choose r * c.choose r : Nat) : F.Carrier) ≠ 0 := right_ne_zero_of_mul hv
    have hrc : r ≤ c := by
      by_contra hc
      apply hw
      rw [Nat.choose_eq_zero_of_lt (show c < r by omega), Nat.mul_zero, Nat.cast_zero]
    obtain ⟨hma1, hmB, hmc, hme, hmr⟩ : a1 < P.bound ∧ B < P.bound ∧ c < Q.bound ∧ e < Q.bound ∧
        r < P.bound := by simpa using hmem
    refine ⟨(a1 + (c - r), B - r + e, r, a1, B - r), ?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · intro h0
      apply hne
      rw [if_pos hrB]
      have hcond : a1 ≤ a1 + (c - r) ∧ B - r ≤ B - r + e := by omega
      rw [if_pos hcond] at h0
      have e1 : B - r + r = B := by omega
      have e2 : a1 + (c - r) - a1 + r = c := by omega
      have e3 : B - r + e - (B - r) = e := by omega
      rw [e1, e2, e3] at h0
      rw [← h0]
      dsimp only
      rw [mul_comm (P.coeff a1 B * Q.coeff c e)]
    · dsimp only
      simp only [Prod.mk.injEq]
      refine ⟨trivial, ?_, ?_, ?_, trivial⟩ <;> omega
  · rintro ⟨a, b, r, a1, b1⟩ _ hne
    obtain ⟨⟨h1, h2⟩, _⟩ := ite_ne_zero_cond F hne
    dsimp only at h1 h2 ⊢
    rw [if_pos ⟨h1, h2⟩, if_pos (by omega : r ≤ b1 + r)]
    have e1 : a1 + (a - a1 + r - r) = a := by omega
    have e2 : b1 + r - r + (b - b1) = b := by omega
    rw [e1, e2]
    congr 2
    rw [Nat.add_comm b1 r]
    ring

end evmul

end OMA.S_mo_269864

namespace OMA.S_mo_269864

open Polynomial Finset

section opmodel
variable (F : CharZeroField.{u})

noncomputable def xop : Module.End F.Carrier (ℤ → F.Carrier) where
  toFun u n := (n : F.Carrier) * u (n - 1)
  map_add' u v := by funext n; simp only [Pi.add_apply]; ring
  map_smul' c u := by funext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def dop : Module.End F.Carrier (ℤ → F.Carrier) where
  toFun u n := u (n + 1)
  map_add' u v := rfl
  map_smul' c u := rfl

theorem xop_apply (u : ℤ → F.Carrier) (n : ℤ) : xop F u n = (n : F.Carrier) * u (n - 1) := rfl
theorem dop_apply (u : ℤ → F.Carrier) (n : ℤ) : dop F u n = u (n + 1) := rfl

theorem rel0 : dop F * xop F = xop F * dop F + 1 := by
  apply LinearMap.ext; intro u; funext n
  show ((n + 1 : ℤ) : F.Carrier) * u (n + 1 - 1) = (n : F.Carrier) * u (n - 1 + 1) + u n
  simp only [add_sub_cancel_right, sub_add_cancel]
  push_cast; ring

noncomputable def ff (n : ℤ) (a : ℕ) : F.Carrier := (descPochhammer F.Carrier a).eval (n : F.Carrier)

theorem ff_succ (n : ℤ) (a : ℕ) : ff F n (a + 1) = (n : F.Carrier) * ff F (n - 1) a := by
  unfold ff
  rw [descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_X, eval_one]
  push_cast; ring_nf

theorem xpow_apply (a : ℕ) (u : ℤ → F.Carrier) (n : ℤ) :
    (xop F ^ a) u n = ff F n a * u (n - a) := by
  induction a generalizing u n with
  | zero => simp [ff]
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, xop_apply, ih, ff_succ]
    rw [mul_assoc]; congr 2; push_cast; ring

theorem dpow_apply (b : ℕ) (u : ℤ → F.Carrier) (n : ℤ) : (dop F ^ b) u n = u (n + b) := by
  induction b generalizing u n with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', Module.End.mul_apply, dop_apply, ih]; congr 1; push_cast; ring

theorem term_apply (c : F.Carrier) (a b : ℕ) (u : ℤ → F.Carrier) (n : ℤ) :
    (algebraMap F.Carrier (Module.End F.Carrier (ℤ → F.Carrier)) c * (xop F ^ a * dop F ^ b)) u n =
      c * (ff F n a * u (n + b - a)) := by
  rw [Module.End.mul_apply, Module.algebraMap_end_apply, Module.End.mul_apply, Pi.smul_apply,
    xpow_apply, dpow_apply, smul_eq_mul]
  congr 3; ring

noncomputable abbrev iota (P : Weyl1 F) : Module.End F.Carrier (ℤ → F.Carrier) := ev F (xop F) (dop F) P

theorem iota_apply (P : Weyl1 F) (u : ℤ → F.Carrier) (n : ℤ) :
    iota F P u n = ∑ a ∈ range P.bound, ∑ b ∈ range P.bound, P.coeff a b * (ff F n a * u (n + b - a)) := by
  unfold iota ev
  rw [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro a _
  rw [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro b _
  exact term_apply F _ a b u n

noncomputable def dl (j : ℤ) : ℤ → F.Carrier := fun n => if n = j then 1 else 0

noncomputable def sym (P : Weyl1 F) (k : ℤ) : F.Carrier[X] :=
  ∑ a ∈ range P.bound, ∑ b ∈ range P.bound,
    if (b : ℤ) - a = k then C (P.coeff a b) * descPochhammer F.Carrier a else 0

theorem sym_eval (P : Weyl1 F) (k : ℤ) (r : F.Carrier) : (sym F P k).eval r =
    ∑ a ∈ range P.bound, ∑ b ∈ range P.bound,
      if (b : ℤ) - a = k then P.coeff a b * (descPochhammer F.Carrier a).eval r else 0 := by
  unfold sym
  rw [eval_finsetSum]; apply Finset.sum_congr rfl; intro a _
  rw [eval_finsetSum]; apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp

theorem symev (P : Weyl1 F) (k n : ℤ) : (sym F P k).eval (n : F.Carrier) = iota F P (dl F (n + k)) n := by
  rw [sym_eval, iota_apply]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  unfold dl ff
  by_cases h : (b : ℤ) - a = k
  · rw [if_pos h, if_pos (by omega)]; ring
  · rw [if_neg h, if_neg (by omega)]; ring

theorem iota_apply_sym (P : Weyl1 F) (u : ℤ → F.Carrier) (n : ℤ) :
    iota F P u n = ∑ i ∈ Icc (-(P.bound : ℤ)) P.bound, (sym F P i).eval (n : F.Carrier) * u (n + i) := by
  rw [iota_apply]
  simp_rw [sym_eval, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b hb
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  rw [if_pos (by simp only [Finset.mem_Icc]; omega)]
  unfold ff
  rw [show n + ((b : ℤ) - a) = n + b - a by ring]; ring

theorem pext (p q : F.Carrier[X]) (h : ∀ n : ℤ, p.eval (n : F.Carrier) = q.eval (n : F.Carrier)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := Set.range (fun n : ℤ => (n : F.Carrier)))
  · rintro _ ⟨n, rfl⟩; exact h n
  · exact Set.infinite_range_of_injective Int.cast_injective

theorem falling_indep (M : ℕ) (c : ℕ → F.Carrier)
    (h : ∀ N : ℕ, ∑ a ∈ range M, c a * (N.descFactorial a : F.Carrier) = 0) : ∀ a < M, c a = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro haM
    have h1 := h a
    rw [Finset.sum_eq_single a] at h1
    · rw [Nat.descFactorial_self] at h1
      have hf : ((a.factorial : ℕ) : F.Carrier) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      exact (mul_eq_zero.mp h1).resolve_right hf
    · intro a' ha' hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih a' hlt (by simpa using ha'), zero_mul]
      · rw [(Nat.descFactorial_eq_zero_iff_lt).mpr hgt, Nat.cast_zero, mul_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr haM) hn

theorem sym_eq_N (P : Weyl1 F) (k : ℤ) (N : ℕ) (hN : P.bound ≤ N) (r : F.Carrier) : (sym F P k).eval r =
    ∑ a ∈ range N, ∑ b ∈ range N,
      if (b : ℤ) - a = k then P.coeff a b * (descPochhammer F.Carrier a).eval r else 0 := by
  rw [sym_eval]
  have hsub : Finset.range P.bound ⊆ Finset.range N := Finset.range_subset_range.mpr hN
  rw [Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_subset hsub
    intro b _ hb
    rw [P.zero_above a b (Or.inr (by simpa using hb))]
    simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    rw [P.zero_above a b (Or.inl (by simpa using ha))]
    simp

theorem coeff_eq_of_sym (P Q : Weyl1 F) (k : ℤ)
    (h : ∀ N : ℕ, (sym F P k).eval (N : F.Carrier) = (sym F Q k).eval (N : F.Carrier)) :
    ∀ a b : ℕ, (b : ℤ) - a = k → P.coeff a b = Q.coeff a b := by
  set M := max P.bound Q.bound with hM
  have key := falling_indep F M (fun a => ∑ b ∈ range M, if (b : ℤ) - a = k then P.coeff a b - Q.coeff a b else 0)
    (by
      intro N
      have h1 := h N
      rw [sym_eq_N F P k M (le_max_left _ _), sym_eq_N F Q k M (le_max_right _ _),
        ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
      refine Eq.trans ?_ h1
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _
      rw [descPochhammer_eval_eq_descFactorial]
      split_ifs <;> ring)
  intro a b hab
  by_cases hin : a < M ∧ b < M
  · have h2 : (∑ b ∈ range M, if (b:ℤ) - a = k then P.coeff a b - Q.coeff a b else 0) = 0 := key a hin.1
    rw [Finset.sum_eq_single b] at h2
    · rw [if_pos hab] at h2; exact sub_eq_zero.mp h2
    · intro b' _ hb'
      rw [if_neg (by omega)]
    · intro hb; exact absurd (Finset.mem_range.mpr hin.2) hb
  · rw [not_and_or] at hin
    rcases hin with ha | hb
    · rw [P.zero_above a b (Or.inl (by omega)), Q.zero_above a b (Or.inl (by omega))]
    · rw [P.zero_above a b (Or.inr (by omega)), Q.zero_above a b (Or.inr (by omega))]

theorem equiv_of_sym (P Q : Weyl1 F) (h : ∀ k, sym F P k = sym F Q k) : P.equiv Q := by
  intro a b
  exact coeff_eq_of_sym F P Q ((b : ℤ) - a) (fun N => by rw [h]) a b rfl

theorem sym_of_iota (P Q : Weyl1 F) (h : iota F P = iota F Q) (k : ℤ) : sym F P k = sym F Q k :=
  pext F _ _ (fun n => by rw [symev, symev, h])

theorem faith (P Q : Weyl1 F) (h : iota F P = iota F Q) : P.equiv Q :=
  equiv_of_sym F P Q (sym_of_iota F P Q h)

end opmodel

end OMA.S_mo_269864

namespace OMA.S_mo_269864

open Polynomial Finset

section polysec
variable (F : CharZeroField.{u})

noncomputable def toPoly (p : Poly F) : F.Carrier[X] := ∑ i ∈ range p.bound, monomial i (p.coeff i)

theorem toPoly_coeff (p : Poly F) (k : ℕ) : (toPoly F p).coeff k = p.coeff k := by
  unfold toPoly
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [p.zero_above k (by omega)]; rfl

theorem equiv_iff_toPoly (p q : Poly F) : p.equiv q ↔ toPoly F p = toPoly F q :=
  ⟨fun h => Polynomial.ext (fun k => by rw [toPoly_coeff, toPoly_coeff, h k]),
   fun h k => by rw [← toPoly_coeff, h, toPoly_coeff]⟩

noncomputable def ofPoly (g : F.Carrier[X]) : Poly F where
  coeff := g.coeff
  bound := g.natDegree + 1
  zero_above := fun _ hk => coeff_eq_zero_of_natDegree_lt (by omega)

theorem toPoly_ofPoly (g : F.Carrier[X]) : toPoly F (ofPoly F g) = g :=
  Polynomial.ext fun k => by rw [toPoly_coeff]; rfl

theorem toPoly_add (p q : Poly F) : toPoly F (Poly.add p q) = toPoly F p + toPoly F q :=
  Polynomial.ext fun k => by rw [coeff_add, toPoly_coeff, toPoly_coeff, toPoly_coeff]; rfl

theorem toPoly_scale (c : F.Carrier) (p : Poly F) : toPoly F (Poly.scale c p) = C c * toPoly F p :=
  Polynomial.ext fun k => by rw [coeff_C_mul, toPoly_coeff, toPoly_coeff]; rfl

theorem toPoly_mul (p q : Poly F) : toPoly F (Poly.mul p q) = toPoly F p * toPoly F q := by
  apply Polynomial.ext; intro k
  rw [toPoly_coeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  show fieldSum F (k + 1) _ = _
  rw [f_fieldSum]
  apply Finset.sum_congr rfl; intro j _
  rw [toPoly_coeff, toPoly_coeff]; rfl

theorem toPoly_const (c : F.Carrier) : toPoly F (Poly.const F c) = C c := by
  apply Polynomial.ext; intro k
  rw [toPoly_coeff, coeff_C]
  show (if k = 0 then c else F.zero) = _
  rfl

theorem toPoly_linear (c0 c1 : F.Carrier) : toPoly F (Poly.linear F c0 c1) = C c0 + C c1 * X := by
  apply Polynomial.ext; intro k
  rw [toPoly_coeff, coeff_add, coeff_C, coeff_C_mul_X]
  show (if k = 0 then c0 else if k = 1 then c1 else F.zero) = _
  rcases k with _ | _ | k <;> simp

theorem toPoly_pow (p : Poly F) (n : ℕ) : toPoly F (Poly.pow p n) = toPoly F p ^ n := by
  induction n with
  | zero => show toPoly F (Poly.const F F.one) = _; rw [toPoly_const, pow_zero]; rfl
  | succ n ih => show toPoly F (Poly.mul p (Poly.pow p n)) = _; rw [toPoly_mul, ih, pow_succ']

theorem toPoly_polySum (n : ℕ) (f : ℕ → Poly F) : toPoly F (polySum F n f) = ∑ i ∈ range n, toPoly F (f i) := by
  induction n with
  | zero => show toPoly F (Poly.const F F.zero) = _; rw [toPoly_const]; simp
  | succ n ih => show toPoly F (Poly.add (polySum F n f) (f n)) = _; rw [toPoly_add, ih, Finset.sum_range_succ]

theorem toPoly_subst (p : Poly F) (c0 c1 : F.Carrier) :
    toPoly F (p.substAffine c0 c1) = (toPoly F p).comp (C c0 + C c1 * X) := by
  unfold Poly.substAffine
  rw [toPoly_polySum]
  conv_rhs => rw [toPoly, Polynomial.comp, eval₂_finsetSum]
  apply Finset.sum_congr rfl; intro k _
  rw [toPoly_scale, toPoly_pow, toPoly_linear, eval₂_monomial]

theorem toPoly_flip (p : Poly F) (d : ℕ) (s : ℤ) :
    toPoly F (p.flipShift d s) = C ((-1) ^ d) * (toPoly F p).comp (C (s : F.Carrier) + C (-1) * X) := by
  unfold Poly.flipShift
  rw [toPoly_scale, toPoly_subst]
  simp

theorem eval_toPoly (p : Poly F) (c : F.Carrier) : p.eval c = (toPoly F p).eval c := by
  unfold Poly.eval toPoly
  rw [f_fieldSum, eval_finsetSum]
  apply Finset.sum_congr rfl; intro k _
  rw [eval_monomial, f_mul, f_fieldPow]

end polysec

section evbasic
variable (F : CharZeroField.{u}) {R : Type*} [Ring R] [Algebra F.Carrier R]

theorem ev_zero (x d : R) : ev F x d (Weyl1.zero F) = 0 := by
  unfold ev; rfl

theorem ev_one (x d : R) : ev F x d (Weyl1.one F) = 1 := by
  unfold ev; simp [Finset.sum_range_succ, Weyl1.one]

theorem ev_X (x d : R) : ev F x d (Weyl1.X F) = x := by
  unfold ev; simp [Finset.sum_range_succ, Weyl1.X]

theorem ev_D (x d : R) : ev F x d (Weyl1.D F) = d := by
  unfold ev; simp [Finset.sum_range_succ, Weyl1.D]

theorem ev_euler (x d : R) : ev F x d (Weyl1.euler F) = x * d := by
  unfold ev; simp [Finset.sum_range_succ, Weyl1.euler]

theorem ev_pow (x d : R) (hxd : d * x = x * d + 1) (P : Weyl1 F) (n : ℕ) :
    ev F x d (Weyl1.pow P n) = ev F x d P ^ n := by
  induction n with
  | zero => show ev F x d (Weyl1.one F) = _; rw [ev_one, pow_zero]
  | succ n ih => show ev F x d (Weyl1.mul P (Weyl1.pow P n)) = _; rw [ev_mul F x d hxd, ih, pow_succ']

theorem ev_wsum (x d : R) (n : ℕ) (f : ℕ → Weyl1 F) :
    ev F x d (weyl1Sum F n f) = ∑ i ∈ range n, ev F x d (f i) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact ev_zero F x d
  | succ n ih => show ev F x d (Weyl1.add (weyl1Sum F n f) (f n)) = _; rw [ev_add, ih, Finset.sum_range_succ]

theorem ev_evalEuler (x d : R) (hxd : d * x = x * d + 1) (p : Poly F) :
    ev F x d (Weyl1.evalEuler p) = aeval (x * d) (toPoly F p) := by
  unfold Weyl1.evalEuler toPoly
  rw [ev_wsum, map_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [ev_scale, ev_pow F x d hxd, ev_euler, aeval_monomial]

end evbasic

section tausec
variable (F : CharZeroField.{u}) {R : Type*} [Ring R] [Algebra F.Carrier R]

theorem ev_tau_lhs (x d : R) (P : Weyl1 F) :
    ev F x d P.tau = ∑ t ∈ range P.bound ×ˢ (range P.bound ×ˢ range (P.bound + 1)),
      algebraMap F.Carrier R ((-1) ^ (t.2.1 + t.2.2) *
        ((t.2.2.factorial * (t.1 + t.2.2).choose t.2.2 * (t.2.1 + t.2.2).choose t.2.2 : ℕ) : F.Carrier) *
          P.coeff (t.1 + t.2.2) (t.2.1 + t.2.2)) * (x ^ t.1 * d ^ t.2.1) := by
  simp only [Finset.sum_product]
  unfold ev
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  show algebraMap F.Carrier R (fieldSum F (P.bound + 1) _) * _ = _
  rw [f_fieldSum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r _
  simp only [f_mul, f_negOnePow, f_castNat, fact_eq, choose_eq]

theorem ev_tau_rhs (x d : R) (hxd : d * x = x * d + 1) (P : Weyl1 F) :
    ∑ A ∈ range P.bound, ∑ B ∈ range P.bound, algebraMap F.Carrier R (P.coeff A B) * ((-d) ^ B * x ^ A) =
    ∑ t ∈ range P.bound ×ˢ (range P.bound ×ˢ range (P.bound + 1)),
      if t.2.2 ≤ t.2.1 then
        algebraMap F.Carrier R ((-1) ^ t.2.1 *
          ((t.2.2.factorial * t.2.1.choose t.2.2 * t.1.choose t.2.2 : ℕ) : F.Carrier) * P.coeff t.1 t.2.1) *
          (x ^ (t.1 - t.2.2) * d ^ (t.2.1 - t.2.2))
      else 0 := by
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl; intro A _
  apply Finset.sum_congr rfl; intro B hB
  have hBlt := Finset.mem_range.mp hB
  rw [neg_pow, mul_assoc, normal_order x d hxd B A, Finset.mul_sum, Finset.mul_sum]
  have hsub : range (B + 1) ⊆ range (P.bound + 1) := Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl; intro r hr
    have hrB : r ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [if_pos hrB]
    have e1 : ((-1 : R) ^ B) = algebraMap F.Carrier R ((-1) ^ B) := by simp
    have e2 : (((r.factorial * B.choose r * A.choose r : ℕ)) : R) =
        algebraMap F.Carrier R ((r.factorial * B.choose r * A.choose r : ℕ) : F.Carrier) := by simp
    rw [e1, e2, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, mul_assoc]
    congr 2; ring
  · intro r _ hr
    have : ¬ r ≤ B := by simp at hr; omega
    rw [if_neg this]

theorem ev_tau (x d : R) (hxd : d * x = x * d + 1) (P : Weyl1 F) :
    ev F x d P.tau =
      ∑ A ∈ range P.bound, ∑ B ∈ range P.bound, algebraMap F.Carrier R (P.coeff A B) * ((-d) ^ B * x ^ A) := by
  rw [ev_tau_lhs, ev_tau_rhs F x d hxd]
  apply Finset.sum_bij_ne_zero (fun t _ _ => (t.1 + t.2.2, t.2.1 + t.2.2, t.2.2))
  · rintro ⟨a, b, r⟩ hmem hne
    have hv := left_ne_zero_of_mul hne
    have hv2 : P.coeff (a + r) (b + r) ≠ 0 := by
      intro h0; apply hv; dsimp only; rw [h0, mul_zero, map_zero]
    have hP := coeff_ne_zero_lt F P _ _ hv2
    simp only [Finset.mem_product, Finset.mem_range] at hmem ⊢
    omega
  · rintro ⟨a, b, r⟩ _ _ ⟨a', b', r'⟩ _ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    omega
  · rintro ⟨A, B, r⟩ hmem hne
    obtain ⟨hrB, hv⟩ := ite_ne_zero_cond F hne
    dsimp only at hrB hv
    have hw : ((r.factorial * B.choose r * A.choose r : ℕ) : F.Carrier) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hv)
    have hrA : r ≤ A := by
      by_contra hc
      apply hw
      rw [Nat.choose_eq_zero_of_lt (show A < r by omega), Nat.mul_zero, Nat.cast_zero]
    obtain ⟨hmA, hmB, hmr⟩ : A < P.bound ∧ B < P.bound ∧ r < P.bound + 1 := by simpa using hmem
    refine ⟨(A - r, B - r, r), ?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · intro h0
      apply hne
      rw [if_pos hrB]
      have e1 : A - r + r = A := by omega
      have e2 : B - r + r = B := by omega
      dsimp only at h0
      rw [e1, e2] at h0
      rw [← h0]
      dsimp only
      congr 2
      push_cast; ring
    · simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, trivial⟩ <;> omega
  · rintro ⟨a, b, r⟩ _ _
    dsimp only
    rw [if_pos (by omega : r ≤ b + r)]
    have e1 : a + r - r = a := by omega
    have e2 : b + r - r = b := by omega
    rw [e1, e2]
    congr 2
    push_cast; ring

end tausec

end OMA.S_mo_269864

namespace OMA.S_mo_269864

open Polynomial Finset

section r0
variable (F : CharZeroField.{u})

theorem iota_mul (P Q : Weyl1 F) : iota F (Weyl1.mul P Q) = iota F P * iota F Q :=
  ev_mul F _ _ (rel0 F) P Q

theorem rel_op : MulOpposite.op (-dop F) * MulOpposite.op (xop F) =
    MulOpposite.op (xop F) * MulOpposite.op (-dop F) + 1 := by
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_add]
  congr 1
  apply LinearMap.ext; intro u; funext n
  show (n : F.Carrier) * (-(u (n - 1 + 1))) = -(((n + 1 : ℤ) : F.Carrier) * u (n + 1 - 1)) + u n
  simp only [sub_add_cancel, add_sub_cancel_right]; push_cast; ring

theorem op_sum' {ι : Type*} (s : Finset ι) (f : ι → Module.End F.Carrier (ℤ → F.Carrier)) :
    MulOpposite.op (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.op (f i) :=
  map_sum (MulOpposite.opAddEquiv) f s

theorem evop_eq (P : Weyl1 F) :
    ev F (MulOpposite.op (xop F)) (MulOpposite.op (-dop F)) P = MulOpposite.op (iota F P.tau) := by
  show _ = MulOpposite.op (ev F (xop F) (dop F) P.tau)
  rw [ev_tau F (xop F) (dop F) (rel0 F) P]
  unfold ev
  rw [op_sum']; apply Finset.sum_congr rfl; intro A _
  rw [op_sum']; apply Finset.sum_congr rfl; intro B _
  rw [MulOpposite.algebraMap_apply, ← MulOpposite.op_pow, ← MulOpposite.op_pow, ← MulOpposite.op_mul,
    ← MulOpposite.op_mul]
  congr 1
  exact (Algebra.commutes _ _).symm

theorem iota_tau_mul (P Q : Weyl1 F) : iota F (Weyl1.mul P Q).tau = iota F Q.tau * iota F P.tau := by
  apply MulOpposite.op_injective
  rw [← evop_eq, ev_mul F _ _ (rel_op F), evop_eq, evop_eq, MulOpposite.op_mul]

theorem iota_tau_add (P Q : Weyl1 F) : iota F (Weyl1.add P Q).tau = iota F P.tau + iota F Q.tau := by
  apply MulOpposite.op_injective
  rw [← evop_eq, ev_add, evop_eq, evop_eq, MulOpposite.op_add]

theorem iota_tau_neg (P : Weyl1 F) : iota F (Weyl1.neg P).tau = - iota F P.tau := by
  apply MulOpposite.op_injective
  rw [← evop_eq, ev_neg, evop_eq, MulOpposite.op_neg]

theorem iota_tau_congr (P Q : Weyl1 F) (h : P.equiv Q) : iota F P.tau = iota F Q.tau := by
  apply MulOpposite.op_injective
  rw [← evop_eq, ← evop_eq, ev_equiv F _ _ P Q h]

theorem theta_apply (u : ℤ → F.Carrier) (n : ℤ) : (xop F * dop F) u n = (n : F.Carrier) * u n := by
  show (n : F.Carrier) * u (n - 1 + 1) = _
  rw [sub_add_cancel]

theorem aeval_theta_apply (g : F.Carrier[X]) : ∀ (u : ℤ → F.Carrier) (n : ℤ),
    (aeval (xop F * dop F) g) u n = g.eval (n : F.Carrier) * u n := by
  induction g using Polynomial.induction_on with
  | C a =>
    intro u n
    rw [aeval_C, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, eval_C]
  | add p q hp hq =>
    intro u n
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, eval_add, add_mul]
  | monomial k a ih =>
    intro u n
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, ih, aeval_X, theta_apply]
    simp only [eval_mul, eval_X, eval_C, eval_pow]
    ring

theorem iota_E_apply (p : Poly F) (u : ℤ → F.Carrier) (n : ℤ) :
    iota F (Weyl1.evalEuler p) u n = (toPoly F p).eval (n : F.Carrier) * u n := by
  rw [show iota F (Weyl1.evalEuler p) = aeval (xop F * dop F) (toPoly F p) from ev_evalEuler F _ _ (rel0 F) p]
  exact aeval_theta_apply F _ u n

theorem sym_E (p : Poly F) (k : ℤ) : sym F (Weyl1.evalEuler p) k = if k = 0 then toPoly F p else 0 := by
  apply pext; intro n
  rw [symev, iota_E_apply]
  unfold dl
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk, if_neg (by omega)]; simp

theorem negdpow_apply (B : ℕ) (u : ℤ → F.Carrier) (n : ℤ) : ((-dop F) ^ B) u n = (-1) ^ B * u (n + B) := by
  induction B generalizing u n with
  | zero => simp
  | succ B ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, dop_apply, ih, pow_succ]
    rw [show n + 1 + (B : ℤ) = n + ((B + 1 : ℕ) : ℤ) by push_cast; ring]
    ring

theorem iota_tau_apply (P : Weyl1 F) (u : ℤ → F.Carrier) (n : ℤ) :
    iota F P.tau u n = ∑ A ∈ range P.bound, ∑ B ∈ range P.bound,
      P.coeff A B * ((-1) ^ B * (ff F (n + B) A * u (n + B - A))) := by
  show ev F (xop F) (dop F) P.tau u n = _
  rw [ev_tau F (xop F) (dop F) (rel0 F) P]
  rw [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro A _
  rw [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro B _
  rw [Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply,
    negdpow_apply, xpow_apply]

theorem ff_neg (z : ℤ) (A : ℕ) :
    ff F z A = (-1) ^ A * (descPochhammer F.Carrier A).eval ((((A : ℤ) - 1 - z : ℤ)) : F.Carrier) := by
  unfold ff
  rw [descPochhammer_eval_eq_ascPochhammer, ← ascPochhammer_eval_neg_eq_descPochhammer]
  congr 1; push_cast; ring

theorem sign_lemma (A B : ℕ) (k : ℤ) (h : (B : ℤ) - A = k) :
    ((-1 : F.Carrier) ^ B * (-1) ^ A) = (-1) ^ k.natAbs := by
  rw [← pow_add]
  rcases Int.natAbs_eq k with hk | hk
  · have : B + A = k.natAbs + 2 * A := by omega
    rw [this, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  · have : B + A = k.natAbs + 2 * B := by omega
    rw [this, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem sym_tau_eval (P : Weyl1 F) (k n : ℤ) :
    (sym F P.tau k).eval (n : F.Carrier) =
      (-1) ^ k.natAbs * (sym F P k).eval (((-n - k - 1 : ℤ)) : F.Carrier) := by
  rw [symev, iota_tau_apply, sym_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro B _
  unfold dl
  by_cases h : (B : ℤ) - A = k
  · rw [if_pos h, if_pos (by omega), ff_neg, ← sign_lemma F A B k h]
    rw [show ((A : ℤ) - 1 - (n + B) : ℤ) = -n - k - 1 by omega]
    ring
  · rw [if_neg h, if_neg (by omega)]; ring

theorem sym_tau (P : Weyl1 F) (k : ℤ) :
    sym F P.tau k = C ((-1) ^ k.natAbs) * (sym F P k).comp (-X - C ((k : F.Carrier) + 1)) := by
  apply pext; intro n
  rw [sym_tau_eval, eval_mul, eval_C, eval_comp]
  congr 2
  simp only [eval_sub, eval_neg, eval_X, eval_C]
  push_cast; ring

theorem tau_tau_equiv (P : Weyl1 F) : P.tau.tau.equiv P := by
  apply equiv_of_sym; intro k
  have hq : (-X - C ((k : F.Carrier) + 1)).comp (-X - C ((k : F.Carrier) + 1)) = (X : F.Carrier[X]) := by
    simp only [sub_comp, neg_comp, X_comp, C_comp]; ring
  rw [sym_tau, sym_tau, mul_comp, C_comp, comp_assoc, hq, comp_X, ← mul_assoc, ← C_mul, ← mul_pow]
  all_goals norm_num

theorem tau_inV (P : Weyl1 F) (k : ℤ) (h : P.inV k) : P.tau.inV k := by
  intro a b hab
  have hs : (∑ r ∈ range (P.bound + 1), F.mul (F.mul (F.negOnePow (b + r))
      (F.castNat (fact r * choose (a + r) r * choose (b + r) r))) (P.coeff (a + r) (b + r))) ≠ 0 := by
    rw [← f_fieldSum]; exact hab
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hP : P.coeff (a + r) (b + r) ≠ F.zero := right_ne_zero_of_mul hr
  have := h _ _ hP
  push_cast at this; omega

theorem tau_hasVDeg (P : Weyl1 F) (m : ℤ) (h : P.hasVDeg m) : P.tau.hasVDeg m := by
  refine ⟨tau_inV F P m h.1, ?_⟩
  by_contra hc
  push Not at hc
  have h1 : P.tau.inV (m - 1) := fun a b hab => by
    have := tau_inV F P m h.1 a b hab; have := hc a b hab; omega
  have h2 := tau_inV F P.tau (m - 1) h1
  obtain ⟨a, b, hab, hm⟩ := h.2
  have := h2 a b (by rw [tau_tau_equiv F P a b]; exact hab)
  omega

theorem sym_mul_eval (Q P : Weyl1 F) (k n : ℤ) :
    (sym F (Weyl1.mul Q P) k).eval (n : F.Carrier) =
      ∑ i ∈ Icc (-(Q.bound : ℤ)) Q.bound,
        (sym F Q i).eval (n : F.Carrier) * (sym F P (k - i)).eval (((n + i : ℤ)) : F.Carrier) := by
  rw [symev, iota_mul, Module.End.mul_apply, iota_apply_sym]
  apply Finset.sum_congr rfl; intro i _
  rw [symev F P (k - i) (n + i), show n + i + (k - i) = n + k by ring]

theorem sym_out (P : Weyl1 F) (k : ℤ) (hk : k ∉ Icc (-(P.bound : ℤ)) P.bound) : sym F P k = 0 := by
  unfold sym; apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro b hb
  rw [if_neg]
  simp only [Finset.mem_Icc, Finset.mem_range, not_and_or, not_le] at ha hb hk
  omega

theorem sym_zero (k : ℤ) : sym F (Weyl1.zero F) k = 0 := by
  unfold sym; rfl

def IsTop (P : Weyl1 F) (t : ℤ) : Prop := sym F P t ≠ 0 ∧ ∀ i, t < i → sym F P i = 0

open Classical in
theorem exists_top (P : Weyl1 F) (h : ¬ P.equiv (Weyl1.zero F)) : ∃ t, IsTop F P t := by
  set S := (Icc (-(P.bound : ℤ)) P.bound).filter (fun i => sym F P i ≠ 0) with hSdef
  by_cases hS : S.Nonempty
  · refine ⟨S.max' hS, (Finset.mem_filter.mp (S.max'_mem hS)).2, ?_⟩
    intro i hi
    by_contra hne
    by_cases hin : i ∈ Icc (-(P.bound : ℤ)) P.bound
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hin, hne⟩
      have := S.le_max' i hiS; omega
    · exact hne (sym_out F P i hin)
  · exfalso; apply h
    apply equiv_of_sym; intro k
    rw [sym_zero]
    by_contra hne
    by_cases hin : k ∈ Icc (-(P.bound : ℤ)) P.bound
    · exact hS ⟨k, Finset.mem_filter.mpr ⟨hin, hne⟩⟩
    · exact hne (sym_out F P k hin)

theorem top_of_hasVDeg (P : Weyl1 F) (m : ℤ) (h : P.hasVDeg m) : IsTop F P m := by
  refine ⟨?_, ?_⟩
  · intro h0
    obtain ⟨a, b, hab, hm⟩ := h.2
    exact hab (coeff_eq_of_sym F P (Weyl1.zero F) m (fun N => by rw [h0, sym_zero]) a b hm)
  · intro i hi
    unfold sym; apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
    split_ifs with hb
    · have : P.coeff a b = 0 := by
        by_contra hne; have := h.1 a b hne; omega
      rw [this, map_zero, zero_mul]
    · rfl

theorem top_mul (Q P : Weyl1 F) (n m : ℤ) (hQ : IsTop F Q n) (hP : IsTop F P m) :
    sym F (Weyl1.mul Q P) (n + m) = sym F Q n * (sym F P m).comp (X + C (n : F.Carrier)) ∧
    (∀ i, n + m < i → sym F (Weyl1.mul Q P) i = 0) := by
  constructor
  · apply pext; intro z
    rw [sym_mul_eval, Finset.sum_eq_single n]
    · rw [show n + m - n = m by ring, eval_mul, eval_comp, eval_add, eval_X, eval_C]; push_cast; ring
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with h1 | h1
      · rw [hP.2 (n + m - i) (by omega), eval_zero, mul_zero]
      · rw [hQ.2 i h1, eval_zero, zero_mul]
    · intro hn
      rw [sym_out F Q n hn, eval_zero, zero_mul]
  · intro i hi
    apply pext; intro z
    rw [sym_mul_eval, eval_zero]
    apply Finset.sum_eq_zero; intro j _
    by_cases hj : j ≤ n
    · rw [hP.2 (i - j) (by omega), eval_zero, mul_zero]
    · rw [hQ.2 j (by omega), eval_zero, zero_mul]

theorem sym_congr (P Q : Weyl1 F) (h : P.equiv Q) (k : ℤ) : sym F P k = sym F Q k :=
  sym_of_iota F P Q (ev_equiv F _ _ P Q h) k

theorem noZeroDiv (P Q : Weyl1 F) (h : (Weyl1.mul P Q).equiv (Weyl1.zero F)) :
    P.equiv (Weyl1.zero F) ∨ Q.equiv (Weyl1.zero F) := by
  by_contra hc
  push Not at hc
  obtain ⟨n, hn⟩ := exists_top F P hc.1
  obtain ⟨m, hm⟩ := exists_top F Q hc.2
  obtain ⟨h1, _⟩ := top_mul F P Q n m hn hm
  rw [sym_congr F _ _ h, sym_zero] at h1
  rcases mul_eq_zero.mp h1.symm with h2 | h2
  · exact hn.1 h2
  · exact hm.1 (comp_X_add_C_eq_zero_iff.mp h2)

end r0

end OMA.S_mo_269864

namespace OMA.S_mo_269864

open Polynomial Finset

section bfun
variable (F : CharZeroField.{u})

theorem sym_add (A B : Weyl1 F) (k : ℤ) : sym F (Weyl1.add A B) k = sym F A k + sym F B k := by
  apply pext; intro n
  rw [eval_add, symev, symev, symev]
  show ev F (xop F) (dop F) (Weyl1.add A B) _ _ = _
  rw [ev_add]; rfl

theorem sym_neg (A : Weyl1 F) (k : ℤ) : sym F (Weyl1.neg A) k = - sym F A k := by
  apply pext; intro n
  rw [eval_neg, symev, symev]
  show ev F (xop F) (dop F) (Weyl1.neg A) _ _ = _
  rw [ev_neg]; rfl

theorem sym_inV (R : Weyl1 F) (j : ℤ) (h : R.inV j) (i : ℤ) (hi : j < i) : sym F R i = 0 := by
  unfold sym; apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
  split_ifs with hb
  · have : R.coeff a b = 0 := by
      by_contra hne; have := h a b hne; omega
    rw [this, map_zero, zero_mul]
  · rfl

theorem inV_of_sym (R : Weyl1 F) (h : ∀ k : ℤ, 0 ≤ k → sym F R k = 0) : R.inV (-1) := by
  intro a b hab
  by_contra hc
  apply hab
  exact coeff_eq_of_sym F R (Weyl1.zero F) ((b : ℤ) - a)
    (fun N => by rw [h _ (by omega), sym_zero]) a b rfl

noncomputable def Fm (m : ℤ) : F.Carrier[X] := if 0 < m then descPochhammer F.Carrier m.toNat else 1

noncomputable def Gf (P : Weyl1 F) (m : ℤ) : F.Carrier[X] :=
  (sym F P m).comp (X + C (((-m : ℤ)) : F.Carrier)) * Fm F m

theorem dvd_sym_neg (Q : Weyl1 F) (m : ℤ) (hm : 0 < m) : descPochhammer F.Carrier m.toNat ∣ sym F Q (-m) := by
  unfold sym
  apply Finset.dvd_sum; intro a _
  apply Finset.dvd_sum; intro b _
  split_ifs with hb
  · apply Dvd.dvd.mul_left
    have hle : m.toNat ≤ a := by omega
    rw [← Nat.add_sub_cancel' hle, ← descPochhammer_mul]
    exact dvd_mul_right _ _
  · exact dvd_zero _

theorem iota_zero_of_equiv (Q : Weyl1 F) (h : Q.equiv (Weyl1.zero F)) : iota F Q = 0 := by
  rw [show iota F Q = iota F (Weyl1.zero F) from ev_equiv F _ _ Q _ h]; exact ev_zero F _ _

theorem char_fwd (P : Weyl1 F) (m : ℤ) (hP : IsTop F P m) (b : Poly F) (hb : P.isBFunction b) :
    Gf F P m ∣ toPoly F b := by
  obtain ⟨Q, R, hR, h⟩ := hb
  have hs : ∀ k, sym F (Weyl1.evalEuler b) k = sym F (Weyl1.mul Q P) k + sym F R k := fun k => by
    rw [sym_congr F _ _ h, sym_add]
  have hk : ∀ k : ℤ, 0 ≤ k → sym F (Weyl1.mul Q P) k = if k = 0 then toPoly F b else 0 := by
    intro k hk
    have := hs k
    rw [sym_inV F R (-1) hR k (by omega), add_zero, sym_E] at this
    exact this.symm
  have h0 := hk 0 le_rfl
  rw [if_pos rfl] at h0
  by_cases hQ : Q.equiv (Weyl1.zero F)
  · have : sym F (Weyl1.mul Q P) 0 = 0 := by
      rw [sym_of_iota F _ (Weyl1.zero F) (by rw [iota_mul, iota_zero_of_equiv F Q hQ, zero_mul]; exact (ev_zero F _ _).symm), sym_zero]
    rw [← h0, this]; exact dvd_zero _
  · obtain ⟨n, hn⟩ := exists_top F Q hQ
    obtain ⟨h1, h2⟩ := top_mul F Q P n m hn hP
    rcases lt_trichotomy (n + m) 0 with hlt | heq | hgt
    · rw [← h0, h2 0 hlt]; exact dvd_zero _
    · have hnm : n = -m := by omega
      have h0' : sym F (Weyl1.mul Q P) (n + m) = toPoly F b := by rw [heq]; exact h0
      rw [← h0', h1, Gf, hnm, mul_comm (sym F Q (-m))]
      apply mul_dvd_mul_left
      unfold Fm
      split_ifs with hm
      · exact dvd_sym_neg F Q m hm
      · exact one_dvd _
    · exfalso
      apply hn.1
      have := hk (n + m) (by omega)
      rw [if_neg (by omega), h1] at this
      rcases mul_eq_zero.mp this with h3 | h3
      · exact h3
      · exact absurd (comp_X_add_C_eq_zero_iff.mp h3) hP.1

/-- the operator `q(theta) x^m` (or `q(theta) d^(-m)`) used for the converse direction -/
noncomputable def Qop (q : F.Carrier[X]) (m : ℤ) : Weyl1 F :=
  if 0 < m then Weyl1.mul (Weyl1.evalEuler (ofPoly F q)) (Weyl1.pow (Weyl1.X F) m.toNat)
  else Weyl1.mul (Weyl1.evalEuler (ofPoly F q)) (Weyl1.pow (Weyl1.D F) (-m).toNat)

theorem iota_pow (P : Weyl1 F) (n : ℕ) : iota F (Weyl1.pow P n) = iota F P ^ n := ev_pow F _ _ (rel0 F) P n

theorem Qop_apply (q : F.Carrier[X]) (m : ℤ) (v : ℤ → F.Carrier) (z : ℤ) :
    iota F (Qop F q m) v z = q.eval (z : F.Carrier) * ((Fm F m).eval (z : F.Carrier) * v (z - m)) := by
  unfold Qop Fm
  split_ifs with hm
  · rw [iota_mul, Module.End.mul_apply, iota_E_apply, toPoly_ofPoly, iota_pow,
      show iota F (Weyl1.X F) = xop F from ev_X F _ _, xpow_apply]
    unfold ff
    rw [show ((m.toNat : ℕ) : ℤ) = m by omega]
  · rw [iota_mul, Module.End.mul_apply, iota_E_apply, toPoly_ofPoly, iota_pow,
      show iota F (Weyl1.D F) = dop F from ev_D F _ _, dpow_apply, eval_one, one_mul]
    rw [show (((-m).toNat : ℕ) : ℤ) = -m by omega, sub_eq_add_neg]

theorem QP_eval (q : F.Carrier[X]) (P : Weyl1 F) (m k z : ℤ) :
    (sym F (Weyl1.mul (Qop F q m) P) k).eval (z : F.Carrier) =
      q.eval (z : F.Carrier) * ((Fm F m).eval (z : F.Carrier) *
        (sym F P (k + m)).eval (((z - m : ℤ)) : F.Carrier)) := by
  rw [symev, iota_mul, Module.End.mul_apply, Qop_apply, symev F P (k + m) (z - m),
    show z - m + (k + m) = z + k by ring]

theorem char_bwd (P : Weyl1 F) (m : ℤ) (hP : IsTop F P m) (b : Poly F) (hb : Gf F P m ∣ toPoly F b) :
    P.isBFunction b := by
  obtain ⟨q, hq⟩ := hb
  set Q := Qop F q m
  have hQP : ∀ k : ℤ, 0 ≤ k → sym F (Weyl1.mul Q P) k = if k = 0 then toPoly F b else 0 := by
    intro k hk
    apply pext; intro z
    rw [QP_eval]
    split_ifs with hk0
    · subst hk0
      rw [hq, Gf, eval_mul, eval_mul, eval_comp, eval_add, eval_X, eval_C, zero_add]
      push_cast; ring
    · rw [hP.2 (k + m) (by omega), eval_zero, eval_zero, mul_zero, mul_zero]
  refine ⟨Q, Weyl1.add (Weyl1.evalEuler b) (Weyl1.neg (Weyl1.mul Q P)), ?_, ?_⟩
  · apply inV_of_sym
    intro k hk
    rw [sym_add, sym_neg, sym_E, hQP k hk]
    split_ifs <;> simp
  · apply faith
    show ev F (xop F) (dop F) _ = ev F (xop F) (dop F) _
    rw [ev_add, ev_add, ev_neg]; abel

theorem char_iff (P : Weyl1 F) (m : ℤ) (hP : IsTop F P m) (b : Poly F) :
    P.isBFunction b ↔ Gf F P m ∣ toPoly F b :=
  ⟨char_fwd F P m hP b, char_bwd F P m hP b⟩

end bfun

end OMA.S_mo_269864

namespace OMA.S_mo_269864

open Polynomial Finset

section assemble
variable (F : CharZeroField.{u})

theorem iota_add (P Q : Weyl1 F) : iota F (Weyl1.add P Q) = iota F P + iota F Q := ev_add F _ _ P Q
theorem iota_neg (P : Weyl1 F) : iota F (Weyl1.neg P) = - iota F P := ev_neg F _ _ P
theorem iota_eq (P Q : Weyl1 F) (h : P.equiv Q) : iota F P = iota F Q := ev_equiv F _ _ P Q h
theorem equiv_symm' (P Q : Weyl1 F) (h : P.equiv Q) : Q.equiv P := fun a b => (h a b).symm

theorem Fm_flip (m : ℤ) : (Fm F m).comp (C (((m - 1 : ℤ)) : F.Carrier) - X) =
    C (if 0 < m then (-1 : F.Carrier) ^ m.toNat else 1) * Fm F m := by
  unfold Fm
  split_ifs with hm
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = (t : ℤ) := ⟨m.toNat, by omega⟩
    simp only [Int.toNat_natCast]
    apply pext; intro n
    rw [eval_comp, eval_mul, eval_C]
    simp only [eval_sub, eval_C, eval_X]
    have := ff_neg F n t
    unfold ff at this
    rw [this, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1; push_cast; ring
  · simp

theorem Gf_comp (P : Weyl1 F) (m : ℤ) : (Gf F P m).comp (C (((m - 1 : ℤ)) : F.Carrier) - X) =
    C (if 0 < m then (-1 : F.Carrier) ^ m.toNat else 1) * ((sym F P m).comp (-X - 1) * Fm F m) := by
  unfold Gf
  rw [mul_comp, comp_assoc, Fm_flip]
  have : (X + C (((-m : ℤ)) : F.Carrier)).comp (C (((m - 1 : ℤ)) : F.Carrier) - X) = -X - 1 := by
    simp only [add_comp, sub_comp, neg_comp, one_comp, X_comp, C_comp, Int.cast_sub, Int.cast_neg, Int.cast_one,
      map_sub, map_neg, map_one]
    ring
  rw [this]; ring

theorem Gf_tau (P : Weyl1 F) (m : ℤ) : Gf F P.tau m =
    C ((-1 : F.Carrier) ^ m.natAbs) * ((sym F P m).comp (-X - 1) * Fm F m) := by
  unfold Gf
  rw [sym_tau, mul_comp, C_comp, comp_assoc]
  have : (-X - C ((m : F.Carrier) + 1)).comp (X + C (((-m : ℤ)) : F.Carrier)) = -X - 1 := by
    simp only [add_comp, sub_comp, neg_comp, one_comp, X_comp, C_comp, Int.cast_neg, map_neg, map_add, map_one]
    ring
  rw [this]; ring

noncomputable def qf (m : ℤ) : F.Carrier[X] := C (((m - 1 : ℤ)) : F.Carrier) - X
noncomputable def gM (P : Weyl1 F) (m : ℤ) : F.Carrier[X] := C (Gf F P m).leadingCoeff⁻¹ * Gf F P m
noncomputable def gD (P : Weyl1 F) (m : ℤ) : F.Carrier[X] :=
  C ((-1) ^ (gM F P m).natDegree) * (gM F P m).comp (qf F m)

theorem monic_ofPoly (g : F.Carrier[X]) (d : ℕ) (hg : g.Monic) (hd : g.natDegree = d) :
    (ofPoly F g).isMonicOfDeg d := by
  subst hd
  exact ⟨hg.coeff_natDegree, fun k hk => coeff_eq_zero_of_natDegree_lt hk⟩

theorem dvd_iff_exists (gg : F.Carrier[X]) (b : Poly F) :
    (gg ∣ toPoly F b) ↔ ∃ q : Poly F, b.equiv (Poly.mul q (ofPoly F gg)) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨ofPoly F c, ?_⟩
    rw [equiv_iff_toPoly, toPoly_mul, toPoly_ofPoly, toPoly_ofPoly, hc, mul_comm]
  · rintro ⟨q, hq⟩
    rw [equiv_iff_toPoly, toPoly_mul, toPoly_ofPoly] at hq
    rw [hq]; exact dvd_mul_left _ _

theorem part2 (P : Weyl1 F) (m : ℤ) (h : P.hasVDeg m) :
    P.tau.hasVDeg m ∧
    ∃ (d : ℕ) (bM bDual : Poly F),
      bM.isMonicOfDeg d ∧ bDual.isMonicOfDeg d ∧
      (∀ b : Poly F, P.isBFunction b ↔ ∃ q : Poly F, b.equiv (Poly.mul q bM)) ∧
      (∀ b : Poly F, P.tau.isBFunction b ↔ ∃ q : Poly F, b.equiv (Poly.mul q bDual)) ∧
      bDual.equiv (bM.flipShift d (m - 1)) ∧
      (∀ α : F.Carrier, bM.eval α = F.zero ↔
        bDual.eval (F.add (F.neg α) (F.castInt (m - 1))) = F.zero) := by
  have hT := tau_hasVDeg F P m h
  refine ⟨hT, ?_⟩
  have hP := top_of_hasVDeg F P m h
  have hPT := top_of_hasVDeg F P.tau m hT
  have hFm : Fm F m ≠ 0 := by
    unfold Fm; split_ifs
    · exact (monic_descPochhammer _ _).ne_zero
    · exact one_ne_zero
  have hG : Gf F P m ≠ 0 := mul_ne_zero (comp_X_add_C_ne_zero_iff.mpr hP.1) hFm
  have hlc : (Gf F P m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  have hgm : (gM F P m).Monic := by
    unfold Monic gM; rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hGg : Gf F P m = C (Gf F P m).leadingCoeff * gM F P m := by
    unfold gM; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
  have hqq : qf F m = -(X - C (((m - 1 : ℤ)) : F.Carrier)) := by unfold qf; ring
  have hnq : (qf F m).natDegree = 1 := by rw [hqq, natDegree_neg, natDegree_X_sub_C]
  have hlq : (qf F m).leadingCoeff = -1 := by rw [hqq, leadingCoeff_neg, leadingCoeff_X_sub_C]
  have hs : ((-1 : F.Carrier) ^ (gM F P m).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hg2deg : (gD F P m).natDegree = (gM F P m).natDegree := by
    unfold gD; rw [natDegree_C_mul hs, natDegree_comp, hnq, mul_one]
  have hg2m : (gD F P m).Monic := by
    unfold Monic gD
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hnq]; exact one_ne_zero),
      hgm.leadingCoeff, hlq, one_mul, ← mul_pow]
    norm_num
  have hc' : (if 0 < m then (-1 : F.Carrier) ^ m.toNat else 1) ≠ 0 := by
    split_ifs
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · exact one_ne_zero
  have hσ : ((-1 : F.Carrier) ^ m.natAbs) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hdiv1 : ∀ b : Poly F, P.isBFunction b ↔ gM F P m ∣ toPoly F b := fun b => by
    rw [char_iff F P m hP, hGg, C_mul_dvd hlc]
  have hdiv2 : ∀ b : Poly F, P.tau.isBFunction b ↔ gD F P m ∣ toPoly F b := fun b => by
    rw [char_iff F P.tau m hPT, Gf_tau, C_mul_dvd hσ, ← C_mul_dvd hc', ← Gf_comp, gD, C_mul_dvd hs,
      hGg, mul_comp, C_comp, C_mul_dvd hlc, qf]
  refine ⟨(gM F P m).natDegree, ofPoly F (gM F P m), ofPoly F (gD F P m),
    monic_ofPoly F _ _ hgm rfl, monic_ofPoly F _ _ hg2m hg2deg,
    fun b => (hdiv1 b).trans (dvd_iff_exists F _ b), fun b => (hdiv2 b).trans (dvd_iff_exists F _ b), ?_, ?_⟩
  · rw [equiv_iff_toPoly, toPoly_flip, toPoly_ofPoly, toPoly_ofPoly, gD, qf]
    congr 2
    rw [map_neg, map_one]; ring
  · intro α
    rw [eval_toPoly, eval_toPoly, toPoly_ofPoly, toPoly_ofPoly, gD]
    simp only [f_add, f_neg, f_castInt, f_zero]
    rw [eval_mul, eval_C, eval_comp, qf]
    simp only [eval_sub, eval_C, eval_X]
    rw [show ((m - 1 : ℤ) : F.Carrier) - (-α + ((m - 1 : ℤ) : F.Carrier)) = α by ring]
    rw [mul_eq_zero, or_iff_right hs]

end assemble

end OMA.S_mo_269864

namespace OMA.S_mo_269864

open Polynomial Finset

section final
variable (F : CharZeroField.{u})

theorem tauE_equiv (b : Poly F) : (Weyl1.evalEuler b).tau.equiv
    (Weyl1.evalEuler (b.substAffine (F.neg F.one) (F.neg F.one))) := by
  apply equiv_of_sym; intro k
  rw [sym_tau, sym_E, sym_E, toPoly_subst]
  split_ifs with hk
  · subst hk
    simp only [f_neg, f_one, Int.natAbs_zero, pow_zero, map_one, one_mul, Int.cast_zero, zero_add]
    congr 1
    simp only [map_neg, map_one]; ring
  · simp

theorem iota_E_congr (p q : Poly F) (h : toPoly F p = toPoly F q) :
    iota F (Weyl1.evalEuler p) = iota F (Weyl1.evalEuler q) := by
  rw [show iota F (Weyl1.evalEuler p) = aeval (xop F * dop F) (toPoly F p) from ev_evalEuler F _ _ (rel0 F) p,
    show iota F (Weyl1.evalEuler q) = aeval (xop F * dop F) (toPoly F q) from ev_evalEuler F _ _ (rel0 F) q, h]

theorem subst_twice (b : Poly F) : toPoly F ((b.substAffine (F.neg F.one) (F.neg F.one)).substAffine
    (F.neg F.one) (F.neg F.one)) = toPoly F b := by
  rw [toPoly_subst, toPoly_subst, comp_assoc]
  have : (C (F.neg F.one) + C (F.neg F.one) * X).comp (C (F.neg F.one) + C (F.neg F.one) * X) =
      (X : F.Carrier[X]) := by
    simp only [add_comp, mul_comp, neg_comp, one_comp, C_comp, X_comp, f_neg, f_one, map_neg, map_one]; ring
  rw [this, comp_X]

theorem part1_bf (P : Weyl1 F) (b : Poly F) :
    P.isBFunction b ↔ P.tau.isRightBFunction (b.substAffine (F.neg F.one) (F.neg F.one)) := by
  constructor
  · rintro ⟨Q, R, hR, h⟩
    refine ⟨Q.tau, R.tau, tau_inV F R (-1) hR, ?_⟩
    apply faith
    rw [← iota_eq F _ _ (tauE_equiv F b), iota_tau_congr F _ _ h, iota_tau_add, iota_tau_mul, iota_add,
      iota_mul]
  · rintro ⟨T, R', hR', h⟩
    refine ⟨T.tau, R'.tau, tau_inV F R' (-1) hR', ?_⟩
    apply faith
    rw [iota_E_congr F b _ (subst_twice F b).symm, ← iota_eq F _ _ (tauE_equiv F _),
      iota_tau_congr F _ _ h, iota_tau_add, iota_tau_mul, iota_add, iota_mul,
      iota_eq F _ _ (tau_tau_equiv F P)]

theorem part2_ideal (P R : Weyl1 F) :
    (∃ S : Weyl1 F, (Weyl1.add R (Weyl1.neg (Weyl1.mul P S))).equiv (Weyl1.zero F)) ↔
    (∃ T : Weyl1 F, (Weyl1.add R.tau (Weyl1.neg (Weyl1.mul T P.tau))).equiv (Weyl1.zero F)) := by
  constructor
  · rintro ⟨S, hS⟩
    have h1 := iota_eq F _ _ hS
    rw [iota_add, iota_neg, show iota F (Weyl1.zero F) = 0 from ev_zero F _ _, add_neg_eq_zero] at h1
    have hR : R.equiv (Weyl1.mul P S) := faith F _ _ (by rw [h1, iota_mul])
    refine ⟨S.tau, faith F _ _ ?_⟩
    rw [iota_add, iota_neg, iota_tau_congr F _ _ hR, iota_tau_mul, iota_mul,
      show iota F (Weyl1.zero F) = 0 from ev_zero F _ _, add_neg_cancel]
  · rintro ⟨T, hT⟩
    have h1 := iota_eq F _ _ hT
    rw [iota_add, iota_neg, show iota F (Weyl1.zero F) = 0 from ev_zero F _ _, add_neg_eq_zero] at h1
    have hR : R.tau.equiv (Weyl1.mul T P.tau) := faith F _ _ (by rw [h1, iota_mul])
    refine ⟨T.tau, faith F _ _ ?_⟩
    rw [iota_add, iota_neg, ← iota_eq F _ _ (tau_tau_equiv F R), iota_tau_congr F _ _ hR, iota_tau_mul,
      iota_eq F _ _ (tau_tau_equiv F P), iota_mul,
      show iota F (Weyl1.zero F) = 0 from ev_zero F _ _, add_neg_cancel]

theorem ffs (n : ℕ) (f : Fin n → F.Carrier) : fieldFinSum F n f = ∑ i, f i := by
  induction n with
  | zero => simp [fieldFinSum]
  | succ n ih =>
    show F.add (fieldFinSum F n _) _ = _
    rw [ih, Fin.sum_univ_castSucc]; rfl

theorem ifs (n : ℕ) (f : Fin n → ℤ) : intFinSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [intFinSum]
  | succ n ih =>
    show intFinSum n _ + _ = _
    rw [ih, Fin.sum_univ_castSucc]; rfl

theorem iota_euler : iota F (Weyl1.euler F) = xop F * dop F := ev_euler F _ _

theorem iota_E_lin (c0 c1 : F.Carrier) :
    iota F (Weyl1.evalEuler (Poly.linear F c0 c1)) = algebraMap F.Carrier _ c0 + algebraMap F.Carrier _ c1 * (xop F * dop F) := by
  rw [show iota F (Weyl1.evalEuler (Poly.linear F c0 c1)) = aeval (xop F * dop F) (toPoly F (Poly.linear F c0 c1))
    from ev_evalEuler F _ _ (rel0 F) _, toPoly_linear]
  simp

theorem iota_euler_tau : iota F (Weyl1.euler F).tau = -(xop F * dop F) - 1 := by
  apply MulOpposite.op_injective
  rw [← evop_eq, ev_euler, ← MulOpposite.op_mul]
  congr 1
  apply LinearMap.ext; intro u; funext n
  show -(((n + 1 : ℤ) : F.Carrier) * u (n + 1 - 1)) = -((n : F.Carrier) * u (n - 1 + 1)) - u n
  simp only [sub_add_cancel, add_sub_cancel_right]; push_cast; ring

theorem iota_X : iota F (Weyl1.X F) = xop F := ev_X F _ _
theorem iota_D : iota F (Weyl1.D F) = dop F := ev_D F _ _
theorem iota_one : iota F (Weyl1.one F) = 1 := ev_one F _ _
theorem iota_zero : iota F (Weyl1.zero F) = 0 := ev_zero F _ _

end final

end OMA.S_mo_269864

open OMA.S_mo_269864 in
theorem OMA.solution : type_of% @OMA.S_mo_269864.main := by
  intro F
  refine ⟨?_, ?_, ?_, fun P Q => faith F _ _ (by rw [iota_tau_mul, iota_mul]), tau_tau_equiv F, tau_inV F,
    tauE_equiv F, part1_bf F, noZeroDiv F, part2_ideal F, part2 F, ?_, ?_⟩
  · apply faith
    rw [iota_add, iota_neg, iota_mul, iota_mul, iota_X, iota_D, iota_one, rel0]; abel
  · apply faith
    rw [iota_X]
    apply MulOpposite.op_injective
    rw [← evop_eq, ev_X]
  · apply faith
    rw [iota_neg, iota_D]
    apply MulOpposite.op_injective
    rw [← evop_eq, ev_D]
  · intro n w P m α hP
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨_, d, bM, bD, h1, h2, h3, h4, _, h6⟩ := part2 F (P i) (m i) (hP i)
      exact ⟨d, bM, bD, h1, h2, h3, h4, (h6 (α i)).mp⟩
    · rw [ffs, ffs, ifs, ifs]
      simp only [f_mul, f_add, f_neg, f_castInt]
      push_cast
      simp only [mul_add, mul_neg, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib]
      ring
  · refine ⟨Poly.linear F F.zero F.one, Poly.linear F F.one F.one, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · refine ⟨Weyl1.one F, Weyl1.zero F, fun a b h => absurd rfl h, faith F _ _ ?_⟩
      rw [iota_E_lin, iota_add, iota_mul, iota_one, iota_euler, iota_zero]
      simp
    · refine ⟨Weyl1.neg (Weyl1.one F), Weyl1.zero F, fun a b h => absurd rfl h, faith F _ _ ?_⟩
      rw [iota_E_lin, iota_add, iota_mul, iota_neg, iota_one, iota_euler_tau, iota_zero]
      simp only [f_one, map_one, one_mul, add_zero]
      have key : ∀ T : Module.End F.Carrier (ℤ → F.Carrier), 1 + T = -1 * (-T - 1) := fun T => by
        apply LinearMap.ext; intro u; funext n
        simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sub_apply,
          Module.End.one_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
        ring
      exact key _
    · intro h
      have h0 := h 0
      have : (1 : F.Carrier) = 0 := by simpa [Poly.linear] using h0.symm
      exact one_ne_zero this
