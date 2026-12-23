import OMAStatements.S_mo_491404
import Mathlib

open OMA.S_mo_491404

namespace OMA.P_mo_491404

section Fld
variable (K : FinField)

def F : Type := Fin K.q

instance instFintypeF : Fintype (F K) := inferInstanceAs (Fintype (Fin K.q))
instance instDecEqF : DecidableEq (F K) := inferInstanceAs (DecidableEq (Fin K.q))

theorem card_F : Fintype.card (F K) = K.q := Fintype.card_fin K.q

theorem add_zero' (a : Fin K.q) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem mul_zero' (a : Fin K.q) : K.mul a K.zero = K.zero := by
  have h1 : K.mul a K.zero = K.add (K.mul a K.zero) (K.mul a K.zero) := by
    rw [← K.left_distrib, K.zero_add]
  calc K.mul a K.zero
      = K.add (K.mul a K.zero) (K.add (K.mul a K.zero) (K.neg (K.mul a K.zero))) := by
        rw [K.add_neg, add_zero']
    _ = K.add (K.add (K.mul a K.zero) (K.mul a K.zero)) (K.neg (K.mul a K.zero)) := by
        rw [K.add_assoc]
    _ = K.zero := by rw [← h1, K.add_neg]

theorem right_distrib' (a b c : Fin K.q) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

instance instZeroF : Zero (F K) := ⟨K.zero⟩
instance instOneF : One (F K) := ⟨K.one⟩
instance instAddF : Add (F K) := ⟨K.add⟩
instance instMulF : Mul (F K) := ⟨K.mul⟩
instance instNegF : Neg (F K) := ⟨K.neg⟩
instance instSubF : Sub (F K) := ⟨fun a b => K.add a (K.neg b)⟩

instance instCommRingF : CommRing (F K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := add_zero' K
  add_comm := K.add_comm
  neg_add_cancel a := (K.add_comm (K.neg a) a).trans (K.add_neg a)
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one a := (K.mul_comm a K.one).trans (K.one_mul a)
  zero_mul a := (K.mul_comm K.zero a).trans (mul_zero' K a)
  mul_zero := mul_zero' K
  left_distrib := K.left_distrib
  right_distrib := right_distrib' K
  mul_comm := K.mul_comm
  sub_eq_add_neg _ _ := rfl

theorem isFieldF : IsField (F K) where
  exists_pair_ne := ⟨0, 1, fun h => K.one_ne_zero h.symm⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := ⟨K.inv a, K.mul_inv a ha⟩

noncomputable instance instFieldF : Field (F K) := (isFieldF K).toField

abbrev S : Type := (F K × F K) ⊕ (F K ⊕ Unit)

def emb : S K → Vec3 K
  | .inl p => ((1 : F K), p.1, p.2)
  | .inr (.inl b) => ((0 : F K), (1 : F K), b)
  | .inr (.inr _) => ((0 : F K), (0 : F K), (1 : F K))

theorem emb_norm : ∀ s : S K, IsNormVec3 K (emb K s)
  | .inl _ => Or.inl rfl
  | .inr (.inl _) => Or.inr (Or.inl ⟨rfl, rfl⟩)
  | .inr (.inr _) => Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

def back (v : F K × F K × F K) : S K :=
  if v.1 = 1 then .inl (v.2.1, v.2.2)
  else if v.2.1 = 1 then .inr (.inl v.2.2) else .inr (.inr ())

theorem back_emb (s : S K) : back K (emb K s) = s := by
  rcases s with p | b | u
  · simp [back, emb]
  · simp [back, emb]
  · simp [back, emb]

theorem emb_back (x y z : F K) (h : IsNormVec3 K (x, y, z)) : emb K (back K (x, y, z)) = (x, y, z) := by
  change x = 1 ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 0 ∧ z = 1) at h
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [back, emb] <;> rfl

def normEquiv : S K ≃ Line3 K where
  toFun s := ⟨emb K s, emb_norm K s⟩
  invFun l := back K l.1
  left_inv s := back_emb K s
  right_inv l := Subtype.ext (emb_back K l.1.1 l.1.2.1 l.1.2.2 l.2)

theorem card_sub {α : Type} [Fintype α] (R : α → Prop) [DecidablePred R] :
    Fintype.card {x // R x} = ∑ x, if R x then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter]

theorem equivFin_of {α β : Type} (e : α ≃ β) [Fintype β] {N : ℕ} (h : Fintype.card β = N) :
    EquivFin α N :=
  let f := e.trans (Fintype.equivFinOfCardEq h)
  ⟨f, f.symm, f.left_inv, f.right_inv⟩

def lineEquiv (P : Vec3 K → Prop) : {l : Line3 K // P l.1} ≃ {s : S K // P (emb K s)} :=
  (Equiv.subtypeEquiv (p := fun s => P (emb K s)) (q := fun l : Line3 K => P l.1)
    (normEquiv K) (fun _ => Iff.rfl)).symm

def flagEquiv (P : Vec3 K → Vec3 K → Prop) :
    {fl : Flag3 K // P fl.1.1.1 fl.1.2.1} ≃
      {st : S K × S K // dot3 K (emb K st.2) (emb K st.1) = K.zero ∧ P (emb K st.1) (emb K st.2)} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : Line3 K × Plane3 K => dot3 K p.2.1 p.1.1 = K.zero) (fun p => P p.1.1 p.2.1)).trans
    (Equiv.subtypeEquiv
      (p := fun st : S K × S K => dot3 K (emb K st.2) (emb K st.1) = K.zero ∧ P (emb K st.1) (emb K st.2))
      (q := fun p : Line3 K × Plane3 K => dot3 K p.2.1 p.1.1 = K.zero ∧ P p.1.1 p.2.1)
      ((normEquiv K).prodCongr (normEquiv K) : S K × S K ≃ Line3 K × Plane3 K)
      (fun _ => Iff.rfl)).symm

theorem dot_iff (x y z a b c : F K) :
    dot3 K (x, y, z) (a, b, c) = K.zero ↔ x * a + y * b + z * c = 0 := Iff.rfl

theorem lineInv_p111 (x y z : F K) : LineInv K .p111 (x, y, z) :=
  ⟨K.zero, by
    show ((0 : F K), (0 : F K), (0 : F K)) = ((0 : F K) * x, (0 : F K) * y, (0 : F K) * z)
    simp⟩

theorem planeInv_p111 (x y z : F K) : PlaneInv K .p111 (x, y, z) := by
  show ∀ v : F K × F K × F K, x * v.1 + y * v.2.1 + z * v.2.2 = 0 → x * 0 + y * 0 + z * 0 = 0
  intro v _; simp

theorem lineInv_p21 (x y z : F K) : LineInv K .p21 (x, y, z) ↔ y = 0 := by
  show (∃ c : F K, ((y, 0, 0) : F K × F K × F K) = (c * x, c * y, c * z)) ↔ y = 0
  constructor
  · rintro ⟨c, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, _⟩ := h
    rcases mul_eq_zero.1 h2.symm with hc | hy
    · rw [h1, hc, zero_mul]
    · exact hy
  · intro hy
    exact ⟨0, by simp [hy]⟩

theorem lineInv_p3 (x y z : F K) : LineInv K .p3 (x, y, z) ↔ y = 0 ∧ z = 0 := by
  show (∃ c : F K, ((y, z, 0) : F K × F K × F K) = (c * x, c * y, c * z)) ↔ y = 0 ∧ z = 0
  constructor
  · rintro ⟨c, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rcases mul_eq_zero.1 h3.symm with hc | hz
    · subst hc; simp only [zero_mul] at h1 h2; exact ⟨h1, h2⟩
    · subst hz
      rcases mul_eq_zero.1 h2.symm with hc | hy
      · subst hc; simp only [zero_mul] at h1; exact ⟨h1, rfl⟩
      · exact ⟨hy, rfl⟩
  · rintro ⟨hy, hz⟩
    exact ⟨0, by simp [hy, hz]⟩

theorem planeInv_p21 (x y z : F K) : PlaneInv K .p21 (x, y, z) ↔ x = 0 := by
  show (∀ v : F K × F K × F K, x * v.1 + y * v.2.1 + z * v.2.2 = 0 →
      x * v.2.1 + y * 0 + z * 0 = 0) ↔ x = 0
  constructor
  · intro h
    by_contra hx
    have hh : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    have := h (-y * x⁻¹, 1, 0) (by simp only; linear_combination (-y) * hh)
    simp only [mul_one, mul_zero, add_zero] at this
    exact hx this
  · intro hx v _
    rw [hx]; ring

theorem planeInv_p3 (x y z : F K) : PlaneInv K .p3 (x, y, z) ↔ x = 0 ∧ y = 0 := by
  show (∀ v : F K × F K × F K, x * v.1 + y * v.2.1 + z * v.2.2 = 0 →
      x * v.2.1 + y * v.2.2 + z * 0 = 0) ↔ x = 0 ∧ y = 0
  constructor
  · intro h
    have hx : x = 0 := by
      by_contra hx
      have hh : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
      have := h (-y * x⁻¹, 1, 0) (by simp only; linear_combination (-y) * hh)
      simp only [mul_one, mul_zero, add_zero] at this
      exact hx this
    refine ⟨hx, ?_⟩
    by_contra hy
    have hh : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    have := h (0, -z * y⁻¹, 1) (by simp only; rw [hx]; linear_combination (-z) * hh)
    simp only [hx, mul_one, mul_zero, add_zero, zero_mul, zero_add] at this
    exact hy this
  · rintro ⟨hx, hy⟩ v _
    rw [hx, hy]; ring

theorem quotZero_p21 (x y z : F K) : QuotZero K .p21 (x, y, z) ↔ (y = 0 ∧ z = 0) ∧ x ≠ 0 := by
  show (∀ w : F K × F K × F K, ∃ c : F K, ((w.2.1, 0, 0) : F K × F K × F K) = (c * x, c * y, c * z))
    ↔ (y = 0 ∧ z = 0) ∧ x ≠ 0
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h (0, 1, 0)
    simp only [Prod.mk.injEq] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at h1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases mul_eq_zero.1 h2.symm with h | h
      · exact absurd h hc0
      · exact h
    · rcases mul_eq_zero.1 h3.symm with h | h
      · exact absurd h hc0
      · exact h
    · rintro rfl; simp at h1
  · rintro ⟨⟨hy, hz⟩, hx⟩ w
    refine ⟨w.2.1 * x⁻¹, ?_⟩
    simp [hy, hz, hx]


theorem sumF_const (c : ℕ) : ∑ _x : F K, c = K.q * c := by
  simp [card_F]

theorem sumS (f : S K → ℕ) :
    ∑ s, f s = ∑ a : F K, ∑ b : F K, f (.inl (a, b)) + ∑ b : F K, f (.inr (.inl b)) + f (.inr (.inr ())) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [add_assoc]

theorem lin_iff (u b d : F K) (hb : b ≠ 0) : u + d * b = 0 ↔ d = -u * b⁻¹ := by
  have hh : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  constructor
  · intro h; linear_combination b⁻¹ * h - d * hh
  · rintro rfl; linear_combination (-u) * hh

theorem invLine_card (μ : Partition3) : EquivFin (InvLine3 K μ) (spalt12Count μ K.q) := by
  classical
  refine equivFin_of (lineEquiv K (LineInv K μ)) ?_
  rw [card_sub, sumS]
  cases μ
  · simp only [emb, lineInv_p3]
    simp [ite_and, spalt12Count, kfTilde]
  · simp [emb, lineInv_p21, spalt12Count, kfTilde, card_F]; ring
  · simp [emb, lineInv_p111, spalt12Count, kfTilde, card_F]; ring

def hallEquiv (Q : Vec3 K → Prop) :
    {l : InvLine3 K .p21 // Q l.1.1} ≃ {s : S K // LineInv K .p21 (emb K s) ∧ Q (emb K s)} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun l : Line3 K => LineInv K .p21 l.1) (fun l => Q l.1)).trans
    (lineEquiv K (fun v => LineInv K .p21 v ∧ Q v))

theorem hall11_card : EquivFin (HallSub21To11 K) 1 := by
  classical
  refine equivFin_of (hallEquiv K (QuotZero K .p21)) ?_
  rw [card_sub, sumS]
  simp only [emb, lineInv_p21, quotZero_p21]
  simp [ite_and]

theorem hall2_card : EquivFin (HallSub21To2 K) K.q := by
  classical
  refine equivFin_of (hallEquiv K (fun v => ¬ QuotZero K .p21 v)) ?_
  rw [card_sub, sumS]
  simp only [emb, lineInv_p21, quotZero_p21]
  simp [ite_and]
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F K))) (fun x => x = 0)
  simp [card_F, Finset.filter_eq'] at h1
  omega

theorem springer_card (μ : Partition3) : EquivFin (SpringerFiber3 K μ) (springerCount μ K.q) := by
  classical
  refine equivFin_of (flagEquiv K (fun v w => LineInv K μ v ∧ PlaneInv K μ w)) ?_
  rw [card_sub, Fintype.sum_prod_type]
  cases μ
  · simp only [sumS, emb, dot_iff, lineInv_p3, planeInv_p3, one_mul, mul_one, zero_mul, mul_zero,
      zero_add, add_zero]
    simp [ite_and, springerCount, kfTilde, fDeg3]
  · simp only [sumS, emb, dot_iff, lineInv_p21, planeInv_p21, one_mul, mul_one, zero_mul, mul_zero,
      zero_add, add_zero]
    simp [ite_and, springerCount, kfTilde, fDeg3]
    rw [Fintype.sum_eq_single (0 : F K) (fun a ha => by simp [ha])]
    simp only [zero_add, if_true, mul_eq_zero]
    have hg : ∀ b : F K, ((∑ d : F K, if d = 0 ∨ b = 0 then 1 else 0) + if b = 0 then 1 else 0)
        = 1 + if b = 0 then K.q else 0 := by
      intro b
      by_cases hb : b = 0
      · subst hb; simp [card_F]; ring
      · simp [hb]
    rw [Finset.sum_congr rfl (fun b _ => hg b)]
    simp [Finset.sum_add_distrib, card_F]
    ring
  · have key : ∀ s : S K, (∑ t : S K, if dot3 K (emb K t) (emb K s) = K.zero ∧
        (LineInv K .p111 (emb K s) ∧ PlaneInv K .p111 (emb K t)) then 1 else 0) = K.q + 1 := by
      intro s
      rw [sumS]
      rcases s with ⟨a, b⟩ | b | u
      · simp only [emb, dot_iff, lineInv_p111, planeInv_p111, and_true, one_mul, mul_one, zero_mul,
          zero_add, add_zero]
        by_cases hb : b = 0
        · subst hb
          simp only [mul_zero, add_zero]
          by_cases ha : a = 0
          · subst ha; simp [card_F]
          · simp [lin_iff K 1 a _ ha, ha, card_F]
        · simp [lin_iff K _ b _ hb, hb, card_F]
      · simp only [emb, dot_iff, lineInv_p111, planeInv_p111, and_true, one_mul, mul_one, zero_mul,
          zero_add, add_zero]
        by_cases hb : b = 0
        · subst hb; simp [card_F]
        · simp [lin_iff K _ b _ hb, hb, card_F]
      · simp only [emb, dot_iff, lineInv_p111, planeInv_p111, and_true, one_mul, mul_one, zero_mul,
          zero_add, add_zero]
        simp [card_F]
    rw [Finset.sum_congr rfl (fun s _ => key s)]
    simp [card_F, springerCount, kfTilde, fDeg3]
    ring

end Fld

theorem qInt_add (q a b : ℕ) : qInt q (a + b) = qInt q a + q ^ a * qInt q b := by
  induction a with
  | zero => simp [qInt]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [qInt, ih, pow_succ]
    ring

theorem qBinom_lt (q : ℕ) : ∀ n k, n < k → qBinom q n k = 0
  | _, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [qBinom, qBinom_lt q n (k + 1) (by omega), qBinom_lt q n k (by omega)]
    simp

theorem qBinom_fact (q : ℕ) : ∀ n k, k ≤ n → qBinom q n k * qFact q k * qFact q (n - k) = qFact q n
  | n, 0, _ => by simp [qBinom, qFact]
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    rcases Nat.lt_or_ge k n with hk | hk
    · have ih1 := qBinom_fact q n (k + 1) hk
      have ih2 := qBinom_fact q n k hk.le
      obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
      rw [show k + 1 + m - (k + 1) = m by omega] at ih1
      rw [show k + 1 + m - k = m + 1 by omega] at ih2
      rw [show k + 1 + m + 1 - (k + 1) = m + 1 by omega, qBinom]
      have e1 : qFact q (m + 1) = qInt q (m + 1) * qFact q m := rfl
      have e2 : qFact q (k + 1) = qInt q (k + 1) * qFact q k := rfl
      have e3 : qFact q (k + 1 + m + 1) = qInt q (k + 1 + m + 1) * qFact q (k + 1 + m) := rfl
      have hI : qInt q (k + 1 + m + 1) = qInt q (k + 1) + q ^ (k + 1) * qInt q (m + 1) := by
        rw [← qInt_add, show k + 1 + (m + 1) = k + 1 + m + 1 by omega]
      calc (q ^ (k + 1) * qBinom q (k + 1 + m) (k + 1) + qBinom q (k + 1 + m) k) * qFact q (k + 1)
            * qFact q (m + 1)
          = q ^ (k + 1) * qInt q (m + 1) * (qBinom q (k + 1 + m) (k + 1) * qFact q (k + 1) * qFact q m)
            + qInt q (k + 1) * (qBinom q (k + 1 + m) k * qFact q k * qFact q (m + 1)) := by
            rw [e1, e2]; ring
        _ = qFact q (k + 1 + m + 1) := by
            rw [ih1, ih2, e3, hI]; ring
    · obtain rfl : k = n := by omega
      have ih := qBinom_fact q k k le_rfl
      rw [Nat.sub_self] at ih
      rw [Nat.sub_self, qBinom, qBinom_lt q k (k + 1) (by omega)]
      have e2 : qFact q (k + 1) = qInt q (k + 1) * qFact q k := rfl
      calc (q ^ (k + 1) * 0 + qBinom q k k) * qFact q (k + 1) * qFact q 0
          = qInt q (k + 1) * (qBinom q k k * qFact q k * qFact q 0) := by rw [e2]; ring
        _ = qFact q (k + 1) := by rw [ih, e2]

theorem geom (p l : ℕ) : p * qInt (p + 1) l + 1 = (p + 1) ^ l := by
  induction l with
  | zero => simp [qInt]
  | succ l ih =>
    simp only [qInt, pow_succ]
    rw [← ih]; ring

theorem glAux (p m : ℕ) : ∀ j, j ≤ m → glOrderAux (p + 1) m j * qFact (p + 1) (m - j)
    = (p + 1) ^ (∑ i ∈ Finset.range j, i) * p ^ j * qFact (p + 1) m
  | 0, _ => by simp [glOrderAux]
  | j + 1, h => by
    obtain ⟨r, rfl⟩ : ∃ r, m = j + 1 + r := ⟨m - (j + 1), by omega⟩
    have ih := glAux p (j + 1 + r) j (by omega)
    rw [show j + 1 + r - j = r + 1 by omega] at ih
    rw [show j + 1 + r - (j + 1) = r by omega]
    have hs : (p + 1) ^ (j + 1 + r) - (p + 1) ^ j = (p + 1) ^ j * (p * qInt (p + 1) (r + 1)) := by
      have g := geom p (r + 1)
      rw [show j + 1 + r = j + (r + 1) by omega, pow_add, ← g, Nat.mul_add, mul_one, Nat.add_sub_cancel]
    have e1 : qFact (p + 1) (r + 1) = qInt (p + 1) (r + 1) * qFact (p + 1) r := rfl
    rw [e1] at ih
    simp only [glOrderAux]
    rw [hs, Finset.sum_range_succ, pow_add, pow_succ p j]
    calc (p + 1) ^ j * (p * qInt (p + 1) (r + 1)) * glOrderAux (p + 1) (j + 1 + r) j * qFact (p + 1) r
        = (p + 1) ^ j * p * (glOrderAux (p + 1) (j + 1 + r) j * (qInt (p + 1) (r + 1) * qFact (p + 1) r)) := by
          ring
      _ = _ := by rw [ih]; ring

theorem glOrder_eq (q n : ℕ) (hq : 1 ≤ q) :
    glOrder q n = (q - 1) ^ n * q ^ (n * (n - 1) / 2) * qFact q n := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have h := glAux p n n le_rfl
  rw [Nat.sub_self, Finset.sum_range_id] at h
  simp only [qFact, mul_one] at h
  unfold glOrder
  rw [h, Nat.add_sub_cancel]
  ring

end OMA.P_mo_491404

theorem OMA.solution : type_of% @OMA.S_mo_491404.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam t x0 x1 x2
    cases lam <;>
    · dsimp only [part3Tuple]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [hlAlternant, hlTerm, vLam3, vdm3, hlP3, monSym3, schur3, kfHomog] <;> ring
  · intro lam μ q
    cases lam <;> cases μ <;> refine ⟨?_, fun s => ?_⟩ <;>
      simp only [kfHomog, kfTilde, nPart3] <;> (push_cast; try ring)
  · intro t x0 x1 x2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hlAlternant, hlTerm, vdm3, hlP2, hlP11, hlP1, hlP3, monSym3]
      ring
  · intro K μ
    exact ⟨OMA.P_mo_491404.springer_card K μ, OMA.P_mo_491404.invLine_card K μ⟩
  · intro K
    exact ⟨OMA.P_mo_491404.hall11_card K, OMA.P_mo_491404.hall2_card K⟩
  · intro q n k
    exact ⟨OMA.P_mo_491404.qBinom_fact q n k, OMA.P_mo_491404.glOrder_eq q n⟩
  · exact ⟨rfl, rfl⟩
