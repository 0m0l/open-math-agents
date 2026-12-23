import OMAStatements.S_mo_500775
import Mathlib

open OMA.S_mo_500775

namespace OMA.P_mo_500775

/-! group lemmas -/
theorem g_mul_right_inv (G : Grp) (a : G.G) : G.mul a (G.inv a) = G.one := by
  have h1 := G.mul_left_inv (G.inv a)
  calc G.mul a (G.inv a) = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by rw [h1]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by
        rw [G.mul_assoc, ← G.mul_assoc (G.inv a)]
    _ = G.one := by rw [G.mul_left_inv, G.one_mul, h1]

theorem g_inv_mul_cancel (G : Grp) (a b : G.G) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

theorem g_mul_inv_cancel (G : Grp) (a b : G.G) : G.mul (G.mul b a) (G.inv a) = b := by
  rw [G.mul_assoc, g_mul_right_inv, G.mul_one]

theorem g_right_cancel (G : Grp) {a b c : G.G} (h : G.mul b a = G.mul c a) : b = c := by
  rw [← g_mul_inv_cancel G a b, h, g_mul_inv_cancel]

theorem g_inv_inv (G : Grp) (a : G.G) : G.inv (G.inv a) = a := by
  apply g_right_cancel G (a := G.inv a)
  rw [G.mul_left_inv, g_mul_right_inv]

theorem sub_inv_iff (G : Grp) (H : Subgrp G) (a : G.G) : H.mem (G.inv a) ↔ H.mem a := by
  constructor
  · intro h; have := H.inv_mem h; rwa [g_inv_inv] at this
  · exact H.inv_mem

theorem hom_one (G H : Grp) (f : GrpHom G H) : f.toFun G.one = H.one := by
  have h := f.map_mul G.one G.one
  rw [G.one_mul] at h
  apply g_right_cancel H (a := f.toFun G.one)
  rw [H.one_mul]; exact h.symm

theorem hom_inv (G H : Grp) (f : GrpHom G H) (a : G.G) : f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply g_right_cancel H (a := f.toFun a)
  rw [← f.map_mul, G.mul_left_inv, H.mul_left_inv, hom_one]

theorem part1a (G : Grp) (L : LeviDecomp G) :
    (∀ r, L.Gphi.mem r → (L.Gphi0.mem r ↔ L.GX0.mem r)) ∧
      (∀ r₁ r₂, L.Gphi.mem r₁ → L.Gphi.mem r₂ →
        (SameCoset L.Gphi0 r₁ r₂ ↔ SameCoset L.GX0 r₁ r₂)) ∧
      (∀ g, ∃ r, L.Gphi.mem r ∧ SameCoset L.GX0 g r) := by
  have h1 : ∀ r, L.Gphi.mem r → (L.Gphi0.mem r ↔ L.GX0.mem r) := by
    intro r hr
    constructor
    · intro h
      exact (L.gx0_char r).2 ⟨r, G.one, h, L.UX.one_mem, (G.mul_one r).symm⟩
    · intro h
      obtain ⟨r', u, hr', hu, e⟩ := (L.gx0_char r).1 h
      have hr'phi : L.Gphi.mem r' := L.gphi0_normal.1 hr'
      have hu' : u = G.mul (G.inv r') r := by rw [e, g_inv_mul_cancel]
      have hugphi : L.Gphi.mem u := by
        rw [hu']; exact L.Gphi.mul_mem (L.Gphi.inv_mem hr'phi) hr
      have hu1 := L.disjoint u hugphi hu
      rw [e, hu1, G.mul_one]; exact hr'
  refine ⟨h1, ?_, ?_⟩
  · intro r₁ r₂ h₁ h₂
    exact h1 _ (L.Gphi.mul_mem (L.Gphi.inv_mem h₁) h₂)
  · intro g
    obtain ⟨r, u, hr, hu, e⟩ := L.factor g
    refine ⟨r, hr, ?_⟩
    have : G.mul (G.inv g) r = G.inv u := by
      apply g_right_cancel G (a := u)
      rw [G.mul_left_inv, G.mul_assoc, ← e, G.mul_left_inv]
    unfold SameCoset
    rw [this]
    exact (L.gx0_char _).2 ⟨G.one, G.inv u, L.Gphi0.one_mem, L.UX.inv_mem hu, (G.one_mul _).symm⟩

theorem part1b : ∀ (G Gad : Grp) (I : CentralIsogeny G Gad)
       (Gphi Gphi0 : Subgrp G) (GadPhi0 : Subgrp Gad),
      IsNormalIn Gphi Gphi0 →
      (∀ z, I.Z.mem z → Gphi.mem z) →
      (∀ y, GadPhi0.mem y ↔ ∃ r, Gphi0.mem r ∧ I.pi.toFun r = y) →
      (∀ r, Gphi.mem r →
        (GadPhi0.mem (I.pi.toFun r) ↔ ∃ z, I.Z.mem z ∧ SameCoset Gphi0 r z)) ∧
      (∀ z, I.Z.mem z → (SameCoset Gphi0 z G.one ↔ Gphi0.mem z)) := by
  intro G Gad I Gphi Gphi0 GadPhi0 _ _ hGad
  refine ⟨?_, ?_⟩
  · intro r _
    rw [hGad]
    constructor
    · rintro ⟨r', hr', e⟩
      refine ⟨G.mul r (G.inv r'), ?_, ?_⟩
      · rw [← I.ker_eq, I.pi.map_mul, hom_inv, ← e, g_mul_right_inv]
      · unfold SameCoset; rw [g_inv_mul_cancel]; exact Gphi0.inv_mem hr'
    · rintro ⟨z, hz, hw⟩
      unfold SameCoset at hw
      refine ⟨G.inv (G.mul (G.inv r) z), Gphi0.inv_mem hw, ?_⟩
      rw [hom_inv, I.pi.map_mul, (I.ker_eq z).2 hz, Gad.mul_one, hom_inv, g_inv_inv]
  · intro z _
    unfold SameCoset
    rw [G.mul_one, sub_inv_iff]

/-! Bool / ZMod 2 -/
def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem toZ_xor (a b : Bool) : toZ (xor a b) = toZ a + toZ b := by
  cases a <;> cases b <;> decide

theorem toZ_and (a b : Bool) : toZ (a && b) = toZ a * toZ b := by
  cases a <;> cases b <;> decide

theorem toZ_inj {a b : Bool} (h : toZ a = toZ b) : a = b := by
  revert h; cases a <;> cases b <;> decide

theorem toZ_false : toZ false = 0 := rfl

theorem toZ_xorFinAux : ∀ (n : Nat) (f : Fin n → Bool),
    toZ (xorFinAux n f) = ∑ j, toZ (f j) := by
  intro n
  induction n with
  | zero => intro f; simp [xorFinAux, toZ]
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_castSucc]
    simp only [xorFinAux, toZ_xor, ih]
    rfl

theorem beta_z {b : Nat} (v w : Fin b → Bool) :
    toZ (cliffBeta v w) = ∑ j, ∑ k, toZ (decide (k.val ≤ j.val)) * toZ (v j) * toZ (w k) := by
  unfold cliffBeta
  rw [toZ_xorFinAux]
  congr 1; funext j
  rw [toZ_xorFinAux]
  congr 1; funext k
  rw [toZ_and, toZ_and]

theorem beta_xor_left {b : Nat} (u v w : Fin b → Bool) :
    cliffBeta (vecXor u v) w = xor (cliffBeta u w) (cliffBeta v w) := by
  apply toZ_inj
  rw [toZ_xor, beta_z, beta_z, beta_z, ← Finset.sum_add_distrib]
  congr 1; funext j
  rw [← Finset.sum_add_distrib]
  congr 1; funext k
  simp only [vecXor, toZ_xor]; ring

theorem beta_xor_right {b : Nat} (u v w : Fin b → Bool) :
    cliffBeta w (vecXor u v) = xor (cliffBeta w u) (cliffBeta w v) := by
  apply toZ_inj
  rw [toZ_xor, beta_z, beta_z, beta_z, ← Finset.sum_add_distrib]
  congr 1; funext j
  rw [← Finset.sum_add_distrib]
  congr 1; funext k
  simp only [vecXor, toZ_xor]; ring

theorem beta_zero_left {b : Nat} (w : Fin b → Bool) : cliffBeta (fun _ => false) w = false := by
  apply toZ_inj; rw [beta_z]; simp [toZ]

theorem beta_zero_right {b : Nat} (w : Fin b → Bool) : cliffBeta w (fun _ => false) = false := by
  apply toZ_inj; rw [beta_z]; simp [toZ]

theorem parity_z {b : Nat} (v : Fin b → Bool) : toZ (parityOf v) = ∑ j, toZ (v j) :=
  toZ_xorFinAux b v

theorem inter_z {b : Nat} (v w : Fin b → Bool) :
    toZ (interParity v w) = ∑ j, toZ (v j) * toZ (w j) := by
  unfold interParity; rw [toZ_xorFinAux]; simp only [toZ_and]

theorem parity_xor {b : Nat} (u v : Fin b → Bool) :
    parityOf (vecXor u v) = xor (parityOf u) (parityOf v) := by
  apply toZ_inj
  rw [toZ_xor, parity_z, parity_z, parity_z, ← Finset.sum_add_distrib]
  simp only [vecXor, toZ_xor]

theorem parity_zero (b : Nat) : parityOf (fun _ : Fin b => false) = false := by
  apply toZ_inj; rw [parity_z]; simp [toZ]

theorem le_add_z {b : Nat} (j k : Fin b) :
    toZ (decide (k.val ≤ j.val)) + toZ (decide (j.val ≤ k.val)) = 1 + (if j = k then 1 else 0) := by
  by_cases h : j = k
  · subst h; simp [toZ]
  · have hv : j.val ≠ k.val := fun e => h (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hv with h1 | h1
    · simp [toZ, h, Nat.le_of_lt h1, Nat.not_le.mpr h1]
    · simp [toZ, h, Nat.le_of_lt h1, Nat.not_le.mpr h1]

theorem comm_beta {b : Nat} (v w : Fin b → Bool) :
    xor (cliffBeta v w) (cliffBeta w v) = xor (interParity v w) (parityOf v && parityOf w) := by
  apply toZ_inj
  rw [toZ_xor, toZ_xor, toZ_and, beta_z, beta_z, inter_z, parity_z, parity_z]
  have h2 : (∑ j, ∑ k, toZ (decide (k.val ≤ j.val)) * toZ (w j) * toZ (v k))
      = ∑ j, ∑ k, toZ (decide (j.val ≤ k.val)) * toZ (w k) * toZ (v j) := Finset.sum_comm
  rw [h2, ← Finset.sum_add_distrib]
  have h3 : ∀ j k : Fin b, toZ (decide (k.val ≤ j.val)) * toZ (v j) * toZ (w k)
      + toZ (decide (j.val ≤ k.val)) * toZ (w k) * toZ (v j)
      = toZ (v j) * toZ (w k) + (if j = k then toZ (v j) * toZ (w k) else 0) := by
    intro j k
    rw [show toZ (decide (k.val ≤ j.val)) * toZ (v j) * toZ (w k)
      + toZ (decide (j.val ≤ k.val)) * toZ (w k) * toZ (v j)
      = (toZ (decide (k.val ≤ j.val)) + toZ (decide (j.val ≤ k.val))) * (toZ (v j) * toZ (w k)) by ring,
      le_add_z]
    split_ifs <;> ring
  simp_rw [← Finset.sum_add_distrib, h3, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul_sum]
  ring

theorem xor_allfalse : ∀ (n : Nat) (f : Fin n → Bool), (∀ j, f j = false) → xorFinAux n f = false := by
  intro n f h
  apply toZ_inj; rw [toZ_xorFinAux]; simp [h, toZ]

theorem xor_ext (m : Nat) : ∀ (n : Nat) (f : Fin (m + n) → Bool),
    (∀ j : Fin (m + n), m ≤ j.val → f j = false) →
    xorFinAux (m + n) f = xorFinAux m (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m n)⟩) := by
  intro n
  induction n with
  | zero => intro f _; rfl
  | succ n ih =>
    intro f hf
    have e : xorFinAux (m + (n + 1)) f
        = xor (xorFinAux (m + n) (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (f ⟨m + n, Nat.lt_succ_self _⟩) := rfl
    rw [e, hf _ (by simp), Bool.xor_false, ih]
    · intro j hj; exact hf _ hj


theorem cliff_ext {b : Nat} {x y : CliffElem b} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y :=
  Prod.ext h1 h2

theorem vecXor_self {b : Nat} (v : Fin b → Bool) : vecXor v v = fun _ => false := by
  funext j; simp [vecXor]

theorem vecXor_zero_left {b : Nat} (v : Fin b → Bool) : vecXor (fun _ => false) v = v := by
  funext j; simp [vecXor]

theorem vecXor_zero_right {b : Nat} (v : Fin b → Bool) : vecXor v (fun _ => false) = v := by
  funext j; simp [vecXor]

theorem vecXor_comm {b : Nat} (u v : Fin b → Bool) : vecXor u v = vecXor v u := by
  funext j; simp [vecXor, Bool.xor_comm]

theorem cliff_assoc {b : Nat} (x y z : CliffElem b) :
    cliffMul (cliffMul x y) z = cliffMul x (cliffMul y z) := by
  apply cliff_ext
  · simp only [cliffMul, beta_xor_left, beta_xor_right]
    cases x.1 <;> cases y.1 <;> cases z.1 <;> cases cliffBeta x.2 y.2 <;>
      cases cliffBeta x.2 z.2 <;> cases cliffBeta y.2 z.2 <;> rfl
  · funext j; simp only [cliffMul, vecXor, Bool.xor_assoc]

theorem z0_mul_ne {b : Nat} (m : CliffElem b) : cliffMul (cliffZ0 b) m ≠ m := by
  intro h
  have := congrArg Prod.fst h
  simp only [cliffMul, cliffZ0, beta_zero_left] at this
  cases m.1 <;> simp at this

theorem comm_formula {b : Nat} (x y : CliffElem b) (hx : IsCliffEven x) (hy : IsCliffEven y) :
    cliffMul x y =
      if interParity x.2 y.2 then cliffMul (cliffZ0 b) (cliffMul y x) else cliffMul y x := by
  have hc := comm_beta x.2 y.2
  unfold IsCliffEven IsEvenVec at hx hy
  rw [hx, hy] at hc
  split_ifs with hi
  · apply cliff_ext
    · simp only [cliffMul, cliffZ0, beta_zero_left]
      rw [hi] at hc
      revert hc
      cases x.1 <;> cases y.1 <;> cases cliffBeta x.2 y.2 <;> cases cliffBeta y.2 x.2 <;> decide
    · simp only [cliffMul, cliffZ0, vecXor_zero_left]; exact vecXor_comm _ _
  · apply cliff_ext
    · simp only [cliffMul]
      rw [Bool.not_eq_true] at hi
      rw [hi] at hc
      revert hc
      cases x.1 <;> cases y.1 <;> cases cliffBeta x.2 y.2 <;> cases cliffBeta y.2 x.2 <;> decide
    · simp only [cliffMul]; exact vecXor_comm _ _

theorem part4_hyper (b : Nat) :
    ∃ (toH : (Fin b → Bool) → (Fin (b - 1) → Bool))
         (fromH : (Fin (b - 1) → Bool) → (Fin b → Bool)),
        (∀ u v, toH (vecXor u v) = vecXor (toH u) (toH v)) ∧
        (∀ w, IsEvenVec (fromH w)) ∧
        (∀ v, IsEvenVec v → fromH (toH v) = v) ∧
        (∀ w, toH (fromH w) = w) := by
  cases b with
  | zero =>
    refine ⟨fun _ => fun j => j.elim0, fun _ => fun j => j.elim0, ?_, ?_, ?_, ?_⟩
    · intro u v; funext j; exact j.elim0
    · intro w; rfl
    · intro v _; funext j; exact j.elim0
    · intro w; funext j; exact j.elim0
  | succ n =>
    try simp only [Nat.add_sub_cancel]
    refine ⟨fun v j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
      fun w j => if h : j.val < n then w ⟨j.val, h⟩ else parityOf w, ?_, ?_, ?_, ?_⟩
    · intro u v; funext j; rfl
    · intro w
      unfold IsEvenVec
      have e : parityOf (fun j : Fin (n+1) => if h : j.val < n then w ⟨j.val, h⟩ else parityOf w)
          = xor (xorFinAux n (fun j : Fin n => (fun j : Fin (n+1) => if h : j.val < n then w ⟨j.val, h⟩ else parityOf w) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
              ((fun j : Fin (n+1) => if h : j.val < n then w ⟨j.val, h⟩ else parityOf w) ⟨n, Nat.lt_succ_self n⟩) := rfl
      rw [e]
      simp only [Fin.is_lt, dif_pos, lt_self_iff_false, dif_neg, not_false_eq_true]
      simp [parityOf]
    · intro v hv
      funext j
      by_cases h : j.val < n
      · simp [h]
      · simp only [h, dif_neg, not_false_eq_true]
        have hj : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := j.isLt; simp; omega)
        unfold IsEvenVec at hv
        have e : parityOf v = xor (xorFinAux n (fun j : Fin n => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
            (v ⟨n, Nat.lt_succ_self n⟩) := rfl
        rw [e] at hv
        rw [hj]
        unfold parityOf
        have key : ∀ p q : Bool, xor p q = false → p = q := by decide
        exact key _ _ hv
    · intro w; funext j; simp

theorem partC_lemma (a : Nat) (c : Fin a → Bool) (hc : ∃ j, c j = true) :
    ∃ (q : (Fin a → Bool) → (Fin (a - 1) → Bool))
          (s : (Fin (a - 1) → Bool) → (Fin a → Bool)),
          (∀ u v, q (vecXor u v) = vecXor (q u) (q v)) ∧
          (∀ w, q (s w) = w) ∧
          (∀ v, q v = (fun _ => false) ↔ v = (fun _ => false) ∨ v = c) := by
  obtain ⟨j0, hj0⟩ := hc
  cases a with
  | zero => exact j0.elim0
  | succ n =>
    try simp only [Nat.add_sub_cancel]
    refine ⟨fun v i => xor (v (j0.succAbove i)) (v j0 && c (j0.succAbove i)),
      fun w => Fin.insertNth j0 false w, ?_, ?_, ?_⟩
    · intro u v; funext i; simp only [vecXor]
      cases u (j0.succAbove i) <;> cases v (j0.succAbove i) <;> cases u j0 <;> cases v j0 <;>
        cases c (j0.succAbove i) <;> rfl
    · intro w; funext i; simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    · intro v
      constructor
      · intro h
        have h' : ∀ i, v (j0.succAbove i) = (v j0 && c (j0.succAbove i)) := by
          intro i
          have := congrFun h i
          simp only at this
          revert this
          cases v (j0.succAbove i) <;> cases (v j0 && c (j0.succAbove i)) <;> simp
        cases hv0 : v j0
        · left; funext j
          rcases Fin.eq_self_or_eq_succAbove j0 j with e | ⟨i, e⟩
          · rw [e, hv0]
          · rw [e, h' i, hv0]; rfl
        · right; funext j
          rcases Fin.eq_self_or_eq_succAbove j0 j with e | ⟨i, e⟩
          · rw [e, hv0, hj0]
          · rw [e, h' i, hv0]; rfl
      · rintro (h | h)
        · subst h; funext i; rfl
        · subst h; funext i; simp [hj0]


theorem even_small (b : Nat) (hb : b ≤ 2) : ∀ v w : Fin b → Bool,
    parityOf v = false → parityOf w = false → interParity v w = false := by
  interval_cases b <;> decide

theorem part4_comm (b : Nat) :
    ((∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → cliffMul x y = cliffMul y x) ↔ b ≤ 2) := by
  constructor
  · intro h
    by_contra hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ b by omega)
    let v : Fin (3 + n) → Bool := fun j => decide (j.val < 2)
    let w : Fin (3 + n) → Bool := fun j => decide (j.val = 1 ∨ j.val = 2)
    have hv : IsCliffEven ((false, v) : CliffElem (3 + n)) := by
      show xorFinAux (3 + n) v = false
      rw [xor_ext 3 n]
      · rfl
      · intro j hj; simp only [v, decide_eq_false_iff_not]; omega
    have hw : IsCliffEven ((false, w) : CliffElem (3 + n)) := by
      show xorFinAux (3 + n) w = false
      rw [xor_ext 3 n]
      · rfl
      · intro j hj; simp only [w, decide_eq_false_iff_not]; omega
    have hi : interParity v w = true := by
      show xorFinAux (3 + n) (fun j => v j && w j) = true
      rw [xor_ext 3 n]
      · rfl
      · intro j hj; simp only [v, w, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have h1 := h _ _ hv hw
    rw [comm_formula _ _ hv hw] at h1
    simp only [hi, if_true] at h1
    exact z0_mul_ne _ h1
  · intro hb x y hx hy
    rw [comm_formula x y hx hy, even_small b hb _ _ hx hy]
    rfl

theorem beta_two (n : Nat) :
    cliffBeta (fun j : Fin (2 + n) => decide (j.val < 2)) (fun j => decide (j.val < 2)) = true := by
  have key : ∀ t : Nat, xorFinAux (2 + n) (fun k : Fin (2 + n) => decide (k.val ≤ t) && decide (t < 2) && decide (k.val < 2))
      = xorFinAux 2 (fun k : Fin 2 => decide (k.val ≤ t) && decide (t < 2) && decide (k.val < 2)) := by
    intro t
    rw [xor_ext 2 n]
    intro k hk; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold cliffBeta
  rw [xor_ext 2 n]
  · simp only [key]
    rfl
  · intro j hj
    apply xor_allfalse
    intro k; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem part4_nonsplit (b : Nat) : 2 ≤ b → ¬ ∃ s : (Fin b → Bool) → CliffElem b,
        (∀ v, IsEvenVec v → (s v).2 = v) ∧
        (∀ u v, IsEvenVec u → IsEvenVec v → s (vecXor u v) = cliffMul (s u) (s v)) := by
  intro hb
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hb
  rintro ⟨s, hs1, hs2⟩
  let v : Fin (2 + n) → Bool := fun j => decide (j.val < 2)
  have hv : IsEvenVec v := by
    show xorFinAux (2 + n) v = false
    rw [xor_ext 2 n]
    · rfl
    · intro j hj; simp only [v, decide_eq_false_iff_not]; omega
  have h0 : IsEvenVec (fun _ : Fin (2 + n) => false) := parity_zero _
  have e1 := hs2 v v hv hv
  have e2 := hs2 _ _ h0 h0
  rw [vecXor_self] at e1 e2
  have f1 := congrArg Prod.fst e1
  have f2 := congrArg Prod.fst e2
  simp only [cliffMul, hs1 v hv, hs1 _ h0, beta_zero_left, Bool.xor_self, Bool.false_xor] at f1 f2
  rw [f2, beta_two] at f1
  exact Bool.false_ne_true f1

/-! Part 2 -/
theorem p2_bezout : ∀ parts : List (Nat × Nat), ∃ u : Fin parts.length → Int,
    ∑ j, u j * ((parts.get j).1 : Int) = (listGcd (partSizes parts) : Int) := by
  intro parts
  induction parts with
  | nil => exact ⟨fun j => j.elim0, by simp [listGcd, partSizes]⟩
  | cons p ps ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨Fin.cons (Nat.gcdA p.1 (listGcd (partSizes ps)))
      (fun j => Nat.gcdB p.1 (listGcd (partSizes ps)) * u j), ?_⟩
    show ∑ j : Fin (ps.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, List.length_cons, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    have e : listGcd (partSizes (p :: ps)) = Nat.gcd p.1 (listGcd (partSizes ps)) := rfl
    rw [e, Nat.gcd_eq_gcd_ab]
    simp only [List.get_eq_getElem] at hu
    rw [← hu, Finset.sum_mul]
    simp only [mul_assoc]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro x _; ring

theorem p2_dvd : ∀ parts : List (Nat × Nat), ∀ p ∈ parts, listGcd (partSizes parts) ∣ p.1 := by
  intro parts
  induction parts with
  | nil => intro p hp; simp at hp
  | cons q qs ih =>
    intro p hp
    have e : listGcd (partSizes (q :: qs)) = Nat.gcd q.1 (listGcd (partSizes qs)) := rfl
    rw [e]
    rcases List.mem_cons.1 hp with h | h
    · subst h; exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih p h)

theorem p2_sum : ∀ parts : List (Nat × Nat), listGcd (partSizes parts) ∣ partSum parts := by
  intro parts
  induction parts with
  | nil => simp [partSum]
  | cons q qs ih =>
    have e : listGcd (partSizes (q :: qs)) = Nat.gcd q.1 (listGcd (partSizes qs)) := rfl
    have e2 : partSum (q :: qs) = q.1 * q.2 + partSum qs := rfl
    rw [e, e2]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (dvd_trans (Nat.gcd_dvd_right _ _) ih)

theorem p2_pos (parts : List (Nat × Nat)) (h : IsTypeAPart parts) : 1 ≤ listGcd (partSizes parts) := by
  obtain ⟨hne, hp⟩ := h
  cases parts with
  | nil => exact absurd rfl hne
  | cons q qs =>
    have e : listGcd (partSizes (q :: qs)) = Nat.gcd q.1 (listGcd (partSizes qs)) := rfl
    rw [e]
    exact Nat.gcd_pos_of_pos_left _ (hp q (List.mem_cons_self ..)).1


theorem part2 : ∀ (parts : List (Nat × Nat)),
      IsTypeAPart parts →
      let k := parts.length
      let vec : Fin k → Nat := fun j => (parts.get j).1
      let d := listGcd (partSizes parts)
      1 ≤ d ∧
      (∃ (toFin : (Fin k → Int) → Fin d) (fromFin : Fin d → (Fin k → Int)),
        (∀ c, IsTorsMod vec (fromFin c)) ∧
        (∀ c, toFin (fromFin c) = c) ∧
        (∀ a b, ModVec vec a b → toFin a = toFin b) ∧
        (∀ a, IsTorsMod vec a → ModVec vec a (fromFin (toFin a))) ∧
        (∀ a b, (toFin (fun j => a j + b j)).val = ((toFin a).val + (toFin b).val) % d)) ∧
      (d ∣ partSum parts) := by
  intro parts hA k vec d
  have hd1 : 1 ≤ d := p2_pos parts hA
  have hdpos : (0 : Int) < (d : Int) := by exact_mod_cast hd1
  have hdne : (d : Int) ≠ 0 := ne_of_gt hdpos
  obtain ⟨u, hu⟩ := p2_bezout parts
  have hdv : ∀ j : Fin k, (d : Int) ∣ (vec j : Int) := fun j =>
    Int.natCast_dvd_natCast.2 (p2_dvd parts _ (List.get_mem _ _))
  let e : Fin k → Int := fun j => (vec j : Int) / (d : Int)
  have hde : ∀ j, (d : Int) * e j = (vec j : Int) := fun j => Int.mul_ediv_cancel' (hdv j)
  have hu' : ∑ j, u j * (vec j : Int) = (d : Int) := hu
  have hue : ∑ j, u j * e j = 1 := by
    apply mul_left_cancel₀ hdne
    have hh : ∀ j, (d : Int) * (u j * e j) = u j * (vec j : Int) := by
      intro j; rw [← hde j]; ring
    rw [Finset.mul_sum, mul_one]; simp_rw [hh]; exact hu'
  let S : (Fin k → Int) → Int := fun a => ∑ j, u j * a j
  have hmod_nonneg : ∀ x : Int, 0 ≤ x % (d : Int) := fun x => Int.emod_nonneg x hdne
  have hmod_lt : ∀ x : Int, x % (d : Int) < (d : Int) := fun x => Int.emod_lt_of_pos x hdpos
  let toFin : (Fin k → Int) → Fin d := fun a => ⟨(S a % (d : Int)).toNat, by
    have h1 := hmod_nonneg (S a); have h2 := hmod_lt (S a); omega⟩
  have htoFin : ∀ a, ((toFin a).val : Int) = S a % (d : Int) := fun a =>
    Int.toNat_of_nonneg (hmod_nonneg _)
  let fromFin : Fin d → (Fin k → Int) := fun c j => (c.val : Int) * e j
  have hSfrom : ∀ c : Fin d, S (fromFin c) = (c.val : Int) := by
    intro c
    show ∑ j, u j * ((c.val : Int) * e j) = _
    rw [show (∑ j, u j * ((c.val : Int) * e j)) = (c.val : Int) * ∑ j, u j * e j by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring, hue, mul_one]
  refine ⟨hd1, ⟨toFin, fromFin, ?_, ?_, ?_, ?_, ?_⟩, p2_sum parts⟩
  · intro c
    refine ⟨d, hd1, (c.val : Int), ?_⟩
    intro j
    show (d : Int) * ((c.val : Int) * e j) - 0 = (c.val : Int) * (vec j : Int)
    rw [← hde j]; ring
  · intro c
    apply Fin.ext
    have h := htoFin (fromFin c)
    rw [hSfrom, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast c.isLt)] at h
    exact_mod_cast h
  · intro a b ⟨q, hq⟩
    apply Fin.ext
    have hS : S a = S b + q * (d : Int) := by
      show ∑ j, u j * a j = ∑ j, u j * b j + q * (d : Int)
      rw [← hu', Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      have := hq j
      linear_combination u j * this
    have h1 := htoFin a
    have h2 := htoFin b
    rw [hS, Int.add_mul_emod_self_right] at h1
    have : ((toFin a).val : Int) = ((toFin b).val : Int) := by rw [h1, h2]
    exact_mod_cast this
  · intro a ⟨m, hm1, q, hq⟩
    have hmne : (m : Int) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hmS : (m : Int) * S a = q * (d : Int) := by
      show (m : Int) * ∑ j, u j * a j = q * (d : Int)
      rw [← hu', Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      have := hq j
      simp only [sub_zero] at this
      linear_combination u j * this
    have haj : ∀ j, a j = S a * e j := by
      intro j
      apply mul_left_cancel₀ hmne
      have := hq j
      simp only [sub_zero] at this
      rw [this, ← mul_assoc, hmS, ← hde j]; ring
    refine ⟨S a / (d : Int), ?_⟩
    intro j
    show a j - ((toFin a).val : Int) * e j = S a / (d : Int) * (vec j : Int)
    rw [htoFin, haj j, ← hde j]
    have := Int.mul_ediv_add_emod (S a) (d : Int)
    linear_combination (-(e j)) * this
  · intro a b
    have hS : S (fun j => a j + b j) = S a + S b := by
      show ∑ j, u j * (a j + b j) = ∑ j, u j * a j + ∑ j, u j * b j
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    have h1 := htoFin (fun j => a j + b j)
    have h2 := htoFin a
    have h3 := htoFin b
    rw [hS, Int.add_emod, ← h2, ← h3] at h1
    have : (((toFin (fun j => a j + b j)).val : Nat) : Int) = (((toFin a).val + (toFin b).val) % d : Nat) := by
      rw [h1]; push_cast; rfl
    exact_mod_cast this

/-! Part 5 -/
theorem half_zero (x : Nat) : x / 2 = 0 ↔ x < 2 := by omega

theorem termC_zero (p : Nat × Nat) (hp : 1 ≤ p.2) :
    (if p.1 % 2 == 1 then p.2 * (p.2 + 1) / 2 else p.2 * (p.2 - 1) / 2) = 0 ↔ (p.1 % 2 = 0 ∧ p.2 = 1) := by
  obtain ⟨i, r⟩ := p
  simp only at hp ⊢
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hp
  by_cases hi : i % 2 = 1
  · simp only [hi, beq_self_eq_true, if_true, half_zero]
    constructor
    · intro h; nlinarith
    · intro h; omega
  · have hi0 : i % 2 = 0 := by omega
    simp only [hi0, if_neg (by decide : ¬ ((0 == 1) = true)), half_zero, Nat.add_sub_cancel_left, true_and]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos s with h' | h'
      · omega
      · nlinarith
    · intro h; have : s = 0 := by omega
      subst this; simp

theorem termBD_zero (p : Nat × Nat) (hp : 1 ≤ p.2) :
    (if p.1 % 2 == 1 then p.2 * (p.2 - 1) / 2 else p.2 * (p.2 + 1) / 2) = 0 ↔ (p.1 % 2 = 1 ∧ p.2 = 1) := by
  obtain ⟨i, r⟩ := p
  simp only at hp ⊢
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hp
  by_cases hi : i % 2 = 1
  · simp only [hi, beq_self_eq_true, if_true, half_zero, Nat.add_sub_cancel_left, true_and]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos s with h' | h'
      · omega
      · nlinarith
    · intro h; have : s = 0 := by omega
      subst this; simp
  · have hi0 : i % 2 = 0 := by omega
    simp only [hi0, if_neg (by decide : ¬ ((0 == 1) = true)), half_zero]
    constructor
    · intro h; nlinarith
    · intro h; omega

theorem dimC_cons (p : Nat × Nat) (ps : List (Nat × Nat)) :
    dimC (p :: ps) = (if p.1 % 2 == 1 then p.2 * (p.2 + 1) / 2 else p.2 * (p.2 - 1) / 2) + dimC ps := rfl

theorem dimBD_cons (p : Nat × Nat) (ps : List (Nat × Nat)) :
    dimBD (p :: ps) = (if p.1 % 2 == 1 then p.2 * (p.2 - 1) / 2 else p.2 * (p.2 + 1) / 2) + dimBD ps := rfl

theorem part5C : ∀ parts : List (Nat × Nat), IsSympPart parts →
    (dimC parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 0 ∧ p.2 = 1) := by
  intro parts
  induction parts with
  | nil => intro _; simp [dimC]
  | cons q qs ih =>
    intro h
    have hq := h q (List.mem_cons_self ..)
    have hqs : IsSympPart qs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [dimC_cons, Nat.add_eq_zero_iff, termC_zero q hq.2.1, ih hqs, List.forall_mem_cons]

theorem part5BD : ∀ parts : List (Nat × Nat), IsOrthPart parts →
    (dimBD parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 1 ∧ p.2 = 1) := by
  intro parts
  induction parts with
  | nil => intro _; simp [dimBD]
  | cons q qs ih =>
    intro h
    have hq := h q (List.mem_cons_self ..)
    have hqs : IsOrthPart qs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [dimBD_cons, Nat.add_eq_zero_iff, termBD_zero q hq.2.1, ih hqs, List.forall_mem_cons]

theorem part5A (parts : List (Nat × Nat)) (hA : IsTypeAPart parts) :
    (dimA parts = 0 ↔ ∃ n, parts = [(n, 1)] ∧ 1 ≤ n) := by
  obtain ⟨hne, hp⟩ := hA
  match parts, hne, hp with
  | [], hne, _ => exact absurd rfl hne
  | [(i, r)], _, hp =>
    have h1 := hp (i, r) (List.mem_singleton_self _)
    simp only at h1
    have e : dimA [(i, r)] = r * r + 0 - 1 := rfl
    rw [e]
    constructor
    · intro h
      have hrr : r * r ≤ 1 := by omega
      have hr : r = 1 := by nlinarith
      exact ⟨i, by rw [hr], h1.1⟩
    · rintro ⟨n, hn, _⟩
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hn
      rw [hn.2]
  | (i, r) :: (i', r') :: rest, _, hp =>
    have h1 := hp (i, r) (List.mem_cons_self ..)
    have h2 := hp (i', r') (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    have e : dimA ((i, r) :: (i', r') :: rest)
        = r * r + (r' * r' + ((rest.map (fun p => p.2 * p.2)).foldr (· + ·) 0)) - 1 := rfl
    rw [e]
    have := Nat.mul_le_mul h1.2 h1.2
    have := Nat.mul_le_mul h2.2 h2.2
    constructor
    · intro h; omega
    · rintro ⟨n, hn, _⟩; simp at hn


theorem spin_iff (parts : List (Nat × Nat)) :
    spinPi1Nontrivial parts = true ↔ ∃ p ∈ oddParts parts, 2 ≤ p.2 := by
  simp [spinPi1Nontrivial, List.any_eq_true]

theorem part3 : ∀ (parts : List (Nat × Nat)),
      IsSympPart parts →
      (centerImgC parts = (fun _ => false) ↔ ∀ p ∈ evenParts parts, p.2 % 2 = 0) ∧
      ((∃ p ∈ evenParts parts, p.2 % 2 = 1) →
        let a := (evenParts parts).length
        ∃ (q : (Fin a → Bool) → (Fin (a - 1) → Bool))
          (s : (Fin (a - 1) → Bool) → (Fin a → Bool)),
          (∀ u v, q (vecXor u v) = vecXor (q u) (q v)) ∧
          (∀ w, q (s w) = w) ∧
          (∀ v, q v = (fun _ => false) ↔ v = (fun _ => false) ∨ v = centerImgC parts)) := by
  intro parts _
  refine ⟨?_, ?_⟩
  · constructor
    · intro h p hp
      obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hp
      have := congrFun h n
      simp only [centerImgC] at this
      revert this
      generalize ((evenParts parts).get n).2 = r
      intro this
      simp at this
      omega
    · intro h; funext j; simp only [centerImgC]
      have := h ((evenParts parts).get j) (List.get_mem _ _)
      show (((evenParts parts).get j).2 % 2 == 1) = false
      rw [this]; rfl
  · rintro ⟨p, hp, hodd⟩
    intro a
    apply partC_lemma
    obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hp
    refine ⟨n, ?_⟩
    show (((evenParts parts).get n).2 % 2 == 1) = true
    rw [hodd]; rfl

theorem part4 : ∀ (b : Nat),
      (∃ (toH : (Fin b → Bool) → (Fin (b - 1) → Bool))
         (fromH : (Fin (b - 1) → Bool) → (Fin b → Bool)),
        (∀ u v, toH (vecXor u v) = vecXor (toH u) (toH v)) ∧
        (∀ w, IsEvenVec (fromH w)) ∧
        (∀ v, IsEvenVec v → fromH (toH v) = v) ∧
        (∀ w, toH (fromH w) = w)) ∧
      (IsCliffEven (cliffOne b) ∧ IsCliffEven (cliffZ0 b) ∧
       (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → IsCliffEven (cliffMul x y)) ∧
       (∀ x : CliffElem b, IsCliffEven x → IsCliffEven (cliffInv x))) ∧
      (∀ x y z : CliffElem b, cliffMul (cliffMul x y) z = cliffMul x (cliffMul y z)) ∧
      (∀ x : CliffElem b, cliffMul (cliffOne b) x = x ∧ cliffMul x (cliffOne b) = x) ∧
      (∀ x : CliffElem b, cliffMul (cliffInv x) x = cliffOne b ∧ cliffMul x (cliffInv x) = cliffOne b) ∧
      (cliffZ0 b ≠ cliffOne b ∧ cliffMul (cliffZ0 b) (cliffZ0 b) = cliffOne b ∧
       ∀ x : CliffElem b, cliffMul (cliffZ0 b) x = cliffMul x (cliffZ0 b)) ∧
      (∀ x y : CliffElem b, (cliffMul x y).2 = vecXor x.2 y.2) ∧
      (∀ v : Fin b → Bool, IsEvenVec v → ∃ x : CliffElem b, IsCliffEven x ∧ x.2 = v) ∧
      (∀ x : CliffElem b, x.2 = (fun _ => false) ↔ x = cliffOne b ∨ x = cliffZ0 b) ∧
      (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y →
        cliffMul x y =
          if interParity x.2 y.2 then cliffMul (cliffZ0 b) (cliffMul y x)
          else cliffMul y x) ∧
      ((∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → cliffMul x y = cliffMul y x) ↔ b ≤ 2) ∧
      (2 ≤ b → ¬ ∃ s : (Fin b → Bool) → CliffElem b,
        (∀ v, IsEvenVec v → (s v).2 = v) ∧
        (∀ u v, IsEvenVec u → IsEvenVec v → s (vecXor u v) = cliffMul (s u) (s v))) := by
  intro b
  refine ⟨part4_hyper b, ⟨parity_zero b, parity_zero b, ?_, ?_⟩, cliff_assoc, ?_, ?_,
    ⟨?_, ?_, ?_⟩, fun _ _ => rfl, ?_, ?_, comm_formula, part4_comm b, part4_nonsplit b⟩
  · intro x y hx hy
    unfold IsCliffEven IsEvenVec at *
    show parityOf (vecXor x.2 y.2) = false
    rw [parity_xor, hx, hy]; rfl
  · intro x hx; exact hx
  · intro x
    constructor
    · apply cliff_ext
      · simp only [cliffMul, cliffOne, beta_zero_left, Bool.false_xor, Bool.xor_false]
      · exact vecXor_zero_left _
    · apply cliff_ext
      · simp only [cliffMul, cliffOne, beta_zero_right, Bool.xor_false]
      · exact vecXor_zero_right _
  · intro x
    constructor
    · apply cliff_ext
      · simp only [cliffMul, cliffInv, cliffOne]
        cases x.1 <;> cases cliffBeta x.2 x.2 <;> rfl
      · exact vecXor_self _
    · apply cliff_ext
      · simp only [cliffMul, cliffInv, cliffOne]
        cases x.1 <;> cases cliffBeta x.2 x.2 <;> rfl
      · exact vecXor_self _
  · intro h
    have := congrArg Prod.fst h
    exact Bool.noConfusion this
  · apply cliff_ext
    · simp only [cliffMul, cliffZ0, cliffOne, beta_zero_left]; rfl
    · exact vecXor_self (fun _ : Fin b => false)
  · intro x
    apply cliff_ext
    · simp only [cliffMul, cliffZ0, beta_zero_left, beta_zero_right]
      cases x.1 <;> rfl
    · exact vecXor_comm _ _
  · intro v hv; exact ⟨(false, v), hv, rfl⟩
  · intro x
    constructor
    · intro h
      cases ha : x.1
      · left; exact cliff_ext ha h
      · right; exact cliff_ext ha h
    · rintro (h | h) <;> rw [h] <;> rfl

theorem q8 : (∃ x y : CliffElem 3,
      IsCliffEven x ∧ IsCliffEven y ∧
      cliffMul x x = cliffZ0 3 ∧
      cliffMul y y = cliffZ0 3 ∧
      cliffMul (cliffMul x y) (cliffMul x y) = cliffZ0 3 ∧
      cliffMul x y = cliffMul (cliffZ0 3) (cliffMul y x)) := by
  refine ⟨(false, fun j => decide (j.val < 2)), (false, fun j => decide (j.val = 1 ∨ j.val = 2)),
    rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals (apply cliff_ext; rfl; decide)

end OMA.P_mo_500775

theorem OMA.solution : type_of% @OMA.S_mo_500775.main := by
  refine ⟨fun G L => OMA.P_mo_500775.part1a G L, OMA.P_mo_500775.part1b, OMA.P_mo_500775.part2,
    OMA.P_mo_500775.part3, OMA.P_mo_500775.part4, OMA.P_mo_500775.q8, OMA.P_mo_500775.spin_iff, ?_⟩
  intro parts
  refine ⟨OMA.P_mo_500775.part5A parts, OMA.P_mo_500775.part5C parts,
    OMA.P_mo_500775.part5BD parts, ?_⟩
  intro hO h0
  rw [OMA.P_mo_500775.part5BD parts hO] at h0
  cases hs : spinPi1Nontrivial parts
  · rfl
  · exfalso
    obtain ⟨p, hp, h2⟩ := (OMA.P_mo_500775.spin_iff parts).1 hs
    have := h0 p (List.mem_filter.1 hp).1
    omega
