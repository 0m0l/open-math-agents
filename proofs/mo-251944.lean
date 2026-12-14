import OMAStatements.S_mo_251944
import Mathlib.Tactic.Ring

open OMA.S_mo_251944

namespace OMA.P_mo_251944

section Part1

theorem TruncPoly2.ext_iff {k : Type*} (u v : TruncPoly2 k) :
    u = v ↔ u.c0 = v.c0 ∧ u.c1 = v.c1 ∧ u.c2 = v.c2 := by
  cases u; cases v; simp

theorem DerTruncPoly2.ext_fun {k : Type*} [CommRing k] {D₁ D₂ : DerTruncPoly2 k}
    (h : D₁.toFun = D₂.toFun) : D₁ = D₂ := by
  cases D₁; cases D₂; cases h; rfl

theorem part1a (k : Type*) [CommRing k] [Nontrivial k]
    (lam : LinearFormTruncPoly2 k) :
    ∃ v : TruncPoly2 k, v ≠ TruncPoly2.zero ∧ ∀ w : TruncPoly2 k, lam.toFun (v.mul w) = 0 := by
  let a : k := lam.toFun ⟨0, 1, 0⟩
  let b : k := lam.toFun ⟨0, 0, 1⟩
  by_cases ha : a = 0
  · refine ⟨⟨0, 1, 0⟩, ?_, ?_⟩
    · intro h
      have h1 : (1 : k) = 0 := congrArg TruncPoly2.c1 h
      exact one_ne_zero h1
    · intro w
      have hw : (TruncPoly2.mk (0 : k) 1 0).mul w = TruncPoly2.smul w.c0 ⟨0, 1, 0⟩ := by
        rw [TruncPoly2.ext_iff]
        refine ⟨?_, ?_, ?_⟩ <;> dsimp [TruncPoly2.mul, TruncPoly2.smul] <;> ring
      rw [hw, lam.map_smul]
      change w.c0 * a = 0
      rw [ha, mul_zero]
  · refine ⟨⟨0, b, -a⟩, ?_, ?_⟩
    · intro h
      have h2 : -a = 0 := congrArg TruncPoly2.c2 h
      exact ha (neg_eq_zero.mp h2)
    · intro w
      have hv : (TruncPoly2.mk (0 : k) b (-a)) =
          (TruncPoly2.smul b ⟨0, 1, 0⟩).add (TruncPoly2.smul (-a) ⟨0, 0, 1⟩) := by
        rw [TruncPoly2.ext_iff]
        refine ⟨?_, ?_, ?_⟩ <;> dsimp [TruncPoly2.add, TruncPoly2.smul] <;> ring
      have hlam : lam.toFun ⟨0, b, -a⟩ = 0 := by
        rw [hv, lam.map_add, lam.map_smul, lam.map_smul]
        change b * a + (-a) * b = 0
        ring
      have hw : (TruncPoly2.mk (0 : k) b (-a)).mul w = TruncPoly2.smul w.c0 ⟨0, b, -a⟩ := by
        rw [TruncPoly2.ext_iff]
        refine ⟨?_, ?_, ?_⟩ <;> dsimp [TruncPoly2.mul, TruncPoly2.smul] <;> ring
      rw [hw, lam.map_smul, hlam, mul_zero]

def zeroDer (k : Type*) [CommRing k] : DerTruncPoly2 k where
  toFun _ := ⟨0, 0, 0⟩
  map_add _ _ := by
    rw [TruncPoly2.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> dsimp [TruncPoly2.add] <;> ring
  map_smul _ _ := by
    rw [TruncPoly2.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> dsimp [TruncPoly2.smul] <;> ring
  leibniz _ _ := by
    rw [TruncPoly2.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> dsimp [TruncPoly2.mul, TruncPoly2.add] <;> ring

def eulerXDer (k : Type*) [CommRing k] : DerTruncPoly2 k where
  toFun w := ⟨0, w.c1, 0⟩
  map_add u v := by
    rw [TruncPoly2.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> dsimp [TruncPoly2.add] <;> ring
  map_smul r u := by
    rw [TruncPoly2.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> dsimp [TruncPoly2.smul] <;> ring
  leibniz u v := by
    rw [TruncPoly2.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> dsimp [TruncPoly2.mul, TruncPoly2.add] <;> ring

theorem part1b (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ ∃ Delta : DerTruncPoly2 k → TruncPoly2 k,
      (∀ D₁ D₂, Delta (D₁.add D₂) = (Delta D₁).add (Delta D₂)) ∧
      (∀ (z : TruncPoly2 k) (D : DerTruncPoly2 k),
        D.toFun z = (Delta (DerTruncPoly2.act z D)).add (z.mul (Delta D)).neg) := by
  rintro ⟨Delta, hadd, hbv⟩
  let D0 := zeroDer k
  let Dx := eulerXDer k
  have hD0add : D0.add D0 = D0 := by
    apply DerTruncPoly2.ext_fun
    funext w
    rw [TruncPoly2.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [DerTruncPoly2.add, TruncPoly2.add, D0, zeroDer] <;> ring
  have hDelta0_eq : Delta D0 = (Delta D0).add (Delta D0) := by
    have h := hadd D0 D0
    rw [hD0add] at h
    exact h
  have hDelta0 : Delta D0 = ⟨0, 0, 0⟩ := by
    rw [TruncPoly2.ext_iff] at hDelta0_eq ⊢
    rcases hDelta0_eq with ⟨h0, h1, h2⟩
    dsimp [TruncPoly2.add] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · calc (Delta D0).c0 = (Delta D0).c0 + (Delta D0).c0 - (Delta D0).c0 := by ring
        _ = (Delta D0).c0 - (Delta D0).c0 := by rw [← h0]
        _ = 0 := by ring
    · calc (Delta D0).c1 = (Delta D0).c1 + (Delta D0).c1 - (Delta D0).c1 := by ring
        _ = (Delta D0).c1 - (Delta D0).c1 := by rw [← h1]
        _ = 0 := by ring
    · calc (Delta D0).c2 = (Delta D0).c2 + (Delta D0).c2 - (Delta D0).c2 := by ring
        _ = (Delta D0).c2 - (Delta D0).c2 := by rw [← h2]
        _ = 0 := by ring
  let x : TruncPoly2 k := ⟨0, 1, 0⟩
  let y : TruncPoly2 k := ⟨0, 0, 1⟩
  have hactx : DerTruncPoly2.act x Dx = D0 := by
    apply DerTruncPoly2.ext_fun
    funext w
    rw [TruncPoly2.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [DerTruncPoly2.act, TruncPoly2.mul, x, Dx, eulerXDer, D0, zeroDer] <;> ring
  have hacty : DerTruncPoly2.act y Dx = D0 := by
    apply DerTruncPoly2.ext_fun
    funext w
    rw [TruncPoly2.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [DerTruncPoly2.act, TruncPoly2.mul, y, Dx, eulerXDer, D0, zeroDer] <;> ring
  have hx := hbv x Dx
  rw [hactx, hDelta0] at hx
  have hy := hbv y Dx
  rw [hacty, hDelta0] at hy
  have hc1 : (1 : k) = -(Delta Dx).c0 := by
    have := congrArg TruncPoly2.c1 hx
    dsimp [Dx, eulerXDer, x, TruncPoly2.add, TruncPoly2.mul, TruncPoly2.neg] at this
    ring_nf at this ⊢
    exact this
  have hc2 : (0 : k) = -(Delta Dx).c0 := by
    have := congrArg TruncPoly2.c2 hy
    dsimp [Dx, eulerXDer, y, TruncPoly2.add, TruncPoly2.mul, TruncPoly2.neg] at this
    ring_nf at this
    exact this
  exact one_ne_zero (hc1.trans hc2.symm)

end Part1

section Part2

theorem part2 (k : Type*) [CommRing k] :
    (∀ u v : DualNum k, (u.mul v).trace = (v.mul u).trace) ∧
    (∀ v : DualNum k, (∀ w : DualNum k, (v.mul w).trace = 0) → v = ⟨0, 0⟩) ∧
    (∀ (c : k) (z : DualNum k),
      DualNum.eulerDer c z =
        (DualNum.mk (-(z.c0 * c)) 0).add (z.mul ⟨-c, 0⟩).neg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    dsimp [DualNum.mul, DualNum.trace]
    ring
  · intro v hv
    have h0 := hv ⟨0, 1⟩
    have h1 := hv ⟨1, 0⟩
    dsimp [DualNum.mul, DualNum.trace] at h0 h1
    cases v
    congr 1
    · simpa using h0
    · simpa using h1
  · intro c z
    dsimp [DualNum.eulerDer, DualNum.add, DualNum.mul, DualNum.neg]
    congr 1 <;> ring

end Part2

section Part3

theorem signPow_zero (k : Type*) [CommRing k] : signPow k 0 = 1 := by
  simp [signPow]

theorem signPow_succ (k : Type*) [CommRing k] (m : ℕ) :
    signPow k (m + 1) = - signPow k m := by
  simp [signPow, pow_succ]

theorem signPow_add (k : Type*) [CommRing k] (a b : ℕ) :
    signPow k (a + b) = signPow k a * signPow k b := by
  simp [signPow, pow_add]

theorem signPow_add_two_mul (k : Type*) [CommRing k] (a b : ℕ) :
    signPow k (a + 2 * b) = signPow k a := by
  simp [signPow, pow_add, pow_mul]

theorem signPow_mul (k : Type*) [CommRing k] (a b : ℕ) :
    (signPow k a) ^ b = signPow k (a * b) := by
  simp [signPow, pow_mul]

theorem even_mul_succ (n : ℕ) : ∃ m, n * (n + 1) = 2 * m := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + n + 1, ?_⟩
    have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [h, hm]
    ring

theorem faceTuple_lt {A : Type*} [Ring A] {n : ℕ} {i : Fin (n + 2)} (hi : i.1 ≤ n)
    {m : Fin (n + 1)} (hm : m.1 < i.1) (a : Fin (n + 2) → A) :
    faceTuple i a m = a ⟨m.1, by omega⟩ := by
  unfold faceTuple
  rw [dif_pos hi, if_pos hm]

theorem faceTuple_eq {A : Type*} [Ring A] {n : ℕ} {i : Fin (n + 2)} (hi : i.1 ≤ n)
    {m : Fin (n + 1)} (hm : m.1 = i.1) (a : Fin (n + 2) → A) :
    faceTuple i a m = a ⟨i.1, by omega⟩ * a ⟨i.1 + 1, by omega⟩ := by
  unfold faceTuple
  rw [dif_pos hi, if_neg (by omega), if_pos hm]

theorem faceTuple_gt {A : Type*} [Ring A] {n : ℕ} {i : Fin (n + 2)} (hi : i.1 ≤ n)
    {m : Fin (n + 1)} (hm : i.1 < m.1) (a : Fin (n + 2) → A) :
    faceTuple i a m = a ⟨m.1 + 1, by omega⟩ := by
  unfold faceTuple
  rw [dif_pos hi, if_neg (by omega), if_neg (by omega)]

theorem faceTuple_last_zero {A : Type*} [Ring A] {n : ℕ} {i : Fin (n + 2)} (hi : i.1 = n + 1)
    {m : Fin (n + 1)} (hm : m.1 = 0) (a : Fin (n + 2) → A) :
    faceTuple i a m = a ⟨n + 1, by omega⟩ * a ⟨0, by omega⟩ := by
  unfold faceTuple
  rw [dif_neg (by omega), if_pos hm]

theorem faceTuple_last_pos {A : Type*} [Ring A] {n : ℕ} {i : Fin (n + 2)} (hi : i.1 = n + 1)
    {m : Fin (n + 1)} (hm : 0 < m.1) (a : Fin (n + 2) → A) :
    faceTuple i a m = a ⟨m.1, by omega⟩ := by
  unfold faceTuple
  rw [dif_neg (by omega), if_neg (by omega)]

theorem fin_cons_zero_mk {α : Type*} {n : ℕ} (x : α) (f : Fin n → α) (p : 0 < n + 1) :
    @Fin.cons n (fun _ => α) x f ⟨0, p⟩ = x := by
  rw [show (⟨0, p⟩ : Fin (n + 1)) = 0 from Fin.ext (by simp)]
  exact @Fin.cons_zero n (fun _ => α) x f

theorem fin_cons_succ_mk {α : Type*} {n : ℕ} (x : α) (f : Fin n → α) (k : ℕ) (hk : k < n)
    (p : k + 1 < n + 1) :
    @Fin.cons n (fun _ => α) x f ⟨k + 1, p⟩ = f ⟨k, hk⟩ := by
  rw [show (⟨k + 1, p⟩ : Fin (n + 1)) = Fin.succ ⟨k, hk⟩ from Fin.ext rfl]
  exact @Fin.cons_succ n (fun _ => α) x f ⟨k, hk⟩

theorem faceTuple_zero_cons {A : Type*} [Ring A] {n : ℕ} (a : Fin (n + 2) → A) :
    faceTuple ⟨0, by omega⟩ (Fin.cons 1 a) = a := by
  funext m
  have h0 : (⟨0, by omega⟩ : Fin (n + 3)).1 ≤ n + 1 := by dsimp; omega
  by_cases hm0 : m.1 = 0
  · rw [faceTuple_eq h0 (by dsimp; omega)]
    dsimp only
    rw [fin_cons_zero_mk 1 a, fin_cons_succ_mk 1 a 0 (by omega), one_mul]
    exact congrArg a (Fin.ext hm0.symm)
  · rw [faceTuple_gt h0 (by dsimp; omega)]
    have hsucc : (⟨m.1 + 1, by omega⟩ : Fin (n + 3)) = Fin.succ m := Fin.ext rfl
    rw [hsucc, Fin.cons_succ]

theorem faceTuple_succ_cons {A : Type*} [Ring A] {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 2) → A) :
    faceTuple ⟨i.1 + 1, by omega⟩ (Fin.cons 1 a) = Fin.cons 1 (faceTuple ⟨i.1, by omega⟩ a) := by
  funext m
  have hi1 : (⟨i.1 + 1, by omega⟩ : Fin (n + 3)).1 ≤ n + 1 := by dsimp; omega
  have hi0 : (⟨i.1, by omega⟩ : Fin (n + 2)).1 ≤ n := by dsimp; omega
  refine Fin.cases ?_ ?_ m
  · rw [faceTuple_lt hi1 (by dsimp; omega)]
    rfl
  · intro m'
    simp only [Fin.cons_succ]
    by_cases hlt : m'.1 < i.1
    · rw [faceTuple_lt hi1 (by dsimp; omega), faceTuple_lt hi0 (by dsimp; omega)]
      have hsucc : (⟨(Fin.succ m').1, by omega⟩ : Fin (n + 3)) = Fin.succ ⟨m'.1, by omega⟩ :=
        Fin.ext rfl
      rw [hsucc, Fin.cons_succ]
    · by_cases heq : m'.1 = i.1
      · rw [faceTuple_eq hi1 (by dsimp; omega), faceTuple_eq hi0 (by dsimp; omega)]
        dsimp only
        rw [fin_cons_succ_mk 1 a i.1 (by omega), fin_cons_succ_mk 1 a (i.1 + 1) (by omega)]
      · rw [faceTuple_gt hi1 (by dsimp; omega), faceTuple_gt hi0 (by dsimp; omega)]
        have hs : (⟨(Fin.succ m').1 + 1, by omega⟩ : Fin (n + 3)) = Fin.succ ⟨m'.1 + 1, by omega⟩ :=
          Fin.ext rfl
        rw [hs, Fin.cons_succ]

theorem part3_homotopy {k A : Type*} [CommRing k] [Ring A] (n : ℕ)
    (f : Cochain k A (n + 1)) (a : Fin (n + 2) → A) :
    barCoboundary (extraDeg f) a + extraDeg (barCoboundary f) a = f a := by
  have hL : barCoboundary (extraDeg f) a =
      ∑ i : Fin (n + 1), signPow k i.1 * f (Fin.cons 1 (faceTuple ⟨i.1, by omega⟩ a)) := rfl
  have hR : extraDeg (barCoboundary f) a =
      f a + ∑ i : Fin (n + 1), (- signPow k i.1) * f (Fin.cons 1 (faceTuple ⟨i.1, by omega⟩ a)) := by
    unfold extraDeg barCoboundary
    rw [Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, signPow_zero, one_mul]
      rw [faceTuple_zero_cons]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, signPow_succ, neg_mul]
      rw [faceTuple_succ_cons]
  rw [hL, hR]
  have hneg : (∑ i : Fin (n + 1), (- signPow k i.1) * f (Fin.cons 1 (faceTuple ⟨i.1, by omega⟩ a))) =
      - ∑ i : Fin (n + 1), signPow k i.1 * f (Fin.cons 1 (faceTuple ⟨i.1, by omega⟩ a)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [neg_mul]
  rw [hneg]
  ring

theorem cycTuple_apply {A : Type*} {n : ℕ} (a : Fin (n + 1) → A) (m : Fin (n + 1)) :
    cycTuple a m = a ⟨(m.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  unfold cycTuple
  by_cases hm : m.1 = 0
  · rw [if_pos hm]
    refine congrArg a (Fin.ext ?_)
    dsimp only
    rw [hm, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  · rw [if_neg hm]
    refine congrArg a (Fin.ext ?_)
    dsimp only
    have hlt : m.1 - 1 < n + 1 := by omega
    have heq : m.1 + n = (m.1 - 1) + (n + 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

theorem cycTuple_iterate {A : Type*} {n : ℕ} (r : ℕ) (a : Fin (n + 1) → A) (m : Fin (n + 1)) :
    (cycTuple^[r] a) m = a ⟨(m.1 + r * n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  induction r generalizing m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_mul, add_zero]
    exact congrArg a (Fin.ext (Nat.mod_eq_of_lt m.2).symm)
  | succ r ih =>
    rw [Function.iterate_succ_apply', cycTuple_apply, ih]
    refine congrArg a (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.succ_mul, add_comm (r * n) n, ← add_assoc]

theorem cycTuple_period {A : Type*} {n : ℕ} (a : Fin (n + 1) → A) :
    cycTuple^[n + 1] a = a := by
  funext m
  rw [cycTuple_iterate]
  refine congrArg a (Fin.ext ?_)
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2]

theorem cycOpPow_eq {k A : Type*} [CommRing k] {n : ℕ} (r : ℕ) (f : Cochain k A n)
    (a : Fin (n + 1) → A) :
    cycOpPow r f a = signPow k (n * r) * f (cycTuple^[r] a) := by
  induction r generalizing a with
  | zero =>
    simp [cycOpPow, signPow_zero]
  | succ r ih =>
    rw [cycOpPow, cycOp, ih, Function.iterate_succ_apply, ← mul_assoc, ← signPow_add]
    congr 2
    ring

theorem cycOpPow_period {k A : Type*} [CommRing k] {n : ℕ} (f : Cochain k A n) :
    cycOpPow (n + 1) f = f := by
  funext a
  rw [cycOpPow_eq, cycTuple_period]
  obtain ⟨m, hm⟩ := even_mul_succ n
  rw [hm, ← zero_add (2 * m), signPow_add_two_mul, signPow_zero, one_mul]

theorem cycOp_sub {k A : Type*} [CommRing k] {n : ℕ} (f g : Cochain k A n) (a : Fin (n + 1) → A) :
    cycOp (fun x => f x - g x) a = cycOp f a - cycOp g a := by
  simp [cycOp, mul_sub]

theorem cycOpPow_sub {k A : Type*} [CommRing k] {n : ℕ} (r : ℕ) (f g : Cochain k A n)
    (a : Fin (n + 1) → A) :
    cycOpPow r (fun x => f x - g x) a = cycOpPow r f a - cycOpPow r g a := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    simp only [cycOpPow, cycOp]
    rw [ih, mul_sub]

theorem cycOpPow_cycOp {k A : Type*} [CommRing k] {n : ℕ} (r : ℕ) (f : Cochain k A n) :
    cycOpPow r (cycOp f) = cycOp (cycOpPow r f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [cycOpPow, ih]

theorem cycOp_normOp {k A : Type*} [CommRing k] {n : ℕ} (f : Cochain k A n)
    (a : Fin (n + 1) → A) :
    cycOp (normOp f) a = ∑ r : Fin (n + 1), cycOpPow (r.1 + 1) f a := by
  simp only [normOp, cycOp, Finset.mul_sum]
  rfl

theorem sum_telescope {k : Type*} [CommRing k] (n : ℕ) (g : ℕ → k) (hg : g (n + 1) = g 0) :
    ∑ r : Fin (n + 1), g r.1 = ∑ r : Fin (n + 1), g (r.1 + 1) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  rw [hg, add_comm]

theorem part3_norm {k A : Type*} [CommRing k] [Ring A] (n : ℕ)
    (f : Cochain k A n) (a : Fin (n + 1) → A) :
    normOp f a - cycOp (normOp f) a = 0 ∧
    normOp (fun x => f x - cycOp f x) a = 0 := by
  have htel : ∑ r : Fin (n + 1), cycOpPow r.1 f a = ∑ r : Fin (n + 1), cycOpPow (r.1 + 1) f a :=
    sum_telescope n (fun r => cycOpPow r f a) (by rw [cycOpPow_period]; rfl)
  refine ⟨?_, ?_⟩
  · rw [cycOp_normOp]
    change (∑ r : Fin (n + 1), cycOpPow r.1 f a) - (∑ r : Fin (n + 1), cycOpPow (r.1 + 1) f a) = 0
    rw [htel, sub_self]
  · unfold normOp
    have hsub : (∑ r : Fin (n + 1), cycOpPow r.1 (fun x => f x - cycOp f x) a) =
        ∑ r : Fin (n + 1), (cycOpPow r.1 f a - cycOpPow (r.1 + 1) f a) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [cycOpPow_sub, cycOpPow_cycOp]
      rfl
    rw [hsub, Finset.sum_sub_distrib, htel, sub_self]

theorem cycTuple_zero {A : Type*} {n : ℕ} (a : Fin (n + 1) → A) {m : Fin (n + 1)}
    (hm : m.1 = 0) : cycTuple a m = a ⟨n, by omega⟩ := by
  unfold cycTuple
  rw [if_pos hm]

theorem cycTuple_pos {A : Type*} {n : ℕ} (a : Fin (n + 1) → A) {m : Fin (n + 1)}
    (hm : 0 < m.1) : cycTuple a m = a ⟨m.1 - 1, by omega⟩ := by
  unfold cycTuple
  rw [if_neg (by omega)]

theorem faceTuple_zero_cycTuple {A : Type*} [Ring A] {n : ℕ} (a : Fin (n + 2) → A) :
    faceTuple (0 : Fin (n + 2)) (cycTuple a) = faceTuple ⟨n + 1, by omega⟩ a := by
  funext m
  have h0 : (0 : Fin (n + 2)).1 ≤ n := by simp only [Fin.val_zero]; omega
  have hn : (⟨n + 1, by omega⟩ : Fin (n + 2)).1 = n + 1 := rfl
  by_cases hm : m.1 = 0
  · rw [faceTuple_eq h0 (by simp only [Fin.val_zero]; exact hm), faceTuple_last_zero hn hm]
    rw [cycTuple_zero a (by simp), cycTuple_pos a (by simp)]
    rfl
  · have h0val : (0 : Fin (n + 2)).1 = 0 := rfl
    rw [faceTuple_gt h0 (by rw [h0val]; omega), faceTuple_last_pos hn (by omega)]
    rw [cycTuple_pos a (by dsimp; omega)]
    rfl

theorem faceTuple_succ_cycTuple {A : Type*} [Ring A] {n : ℕ} (i : Fin (n + 1))
    (a : Fin (n + 2) → A) :
    faceTuple i.succ (cycTuple a) = cycTuple (faceTuple ⟨i.1, by omega⟩ a) := by
  funext m
  have hi_le : (⟨i.1, by omega⟩ : Fin (n + 2)).1 ≤ n := by dsimp; omega
  by_cases hin : i.1 < n
  · have his : (i.succ).1 ≤ n := by dsimp; omega
    by_cases hm0 : m.1 = 0
    · rw [faceTuple_lt his (by dsimp; omega), cycTuple_zero _ hm0]
      rw [cycTuple_zero a (by dsimp; omega), faceTuple_gt hi_le (by dsimp; omega)]
    · rw [cycTuple_pos _ (by omega)]
      by_cases hlt : m.1 - 1 < i.1
      · rw [faceTuple_lt his (by dsimp; omega), faceTuple_lt hi_le (by dsimp; omega)]
        rw [cycTuple_pos a (by dsimp; omega)]
      · by_cases heq : m.1 - 1 = i.1
        · rw [faceTuple_eq his (by dsimp; omega), faceTuple_eq hi_le (by dsimp; omega)]
          rw [cycTuple_pos a (by dsimp; omega), cycTuple_pos a (by dsimp; omega)]
          congr 1 <;> exact congrArg a (Fin.ext (by dsimp; omega))
        · rw [faceTuple_gt his (by dsimp; omega), faceTuple_gt hi_le (by dsimp; omega)]
          rw [cycTuple_pos a (by dsimp; omega)]
          exact congrArg a (Fin.ext (by dsimp; omega))
  · have hin_eq : i.1 = n := by omega
    have his : (i.succ).1 = n + 1 := by dsimp; omega
    by_cases hm0 : m.1 = 0
    · rw [faceTuple_last_zero his hm0, cycTuple_zero _ hm0]
      rw [cycTuple_pos a (by dsimp; omega), cycTuple_zero a rfl]
      rw [faceTuple_eq hi_le (by dsimp; omega)]
      congr 1
      · exact congrArg a (Fin.ext (by dsimp; omega))
      · exact congrArg a (Fin.ext (by dsimp; omega))
    · rw [faceTuple_last_pos his (by omega), cycTuple_pos _ (by dsimp; omega)]
      rw [cycTuple_pos _ (by omega), faceTuple_lt hi_le (by dsimp; omega)]

theorem part3_cyc_hoch {k A : Type*} [CommRing k] [Ring A] (n : ℕ)
    (f : Cochain k A n) (a : Fin (n + 2) → A) :
    hochCoboundary f a - cycOp (hochCoboundary f) a =
      barCoboundary (fun x => f x - cycOp f x) a := by
  unfold hochCoboundary cycOp barCoboundary
  have hL : (∑ i : Fin (n + 2), signPow k i.1 * f (faceTuple i a)) =
      (∑ i : Fin (n + 1), signPow k i.1 * f (faceTuple ⟨i.1, by omega⟩ a)) +
        signPow k (n + 1) * f (faceTuple ⟨n + 1, by omega⟩ a) := by
    rw [Fin.sum_univ_castSucc]
    rfl
  have hR : signPow k (n + 1) * (∑ j : Fin (n + 2), signPow k j.1 * f (faceTuple j (cycTuple a))) =
      signPow k (n + 1) * f (faceTuple ⟨n + 1, by omega⟩ a) +
        ∑ i : Fin (n + 1), signPow k i.1 * (signPow k n * f (cycTuple (faceTuple ⟨i.1, by omega⟩ a))) := by
    rw [Fin.sum_univ_succ, mul_add]
    congr 1
    · simp only [Fin.val_zero, signPow_zero, one_mul, faceTuple_zero_cycTuple]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [faceTuple_succ_cycTuple]
      simp only [Fin.val_succ, ← mul_assoc]
      congr 1
      rw [signPow_succ, signPow_succ]
      ring
  rw [hL, hR]
  have hrhs : (∑ i : Fin (n + 1), signPow k i.1 *
      (f (faceTuple ⟨i.1, by omega⟩ a) - signPow k n * f (cycTuple (faceTuple ⟨i.1, by omega⟩ a)))) =
      (∑ i : Fin (n + 1), signPow k i.1 * f (faceTuple ⟨i.1, by omega⟩ a)) -
      (∑ i : Fin (n + 1), signPow k i.1 * (signPow k n * f (cycTuple (faceTuple ⟨i.1, by omega⟩ a)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_sub]
  rw [hrhs]
  ring

theorem faceTuple_cycTuplePow {A : Type*} [Ring A] {n : ℕ} (r : ℕ) (hr : r ≤ n)
    (i : Fin (n + 2)) (a : Fin (n + 2) → A) :
    (∀ h : i.1 + r ≤ n, faceTuple ⟨i.1 + r, by omega⟩ (cycTuple^[r] a) = cycTuple^[r] (faceTuple i a)) ∧
    (∀ h : n + 1 ≤ i.1 + r, faceTuple ⟨i.1 + r - (n + 1), by omega⟩ (cycTuple^[r + 1] a) =
      cycTuple^[r] (faceTuple i a)) := by
  induction r generalizing i a with
  | zero =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [add_zero, Function.iterate_zero, id_eq]
    · have hi : i.1 = n + 1 := by omega
      have hid : i = ⟨n + 1, by omega⟩ := Fin.ext hi
      have hsub : i.1 + 0 - (n + 1) = 0 := by omega
      simp only [hsub, zero_add, Function.iterate_one, Function.iterate_zero, id_eq]
      have hft : faceTuple i a = faceTuple ⟨n + 1, by omega⟩ a :=
        congrArg (fun x => faceTuple x a) hid
      rw [hft]
      exact faceTuple_zero_cycTuple a
  | succ r ih =>
    have hr' : r ≤ n := by omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hin : i.1 ≤ n := by omega
      have hcomm : cycTuple (faceTuple i a) = faceTuple ⟨i.1 + 1, by omega⟩ (cycTuple a) := by
        have hsub := faceTuple_succ_cycTuple ⟨i.1, by omega⟩ a
        exact hsub.symm
      conv_rhs => rw [Function.iterate_succ_apply, hcomm]
      have ih1 := (ih hr' ⟨i.1 + 1, by omega⟩ (cycTuple a)).1 (by dsimp; omega)
      rw [← ih1, Function.iterate_succ_apply]
      congr 2
      dsimp; omega
    · by_cases hin : i.1 ≤ n
      · have hcomm : cycTuple (faceTuple i a) = faceTuple ⟨i.1 + 1, by omega⟩ (cycTuple a) := by
          have hsub := faceTuple_succ_cycTuple ⟨i.1, by omega⟩ a
          exact hsub.symm
        conv_rhs => rw [Function.iterate_succ_apply, hcomm]
        have ih2 := (ih hr' ⟨i.1 + 1, by omega⟩ (cycTuple a)).2 (by dsimp; omega)
        rw [← ih2, Function.iterate_succ_apply (f := cycTuple) (n := r + 1)]
        congr 2
        dsimp; omega
      · have hi : i.1 = n + 1 := by omega
        have hid : i = ⟨n + 1, by omega⟩ := Fin.ext hi
        have hcomm : cycTuple (faceTuple i a) = faceTuple ⟨1, by omega⟩ (cycTuple (cycTuple a)) := by
          have hft : faceTuple i a = faceTuple ⟨n + 1, by omega⟩ a :=
            congrArg (fun x => faceTuple x a) hid
          rw [hft, ← faceTuple_zero_cycTuple a]
          have hsub := faceTuple_succ_cycTuple ⟨0, by omega⟩ (cycTuple a)
          exact hsub.symm
        conv_rhs => rw [Function.iterate_succ_apply, hcomm]
        have ih1 := (ih hr' ⟨1, by omega⟩ (cycTuple (cycTuple a))).1 (by
          have h1val : (⟨1, by omega⟩ : Fin (n + 2)).1 = 1 := rfl
          rw [h1val]; omega)
        rw [← ih1]
        have hiter : cycTuple^[r] (cycTuple (cycTuple a)) = cycTuple^[r + 2] a := by
          rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
        rw [hiter]
        congr 2
        have h1val : (⟨1, by omega⟩ : Fin (n + 2)).1 = 1 := rfl
        rw [hi, h1val]; omega

def bnEquiv (n : ℕ) : Fin (n + 2) × Fin (n + 1) ≃ Fin (n + 2) × Fin (n + 1) where
  toFun p :=
    if h : p.1.1 + p.2.1 ≤ n then
      (⟨p.2.1, by omega⟩, ⟨p.1.1 + p.2.1, by omega⟩)
    else
      (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1 + p.2.1 - (n + 1), by omega⟩)
  invFun q :=
    if h : q.1.1 ≤ q.2.1 then
      (⟨q.2.1 - q.1.1, by omega⟩, ⟨q.1.1, by omega⟩)
    else
      (⟨q.2.1 + (n + 2) - q.1.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
    dsimp only
    by_cases h1 : i + r ≤ n
    · rw [dif_pos h1]
      dsimp only
      rw [dif_pos (by omega)]
      ext <;> dsimp only <;> omega
    · rw [dif_neg h1]
      dsimp only
      rw [dif_neg (by omega)]
      ext <;> dsimp only <;> omega
  right_inv q := by
    rcases q with ⟨⟨s, hs⟩, ⟨j, hj⟩⟩
    dsimp only
    by_cases h1 : s ≤ j
    · rw [dif_pos h1]
      dsimp only
      rw [dif_pos (by omega)]
      ext <;> dsimp only <;> omega
    · rw [dif_neg h1]
      dsimp only
      rw [dif_neg (by omega)]
      ext <;> dsimp only <;> omega

theorem part3_hoch_norm {k A : Type*} [CommRing k] [Ring A] (n : ℕ)
    (f : Cochain k A n) (a : Fin (n + 2) → A) :
    hochCoboundary (normOp f) a = normOp (barCoboundary f) a := by
  unfold hochCoboundary normOp barCoboundary
  simp_rw [cycOpPow_eq, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hcast : ∀ (j : Fin (n + 1)) (hj : j.1 < n + 2),
      (⟨j.1, hj⟩ : Fin (n + 2)) = Fin.castSucc j := fun _ _ => rfl
  simp_rw [hcast]
  apply Fintype.sum_equiv (bnEquiv n)
  intro p
  rcases p with ⟨i, r⟩
  by_cases h : i.1 + r.1 ≤ n
  · have hq : bnEquiv n (i, r) = (⟨r.1, by omega⟩, ⟨i.1 + r.1, by omega⟩) := by
      simp [bnEquiv, h]
    rw [hq]
    dsimp only
    rw [← mul_assoc, ← signPow_add, ← mul_assoc, ← signPow_add]
    have hface := (faceTuple_cycTuplePow r.1 (by omega) i a).1 h
    have hcs : Fin.castSucc (⟨i.1 + r.1, by omega⟩ : Fin (n + 1)) = ⟨i.1 + r.1, by omega⟩ := rfl
    rw [hcs, hface]
    have hpow : (n + 1) * r.1 + (i.1 + r.1) = (i.1 + n * r.1) + 2 * r.1 := by ring
    have hsgn : signPow k ((n + 1) * r.1 + (i.1 + r.1)) = signPow k (i.1 + n * r.1) := by
      rw [hpow, signPow_add_two_mul]
    rw [hsgn]
  · have hq : bnEquiv n (i, r) = (⟨r.1 + 1, by omega⟩, ⟨i.1 + r.1 - (n + 1), by omega⟩) := by
      simp [bnEquiv, h]
    rw [hq]
    dsimp only
    rw [← mul_assoc, ← signPow_add, ← mul_assoc, ← signPow_add]
    have hface := (faceTuple_cycTuplePow r.1 (by omega) i a).2 (by omega)
    have hcs : Fin.castSucc (⟨i.1 + r.1 - (n + 1), by omega⟩ : Fin (n + 1)) =
        ⟨i.1 + r.1 - (n + 1), by omega⟩ := rfl
    rw [hcs, hface]
    have hsub : n + 1 + (i.1 + r.1 - (n + 1)) = i.1 + r.1 := by omega
    have hpow : (n + 1) * (r.1 + 1) + (i.1 + r.1 - (n + 1)) = (i.1 + n * r.1) + 2 * r.1 := by
      calc (n + 1) * (r.1 + 1) + (i.1 + r.1 - (n + 1))
          = (n + 1) * r.1 + (n + 1 + (i.1 + r.1 - (n + 1))) := by ring
        _ = (n + 1) * r.1 + (i.1 + r.1) := by rw [hsub]
        _ = (i.1 + n * r.1) + 2 * r.1 := by ring
    have hsgn : signPow k ((n + 1) * (r.1 + 1) + (i.1 + r.1 - (n + 1))) = signPow k (i.1 + n * r.1) := by
      rw [hpow, signPow_add_two_mul]
    rw [hsgn]

theorem faceTuple_faceTuple_of_le {A : Type*} [Ring A] {n : ℕ}
    (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : i.1 ≤ j.1) (a : Fin (n + 3) → A) :
    faceTuple j (faceTuple i a) =
      faceTuple ⟨i.1, by omega⟩ (faceTuple ⟨j.1 + 1, by omega⟩ a) := by
  funext m
  have hi_le : i.1 ≤ n + 1 := by omega
  by_cases hj_le : j.1 ≤ n
  · have hi_le' : (⟨i.1, by omega⟩ : Fin (n + 2)).1 ≤ n := by dsimp; omega
    have hj1_le : (⟨j.1 + 1, by omega⟩ : Fin (n + 3)).1 ≤ n + 1 := by dsimp; omega
    by_cases hm_lt_i : m.1 < i.1
    · rw [faceTuple_lt hj_le (by omega), faceTuple_lt hi_le (by dsimp; omega)]
      rw [faceTuple_lt hi_le' (by dsimp; omega), faceTuple_lt hj1_le (by dsimp; omega)]
    · by_cases hm_eq_i : m.1 = i.1
      · by_cases hij_eq : i.1 = j.1
        · rw [faceTuple_eq hj_le (by omega), faceTuple_eq hi_le (by dsimp; omega)]
          rw [faceTuple_gt hi_le (by dsimp; omega)]
          rw [faceTuple_eq hi_le' (by dsimp; omega), faceTuple_lt hj1_le (by dsimp; omega)]
          rw [faceTuple_eq hj1_le (by dsimp; omega)]
          rw [mul_assoc]
          congr 1
          congr 1
          exact congrArg a (Fin.ext (by dsimp; omega))
        · rw [faceTuple_lt hj_le (by omega), faceTuple_eq hi_le (by dsimp; omega)]
          rw [faceTuple_eq hi_le' (by dsimp; omega)]
          rw [faceTuple_lt hj1_le (by dsimp; omega), faceTuple_lt hj1_le (by dsimp; omega)]
      · by_cases hm_lt_j : m.1 < j.1
        · rw [faceTuple_lt hj_le hm_lt_j, faceTuple_gt hi_le (by dsimp; omega)]
          rw [faceTuple_gt hi_le' (by dsimp; omega), faceTuple_lt hj1_le (by dsimp; omega)]
        · by_cases hm_eq_j : m.1 = j.1
          · rw [faceTuple_eq hj_le hm_eq_j, faceTuple_gt hi_le (by dsimp; omega)]
            rw [faceTuple_gt hi_le (by dsimp; omega)]
            rw [faceTuple_gt hi_le' (by dsimp; omega), faceTuple_eq hj1_le (by dsimp; omega)]
          · rw [faceTuple_gt hj_le (by omega), faceTuple_gt hi_le (by dsimp; omega)]
            rw [faceTuple_gt hi_le' (by dsimp; omega), faceTuple_gt hj1_le (by dsimp; omega)]
  · have hj_eq : j.1 = n + 1 := by omega
    have hj1_eq : (⟨j.1 + 1, by omega⟩ : Fin (n + 3)).1 = n + 2 := by dsimp; omega
    by_cases hm0 : m.1 = 0
    · rw [faceTuple_last_zero hj_eq hm0]
      by_cases hi0 : i.1 = 0
      · have hi_le' : (⟨i.1, by omega⟩ : Fin (n + 2)).1 ≤ n := by dsimp; omega
        rw [faceTuple_gt hi_le (by dsimp; omega), faceTuple_eq hi_le (by dsimp; omega)]
        rw [faceTuple_eq hi_le' (by dsimp; omega)]
        rw [faceTuple_last_zero hj1_eq (by dsimp; omega), faceTuple_last_pos hj1_eq (by dsimp; omega)]
        rw [mul_assoc]
        congr 1
        congr 1
        exact congrArg a (Fin.ext (by dsimp; omega))
      · by_cases hin : i.1 ≤ n
        · have hi_le' : (⟨i.1, by omega⟩ : Fin (n + 2)).1 ≤ n := by dsimp; omega
          rw [faceTuple_gt hi_le (by dsimp; omega), faceTuple_lt hi_le (by dsimp; omega)]
          rw [faceTuple_lt hi_le' (by dsimp; omega), faceTuple_last_zero hj1_eq (by dsimp; omega)]
        · have hi_val : i.1 = n + 1 := by omega
          have hi_eq : (⟨i.1, by omega⟩ : Fin (n + 2)).1 = n + 1 := by dsimp; omega
          rw [faceTuple_eq hi_le (by dsimp; omega), faceTuple_lt hi_le (by dsimp; omega)]
          rw [faceTuple_last_zero hi_eq hm0]
          rw [faceTuple_last_pos hj1_eq (by dsimp; omega), faceTuple_last_zero hj1_eq rfl]
          rw [mul_assoc]
          congr 1
          · exact congrArg a (Fin.ext (by dsimp; omega))
          · congr 1
            exact congrArg a (Fin.ext (by dsimp; omega))
    · rw [faceTuple_last_pos hj_eq (by omega)]
      by_cases hin : i.1 ≤ n
      · have hi_le' : (⟨i.1, by omega⟩ : Fin (n + 2)).1 ≤ n := by dsimp; omega
        by_cases hm_lt_i : m.1 < i.1
        · rw [faceTuple_lt hi_le (by dsimp; omega)]
          rw [faceTuple_lt hi_le' (by dsimp; omega), faceTuple_last_pos hj1_eq (by dsimp; omega)]
        · by_cases hm_eq_i : m.1 = i.1
          · rw [faceTuple_eq hi_le (by dsimp; omega)]
            rw [faceTuple_eq hi_le' (by dsimp; omega)]
            rw [faceTuple_last_pos hj1_eq (by dsimp; omega), faceTuple_last_pos hj1_eq (by dsimp; omega)]
          · rw [faceTuple_gt hi_le (by dsimp; omega)]
            rw [faceTuple_gt hi_le' (by dsimp; omega), faceTuple_last_pos hj1_eq (by dsimp; omega)]
      · have hi_eq : (⟨i.1, by omega⟩ : Fin (n + 2)).1 = n + 1 := by dsimp; omega
        rw [faceTuple_lt hi_le (by dsimp; omega)]
        rw [faceTuple_last_pos hi_eq (by omega), faceTuple_last_pos hj1_eq (by dsimp; omega)]

theorem part3_hoch_sq {k A : Type*} [CommRing k] [Ring A] (n : ℕ)
    (f : Cochain k A n) (a : Fin (n + 3) → A) :
    hochCoboundary (hochCoboundary f) a = 0 := by
  unfold hochCoboundary
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let term : Fin (n + 3) × Fin (n + 2) → k := fun p =>
    signPow k (p.1.1 + p.2.1) * f (faceTuple p.2 (faceTuple p.1 a))
  have hrew : (∑ p : Fin (n + 3) × Fin (n + 2),
      signPow k p.1.1 * (signPow k p.2.1 * f (faceTuple p.2 (faceTuple p.1 a)))) =
      ∑ p : Fin (n + 3) × Fin (n + 2), term p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [term]
    rw [← mul_assoc, signPow_add]
  rw [hrew]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2)))
    (fun p => p.1.1 ≤ p.2.1)]
  have hbij : (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => ¬ p.1.1 ≤ p.2.1),
      term p) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1),
      (- term p) := by
    refine Finset.sum_bij (fun p _ => (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      omega
    · intro p hp q hq heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have h1 := congrArg (fun x : Fin (n + 3) × Fin (n + 2) => x.1.1) heq
      have h2 := congrArg (fun x : Fin (n + 3) × Fin (n + 2) => x.2.1) heq
      dsimp only at h1 h2
      ext <;> omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(⟨q.2.1 + 1, by omega⟩, ⟨q.1.1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp only [term]
      have hle : (⟨p.2.1, by omega⟩ : Fin (n + 3)).1 ≤ (⟨p.1.1 - 1, by omega⟩ : Fin (n + 2)).1 := by
        dsimp only; omega
      have hft := faceTuple_faceTuple_of_le ⟨p.2.1, by omega⟩ ⟨p.1.1 - 1, by omega⟩ hle a
      have h1 : (⟨(⟨p.1.1 - 1, by omega⟩ : Fin (n + 2)).1 + 1, by omega⟩ : Fin (n + 3)) = p.1 :=
        Fin.ext (by dsimp only; omega)
      have h2 : (⟨(⟨p.2.1, by omega⟩ : Fin (n + 3)).1, by omega⟩ : Fin (n + 2)) = p.2 :=
        Fin.ext rfl
      rw [h1, h2] at hft
      rw [← hft]
      have hadd : p.1.1 + p.2.1 = (p.2.1 + (p.1.1 - 1)) + 1 := by omega
      rw [hadd, signPow_succ, neg_mul]
  rw [hbij, ← Finset.sum_add_distrib]
  simp

theorem normOp_zero {k A : Type*} [CommRing k] {n : ℕ} (a : Fin (n + 1) → A) :
    normOp (fun _ : Fin (n + 1) → A => (0 : k)) a = 0 := by
  unfold normOp
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [cycOpPow_eq, mul_zero]

theorem normOp_add {k A : Type*} [CommRing k] {n : ℕ} (f g : Cochain k A n)
    (a : Fin (n + 1) → A) :
    normOp f a + normOp g a = normOp (fun x => f x + g x) a := by
  unfold normOp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cycOpPow_eq, cycOpPow_eq, cycOpPow_eq, mul_add]

theorem part3_connesB_sq {k A : Type*} [CommRing k] [Ring A] (n : ℕ)
    (f : Cochain k A (n + 2)) (a : Fin (n + 1) → A) :
    connesB (connesB f) a = 0 := by
  unfold connesB
  have hzero : (fun x : Fin (n + 2) → A =>
      normOp (extraDeg (fun x => f x - cycOp f x)) x -
      cycOp (normOp (extraDeg (fun x => f x - cycOp f x))) x) = fun _ => 0 := by
    funext x
    exact (part3_norm (n + 1) (extraDeg (fun y => f y - cycOp f y)) x).1
  rw [hzero]
  change normOp (extraDeg (fun _ : Fin (n + 2) → A => (0 : k))) a = 0
  have hext : extraDeg (fun _ : Fin (n + 2) → A => (0 : k)) = fun _ => 0 := rfl
  rw [hext, normOp_zero]

theorem part3_mixed {k A : Type*} [CommRing k] [Ring A] (n : ℕ)
    (f : Cochain k A (n + 1)) (a : Fin (n + 2) → A) :
    hochCoboundary (connesB f) a + connesB (hochCoboundary f) a = 0 := by
  let g : Cochain k A (n + 1) := fun x => f x - cycOp f x
  have h1 : hochCoboundary (connesB f) a = normOp (barCoboundary (extraDeg g)) a := by
    unfold connesB
    exact part3_hoch_norm n (extraDeg g) a
  have h2 : connesB (hochCoboundary f) a = normOp (extraDeg (barCoboundary g)) a := by
    unfold connesB
    have heq : (fun x => hochCoboundary f x - cycOp (hochCoboundary f) x) = barCoboundary g := by
      funext x
      exact part3_cyc_hoch (n + 1) f x
    rw [heq]
  rw [h1, h2, normOp_add]
  have hhom : (fun x => barCoboundary (extraDeg g) x + extraDeg (barCoboundary g) x) = g := by
    funext x
    exact part3_homotopy n g x
  rw [hhom]
  exact (part3_norm (n + 1) f a).2

end Part3

end OMA.P_mo_251944

theorem OMA.solution : type_of% @OMA.S_mo_251944.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _
    exact ⟨OMA.P_mo_251944.part1a k, OMA.P_mo_251944.part1b k⟩
  · intro k _
    exact OMA.P_mo_251944.part2 k
  · intro k A _ _ n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_251944.part3_homotopy n
    · exact OMA.P_mo_251944.part3_norm n
    · intro f a
      exact ⟨OMA.P_mo_251944.part3_cyc_hoch n f a, OMA.P_mo_251944.part3_hoch_norm n f a⟩
    · exact OMA.P_mo_251944.part3_hoch_sq n
    · exact OMA.P_mo_251944.part3_connesB_sq n
    · exact OMA.P_mo_251944.part3_mixed n
