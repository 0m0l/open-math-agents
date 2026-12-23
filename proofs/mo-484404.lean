import OMAStatements.S_mo_484404
import Mathlib

open OMA.S_mo_484404
open scoped BigOperators Pointwise

namespace OMA484404
noncomputable section

private abbrev Exp := ℤ × ℤ × ℤ
private abbrev K := ZMod 2
private abbrev A := AddMonoidAlgebra K Exp

private def bit : Bool → K
  | false => 0
  | true => 1

private theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

private theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

private theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide

private def index (B : Nat) : Nat ↪ Int where
  toFun r := (r : Int) - (B : Int)
  inj' := by intro a b h; dsimp at h; omega

private def interval (B : Nat) : Finset Int := (Finset.range (2 * B + 1)).map (index B)

private theorem mem_interval (B : Nat) (i : Int) : i ∈ interval B ↔ i.natAbs ≤ B := by
  simp only [interval, Finset.mem_map, Finset.mem_range]
  change (∃ r : Nat, r < 2 * B + 1 ∧ (r : Int) - (B : Int) = i) ↔ _
  constructor
  · rintro ⟨r, hr, hi⟩
    omega
  · intro h
    exact ⟨(i + (B : Int)).toNat, by omega, by omega⟩

private def box (B : Nat) : Finset Exp :=
  interval B ×ˢ (interval B ×ˢ interval B)

private def encode (p : Laurent3) : A := AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset (box p.bound)
  (fun e => bit (p.coeff e.1 e.2.1 e.2.2)) (by
    rintro ⟨i,j,k⟩ h
    rw [box, Finset.mem_product, Finset.mem_product]
    simp only [mem_interval]
    by_contra! h'
    exact h (by rw [p.vanish i j k (by omega)]; rfl))

@[simp] private theorem enc_apply (p : Laurent3) (e : Exp) :
    (encode p).coeff e = bit (p.coeff e.1 e.2.1 e.2.2) := by simp [encode]

private theorem eq_iff (p q : Laurent3) : Laurent3Eq p q ↔ encode p = encode q := by
  constructor
  · intro h
    ext ⟨i,j,k⟩
    exact congrArg bit (h i j k)
  · intro h i j k
    exact bit_inj (congrArg (fun a : A => a.coeff (i,j,k)) h)

@[simp] private theorem enc_zero : encode l3Zero = 0 := by
  ext e
  rfl

@[simp] private theorem enc_add (p q : Laurent3) : encode (l3Add p q) = encode p + encode q := by
  ext e
  exact bit_xor _ _

@[simp] private theorem enc_mono (i j k : Int) :
    encode (l3Mono i j k) = AddMonoidAlgebra.single (i,j,k) 1 := by
  classical
  ext ⟨a,b,c⟩
  simp only [enc_apply, l3Mono, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : a = i ∧ b = j ∧ c = k
  · simp [h, bit]
  · have h' : ¬ (i = a ∧ j = b ∧ k = c) := by simpa [eq_comm] using h
    simp [h, h', bit]

@[simp] private theorem enc_one : encode l3One = 1 := by
  rw [AddMonoidAlgebra.one_def]
  exact (eq_iff l3One (l3Mono 0 0 0)).mp (fun _ _ _ => rfl) |>.trans (enc_mono 0 0 0)

private theorem sum_xor (n : Nat) (f : Nat → Bool) :
    bit (xorSumNat n f) = ∑ r ∈ Finset.range n, bit (f r) := by
  induction n with
  | zero => simp [xorSumNat, bit]
  | succ n ih => rw [xorSumNat, bit_xor, ih, Finset.sum_range_succ]

private theorem sum_interval (B : Nat) (f : Int → Bool) :
    bit (xorSumInt B f) = ∑ i ∈ interval B, bit (f i) := by
  rw [xorSumInt, sum_xor, interval, Finset.sum_map]
  rfl

private theorem convolution (p q : A) (e : Exp) :
    (p * q).coeff e = p.coeff.sum (fun a r => r * q.coeff (e - a)) := by
  classical
  rw [AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  change (∑ b ∈ q.coeff.support, (Finsupp.single (a + b) (p.coeff a * q.coeff b)) e) = _
  simp only [Finsupp.single_apply]
  have he (b : Exp) : a + b = e ↔ b = e - a := by
    rw [add_comm, eq_sub_iff_add_eq]
  simp_rw [he]
  rw [Finset.sum_ite_eq']
  by_cases hm : e - a ∈ q.coeff.support
  · simp [hm]
  · simp [hm, Finsupp.notMem_support_iff.mp hm]

@[simp] private theorem enc_mul (p q : Laurent3) :
    encode (l3Mul p q) = encode p * encode q := by
  classical
  ext ⟨i,j,k⟩
  rw [convolution, Finsupp.sum_of_support_subset (s := box p.bound)]
  · rw [box, Finset.sum_product]
    simp_rw [Finset.sum_product]
    simp only [enc_apply, l3Mul, sum_interval, bit_and]
    rfl
  · rintro ⟨a,b,c⟩ h
    rw [box, Finset.mem_product, Finset.mem_product]
    simp only [mem_interval]
    by_contra! h'
    exact (Finsupp.mem_support_iff.mp h) (by rw [enc_apply, p.vanish a b c (by omega)]; rfl)
  · intro _ _
    exact zero_mul _

private theorem add_zero' (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem mul_zero' (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h' := congrArg (R.add (R.neg (R.mul a R.zero))) h
  exact (by simpa only [← R.add_assoc, R.add_left_neg, R.zero_add] using h')

private theorem sum_zero' (R : CRing) (n : Nat) :
    ringSumFin R n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ringSumFin, ih, R.zero_add]

private theorem sum_pick (R : CRing) (n : Nat) (g : Fin n → R.carrier) (j : Fin n) :
    ringSumFin R n (fun i => if i.val = j.val then g i else R.zero) = g j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [ringSumFin]
    by_cases h : j.val = n
    · have hfun : (fun i : Fin n => if i.val = j.val then
          g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else R.zero) = fun _ => R.zero := by
        funext i
        rw [if_neg (by have := i.isLt; omega)]
      rw [hfun, sum_zero', if_pos h.symm, R.zero_add]
      exact congrArg g (Fin.ext h.symm)
    · rw [if_neg (Ne.symm h), add_zero']
      exact ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, by have := j.isLt; omega⟩

private def basis (R : CRing) {n : Nat} (i : Fin n) : Fin n → R.carrier :=
  fun j => if j.val = i.val then R.one else R.zero

private theorem basis_mul (R : CRing) {n : Nat} (i j : Fin n) (a : R.carrier) :
    R.mul a (basis R i j) = if j.val = i.val then a else R.zero := by
  by_cases h : j.val = i.val
  · rw [basis, if_pos h, if_pos h, R.mul_comm, R.one_mul]
  · rw [basis, if_neg h, if_neg h, mul_zero']

private theorem sum_app {X : RingedSpace} {V : X.OpenSet} {r s : Nat}
    (φ : LocalOModHom V (freeOMod X r) (freeOMod X s)) (U : X.OpenSet) (h : X.le U V)
    (n : Nat) (v : Fin n → Fin r → (X.O U).carrier) (j : Fin s) :
    φ.app U h (fun k => ringSumFin (X.O U) n (fun i => v i k)) j =
      ringSumFin (X.O U) n (fun i => φ.app U h (v i) j) := by
  induction n with
  | zero =>
    let R := X.O U
    let a := φ.app U h (fun _ => R.zero) j
    have hh : a = R.add a a := by
      have hm := congrFun (φ.map_add U h (fun _ => R.zero) (fun _ => R.zero)) j
      change φ.app U h (fun _ => R.add R.zero R.zero) j = R.add a a at hm
      simpa only [R.zero_add] using hm
    have hh' := congrArg (R.add (R.neg a)) hh
    change a = R.zero
    exact (by simpa only [← R.add_assoc, R.add_left_neg, R.zero_add] using hh'.symm)
  | succ n ih =>
    let w : Fin r → (X.O U).carrier :=
      fun k => ringSumFin (X.O U) n (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ k)
    let z := v ⟨n, Nat.lt_succ_self n⟩
    change φ.app U h ((freeOMod X r).add U w z) j = _
    erw [φ.map_add]
    change (X.O U).add (φ.app U h w j) (φ.app U h z j) = _
    rw [show φ.app U h w j = _ from ih _, ringSumFin]

private theorem matrix_repr {X : RingedSpace} {V : X.OpenSet} {r s : Nat}
    (φ : LocalOModHom V (freeOMod X r) (freeOMod X s)) :
    LocalOModHomEq (matrixToFreeHom V r s (freeHomToMatrix φ)) φ := by
  intro U h a
  funext j
  let R := X.O U
  have hb (i : Fin r) :
      (X.res h).toFun (freeHomToMatrix φ j i) = φ.app U h (basis R i) j := by
    have hn := congrFun (φ.natural h (X.le_refl V) (basis (X.O V) i)) j
    have hr : (freeOMod X r).res h (basis (X.O V) i) = basis R i := by
      funext k
      by_cases hk : k.val = i.val
      · simp [R, freeOMod, basis, hk, (X.res h).map_one]
      · simp [R, freeOMod, basis, hk, (X.res h).map_zero]
    rw [hr] at hn
    exact hn
  change ringSumFin R r (fun i => R.mul ((X.res h).toFun (freeHomToMatrix φ j i)) (a i)) = _
  let v (i : Fin r) : Fin r → R.carrier := (freeOMod X r).smul U (a i) (basis R i)
  have hv : (fun k => ringSumFin R r (fun i => v i k)) = a := by
    funext k
    change (ringSumFin R r (fun i => R.mul (a i) (basis R i k))) = _
    simp only [basis_mul, eq_comm (a := k.val)]
    exact sum_pick R r a k
  rw [← hv] at ⊢
  rw [sum_app]
  congr 1
  funext i
  rw [hb]
  dsimp only [v]
  erw [φ.map_smul]
  change R.mul (φ.app U h (basis R i) j) ((fun k => ringSumFin R r (fun i => v i k)) i) =
    R.mul (a i) (φ.app U h (basis R i) j)
  rw [hv, R.mul_comm]

private theorem matrix_extract {X : RingedSpace} (V : X.OpenSet) (r s : Nat)
    (m : Fin s → Fin r → (X.O V).carrier) (j : Fin s) (i : Fin r) :
    freeHomToMatrix (matrixToFreeHom V r s m) j i = m j i := by
  change ringSumFin (X.O V) r
    (fun k => (X.O V).mul ((X.res (X.le_refl V)).toFun (m j k)) (basis (X.O V) i k)) = _
  simp_rw [X.res_id, basis_mul]
  exact sum_pick _ _ _ _

private theorem inv_natural {X Y : RingedSpace} (f : RingedSpaceMor X Y)
    (e : PushforwardStructIso f) {U V : Y.OpenSet} (h : Y.le U V)
    (t : (X.O (f.preimage V)).carrier) :
    (Y.res h).toFun ((e.inv V).toFun t) =
      (e.inv U).toFun ((X.res (f.preimage_mono h)).toFun t) := by
  have hi : Function.Injective (f.pullback U).toFun :=
    Function.LeftInverse.injective (e.left_inv U)
  apply hi
  rw [← f.pullback_nat, e.right_inv, e.right_inv]

private def push_triv {X Y : RingedSpace} (f : RingedSpaceMor X Y)
    (e : PushforwardStructIso f) (V : Y.OpenSet) (r : Nat) (E : OModule X)
    (iso : LocalOModIso (f.preimage V) E (freeOMod X r)) :
    LocalOModIso V (pushforwardMod f E) (freeOMod Y r) where
  toHom := {
    app := fun U h a i => (e.inv U).toFun (iso.toHom.app _ (f.preimage_mono h) a i)
    map_add := by
      intro U h a b
      change E.sec (f.preimage U) at a b
      funext i
      change (e.inv U).toFun (iso.toHom.app _ _ (E.add _ a b) i) = _
      rw [iso.toHom.map_add]
      exact (e.inv U).map_add _ _
    map_smul := by
      intro U h t a
      change E.sec (f.preimage U) at a
      funext i
      change (e.inv U).toFun (iso.toHom.app _ _ (E.smul _ ((f.pullback U).toFun t) a) i) = _
      rw [iso.toHom.map_smul]
      change (e.inv U).toFun ((X.O _).mul ((f.pullback U).toFun t) _) = _
      rw [(e.inv U).map_mul, e.left_inv]
      rfl
    natural := by
      intro U W h hw a
      funext i
      change (Y.res h).toFun ((e.inv W).toFun (iso.toHom.app _ _ a i)) = _
      rw [inv_natural f e h]
      exact congrArg (fun v => (e.inv U).toFun (v i))
        (iso.toHom.natural (f.preimage_mono h) (f.preimage_mono hw) a)
  }
  invHom := {
    app := fun U h a => iso.invHom.app _ (f.preimage_mono h) (fun i => (f.pullback U).toFun (a i))
    map_add := by
      intro U h a b
      change Fin r → (Y.O U).carrier at a b
      change iso.invHom.app _ _ (fun i => (f.pullback U).toFun ((Y.O U).add (a i) (b i))) = _
      simp_rw [(f.pullback U).map_add]
      exact iso.invHom.map_add _ _ _ _
    map_smul := by
      intro U h t a
      change Fin r → (Y.O U).carrier at a
      change iso.invHom.app _ _ (fun i => (f.pullback U).toFun ((Y.O U).mul t (a i))) = _
      simp_rw [(f.pullback U).map_mul]
      exact iso.invHom.map_smul _ _ _ _
    natural := by
      intro U W h hw a
      change Fin r → (Y.O W).carrier at a
      change E.res (f.preimage_mono h) (iso.invHom.app _ _ (fun i => (f.pullback W).toFun (a i))) =
        iso.invHom.app _ _ (fun i => (f.pullback U).toFun ((Y.res h).toFun (a i)))
      erw [iso.invHom.natural]
      change iso.invHom.app _ _
        (fun i => (X.res (f.preimage_mono h)).toFun ((f.pullback W).toFun (a i))) = _
      apply congrArg (iso.invHom.app (f.preimage U) (f.preimage_mono (Y.le_trans h hw)))
      funext i
      exact f.pullback_nat h (a i)
  }
  left_inv := by
    intro U h a
    change iso.invHom.app _ _ (fun i => (f.pullback U).toFun ((e.inv U).toFun
      (iso.toHom.app _ (f.preimage_mono h) a i))) = a
    simp_rw [e.right_inv]
    exact iso.left_inv _ _ _
  right_inv := by
    intro U h a
    change Fin r → (Y.O U).carrier at a
    funext i
    change (e.inv U).toFun (iso.toHom.app _ (f.preimage_mono h)
      (iso.invHom.app _ (f.preimage_mono h) (fun j => (f.pullback U).toFun (a j))) i) = a i
    erw [iso.right_inv, e.left_inv]

private def mono (e : Exp) : Laurent3 := l3Mono e.1 e.2.1 e.2.2
private def mon (e : Exp) : A := AddMonoidAlgebra.single e 1
private abbrev ex : Exp := (1,0,0)
private abbrev ey : Exp := (0,1,0)
private abbrev ez : Exp := (0,0,1)

@[simp] private theorem enc_m (e : Exp) : encode (mono e) = mon e := by
  rcases e with ⟨i,j,k⟩
  exact enc_mono i j k

private theorem mon_mul (a b : Exp) : mon a * mon b = mon (a + b) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

private theorem mon_zero : mon 0 = 1 := rfl

private theorem shift (d : Exp) (p : A) (e : Exp) :
    (mon d * p).coeff e = p.coeff (e - d) := by
  rw [convolution]
  change (Finsupp.single d (1 : K)).sum _ = _
  rw [Finsupp.sum_single_index] <;> simp

private theorem self_add (p : A) : p + p = 0 := by
  ext e
  change p.coeff e + p.coeff e = 0
  generalize p.coeff e = k
  fin_cases k <;> decide

private def solve (e d t : Exp) (p q : Laurent3) : Laurent3 :=
  l3Add (l3Mul (mono (d - e)) p) (l3Mul (mono (t - e)) q)

private theorem solve_mul (e d t : Exp) (p q : Laurent3) :
    mon e * encode (solve e d t p q) = mon d * encode p + mon t * encode q := by
  simp only [solve, enc_add, enc_mul, enc_m, mul_add, ← mul_assoc, mon_mul]
  simp only [add_sub_cancel]

private theorem solve_rel (e d t : Exp) (p q : Laurent3) :
    mon e * encode (solve e d t p q) + (mon d * encode p + mon t * encode q) = 0 := by
  rw [solve_mul, self_add]

private theorem solve_eq (e d t : Exp) (a p q : Laurent3)
    (h : mon e * encode a + (mon d * encode p + mon t * encode q) = 0) :
    Laurent3Eq (solve e d t p q) a := by
  apply (eq_iff _ _).mpr
  have hh := add_right_cancel ((solve_rel e d t p q).trans h.symm)
  have hc := congrArg (mon (-e) * ·) hh
  simpa only [← mul_assoc, mon_mul, neg_add_cancel, mon_zero, one_mul] using hc

private def Region (T : Exp → Prop) (p : Laurent3) : Prop :=
  ∀ e : Exp, p.coeff e.1 e.2.1 e.2.2 = true → T e

private theorem shift_region (T : Exp → Prop) (d : Exp) (p : Laurent3)
    (h : Region T p) (hd : ∀ e, T e → T (d + e)) :
    Region T (l3Mul (mono d) p) := by
  intro e he
  have hc : (encode (l3Mul (mono d) p)).coeff e = 1 := by rw [enc_apply, he]; rfl
  rw [enc_mul, enc_m, shift, enc_apply] at hc
  have hb : p.coeff (e - d).1 (e - d).2.1 (e - d).2.2 = true := bit_inj hc
  simpa only [add_sub_cancel] using hd (e - d) (h (e - d) hb)

private theorem add_region (T : Exp → Prop) (p q : Laurent3) (hp : Region T p)
    (hq : Region T q) : Region T (l3Add p q) := by
  intro e he
  change xor (p.coeff e.1 e.2.1 e.2.2) (q.coeff e.1 e.2.1 e.2.2) = true at he
  cases h : p.coeff e.1 e.2.1 e.2.2
  · rw [h] at he
    exact hq e (by simpa using he)
  · exact hp e h

private theorem solveX_mem (p q : Laurent3) (hp : IsLocX p) (hq : IsLocX q) :
    IsLocX (solve ex ey ez p q) := by
  intro i j k h
  have hp' : Region (fun e => 0 ≤ e.2.1 ∧ 0 ≤ e.2.2) p := fun e => hp e.1 e.2.1 e.2.2
  have hq' : Region (fun e => 0 ≤ e.2.1 ∧ 0 ≤ e.2.2) q := fun e => hq e.1 e.2.1 e.2.2
  exact add_region _ _ _ (shift_region _ _ _ hp' (by
    rintro ⟨a,b,c⟩ ⟨hb,hc⟩
    dsimp at *
    omega)) (shift_region _ _ _ hq' (by
    rintro ⟨a,b,c⟩ ⟨hb,hc⟩
    dsimp at *
    omega)) (i,j,k) h

private theorem solveY_mem (p q : Laurent3) (hp : IsLocY p) (hq : IsLocY q) :
    IsLocY (solve ey ex ez p q) := by
  intro i j k h
  have hp' : Region (fun e => 0 ≤ e.1 ∧ 0 ≤ e.2.2) p := fun e => hp e.1 e.2.1 e.2.2
  have hq' : Region (fun e => 0 ≤ e.1 ∧ 0 ≤ e.2.2) q := fun e => hq e.1 e.2.1 e.2.2
  exact add_region _ _ _ (shift_region _ _ _ hp' (by
    rintro ⟨a,b,c⟩ ⟨ha,hc⟩
    dsimp at *
    omega)) (shift_region _ _ _ hq' (by
    rintro ⟨a,b,c⟩ ⟨ha,hc⟩
    dsimp at *
    omega)) (i,j,k) h

private theorem solveZ_mem (p q : Laurent3) (hp : IsLocZ p) (hq : IsLocZ q) :
    IsLocZ (solve ez ex ey p q) := by
  intro i j k h
  have hp' : Region (fun e => 0 ≤ e.1 ∧ 0 ≤ e.2.1) p := fun e => hp e.1 e.2.1 e.2.2
  have hq' : Region (fun e => 0 ≤ e.1 ∧ 0 ≤ e.2.1) q := fun e => hq e.1 e.2.1 e.2.2
  exact add_region _ _ _ (shift_region _ _ _ hp' (by
    rintro ⟨a,b,c⟩ ⟨ha,hb⟩
    dsimp at *
    omega)) (shift_region _ _ _ hq' (by
    rintro ⟨a,b,c⟩ ⟨ha,hb⟩
    dsimp at *
    omega)) (i,j,k) h

private theorem syz_rel {P : Laurent3 → Prop} (u : Syzygy3 P) :
    mon ex * encode u.a + (mon ey * encode u.b + mon ez * encode u.c) = 0 := by
  simpa only [enc_add, enc_mul, enc_zero, show encode varX = mon ex from enc_m ex,
    show encode varY = mon ey from enc_m ey, show encode varZ = mon ez from enc_m ez]
    using (eq_iff _ _).mp u.rel

private theorem mk_rel (a b c : Laurent3)
    (h : mon ex * encode a + (mon ey * encode b + mon ez * encode c) = 0) :
    Laurent3Eq (l3Add (l3Mul varX a) (l3Add (l3Mul varY b) (l3Mul varZ c))) l3Zero := by
  apply (eq_iff _ _).mpr
  simpa only [enc_add, enc_mul, enc_zero, show encode varX = mon ex from enc_m ex,
    show encode varY = mon ey from enc_m ey, show encode varZ = mon ez from enc_m ez] using h

private def trivX : SyzygyTriv IsLocX where
  toPair u := (u.b,u.c)
  toPair_mem u := ⟨u.hb,u.hc⟩
  ofPair p q hp hq :=
    ⟨solve ex ey ez p q,p,q,solveX_mem p q hp hq,hp,hq,
      mk_rel _ _ _ (solve_rel ex ey ez p q)⟩
  left_inv u := ⟨solve_eq ex ey ez _ _ _ (syz_rel u),fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  right_inv _ _ _ _ := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  toPair_add _ _ _ _ hb hc := ⟨hb,hc⟩
  toPair_smul _ _ _ _ _ hb hc := ⟨hb,hc⟩

private def trivY : SyzygyTriv IsLocY where
  toPair u := (u.a,u.c)
  toPair_mem u := ⟨u.ha,u.hc⟩
  ofPair p q hp hq :=
    ⟨p,solve ey ex ez p q,q,hp,solveY_mem p q hp hq,hq,mk_rel _ _ _ (by
      simpa only [add_left_comm] using solve_rel ey ex ez p q)⟩
  left_inv u := ⟨fun _ _ _ => rfl,solve_eq ey ex ez _ _ _ (by
    simpa only [add_left_comm] using syz_rel u),fun _ _ _ => rfl⟩
  right_inv _ _ _ _ := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  toPair_add _ _ _ ha _ hc := ⟨ha,hc⟩
  toPair_smul _ _ _ _ ha _ hc := ⟨ha,hc⟩

private def trivZ : SyzygyTriv IsLocZ where
  toPair u := (u.a,u.b)
  toPair_mem u := ⟨u.ha,u.hb⟩
  ofPair p q hp hq :=
    ⟨p,q,solve ez ex ey p q,hp,hq,solveZ_mem p q hp hq,mk_rel _ _ _ (by
      rw [← add_assoc, add_comm]
      exact solve_rel ez ex ey p q)⟩
  left_inv u := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,solve_eq ez ex ey _ _ _ (by
    rw [add_comm, add_assoc]
    exact syz_rel u)⟩
  right_inv _ _ _ _ := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  toPair_add _ _ _ ha hb _ := ⟨ha,hb⟩
  toPair_smul _ _ _ _ ha hb _ := ⟨ha,hb⟩

private def NN (e : Exp) : Prop := 0 ≤ e.1 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2
private def SuppNN (p : A) : Prop := ∀ e, p.coeff e ≠ 0 → NN e

private theorem poly_nn (p : Laurent3) (hp : IsPoly3 p) : SuppNN (encode p) := by
  rintro ⟨i,j,k⟩ h
  rw [enc_apply] at h
  apply hp i j k
  cases hc : p.coeff i j k
  · exact (h (by rw [hc]; rfl)).elim
  · rfl

private theorem nn_mul {p q : A} (hp : SuppNN p) (hq : SuppNN q) : SuppNN (p * q) := by
  classical
  intro e h
  by_contra hn
  apply h
  rw [convolution, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases hb : q.coeff (e - a) = 0
  · rw [hb, mul_zero]
  · have h₁ := hp a (Finsupp.mem_support_iff.mp ha)
    have h₂ := hq (e - a) hb
    rcases e with ⟨i,j,k⟩
    rcases a with ⟨x,y,z⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z at h₁
    change 0 ≤ i - x ∧ 0 ≤ j - y ∧ 0 ≤ k - z at h₂
    change ¬ (0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k) at hn
    omega

private theorem nn_one : SuppNN (1 : A) := by
  intro e h
  classical
  have he : e = 0 := by
    by_contra hn
    exact h (by simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Ne.symm hn])
  subst e
  exact ⟨le_rfl, le_rfl, le_rfl⟩

private theorem at_zero_or_one (p q : A) (e : Exp) (hp : SuppNN p) (hq : SuppNN q)
    (h : ∀ a : Exp, a ≠ 0 → NN a → NN (e - a) → q.coeff (e - a) = 0) :
    (p * q).coeff e = p.coeff 0 * q.coeff e := by
  classical
  rw [convolution, Finsupp.sum]
  rw [Finset.sum_eq_single (0 : Exp)]
  · rw [sub_zero]
  · intro a ha hne
    by_cases hz : q.coeff (e - a) = 0
    · rw [hz, mul_zero]
    · exact (hz (h a hne (hp a (Finsupp.mem_support_iff.mp ha)) (hq _ hz))).elim
  · intro h0
    rw [Finsupp.notMem_support_iff.mp h0, zero_mul]

private theorem at_const (p q : A) (hp : SuppNN p) (hq : SuppNN q) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  apply at_zero_or_one p q 0 hp hq
  rintro ⟨i,j,k⟩ hne hi hj
  change 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k at hi
  change 0 ≤ 0 - i ∧ 0 ≤ 0 - j ∧ 0 ≤ 0 - k at hj
  exact (hne (by change (i,j,k) = (0,0,0); congr <;> omega)).elim

private theorem at_linear (p q : A) (e : Exp) (hp : SuppNN p) (hq : SuppNN q)
    (hs : e.1 + e.2.1 + e.2.2 = 1) (hq0 : q.coeff 0 = 0) :
    (p * q).coeff e = p.coeff 0 * q.coeff e := by
  apply at_zero_or_one p q e hp hq
  rintro ⟨x,y,z⟩ hne ha hb
  rcases e with ⟨i,j,k⟩
  change i + j + k = 1 at hs
  change 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z at ha
  change 0 ≤ i - x ∧ 0 ≤ j - y ∧ 0 ≤ k - z at hb
  have ht : (x,y,z) ≠ ((0,0,0) : Exp) := hne
  simp only [ne_eq, Prod.mk.injEq] at ht
  have he : (i,j,k) - (x,y,z) = (0 : Exp) := by
    change (i-x,j-y,k-z) = (0,0,0)
    congr <;> omega
  rw [he, hq0]

@[simp] private theorem enc_pow (p : Laurent3) (n : Nat) :
    encode (l3Pow p n) = encode p ^ n := by
  induction n with
  | zero => exact enc_one
  | succ n ih => rw [l3Pow, enc_mul, ih, pow_succ']

private theorem pow_nn (p : A) (h : SuppNN p) (n : Nat) : SuppNN (p ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using nn_one
  | succ n ih => rw [pow_succ]; exact nn_mul ih h

private theorem pow_const (p : A) (h : SuppNN p) (h0 : p.coeff 0 = 1) (n : Nat) :
    (p ^ n).coeff 0 = 1 := by
  induction n with
  | zero => simp [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  | succ n ih =>
    rw [pow_succ, at_const _ _ (pow_nn p h n) h, ih, h0, mul_one]

private theorem syz_const (u : Syzygy3 IsPoly3) :
    (encode u.a).coeff 0 = 0 ∧ (encode u.b).coeff 0 = 0 ∧ (encode u.c).coeff 0 = 0 := by
  have hz (p : Laurent3) (hp : IsPoly3 p) (e : Exp) (he : ¬ NN e) :
      (encode p).coeff e = 0 := by
    by_contra hn
    exact he (poly_nn p hp e hn)
  have he (e : Exp) := congrArg (fun p : A => p.coeff e) (syz_rel u)
  have key (e : Exp) :
      (encode u.a).coeff (e - ex) +
        ((encode u.b).coeff (e - ey) + (encode u.c).coeff (e - ez)) = 0 := by
    simpa only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
      Finsupp.add_apply, Finsupp.zero_apply, shift] using he e
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sub_self, hz _ u.hb (ex-ey) (by unfold NN; decide), hz _ u.hc (ex-ez) (by unfold NN; decide),
      add_zero] using key ex
  · simpa only [sub_self, hz _ u.ha (ey-ex) (by unfold NN; decide), hz _ u.hc (ey-ez) (by unfold NN; decide),
      zero_add, add_zero] using key ey
  · simpa only [sub_self, hz _ u.ha (ez-ex) (by unfold NN; decide), hz _ u.hb (ez-ey) (by unfold NN; decide),
      zero_add] using key ez

private abbrev Vec := K × K × K

private def combo (r s : K) (u v : Vec) : Vec :=
  (r*u.1+s*v.1,r*u.2.1+s*v.2.1,r*u.2.2+s*v.2.2)

private def inSpan (u v w : Vec) : Prop := ∃ r s : K, w = combo r s u v

private theorem no_two :
    ∀ u v : Vec, ¬ (inSpan u v (1,0,0) ∧ inSpan u v (0,1,0) ∧ inSpan u v (0,0,1)) := by
  unfold inSpan
  decide

private def jet (a b : Laurent3) : Vec :=
  ((encode a).coeff ey,(encode a).coeff ez,(encode b).coeff ez)

private theorem span_jet (f : Laurent3) (hf : IsPoly3 f) (hf0 : f.coeff 0 0 0 = true)
    (u v : Syzygy3 IsPoly3) (a b c : Laurent3)
    (ha : IsPoly3 a) (hb : IsPoly3 b)
    (ha0 : (encode a).coeff 0 = 0) (hb0 : (encode b).coeff 0 = 0)
    (h : InRfSpan2 f u v a b c) :
    inSpan (jet u.a u.b) (jet v.a v.b) (jet a b) := by
  rcases h with ⟨n,p,q,hp,hq,h₁,h₂,_⟩
  have hf' : SuppNN (encode f) := poly_nn f hf
  have hf0' : (encode f).coeff 0 = 1 := by rw [enc_apply]; exact congrArg bit hf0
  have hu := syz_const u
  have hv := syz_const v
  have linear (e : Exp) (he : e.1 + e.2.1 + e.2.2 = 1)
      (a x y : Laurent3) (ha : IsPoly3 a) (hx : IsPoly3 x) (hy : IsPoly3 y)
      (ha0 : (encode a).coeff 0 = 0) (hx0 : (encode x).coeff 0 = 0) (hy0 : (encode y).coeff 0 = 0)
      (h : Laurent3Eq (l3Mul (l3Pow f n) a) (l3Add (l3Mul p x) (l3Mul q y))) :
      (encode a).coeff e =
        (encode p).coeff 0 * (encode x).coeff e + (encode q).coeff 0 * (encode y).coeff e := by
    have hh := congrArg (fun r : A => r.coeff e) ((eq_iff _ _).mp h)
    simp only [enc_mul, enc_pow, enc_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      at_linear _ _ _ (pow_nn _ hf' n) (poly_nn a ha) he ha0,
      at_linear _ _ _ (poly_nn p hp) (poly_nn x hx) he hx0,
      at_linear _ _ _ (poly_nn q hq) (poly_nn y hy) he hy0,
      pow_const _ hf' hf0' n, one_mul] at hh
    exact hh
  refine ⟨(encode p).coeff 0,(encode q).coeff 0,?_⟩
  exact Prod.ext (linear ey rfl a u.a v.a ha u.ha v.ha ha0 hu.1 hv.1 h₁)
    (Prod.ext (linear ez rfl a u.a v.a ha u.ha v.ha ha0 hu.1 hv.1 h₁)
      (linear ez rfl b u.b v.b hb u.hb v.hb hb0 hu.2.1 hv.2.1 h₂))

private theorem poly_mono (i j k : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    IsPoly3 (l3Mono i j k) := by
  intro a b c h
  change decide (a = i ∧ b = j ∧ c = k) = true at h
  obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true h
  exact ⟨hi,hj,hk⟩

private theorem px : IsPoly3 varX := poly_mono 1 0 0 (by decide) (by decide) (by decide)
private theorem py : IsPoly3 varY := poly_mono 0 1 0 (by decide) (by decide) (by decide)
private theorem pz : IsPoly3 varZ := poly_mono 0 0 1 (by decide) (by decide) (by decide)
private theorem p0 : IsPoly3 l3Zero := fun _ _ _ h => Bool.noConfusion h

private theorem obstruction (f : Laurent3) (hf : IsPoly3 f) (hf0 : f.coeff 0 0 0 = true) :
    ¬ ∃ (u v : Syzygy3 IsPoly3),
      InRfSpan2 f u v koszulV1_a koszulV1_b koszulV1_c ∧
      InRfSpan2 f u v koszulV2_a koszulV2_b koszulV2_c ∧
      InRfSpan2 f u v koszulV3_a koszulV3_b koszulV3_c := by
  rintro ⟨u,v,h₁,h₂,h₃⟩
  exact no_two (jet u.a u.b) (jet v.a v.b)
    ⟨span_jet f hf hf0 u v _ _ _ py px (by decide) (by decide) h₁,
     span_jet f hf hf0 u v _ _ _ pz p0 (by decide) (by decide) h₂,
     span_jet f hf hf0 u v _ _ _ p0 pz (by decide) (by decide) h₃⟩

end
end OMA484404

open OMA484404

theorem OMA.solution : type_of% @OMA.S_mo_484404.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨⟨trivX⟩, ⟨trivY⟩, ⟨trivZ⟩, ?_, ?_, obstruction⟩⟩
  · intro X Y f e V r s
    refine ⟨?_, ?_, ?_⟩
    · rintro E ⟨iso⟩
      exact ⟨push_triv f e V r E iso⟩
    · intro φ ψ h
      have hm (j : Fin s) (i : Fin r) : freeHomToMatrix φ j i = freeHomToMatrix ψ j i := by
        have hh := congrFun (h (f.preimage V) (X.le_refl _) (basis (X.O (f.preimage V)) i)) j
        change freeHomToMatrix (pullbackFreeHom f V r s φ) j i =
          freeHomToMatrix (pullbackFreeHom f V r s ψ) j i at hh
        unfold pullbackFreeHom at hh
        rw [matrix_extract, matrix_extract] at hh
        exact Function.LeftInverse.injective (e.left_inv V) hh
      have hm' : freeHomToMatrix φ = freeHomToMatrix ψ := funext fun j => funext (hm j)
      intro U hU a
      rw [← matrix_repr φ U hU a, ← matrix_repr ψ U hU a, hm']
    · intro ψ
      let m : Fin s → Fin r → (Y.O V).carrier :=
        fun j i => (e.inv V).toFun (freeHomToMatrix ψ j i)
      refine ⟨matrixToFreeHom V r s m, ?_⟩
      have hm : (fun j i => (f.pullback V).toFun
          (freeHomToMatrix (matrixToFreeHom V r s m) j i)) = freeHomToMatrix ψ := by
        funext j i
        rw [matrix_extract]
        exact e.right_inv V _
      unfold pullbackFreeHom
      rw [hm]
      exact matrix_repr ψ
  · intro a b c
    simp only [eq_iff, enc_add, enc_mul, enc_one, enc_zero]
    exact ⟨add_assoc _ _ _, add_comm _ _, self_add _, mul_comm _ _, mul_assoc _ _ _,
      one_mul _, mul_add _ _ _⟩
  · intro fx fy hx hx' _ hy h i j k hc
    exact ⟨(hy i j k ((h i j k).symm ▸ hc)).1, (hx' i j k hc).1, (hx i j k hc).ge⟩
  · intro fx fy fz hx hy hz hxy hyz i j k hc
    have hc' : fy.coeff i j k = true := (hxy i j k).symm ▸ hc
    exact ⟨(hy i j k hc').1, (hx i j k hc).1, (hx i j k hc).2⟩
  · intro sx sy sz hab hbb hcb _ _ _
    have glue (a b : Laurent3) (ha : IsLocX a) (hb : IsLocY b) (h : Laurent3Eq a b) :
        IsPoly3 a := by
      intro i j k hc
      exact ⟨(hb i j k ((h i j k).symm ▸ hc)).1, (ha i j k hc).1, (ha i j k hc).2⟩
    exact ⟨glue _ _ sx.ha sy.ha hab, glue _ _ sx.hb sy.hb hbb, glue _ _ sx.hc sy.hc hcb⟩
  · refine ⟨py,px,p0,?_,pz,p0,px,?_,p0,pz,py,?_⟩
    · apply mk_rel
      rw [show encode koszulV1_a = mon ey from enc_m ey,
        show encode koszulV1_b = mon ex from enc_m ex,
        show encode koszulV1_c = 0 from enc_zero, mul_zero, add_zero,
        mul_comm (mon ey) (mon ex), self_add]
    · apply mk_rel
      rw [show encode koszulV2_a = mon ez from enc_m ez,
        show encode koszulV2_b = 0 from enc_zero,
        show encode koszulV2_c = mon ex from enc_m ex, mul_zero, zero_add,
        mul_comm (mon ez) (mon ex), self_add]
    · apply mk_rel
      rw [show encode koszulV3_a = 0 from enc_zero,
        show encode koszulV3_b = mon ez from enc_m ez,
        show encode koszulV3_c = mon ey from enc_m ey, mul_zero, zero_add,
        mul_comm (mon ez) (mon ey), self_add]
