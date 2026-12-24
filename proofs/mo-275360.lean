import OMAStatements.S_mo_275360
import Mathlib

open OMA.S_mo_275360

namespace OMA.P_mo_275360

variable {p : ℕ} {hp : p.Prime}

theorem zhExt {x y : ZHat} (h : ∀ n hn, x.val n hn = y.val n hn) : x = y := by
  cases x
  cases y
  congr
  exact funext fun n => funext (h n)

theorem puExt {u v : PadicUnit p} (h : ∀ k, u.digit k = v.digit k) : u = v := by
  cases u
  cases v
  congr
  exact funext h

theorem ratExt {x y : PadicRatNz p} (hv : x.val = y.val)
    (hd : ∀ k, x.unit.digit k = y.unit.digit k) : x = y := by
  have hu := puExt hd
  cases x
  cases y
  congr

theorem castVal (a : ℤ) (n : ℕ) (hn : 0 < n) :
    (a : ZMod n).val = (zhatIntCast a).val n hn := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact congrArg Int.toNat (ZMod.val_intCast a)

theorem castAdd (a b : ℤ) : zhatIntCast (a + b) = zhatAdd (zhatIntCast a) (zhatIntCast b) := by
  apply zhExt
  intro n hn
  letI : NeZero n := ⟨hn.ne'⟩
  simp only [← castVal, zhatAdd, Int.cast_add, ZMod.val_add]

theorem castZero : zhatIntCast 0 = zhatZero := by
  apply zhExt
  intro n hn
  rw [← castVal, Int.cast_zero, ZMod.val_zero]
  rfl

def red {m n : ℕ} (h : m ∣ n) : ZMod n →+* ZMod m := ZMod.castHom h _

theorem redVal {m n : ℕ} (hn : 0 < n) (h : m ∣ n) (a : ZMod n) :
    (red h a).val = a.val % m := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [red, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

def shift (z : ZHat) (a : ℤ) : ZHat where
  val n _ := ((z.val n ‹0 < n› : ZMod n) - (a : ZMod n)).val
  lt n hn := by
    letI : NeZero n := ⟨hn.ne'⟩
    exact ZMod.val_lt _
  compat m n hm hn h := by
    rw [← redVal hn h, map_sub, map_natCast, map_intCast, ← ZMod.natCast_mod (z.val n hn) m,
      z.compat m n hm hn h]

theorem shiftAdd (z : ZHat) (a : ℤ) : zhatAdd (zhatIntCast a) (shift z a) = z := by
  apply zhExt
  intro n hn
  letI : NeZero n := ⟨hn.ne'⟩
  simp only [zhatAdd, ← castVal, shift, ← ZMod.val_add, add_sub_cancel, ZMod.val_natCast_of_lt (z.lt n hn)]

theorem shiftKernel (z : ZHat) (m : ℕ) (hm : 0 < m) :
    (shift z (z.val m hm : ℤ)).val m hm = 0 := by
  simp [shift]

def restrictW (χ : ContUnramChar p hp) : WeilUnramChar p hp where
  toFun n := χ.toFun (zhatIntCast n)
  map_zero := by rw [castZero, χ.map_zero]
  map_add a b := by rw [castAdd, χ.map_add]

def valuation (W : WeilUnramChar p hp) : ℤ →+ ℤ where
  toFun n := (W.toFun n).val
  map_zero' := congrArg PadicRatNz.val W.map_zero
  map_add' a b := congrArg PadicRatNz.val (W.map_add a b)

theorem fromNegOne {A : Type*} [AddGroup A] (f : ℤ →+ A) (n : ℤ) :
    f n = (-n) • f (-1) := by
  have h : (-n) • (-1 : ℤ) = n := by simp [zsmul_eq_mul]
  rw [← map_zsmul, h]

theorem frobVal (χ : ContUnramChar p hp) : (χ.toFun frobGeom).val = 0 := by
  obtain ⟨m, hm, h⟩ := χ.cont 0
  have hk : (zhatIntCast (-(m : ℤ))).val m hm = 0 := by simp [zhatIntCast]
  have hv := (h _ hk).1
  have he := fromNegOne (valuation (restrictW χ)) (-(m : ℤ))
  change (χ.toFun (zhatIntCast (-(m : ℤ)))).val = _ at he
  rw [hv, neg_neg, zsmul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Int.ofNat_ne_zero.mpr hm.ne')

def coord (u : PadicUnit p) (k : ℕ) : (ZMod (p ^ k))ˣ :=
  ZMod.unitOfCoprime (u.digit k) (by
    cases k with
    | zero => simp
    | succ k =>
      have hh : (u.digit (k + 1) % p).Coprime p := by
        induction k with
        | zero => simpa [Nat.mod_eq_of_lt (by simpa using u.lt 1)] using u.coprime
        | succ k ih =>
          have hh := u.compat (k + 1)
          have hd : p ∣ p ^ (k + 1) := by simp [pow_succ]
          rwa [← Nat.mod_mod_of_dvd _ hd, hh]
      exact (ZMod.coprime_mod_iff_coprime _ _).mp hh |>.pow_right _)

theorem coordVal (hp : p.Prime) (u : PadicUnit p) (k : ℕ) :
    ((coord u k : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val = u.digit k :=
  ZMod.val_natCast_of_lt (u.lt k)

theorem coordRed (u : PadicUnit p) (k : ℕ) :
    Units.map (red (Nat.pow_dvd_pow p (Nat.le_succ k))).toMonoidHom (coord u (k+1)) = coord u k := by
  apply Units.ext
  change red (Nat.pow_dvd_pow p (Nat.le_succ k)) (u.digit (k+1) : ZMod (p ^ (k+1))) =
    (u.digit k : ZMod (p ^ k))
  rw [map_natCast]
  rw [← ZMod.natCast_mod (u.digit (k + 1)) (p ^ k), u.compat]

def fromCoords (hp : p.Prime) (a : ∀ k, (ZMod (p ^ k))ˣ)
    (h : ∀ k, Units.map (red (Nat.pow_dvd_pow p (Nat.le_succ k))).toMonoidHom (a (k+1)) = a k) :
    PadicUnit p where
  digit k := (a k : ZMod (p ^ k)).val
  lt k := by
    letI : NeZero (p ^ k) := ⟨(pow_pos hp.pos _).ne'⟩
    exact ZMod.val_lt _
  compat k := by
    rw [← redVal (pow_pos hp.pos (k+1)) (Nat.pow_dvd_pow p (Nat.le_succ k))]
    exact congrArg (fun t : (ZMod (p ^ k))ˣ => (t : ZMod (p ^ k)).val) (h k)
  coprime := by simpa using ZMod.val_coe_unit_coprime (a 1)

theorem coordOne (k : ℕ) : coord (padicUnitOne hp) k = 1 := by
  apply Units.ext
  simp [coord, padicUnitOne, ZMod.natCast_mod]

theorem coordMul (u v : PadicUnit p) (k : ℕ) :
    coord (padicUnitMul hp u v) k = coord u k * coord v k := by
  apply Units.ext
  simp [coord, padicUnitMul, ZMod.natCast_mod]

noncomputable def digitHom (W : WeilUnramChar p hp) (k : ℕ) :
    ℤ →+ Additive (ZMod (p ^ k))ˣ where
  toFun n := Additive.ofMul (coord (W.toFun n).unit k)
  map_zero' := by rw [W.map_zero]; exact coordOne (hp := hp) k
  map_add' a b := by rw [W.map_add]; exact coordMul (hp := hp) _ _ k

theorem sameW (V W : WeilUnramChar p hp) (h : V.toFun (-1) = W.toFun (-1)) (n : ℤ) :
    V.toFun n = W.toFun n := by
  have hv : valuation V (-1) = valuation W (-1) := congrArg PadicRatNz.val h
  apply ratExt
  · exact (fromNegOne (valuation V) n).trans (hv ▸ (fromNegOne (valuation W) n).symm)
  · intro k
    have hk : digitHom V k (-1) = digitHom W k (-1) :=
      congrArg (fun t : PadicRatNz p => Additive.ofMul (coord t.unit k)) h
    have hh := (fromNegOne (digitHom V k) n).trans (hk ▸ (fromNegOne (digitHom W k) n).symm)
    exact (coordVal hp _ _).symm.trans ((congrArg (fun t : Additive (ZMod (p ^ k))ˣ =>
      ((Additive.toMul t : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val) hh).trans (coordVal hp _ _))

theorem sameC (C D : ContUnramChar p hp) (h : C.toFun frobGeom = D.toFun frobGeom) (z : ZHat) :
    C.toFun z = D.toFun z := by
  have hk (k : ℕ) : (C.toFun z).val = (D.toFun z).val ∧
      (C.toFun z).unit.digit k = (D.toFun z).unit.digit k := by
    obtain ⟨m, hm, hc⟩ := C.cont k
    obtain ⟨n, hn, hd⟩ := D.cont k
    let a : ℤ := z.val (m*n) (mul_pos hm hn)
    have hz := shiftKernel z (m*n) (mul_pos hm hn)
    have hzero (j : ℕ) (hj : 0 < j) (hdiv : j ∣ m*n) :
        (shift z a).val j hj = 0 := by
      rw [← (shift z a).compat j (m*n) hj (mul_pos hm hn) hdiv, hz, Nat.zero_mod]
    have hcm := hc _ (hzero m hm (dvd_mul_right m n))
    have hdn := hd _ (hzero n hn (dvd_mul_left n m))
    have ha : C.toFun (zhatIntCast a) = D.toFun (zhatIntCast a) := sameW (restrictW C) (restrictW D) h a
    rw [← shiftAdd z a, C.map_add, D.map_add, ha]
    exact ⟨congrArg (fun t => (D.toFun (zhatIntCast a)).val + t) (hcm.1.trans hdn.1.symm),
      congrArg (fun t => ((D.toFun (zhatIntCast a)).unit.digit k * t) % p ^ k)
        (hcm.2.trans hdn.2.symm)⟩
  exact ratExt (hk 0).1 fun k => (hk k).2

noncomputable def finitePow {G : Type*} [Group G] [Finite G] (g : G) (z : ZHat) : G :=
  g ^ z.val (orderOf g) (orderOf_pos g)

theorem finitePowMap {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (g : G) (z : ZHat) : f (finitePow g z) = finitePow (f g) z := by
  rw [finitePow, map_pow, ← pow_mod_orderOf,
    z.compat _ _ (orderOf_pos (f g)) (orderOf_pos g) (orderOf_map_dvd f g)]
  rfl

theorem finitePowCast {G : Type*} [Group G] [Finite G] (g : G) (n : ℤ) :
    finitePow g (zhatIntCast n) = g ^ n := by
  have h := Int.emod_nonneg n (by exact_mod_cast (orderOf_pos g).ne' : (orderOf g : ℤ) ≠ 0)
  rw [finitePow, ← zpow_natCast]
  change g ^ (↑(n % (orderOf g : ℤ)).toNat : ℤ) = g ^ n
  rw [Int.toNat_of_nonneg h, zpow_mod_orderOf]

noncomputable def extend (hp : p.Prime) (u : PadicUnit p) : ContUnramChar p hp := by
  letI (k : ℕ) : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  let g (k : ℕ) := (coord u k)⁻¹
  let U (z : ZHat) := fromCoords hp (fun k => finitePow (g k) z) (by
    intro k
    rw [finitePowMap, show Units.map (red (Nat.pow_dvd_pow p (Nat.le_succ k))).toMonoidHom
      (g (k+1)) = g k by simp only [g, map_inv, coordRed]])
  refine ⟨fun z => ⟨0, U z⟩, ?_, ?_, ?_⟩
  · apply ratExt (by rfl)
    intro k
    change ((g k ^ 0 : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val = _
    simp [padicRatOne, padicUnitOne, ZMod.val_one_eq_one_mod]
  · intro x y
    apply ratExt (by rfl)
    intro k
    change ((finitePow (g k) (zhatAdd x y) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val =
      (((finitePow (g k) x : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val *
        ((finitePow (g k) y : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val) % p ^ k
    rw [← ZMod.val_mul, ← Units.val_mul]
    congr 2
    simp only [finitePow, zhatAdd, pow_mod_orderOf, pow_add]
  · intro k
    refine ⟨orderOf (g k), orderOf_pos _, fun z hz => ⟨rfl, ?_⟩⟩
    change ((g k ^ z.val _ _ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val = _
    rw [hz, pow_zero, Units.val_one, ZMod.val_one_eq_one_mod]

theorem extendFrob (hp : p.Prime) (u : PadicUnit p) : (extend hp u).toFun frobGeom = ⟨0, u⟩ := by
  letI (k : ℕ) : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  apply ratExt (by rfl)
  intro k
  change ((finitePow (coord u k)⁻¹ (zhatIntCast (-1)) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val = _
  rw [finitePowCast, zpow_neg_one, inv_inv, coordVal hp]

noncomputable def weil (hp : p.Prime) (x : PadicRatNz p) : WeilUnramChar p hp where
  toFun n := ⟨-n * x.val, ((restrictW (extend hp x.unit)).toFun n).unit⟩
  map_zero := by
    apply ratExt (by simp [padicRatOne])
    intro k
    rw [(restrictW (extend hp x.unit)).map_zero]
  map_add a b := by
    apply ratExt (by dsimp [padicRatMul]; ring)
    intro k
    change ((restrictW (extend hp x.unit)).toFun (a+b)).unit.digit k = _
    rw [(restrictW (extend hp x.unit)).map_add]
    rfl

theorem weilFrob (hp : p.Prime) (x : PadicRatNz p) : (weil hp x).toFun (-1) = x := by
  apply ratExt (by simp [weil])
  intro k
  have h := congrArg (fun t : PadicRatNz p => t.unit.digit k) (extendFrob hp x.unit)
  exact h

end OMA.P_mo_275360

open OMA.P_mo_275360

theorem OMA.solution : type_of% @OMA.S_mo_275360.main := by
  refine ⟨fun p hp => ⟨frobVal, ?_⟩, ?_, ?_⟩
  · intro u
    exact ⟨extend hp u, extendFrob hp u, fun C h => sameC C _ (h.trans (extendFrob hp u).symm)⟩
  · intro p hp x
    refine ⟨⟨weil hp x, weilFrob hp x, fun W h => sameW W _ (h.trans (weilFrob hp x).symm)⟩, ?_⟩
    intro W hw
    constructor
    · rintro ⟨C, hC⟩
      have hh := congrArg PadicRatNz.val ((hC (-1)).trans hw)
      exact hh.symm.trans (frobVal C)
    · intro hx
      refine ⟨extend hp x.unit, sameW (restrictW (extend hp x.unit)) W ?_⟩
      rw [hw]
      exact (extendFrob hp x.unit).trans (by cases x; cases hx; rfl)
  · intro p hp
    refine ⟨⟨weil hp _, weilFrob hp _⟩, ?_⟩
    rintro ⟨C, h⟩
    have hh := congrArg PadicRatNz.val h
    rw [frobVal C] at hh
    exact zero_ne_one hh
