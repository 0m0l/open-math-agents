import OMAStatements.S_mo_228732
import Mathlib

namespace OMA_H_C
open OMA.S_mo_228732.Weil228732 Matrix
variable {F O A R S : Type} [Field F] [CommRing O] [CommRing A] [CommRing R] [CommRing S]
variable (D : Data F O A) {n r s : ℕ}

theorem mm {i j k : Type} [Fintype j] (f : R →+* S)
    (x : Matrix i j R) (y : Matrix j k R) :
    (x*y).map f = x.map f * y.map f :=
  Matrix.ext fun a b => RingHom.map_matrix_mul x y a b f

theorem ma {i j : Type} (f : R →+* S) (x y : Matrix i j R) :
    (x+y).map f = x.map f + y.map f :=
  Matrix.ext fun a b => f.map_add _ _

theorem mo {i : Type} [DecidableEq i] (f : R →+* S) :
    (1 : Matrix i i R).map f = 1 := Matrix.map_one f f.map_zero f.map_one

theorem mz {i j : Type} (f : R →+* S) :
    (0 : Matrix i j R).map f = 0 := Matrix.ext fun _ _ => f.map_zero

def fm (f : R →+* S) (u : Frame R n r s) : Frame S n r s where
  i := u.i.map f
  p := u.p.map f
  t := u.t.map f
  j := u.j.map f
  ti := by simp only [← mm, mo, mz, u.ti]
  pi := by simp only [← mm, mo, mz, u.pi]
  tj := by simp only [← mm, mo, mz, u.tj]
  pj := by simp only [← mm, mo, mz, u.pj]
  total := by
    simpa only [ma, mm, mo] using
      congrArg (fun m : M R n n => m.map f) u.total

theorem eb (g : Bundle A n) (a : Bundle A r) (c : Bundle A s) :
    Extension D g a c ↔ Block D g a c := by
  constructor
  · rintro ⟨u,v,hi,hp⟩
    let U := fm D.rat u
    let V := fm D.int v
    change g.val * V.i = U.i * a.val at hi
    change U.p * g.val = c.val * V.p at hp
    refine ⟨u,v,U.t * (g.val * V.j),?_⟩
    rw [fromCols_map, fromCols_map, mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero]
    change fromCols (g.val * V.i) (g.val * V.j) =
      fromCols (U.i * a.val) (U.i * (U.t * (g.val * V.j)) + U.j * c.val)
    rw [hi]
    congr 1
    calc
      g.val * V.j = (U.i * U.t + U.j * U.p) * (g.val * V.j) := by rw [U.total, Matrix.one_mul]
      _ = _ := by rw [Matrix.add_mul]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.p, hp,
        Matrix.mul_assoc c.val, V.pj, Matrix.mul_one]
  · rintro ⟨u,v,b,h⟩
    let U := fm D.rat u
    let V := fm D.int v
    refine ⟨u,v,?_⟩
    rw [fromCols_map, fromCols_map, mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero] at h
    obtain ⟨hi,hj⟩ := fromCols_ext_iff _ _ _ _ |>.mp h
    change g.val * V.i = U.i * a.val at hi
    change g.val * V.j = U.i * b + U.j * c.val at hj
    refine ⟨hi,?_⟩
    change U.p * g.val = c.val * V.p
    calc
      U.p * g.val = (U.p * g.val) * (V.i * V.t + V.j * V.p) := by rw [V.total, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc (U.p * g.val), ← Matrix.mul_assoc (U.p * g.val)]
        simp only [Matrix.mul_assoc U.p, hi, hj, Matrix.mul_add, ← Matrix.mul_assoc U.p U.i,
          ← Matrix.mul_assoc U.p U.j, U.pi, U.pj, Matrix.zero_mul, Matrix.one_mul, zero_add]

theorem os {x y : A} (hx : IsUnit x) (hy : IsUnit y) :
    D.ordSum (x*y) = D.ordSum x + D.ordSum y := by
  unfold Data.ordSum
  rw [D.mul hx hy]
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

theorem du {m : Type} [Fintype m] [DecidableEq m] (g : (Matrix m m R)ˣ) :
    IsUnit g.val.det := g.isUnit.map Matrix.detMonoidHom

theorem deteq {x y : A} {l : F} {k : O} (hx : IsUnit x) (hy : IsUnit y)
    (hl : IsUnit l) (hk : IsUnit k) (e : x * D.int k = D.rat l * y) :
    D.ordSum x = D.ordSum y := by
  have he := congrArg D.ordSum e
  rwa [os D hx (hk.map D.int), os D (hl.map D.rat) hy, show D.ordSum (D.rat l) = 0 from D.principal hl,
    show D.ordSum (D.int k) = 0 by simp [Data.ordSum, D.integralUnit hk], zero_add, add_zero] at he

def fu (u : Frame R n r s) (e : Fin r ⊕ Fin s ≃ Fin n) :
    (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R)ˣ where
  val := (fromCols u.i u.j).submatrix e id
  inv := (fromRows u.t u.p).submatrix id e
  val_inv := by
    change (fromCols u.i u.j).submatrix e (Equiv.refl _) *
      (fromRows u.t u.p).submatrix (Equiv.refl _) e = 1
    rw [submatrix_mul_equiv, fromCols_mul_fromRows, u.total, submatrix_one_equiv]
  inv_val := by rw [submatrix_mul_equiv _ _ _ e, fromRows_mul_fromCols, u.ti, u.tj, u.pi, u.pj,
    fromBlocks_one, submatrix_id_id]

theorem md {i : Type} [Fintype i] [DecidableEq i]
    (f : R →+* S) (x : Matrix i i R) : (x.map f).det = f x.det :=
  (f.map_det x).symm

theorem oa (g : Bundle A n) (a : Bundle A r) (c : Bundle A s)
    (hn : n = r+s) (h : Block D g a c) : Order D g = Order D a + Order D c := by
  obtain ⟨u,v,b,h⟩ := h
  let e : Fin r ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr hn.symm)
  have hh := congrArg (fun m : Matrix (Fin n) (Fin r ⊕ Fin s) A => (m.submatrix e id).det) h
  change ((g.val * (fromCols v.i v.j).map D.int).submatrix e id).det =
    ((((fromCols u.i u.j).map D.rat) * fromBlocks a.val b 0 c.val).submatrix e id).det at hh
  rw [← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ (Equiv.refl _),
    det_mul, det_mul, det_submatrix_equiv_self] at hh
  change g.val.det * ((fu v e).val.map D.int).det =
    ((fu u e).val.map D.rat).det * (fromBlocks a.val b 0 c.val).det at hh
  rw [md, md, det_fromBlocks_zero₂₁] at hh
  unfold Order
  rw [← os D (du a) (du c)]
  exact deteq D (du g) ((du a).mul (du c)) (du (fu u e)) (du (fu v e)) hh

theorem st (g : Bundle A n) (strict : Bool) : StableFor D strict g ↔ Test D strict g := by
  have cmp (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hn : n = r+s)
      (a : Bundle A r) (c : Bundle A s) (h : Block D g a c) :
      (if strict then Slope D a < Slope D g else Slope D a ≤ Slope D g) ↔
      (if strict then Order D c * (r : ℤ) < Order D a * (s : ℤ)
       else Order D c * (r : ℤ) ≤ Order D a * (s : ℤ)) := by
    have hp : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    have hq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte, Slope, oa D g a c hn h, Int.cast_add]
    · rw [div_le_div_iff₀ hp hq]
      rw [hn, Nat.cast_add]
      exact_mod_cast (show (-(Order D a : ℚ)) * ((r : ℚ) + s) ≤
        -((Order D a : ℚ) + Order D c) * r ↔
        (Order D c : ℚ) * r ≤ (Order D a : ℚ) * s by constructor <;> intro hh <;> linarith)
    · rw [div_lt_div_iff₀ hp hq]
      rw [hn, Nat.cast_add]
      exact_mod_cast (show (-(Order D a : ℚ)) * ((r : ℚ) + s) <
        -((Order D a : ℚ) + Order D c) * r ↔
        (Order D c : ℚ) * r < (Order D a : ℚ) * s by constructor <;> intro hh <;> linarith)
  exact ⟨fun H r s hr hs hn a c h => (cmp r s hr hs hn a c h).mp
    (H r s hr hs hn a c ((eb D g a c).mpr h)),
    fun H r s hr hs hn a c h => (cmp r s hr hs hn a c ((eb D g a c).mp h)).mpr
    (H r s hr hs hn a c ((eb D g a c).mp h))⟩

theorem ch (xs : List (ℕ × ℤ)) (g : Bundle A n) :
    Chain D (Extension D) (StableFor D false) xs g ↔
    Chain D (Block D) (Test D false) xs g := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [Chain, eb D, st D, ih]

def move (u : Frame R n r s) (l : (M R n n)ˣ) : Frame R n r s where
  i := l.val * u.i
  j := l.val * u.j
  p := u.p * l.inv
  t := u.t * l.inv
  ti := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.inv, l.inv_val, Matrix.one_mul, u.ti]
  pi := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.inv, l.inv_val, Matrix.one_mul, u.pi]
  tj := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.inv, l.inv_val, Matrix.one_mul, u.tj]
  pj := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.inv, l.inv_val, Matrix.one_mul, u.pj]
  total := by
    simp only [Matrix.mul_zero, zero_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u.i, ← Matrix.mul_assoc u.j, ← Matrix.mul_add, ← Matrix.add_mul,
      u.total, Matrix.one_mul, l.val_inv]

theorem sc {g h : Bundle A n} (H : SameClass D g h) :
    Order D g = Order D h ∧
    ∀ {r s} (a : Bundle A r) (c : Bundle A s), Block D g a c ↔ Block D h a c := by
  obtain ⟨l,k,e⟩ := H
  have invlaw {T : Type} [CommRing T] (f : T →+* A) (j : (M T n n)ˣ) :
      j.inv.map f * j.val.map f = 1 := by
    rw [← mm, j.inv_val, mo]
  have einv : g.val * k.inv.map D.int = l.inv.map D.rat * h.val := by
    have hh := congrArg (fun m : M A n n => l.inv.map D.rat * m * k.inv.map D.int) e
    have hk : k.val.map D.int * k.inv.map D.int = 1 := by
      rw [← mm, k.val_inv, mo]
    simpa only [Matrix.mul_assoc, hk, Matrix.mul_one, ← Matrix.mul_assoc (l.inv.map D.rat)
      (l.val.map D.rat), invlaw, Matrix.one_mul] using hh.symm
  have forward (g h : Bundle A n) (l : (M F n n)ˣ) (k : (M O n n)ˣ)
      (e : h.val * k.val.map D.int = l.val.map D.rat * g.val)
      {r s : ℕ} (a : Bundle A r) (c : Bundle A s) : Block D g a c → Block D h a c := by
    rintro ⟨u,v,b,hb⟩
    refine ⟨move u l, move v k,b,?_⟩
    change h.val * (fromCols (k.val*v.i) (k.val*v.j)).map D.int =
      (fromCols (l.val*u.i) (l.val*u.j)).map D.rat * _
    rw [← mul_fromCols, ← mul_fromCols, mm, mm,
      ← Matrix.mul_assoc, e, Matrix.mul_assoc, hb, Matrix.mul_assoc]
  refine ⟨?_, fun a c => ⟨forward g h l k e a c, forward h g l⁻¹ k⁻¹ einv a c⟩⟩
  have hd := congrArg Matrix.det e
  rw [det_mul, det_mul, md, md] at hd
  exact (deteq D (du h) (du g) (du l) (du k) hd).symm

theorem ct {g h : Bundle A n} (H : SameClass D g h) (strict : Bool) :
    Test D strict g ↔ Test D strict h := by
  unfold Test
  simp only [(sc D H).2]

theorem cb {g h : Bundle A n} (H : SameClass D g h) (xs : List (ℕ × ℤ)) :
    BlockHN D xs g ↔ BlockHN D xs h := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [BlockHN, Chain, (sc D H).2]

end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_228732.main := by
  intro F O A f o a D n g
  open OMA_H_C in
  exact ⟨fun a c => eb D g a c, fun a c => oa D g a c, st D g,
    fun xs => and_congr_right fun _ => ch D xs g,
    fun h H => ⟨(sc D H).1, ct D H, cb D H⟩⟩
