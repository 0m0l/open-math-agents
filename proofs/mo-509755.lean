import OMAStatements.S_mo_509755
import Mathlib

-- Credit: @pankajarm

--   (d) Part 1 d1 d2 = 0 (k = 0 case): regroup (S',i notin S') <-> (T,i in T), nthTrueFin (T-i) r = nthTrueFin T (succAbove (pos T i) r),
--       then Matrix.det_succ_column_zero + det_zero_of_column_eq;
--   (e) Part 3 homotopy for iota: h_0 x = [S = first e rows] x; h_{k+1} v (alpha,S) = eps(S,j*) v(alpha-d_j*, S-j*) if j* in S and alpha_j*>=1,
--       j* = least j<e with not (alpha_j = 0 and S j); dh+hd=id termwise (j=j* gives v, j<>j* cancel by Koszul sign);
--       k=0 needs det(iota_m) = [m = first e rows] (via (a)).
open OMA.S_mo_509755

namespace OMA.S509755

theorem add_zero' (R : CRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem mul_one' (R : CRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem right_distrib' (R : CRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem add_left_cancel' (R : CRing) (a b c : R.Carrier) (h : R.add a b = R.add a c) : b = c := by
  have := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at this
  exact this

theorem mul_zero' (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply add_left_cancel' R (R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, add_zero']

theorem zero_mul' (R : CRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero']

abbrev ring (R : CRing) : CommRing R.Carrier where
  zero := R.zero
  one := R.one
  add := R.add
  mul := R.mul
  neg := R.neg
  sub a b := R.add a (R.neg b)
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := add_zero' R
  add_comm := R.add_comm
  neg_add_cancel := R.neg_add
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := mul_one' R
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := right_distrib' R
  zero_mul := zero_mul' R
  mul_zero := mul_zero' R
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance instCR (R : CRing) : CommRing R.Carrier := ring R

section
variable {R : CRing}

@[simp] theorem add_eq (a b : R.Carrier) : R.add a b = a + b := rfl
@[simp] theorem mul_eq (a b : R.Carrier) : R.mul a b = a * b := rfl
@[simp] theorem zero_eq : R.zero = 0 := rfl
@[simp] theorem one_eq : R.one = 1 := rfl
@[simp] theorem neg_eq (a : R.Carrier) : R.neg a = -a := rfl

theorem finSum_eq : ∀ {n : Nat} (f : Fin n → R.Carrier), finSum f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq]
    rfl

theorem listSum_eq {α : Type} (l : List α) (g : α → R.Carrier) :
    listSum l g = (l.map g).sum := by
  unfold listSum
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]; rfl

theorem ringSign_eq (k : Nat) : ringSign R k = (-1) ^ k := by
  unfold ringSign
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.2 h)]; rfl
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; rfl

theorem finSkip_eq {n : Nat} (r : Fin (n + 1)) (i : Fin n) : finSkip r i = r.succAbove i := by
  unfold finSkip Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.lt_def.2 h1) h2
  · exact absurd (Fin.lt_def.1 h2) h1
  · rfl

theorem matDet_eq : ∀ {n : Nat} (M : Fin n → Fin n → R.Carrier), matDet M = Matrix.det (Matrix.of M)
  | 0, M => by simp [matDet]
  | n + 1, M => by
    rw [Matrix.det_succ_column_zero, matDet, finSum_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_eq, mul_eq, ringSign_eq, matDet_eq]
    have h1 : Matrix.of (matMinor M i ⟨0, Nat.zero_lt_succ n⟩) =
        (Matrix.of M).submatrix i.succAbove Fin.succ := by
      ext a b
      simp only [matMinor, Matrix.of_apply, Matrix.submatrix_apply, finSkip_eq]
      congr 1
    rw [h1, ← mul_assoc]
    rfl

end

end OMA.S509755

namespace OMA.S509755

abbrev abg (G : AbGrp) : AddCommGroup G.Carrier where
  zero := G.zero
  add := G.add
  neg := G.neg
  sub a b := G.add a (G.neg b)
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero a := by show G.add a G.zero = a; rw [G.add_comm, G.zero_add]
  add_comm := G.add_comm
  neg_add_cancel := G.neg_add
  nsmul := @nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem k0_formula (K : K0Structure) (c : Nat) (M : K.Obj) (P : Nat → K.Obj)
    (res : FiniteExactRes K c M P) :
    K.cl M = abAltSum K.K0 (c + 1) (fun k => K.cl (P k)) := by
  letI := abg K.K0
  have key : ∀ k, k ≤ c + 1 → K.cl M = abAltSum K.K0 k (fun k => K.cl (P k)) +
      (if k % 2 = 0 then K.cl (res.syz k) else -K.cl (res.syz k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [if_pos rfl, res.syz_zero]
      show K.cl M = K.K0.add K.K0.zero (K.cl M)
      rw [K.K0.zero_add]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hs := K.cl_ses (res.ses k (by omega))
      change K.cl (P k) = K.cl (res.syz (k + 1)) + K.cl (res.syz k) at hs
      have hk' : K.cl (res.syz k) = K.cl (P k) - K.cl (res.syz (k + 1)) := by
        rw [hs]; abel
      rw [h1, hk']
      show _ = abAltSum K.K0 k _ + (if k % 2 = 0 then K.cl (P k) else -K.cl (P k)) + _
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h' : (k + 1) % 2 ≠ 0 := by omega
        rw [if_pos h, if_pos h, if_neg h']
        abel
      · have h' : (k + 1) % 2 = 0 := by omega
        rw [if_neg (by omega), if_neg (by omega), if_pos h']
        abel
  rw [key (c + 1) le_rfl, res.syz_top, K.cl_zero]
  show _ = abAltSum K.K0 (c + 1) _
  split_ifs
  · exact add_zero _
  · rw [show -K.K0.zero = (0 : K.K0.Carrier) from neg_zero]; exact add_zero _

end OMA.S509755

namespace OMA.S509755

theorem natSum_eq : ∀ {n : Nat} (f : Fin n → Nat), natSum f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← natSum_eq]
    rfl

theorem boolCount_eq {f : Nat} (S : Fin f → Bool) :
    boolCount S = ∑ i, (if S i then 1 else 0) := natSum_eq _

theorem boolCount_card {f : Nat} (S : Fin f → Bool) :
    boolCount S = (Finset.univ.filter (fun i => S i = true)).card := by
  rw [boolCount_eq, Finset.card_filter]

theorem boolCount_snoc {f : Nat} (m : Fin f → Bool) (b : Bool) :
    boolCount (Fin.snoc (α := fun _ => Bool) m b) = boolCount m + (if b then 1 else 0) := by
  rw [boolCount_eq, boolCount_eq, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem ext_eq_snoc {f : Nat} (m : Fin f → Bool) (b : Bool) :
    (fun i : Fin (f + 1) => if h : i.val < f then m ⟨i.val, h⟩ else b) =
      Fin.snoc (α := fun _ => Bool) m b := by
  funext i
  simp only [Fin.snoc]
  split_ifs <;> rfl

theorem sum_masks_succ {M : Type} [AddCommMonoid M] {f : Nat} (F : (Fin (f + 1) → Bool) → M) :
    ∑ m, F m = ∑ m : Fin f → Bool, F (Fin.snoc (α := fun _ => Bool) m true) +
      ∑ m : Fin f → Bool, F (Fin.snoc (α := fun _ => Bool) m false) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Bool)), Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem boolCount_le {f : Nat} (S : Fin f → Bool) : boolCount S ≤ f := by
  rw [boolCount_card]
  exact (Finset.card_le_univ _).trans (by simp)

theorem boolCount_zero_iff {f : Nat} (S : Fin f → Bool) :
    boolCount S = 0 ↔ S = fun _ => false := by
  rw [boolCount_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; simpa using h (Finset.mem_univ i)
  · intro h i _; simp [h]

theorem enum_sum {R : CRing} : ∀ (f p : Nat) (g : (Fin f → Bool) → R.Carrier),
    listSum (enumMasks f p) g = ∑ m, if boolCount m = p then g m else 0
  | 0, 0, g => by
    rw [listSum_eq]
    simp only [enumMasks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Fintype.sum_unique]
    split_ifs with h
    · congr 1
    · exact absurd rfl h
  | 0, p + 1, g => by
    rw [listSum_eq]
    simp only [enumMasks, List.map_nil, List.sum_nil]
    refine (Finset.sum_eq_zero (fun m _ => ?_)).symm
    have : boolCount m = 0 := rfl
    rw [if_neg (by omega)]
  | f + 1, 0, g => by
    rw [listSum_eq]
    simp only [enumMasks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [if_pos ((boolCount_zero_iff _).2 rfl)]
    · intro m _ hm
      rw [if_neg (fun h => hm ((boolCount_zero_iff _).1 h))]
    · simp
  | f + 1, p + 1, g => by
    have ih1 := enum_sum f p (fun m => g (Fin.snoc (α := fun _ => Bool) m true))
    have ih2 := enum_sum f (p + 1) (fun m => g (Fin.snoc (α := fun _ => Bool) m false))
    rw [listSum_eq] at ih1 ih2 ⊢
    simp only [enumMasks, List.map_append, List.sum_append, List.map_map]
    rw [sum_masks_succ]
    simp only [Function.comp_def, ext_eq_snoc, boolCount_snoc]
    rw [ih1, ih2]
    simp

end OMA.S509755

namespace OMA.S509755

theorem natSum_zero (n : Nat) : natSum (fun _ : Fin n => 0) = 0 := by
  rw [natSum_eq]; simp

theorem p1c {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (x : R.Carrier) :
    (∃ v : ENMod R e f 1, enDiff A 0 v PUnit.unit = x) ↔ InMinorIdeal A x := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun m => if h : boolCount m = e then
      v (⟨fun _ => 0, natSum_zero e, ⟨m, h⟩⟩ : ENBasis e f 1) else 0, ?_⟩
    show listSum _ _ = _
    congr 1
    funext m
    unfold maskMinorOrZero
    split_ifs with h
    · simp only [dif_pos h]
    · simp
  · rintro ⟨coeff, rfl⟩
    refine ⟨fun b => coeff (ENBasis.rows (e := e) (f := f) (k := 1) b).mask, ?_⟩
    show listSum _ _ = _
    congr 1
    funext m
    unfold maskMinorOrZero
    split_ifs with h
    · rfl
    · simp

theorem p1b {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (k : Nat)
    (r : R.Carrier) (u v : ENMod R e f (k + 1)) :
    enDiff A k (enAdd u v) = enAdd (enDiff A k u) (enDiff A k v) ∧
    enDiff A k (enSmul r u) = enSmul r (enDiff A k u) := by
  cases k with
  | zero =>
    constructor
    · funext b
      simp only [enDiff, enDiff1, enAdd, enum_sum, add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      split_ifs <;> simp [add_mul]
    · funext b
      simp only [enDiff, enDiff1, enSmul, enum_sum, mul_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      split_ifs <;> simp [mul_assoc]
  | succ k =>
    constructor
    · funext b
      simp only [enDiff, enDiffSucc, enAdd, finSum_eq, add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      split_ifs <;> simp [mul_add]
    · funext b
      simp only [enDiff, enDiffSucc, enSmul, finSum_eq, mul_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      split_ifs <;> simp; ring

end OMA.S509755

namespace OMA.S509755

theorem natChoose_eq : ∀ n k : Nat, natChoose n k = n.choose k
  | _, 0 => by simp [natChoose]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by rw [natChoose, natChoose_eq, natChoose_eq, Nat.choose_succ_succ]

def maskFinsetEquiv (f p : Nat) :
    {m : Fin f → Bool // boolCount m = p} ≃ {s : Finset (Fin f) // s.card = p} where
  toFun m := ⟨Finset.univ.filter (fun i => m.1 i = true), by rw [← boolCount_card]; exact m.2⟩
  invFun s := ⟨fun i => decide (i ∈ s.1), by
    rw [boolCount_card]
    convert s.2
    ext i; simp⟩
  left_inv m := by
    apply Subtype.ext
    funext i
    simp
  right_inv s := by
    apply Subtype.ext
    ext i
    simp

noncomputable def maskEquivFin (f p : Nat) :
    {m : Fin f → Bool // boolCount m = p} ≃ Fin (f.choose p) :=
  (maskFinsetEquiv f p).trans (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_finset_len, Fintype.card_fin]))

noncomputable def tupleEquivFin (e m : Nat) :
    {α : Fin e → Nat // ∑ i, α i = m} ≃ Fin ((e + m - 1).choose m) :=
  (Sym.equivNatSumOfFintype (Fin e) m).symm.trans (Fintype.equivFinOfCardEq (by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]))

def basisEquiv (e f k : Nat) :
    ENBasis e f k ≃ {α : Fin e → Nat // ∑ i, α i = k - 1} ×
      {m : Fin f → Bool // boolCount m = e + k - 1} where
  toFun b := (⟨b.alpha, by rw [← natSum_eq]; exact b.alpha_sum⟩, ⟨b.rows.mask, b.rows.card_eq⟩)
  invFun p := ⟨p.1.1, by rw [natSum_eq]; exact p.1.2, ⟨p.2.1, p.2.2⟩⟩
  left_inv b := rfl
  right_inv p := rfl

theorem card_basis (e f k : Nat) (hk : 1 ≤ k) :
    Nonempty (FinCard (ENBasis e f k) (natChoose (e + k - 2) (k - 1) * natChoose f (e + k - 1))) := by
  have h1 : e + (k - 1) - 1 = e + k - 2 := by omega
  let E : ENBasis e f k ≃ Fin (natChoose (e + k - 2) (k - 1) * natChoose f (e + k - 1)) :=
    (basisEquiv e f k).trans (((tupleEquivFin e (k - 1)).prodCongr (maskEquivFin f (e + k - 1))).trans
      (finProdFinEquiv.trans (finCongr (by rw [natChoose_eq, natChoose_eq, h1]))))
  exact ⟨⟨E, E.symm, E.left_inv, E.right_inv⟩⟩

theorem basis_empty (e f k : Nat) (hef : e ≤ f) (hk : f - e + 1 < k) (b : ENBasis e f k) : False := by
  have := boolCount_le b.rows.mask
  rw [b.rows.card_eq] at this
  omega

end OMA.S509755

namespace OMA.S509755

def Vs (a c : Nat) : Int :=
  ∑ j ∈ Finset.range (c + 1), (-1 : Int) ^ j * ((a + j).choose j : Int) * ((a + 1 + c).choose (a + 1 + j) : Int)

theorem Vs_zero (c : Nat) : Vs 0 c = 1 := by
  have h := Int.alternating_sum_range_choose (n := c + 1)
  rw [if_neg (by omega), Finset.sum_range_succ'] at h
  unfold Vs
  have : ∀ j ∈ Finset.range (c + 1), (-1 : Int) ^ j * ((0 + j).choose j : Int) * ((0 + 1 + c).choose (0 + 1 + j) : Int)
      = - ((-1 : Int) ^ (j + 1) * ((c + 1).choose (j + 1) : Int)) := by
    intro j _
    rw [show 0 + j = j by omega, Nat.choose_self, show 0 + 1 + c = c + 1 by omega,
      show 0 + 1 + j = j + 1 by omega, pow_succ]
    push_cast; ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
  simp at h
  linarith

theorem Vs_succ (a c : Nat) : Vs (a + 1) c = Vs a c := by
  unfold Vs
  set P : Nat → Int := fun i => (-1 : Int) ^ i * ((a + 1 + i).choose i : Int) *
    ((a + 1 + c).choose (a + 2 + i) : Int) with hP
  set A' : Nat → Int := fun j => (-1 : Int) ^ j * ((a + 1 + j).choose j : Int) *
    ((a + 1 + c).choose (a + 1 + j) : Int) with hA'
  set B : Nat → Int := fun j => (-1 : Int) ^ j * ((a + j).choose j : Int) *
    ((a + 1 + c).choose (a + 1 + j) : Int) with hB
  have hA : ∀ j, (-1 : Int) ^ j * ((a + 1 + j).choose j : Int) * ((a + 1 + 1 + c).choose (a + 1 + 1 + j) : Int)
      = A' j + P j := by
    intro j
    simp only [hA', hP]
    rw [show a + 1 + 1 + c = (a + 1 + c) + 1 by omega, show a + 1 + 1 + j = (a + 1 + j) + 1 by omega,
      Nat.choose_succ_succ', show a + 1 + j + 1 = a + 2 + j by omega]
    push_cast; ring
  have hA'0 : A' 0 = B 0 := by simp [hA', hB]
  have hA's : ∀ i, A' (i + 1) = B (i + 1) - P i := by
    intro i
    simp only [hA', hB, hP]
    rw [show a + 1 + (i + 1) = (a + 1 + i) + 1 by omega, Nat.choose_succ_succ',
      show a + (i + 1) = a + 1 + i by omega, show a + 1 + i + 1 = a + 2 + i by omega]
    push_cast; ring
  have hPc : P c = 0 := by
    show (-1 : Int) ^ c * _ * (((a + 1 + c).choose (a + 2 + c) : Nat) : Int) = 0
    rw [Nat.choose_eq_zero_of_lt (show a + 1 + c < a + 2 + c by omega)]; simp
  rw [Finset.sum_congr rfl (fun j _ => hA j), Finset.sum_add_distrib, Finset.sum_range_succ' A',
    Finset.sum_range_succ P, hPc]
  simp only [hA's, hA'0, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' B]
  ring

theorem Vs_one (a c : Nat) : Vs a c = 1 := by
  induction a with
  | zero => exact Vs_zero c
  | succ a ih => rw [Vs_succ, ih]

theorem intAltSum_eq (n : Nat) (g : Nat → Int) :
    intAltSum n g = ∑ k ∈ Finset.range n, (-1 : Int) ^ k * g k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intAltSum, ih, Finset.sum_range_succ]
    congr 1
    split_ifs with h
    · rw [Even.neg_one_pow (Nat.even_iff.2 h)]; ring
    · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; ring

theorem euler (e f : Nat) (he : 1 ≤ e) (hef : e ≤ f) :
    intAltSum (f - e + 2) (fun k =>
        if k = 0 then (1 : Int)
        else ((natChoose (e + k - 2) (k - 1) * natChoose f (e + k - 1) : Nat) : Int)) = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, f = a + 1 + c := ⟨f - (a + 1), by omega⟩
  rw [intAltSum_eq, show a + 1 + c - (a + 1) + 2 = (c + 1) + 1 by omega, Finset.sum_range_succ']
  have h := Vs_one a c
  unfold Vs at h
  have : ∀ j ∈ Finset.range (c + 1), (-1 : Int) ^ (j + 1) * (if j + 1 = 0 then (1 : Int)
        else ((natChoose (a + 1 + (j + 1) - 2) (j + 1 - 1) * natChoose (a + 1 + c) (a + 1 + (j + 1) - 1) : Nat) : Int))
      = - ((-1 : Int) ^ j * ((a + j).choose j : Int) * ((a + 1 + c).choose (a + 1 + j) : Int)) := by
    intro j _
    rw [if_neg (by omega), natChoose_eq, natChoose_eq, show a + 1 + (j + 1) - 2 = a + j by omega,
      show j + 1 - 1 = j by omega, show a + 1 + (j + 1) - 1 = a + 1 + j by omega, pow_succ]
    push_cast; ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, h]
  simp

end OMA.S509755

namespace OMA.S509755

theorem natSum_multiInc {e : Nat} (α : Fin e → Nat) (j : Fin e) :
    natSum (multiInc α j) = natSum α + 1 := by
  rw [natSum_eq, natSum_eq]
  unfold multiInc
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx)), if_pos rfl]
  ring

theorem boolCount_insert {f : Nat} (S : Fin f → Bool) (i : Fin f) (h : S i = false) :
    boolCount (maskInsert S i) = boolCount S + 1 := by
  rw [boolCount_eq, boolCount_eq]
  unfold maskInsert
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)]), if_pos rfl, h]
  simp

theorem boolPos_insert {f : Nat} (S : Fin f → Bool) (i x : Fin f) (h : S i = false) :
    boolPos (maskInsert S i) x = boolPos S x + (if i.val < x.val then 1 else 0) := by
  unfold boolPos
  rw [natSum_eq, natSum_eq]
  unfold maskInsert
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun y hy => by rw [if_neg (Finset.ne_of_mem_erase hy)])]
  simp [h]

theorem insert_ne {f : Nat} (S : Fin f → Bool) (i i' : Fin f) (h : i' ≠ i) :
    maskInsert S i i' = S i' := by
  unfold maskInsert; rw [if_neg h]

def up {e f k : Nat} (b : ENBasis e f (k + 1)) (i : Fin f) (j : Fin e)
    (h : b.rows.mask i = false) : ENBasis e f (k + 2) :=
  ⟨multiInc b.alpha j, by rw [natSum_multiInc, b.alpha_sum]; rfl,
    ⟨maskInsert b.rows.mask i, by rw [boolCount_insert _ _ h, b.rows.card_eq]; omega⟩⟩

theorem basis_ext {e f k : Nat} (b c : ENBasis e f k) (h1 : b.alpha = c.alpha)
    (h2 : b.rows.mask = c.rows.mask) : b = c := by
  obtain ⟨a, ha, ⟨m, hm⟩⟩ := b
  obtain ⟨a', ha', ⟨m', hm'⟩⟩ := c
  simp only at h1 h2
  subst h1; subst h2; rfl

theorem enDiffSucc_eq {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (k : Nat)
    (v : ENMod R e f (k + 2)) (b : ENBasis e f (k + 1)) :
    enDiffSucc A k v b = ∑ j, ∑ i, (if h : b.rows.mask i = false then
      (-1 : R.Carrier) ^ (boolPos b.rows.mask i) * (A i j * v (up b i j h)) else 0) := by
  unfold enDiffSucc
  rw [finSum_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [finSum_eq]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : b.rows.mask i = false
  · have hα : natSum (multiInc b.alpha j) = k + 1 := by rw [natSum_multiInc, b.alpha_sum]; rfl
    have hm : boolCount (maskInsert b.rows.mask i) = e + (k + 1) := by
      rw [boolCount_insert _ _ h, b.rows.card_eq]; omega
    rw [if_pos h, dif_pos hα, dif_pos hm, dif_pos h, ringSign_eq, boolPos_insert _ _ _ h]
    simp
    rfl
  · rw [if_neg h, dif_neg h]; rfl

end OMA.S509755

namespace OMA.S509755

theorem insert_comm {f : Nat} (S : Fin f → Bool) (i i' : Fin f) :
    maskInsert (maskInsert S i) i' = maskInsert (maskInsert S i') i := by
  funext x; unfold maskInsert; split_ifs <;> simp_all

theorem multiInc_comm {e : Nat} (α : Fin e → Nat) (j j' : Fin e) :
    multiInc (multiInc α j) j' = multiInc (multiInc α j') j := by
  funext x; unfold multiInc; split_ifs <;> simp_all

theorem dd_succ {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (k : Nat)
    (v : ENMod R e f (k + 3)) :
    enDiffSucc A k (enDiffSucc A (k + 1) v) = enZero R e f (k + 1) := by
  refine funext (fun (b : ENBasis e f (k + 1)) => ?_)
  let G : Fin e × Fin f × Fin e × Fin f → R.Carrier := fun x =>
    if h : b.rows.mask x.2.1 = false then
      if h' : (up b x.2.1 x.1 h).rows.mask x.2.2.2 = false then
        (-1 : R.Carrier) ^ (boolPos b.rows.mask x.2.1) * (A x.2.1 x.1 *
          ((-1 : R.Carrier) ^ (boolPos (up b x.2.1 x.1 h).rows.mask x.2.2.2) *
            (A x.2.2.2 x.2.2.1 * v (up (up b x.2.1 x.1 h) x.2.2.2 x.2.2.1 h'))))
      else 0
    else 0
  have hL : enDiffSucc A k (enDiffSucc A (k + 1) v) b = ∑ x, G x := by
    erw [enDiffSucc_eq A k _ b]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    by_cases h : b.rows.mask i = false
    · simp only [G, dif_pos h]
      erw [enDiffSucc_eq A (k + 1) v (up b i j h)]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i' _ => ?_)
      by_cases h' : (up b i j h).rows.mask i' = false
      · rw [dif_pos h', dif_pos h']
      · rw [dif_neg h', dif_neg h']; simp
    · simp only [G]
      rw [dif_neg h]
      simp [dif_neg h]
  rw [hL]
  show _ = (0 : R.Carrier)
  refine Finset.sum_involution (fun x _ => (x.2.2.1, x.2.2.2, x.1, x.2.1)) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun _ _ => rfl)
  · rintro ⟨j, i, j', i'⟩ _
    simp only [G]
    by_cases h1 : b.rows.mask i = false
    · by_cases h2 : (up b i j h1).rows.mask i' = false
      · have hne : i' ≠ i := by
          intro hh; subst hh
          have : (up b i' j h1).rows.mask i' = true := by
            show maskInsert b.rows.mask i' i' = true; unfold maskInsert; simp
          rw [this] at h2; exact absurd h2 (by decide)
        have h1' : b.rows.mask i' = false := by
          have : (up b i j h1).rows.mask i' = b.rows.mask i' := insert_ne b.rows.mask i i' hne
          rw [← this]; exact h2
        have h2' : (up b i' j' h1').rows.mask i = false := by
          show maskInsert b.rows.mask i' i = false
          rw [insert_ne b.rows.mask i' i (Ne.symm hne)]; exact h1
        rw [dif_pos h1, dif_pos h2, dif_pos h1', dif_pos h2']
        have hU : up (up b i j h1) i' j' h2 = up (up b i' j' h1') i j h2' :=
          basis_ext _ _ (multiInc_comm _ _ _) (insert_comm _ _ _)
        rw [hU]
        have p1 : boolPos (up b i j h1).rows.mask i' = boolPos b.rows.mask i' + (if i.val < i'.val then 1 else 0) :=
          boolPos_insert b.rows.mask i i' h1
        have p2 : boolPos (up b i' j' h1').rows.mask i = boolPos b.rows.mask i + (if i'.val < i.val then 1 else 0) :=
          boolPos_insert b.rows.mask i' i h1'
        rw [p1, p2]
        have hv : i.val ≠ i'.val := fun hh => hne (Fin.ext hh).symm
        rcases Nat.lt_or_gt_of_ne hv with hl | hl
        · rw [if_pos hl, if_neg (by omega)]
          simp only [pow_add, pow_one, add_zero]
          ring
        · rw [if_neg (by omega), if_pos hl]
          simp only [pow_add, pow_one, add_zero]
          ring
      · rw [dif_pos h1, dif_neg h2, zero_add]
        by_cases h1' : b.rows.mask i' = false
        · rw [dif_pos h1']
          have h2' : ¬ (up b i' j' h1').rows.mask i = false := by
            show ¬ maskInsert b.rows.mask i' i = false
            by_cases hii : i = i'
            · subst hii; unfold maskInsert; simp
            · rw [insert_ne b.rows.mask i' i hii]
              intro h3
              apply h2
              show maskInsert b.rows.mask i i' = false
              rw [insert_ne b.rows.mask i i' (Ne.symm hii)]; exact h1'
          rw [dif_neg h2']
        · rw [dif_neg h1']
    · rw [dif_neg h1, zero_add]
      by_cases h1' : b.rows.mask i' = false
      · rw [dif_pos h1']
        have h2' : ¬ (up b i' j' h1').rows.mask i = false := by
          show ¬ maskInsert b.rows.mask i' i = false
          unfold maskInsert
          split_ifs
          · simp
          · exact h1
        rw [dif_neg h2']
      · rw [dif_neg h1']
  · rintro ⟨j, i, j', i'⟩ _ hG heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨_, hii, _, _⟩ := heq
    apply hG
    simp only [G]
    by_cases h1 : b.rows.mask i = false
    · rw [dif_pos h1]
      have : ¬ (up b i j h1).rows.mask i' = false := by
        show ¬ maskInsert b.rows.mask i i' = false
        rw [hii]; unfold maskInsert; simp
      rw [dif_neg this]
    · rw [dif_neg h1]

end OMA.S509755

namespace OMA.S509755

def sB {f : Nat} (S : Fin f → Bool) (y : Nat) : Bool := if h : y < f then S ⟨y, h⟩ else false

def cnt {f : Nat} (S : Fin f → Bool) (a b : Nat) : Nat :=
  ∑ y ∈ Finset.Ico a b, (if sB S y = true then 1 else 0)

theorem sB_fin {f : Nat} (S : Fin f → Bool) (x : Fin f) : sB S x.val = S x := by
  unfold sB; rw [dif_pos x.2]

theorem cnt_self {f : Nat} (S : Fin f → Bool) (a : Nat) : cnt S a a = 0 := by
  unfold cnt; simp

theorem cnt_bot {f : Nat} (S : Fin f → Bool) (a b : Nat) (h : a < b) :
    cnt S a b = (if sB S a = true then 1 else 0) + cnt S (a + 1) b := by
  unfold cnt; rw [Finset.sum_eq_sum_Ico_succ_bot h]

theorem cnt_split {f : Nat} (S : Fin f → Bool) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    cnt S a c = cnt S a b + cnt S b c := by
  unfold cnt; rw [Finset.sum_Ico_consecutive _ h1 h2]

theorem boolPos_cnt {f : Nat} (S : Fin f → Bool) (x : Fin f) : boolPos S x = cnt S 0 x.val := by
  unfold boolPos; rw [natSum_eq]
  have h1 : ∑ j : Fin f, (if j.val < x.val ∧ S j = true then 1 else 0) =
      ∑ y ∈ Finset.range f, (if y < x.val ∧ sB S y = true then 1 else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun y => if y < x.val ∧ sB S y = true then 1 else 0) f]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [sB_fin]
  rw [h1, ← Finset.sum_range_add_sum_Ico _ (show x.val ≤ f from x.2.le)]
  have h2 : ∑ y ∈ Finset.Ico x.val f, (if y < x.val ∧ sB S y = true then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun y hy => ?_)
    rw [Finset.mem_Ico] at hy
    rw [if_neg (by omega)]
  rw [h2, add_zero, cnt, Finset.range_eq_Ico]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Finset.mem_Ico] at hy
  by_cases hs : sB S y = true
  · rw [if_pos ⟨hy.2, hs⟩, if_pos hs]
  · rw [if_neg (fun h => hs h.2), if_neg hs]

theorem boolCount_cnt {f : Nat} (S : Fin f → Bool) : boolCount S = cnt S 0 f := by
  rw [boolCount_eq, cnt, ← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sB_fin]

theorem aux_spec {f : Nat} (S : Fin f → Bool) : ∀ (n : Nat) (hle : n ≤ f) (t : Nat),
    t < cnt S (f - n) f →
    f - n ≤ nthTrueAux S n hle t ∧ nthTrueAux S n hle t < f ∧
      sB S (nthTrueAux S n hle t) = true ∧ cnt S (f - n) (nthTrueAux S n hle t) = t := by
  intro n
  induction n with
  | zero =>
    intro hle t ht
    rw [Nat.sub_zero, cnt_self] at ht
    omega
  | succ n ih =>
    intro hle t ht
    have hc : cnt S (f - (n + 1)) f = (if sB S (f - (n + 1)) = true then 1 else 0) + cnt S (f - n) f := by
      rw [cnt_bot S _ _ (by omega), show f - (n + 1) + 1 = f - n by omega]
    have hsi : sB S (f - (n + 1)) = S ⟨f - (n + 1), by omega⟩ := by
      unfold sB; rw [dif_pos (by omega)]
    simp only [nthTrueAux]
    by_cases hS : S ⟨f - (n + 1), by omega⟩ = true
    · rw [if_pos hS]
      rw [hsi, if_pos hS] at hc
      by_cases ht0 : t = 0
      · rw [if_pos ht0]
        refine ⟨le_rfl, by omega, by rw [hsi]; exact hS, by rw [cnt_self]; exact ht0.symm⟩
      · rw [if_neg ht0]
        obtain ⟨a1, a2, a3, a4⟩ := ih (Nat.le_of_succ_le hle) (t - 1) (by omega)
        refine ⟨by omega, a2, a3, ?_⟩
        rw [cnt_bot S _ _ (by omega), show f - (n + 1) + 1 = f - n by omega, a4, hsi, if_pos hS]
        omega
    · rw [if_neg hS]
      rw [hsi, if_neg hS] at hc
      obtain ⟨a1, a2, a3, a4⟩ := ih (Nat.le_of_succ_le hle) t (by omega)
      refine ⟨by omega, a2, a3, ?_⟩
      rw [cnt_bot S _ _ (by omega), show f - (n + 1) + 1 = f - n by omega, a4, hsi, if_neg hS]
      omega

theorem nth_spec {f p : Nat} (S : SubMask f p) (r : Fin p) :
    S.mask (nthTrueFin S r) = true ∧ boolPos S.mask (nthTrueFin S r) = r.val := by
  have hr : r.val < cnt S.mask (f - f) f := by
    rw [Nat.sub_self, ← boolCount_cnt, S.card_eq]; exact r.2
  obtain ⟨_, a2, a3, a4⟩ := aux_spec S.mask f le_rfl r.val hr
  have he : nthTrueFin S r = ⟨nthTrueAux S.mask f le_rfl r.val, a2⟩ := by
    unfold nthTrueFin; rw [dif_pos a2]
  rw [he, boolPos_cnt]
  rw [Nat.sub_self] at a4
  refine ⟨?_, a4⟩
  rw [← sB_fin S.mask]; exact a3

theorem pos_lt {f : Nat} (S : Fin f → Bool) (x y : Fin f) (hx : S x = true) (h : x < y) :
    boolPos S x < boolPos S y := by
  rw [boolPos_cnt, boolPos_cnt, cnt_split S 0 x.val y.val (Nat.zero_le _) h.le,
    cnt_bot S x.val y.val h, sB_fin, if_pos hx]
  omega

theorem pos_inj {f : Nat} (S : Fin f → Bool) (x y : Fin f) (hx : S x = true) (hy : S y = true)
    (h : boolPos S x = boolPos S y) : x = y := by
  rcases lt_trichotomy x y with hl | hl | hl
  · have := pos_lt S x y hx hl; omega
  · exact hl
  · have := pos_lt S y x hy hl; omega

theorem pos_lt_iff {f : Nat} (S : Fin f → Bool) (x y : Fin f) (hx : S x = true) (hy : S y = true) :
    x < y ↔ boolPos S x < boolPos S y := by
  constructor
  · exact pos_lt S x y hx
  · intro h
    rcases lt_trichotomy x y with hl | hl | hl
    · exact hl
    · subst hl; omega
    · have := pos_lt S y x hy hl; omega

theorem pos_lt_count {f : Nat} (S : Fin f → Bool) (x : Fin f) (hx : S x = true) :
    boolPos S x < boolCount S := by
  rw [boolPos_cnt, boolCount_cnt, cnt_split S 0 x.val f (Nat.zero_le _) x.2.le,
    cnt_bot S x.val f x.2, sB_fin, if_pos hx]
  omega

theorem nth_unique {f p : Nat} (S : SubMask f p) (r : Fin p) (x : Fin f) (hx : S.mask x = true)
    (hp : boolPos S.mask x = r.val) : nthTrueFin S r = x := by
  obtain ⟨h1, h2⟩ := nth_spec S r
  exact pos_inj S.mask _ _ h1 hx (by rw [h2, hp])

end OMA.S509755

namespace OMA.S509755

def maskRemove {f : Nat} (S : Fin f → Bool) (i : Fin f) : Fin f → Bool :=
  fun x => if x = i then false else S x

def multiDec {e : Nat} (α : Fin e → Nat) (j : Fin e) : Fin e → Nat :=
  fun x => if x = j then α x - 1 else α x

section
variable {f e : Nat}

theorem insert_self (S : Fin f → Bool) (i : Fin f) : maskInsert S i i = true := by
  unfold maskInsert; simp

theorem remove_self (S : Fin f → Bool) (i : Fin f) : maskRemove S i i = false := by
  unfold maskRemove; simp

theorem remove_ne (S : Fin f → Bool) (i x : Fin f) (h : x ≠ i) : maskRemove S i x = S x := by
  unfold maskRemove; rw [if_neg h]

theorem insert_remove (S : Fin f → Bool) (i : Fin f) (h : S i = true) :
    maskInsert (maskRemove S i) i = S := by
  funext x; unfold maskInsert maskRemove
  by_cases hx : x = i
  · subst hx; simp [h]
  · simp [hx]

theorem remove_insert (S : Fin f → Bool) (i : Fin f) (h : S i = false) :
    maskRemove (maskInsert S i) i = S := by
  funext x; unfold maskInsert maskRemove
  by_cases hx : x = i
  · subst hx; simp [h]
  · simp [hx]

theorem insert_remove_comm (S : Fin f → Bool) (i j : Fin f) (h : j ≠ i) :
    maskInsert (maskRemove S i) j = maskRemove (maskInsert S j) i := by
  funext x; unfold maskInsert maskRemove
  by_cases hx : x = i
  · subst hx; simp [Ne.symm h]
  · by_cases hj : x = j
    · subst hj; simp [hx]
    · simp [hx, hj]

theorem inc_self (α : Fin e → Nat) (j : Fin e) : multiInc α j j = α j + 1 := by
  unfold multiInc; simp

theorem inc_ne (α : Fin e → Nat) (j x : Fin e) (h : x ≠ j) : multiInc α j x = α x := by
  unfold multiInc; rw [if_neg h]

theorem dec_self (α : Fin e → Nat) (j : Fin e) : multiDec α j j = α j - 1 := by
  unfold multiDec; simp

theorem dec_ne (α : Fin e → Nat) (j x : Fin e) (h : x ≠ j) : multiDec α j x = α x := by
  unfold multiDec; rw [if_neg h]

theorem inc_dec (α : Fin e → Nat) (j : Fin e) (h : 1 ≤ α j) : multiInc (multiDec α j) j = α := by
  funext x; unfold multiInc multiDec
  by_cases hx : x = j
  · subst hx; simp; omega
  · simp [hx]

theorem dec_inc (α : Fin e → Nat) (j : Fin e) : multiDec (multiInc α j) j = α := by
  funext x; unfold multiInc multiDec
  by_cases hx : x = j
  · subst hx; simp
  · simp [hx]

theorem inc_dec_comm (α : Fin e → Nat) (t j : Fin e) (h : j ≠ t) :
    multiInc (multiDec α t) j = multiDec (multiInc α j) t := by
  funext x; unfold multiInc multiDec
  by_cases hx : x = t
  · subst hx; simp [Ne.symm h]
  · by_cases hj : x = j
    · subst hj; simp [hx]
    · simp [hx, hj]

theorem boolCount_remove (S : Fin f → Bool) (i : Fin f) (h : S i = true) :
    boolCount (maskRemove S i) + 1 = boolCount S := by
  have := boolCount_insert (maskRemove S i) i (remove_self S i)
  rw [insert_remove S i h] at this; omega

theorem boolPos_remove (S : Fin f → Bool) (i x : Fin f) (h : S i = true) :
    boolPos (maskRemove S i) x + (if i.val < x.val then 1 else 0) = boolPos S x := by
  have := boolPos_insert (maskRemove S i) i x (remove_self S i)
  rw [insert_remove S i h] at this; omega

theorem natSum_dec (α : Fin e → Nat) (j : Fin e) (h : 1 ≤ α j) :
    natSum (multiDec α j) + 1 = natSum α := by
  have := natSum_multiInc (multiDec α j) j
  rw [inc_dec α j h] at this; omega

end

def ext {R : CRing} {e f n : Nat} (v : ENBasis e f n → R.Carrier) (α : Fin e → Nat)
    (S : Fin f → Bool) : R.Carrier :=
  if h : natSum α = n - 1 ∧ boolCount S = e + n - 1 then v ⟨α, h.1, ⟨S, h.2⟩⟩ else 0

theorem ext_b {R : CRing} {e f n : Nat} (v : ENBasis e f n → R.Carrier) (b : ENBasis e f n) :
    ext v b.alpha b.rows.mask = v b := by
  unfold ext; rw [dif_pos ⟨b.alpha_sum, b.rows.card_eq⟩]

def DA {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier)
    (F : (Fin e → Nat) → (Fin f → Bool) → R.Carrier) (α : Fin e → Nat) (S : Fin f → Bool) :
    R.Carrier :=
  ∑ j, ∑ i, if S i = false then
    (-1 : R.Carrier) ^ (boolPos S i) * (A i j * F (multiInc α j) (maskInsert S i)) else 0

theorem enDiffSucc_DA {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (k : Nat)
    (v : ENMod R e f (k + 2)) (b : ENBasis e f (k + 1)) :
    enDiffSucc A k v b = DA A (ext (n := k + 2) v) b.alpha b.rows.mask := by
  rw [enDiffSucc_eq]; unfold DA
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  by_cases h : b.rows.mask i = false
  · rw [dif_pos h, if_pos h]; unfold ext
    split_ifs with hh
    · rfl
    · exact absurd ⟨(up b i j h).alpha_sum, (up b i j h).rows.card_eq⟩ hh
  · rw [dif_neg h, if_neg h]

theorem DA_off {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (k : Nat)
    (v : ENBasis e f (k + 2) → R.Carrier) (α : Fin e → Nat) (S : Fin f → Bool)
    (h : ¬ (natSum α = k + 1 - 1 ∧ boolCount S = e + (k + 1) - 1)) :
    DA A (ext v) α S = 0 := by
  unfold DA
  refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun i _ => ?_))
  split_ifs with hi
  · unfold ext
    rw [dif_neg]
    · simp
    · rintro ⟨h1, h2⟩
      rw [natSum_multiInc] at h1
      rw [boolCount_insert _ _ hi] at h2
      exact h ⟨by omega, by omega⟩
  · rfl

theorem ext_DA {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (k : Nat)
    (v : ENMod R e f (k + 2)) :
    ext (n := k + 1) (enDiffSucc A k v) = DA A (ext (n := k + 2) v) := by
  funext α S
  unfold ext
  split_ifs with h
  · exact enDiffSucc_DA A k v ⟨α, h.1, ⟨S, h.2⟩⟩
  · exact (DA_off A k v α S h).symm

/-- the Koszul-type differential for the canonical inclusion -/
def Di {R : CRing} {f e : Nat} (hef : e ≤ f) (F : (Fin e → Nat) → (Fin f → Bool) → R.Carrier)
    (α : Fin e → Nat) (S : Fin f → Bool) : R.Carrier :=
  ∑ j : Fin e, if S (Fin.castLE hef j) = false then
    (-1 : R.Carrier) ^ (boolPos S (Fin.castLE hef j)) *
      F (multiInc α j) (maskInsert S (Fin.castLE hef j)) else 0

theorem DA_iota {R : CRing} {f e : Nat} (hef : e ≤ f)
    (F : (Fin e → Nat) → (Fin f → Bool) → R.Carrier) (α : Fin e → Nat) (S : Fin f → Bool) :
    DA (canonInclMat R f e) F α S = Di hef F α S := by
  unfold DA Di
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single (Fin.castLE hef j)]
  · have hv : (Fin.castLE hef j).val = j.val := rfl
    by_cases hS : S (Fin.castLE hef j) = false <;> simp [canonInclMat, hS, hv]
  · intro i _ hi
    have hv : i.val ≠ j.val := fun h => hi (Fin.ext (by simpa using h))
    by_cases hS : S i = false <;> simp [canonInclMat, hS, hv]
  · simp

abbrev goodP {f e : Nat} (hef : e ≤ f) (α : Fin e → Nat) (S : Fin f → Bool) (j : Fin e) : Prop :=
  α j = 0 ∧ S (Fin.castLE hef j) = true

abbrev PP {f e : Nat} (hef : e ≤ f) (α : Fin e → Nat) (S : Fin f → Bool) (t : Fin e) : Prop :=
  (∀ j : Fin e, j < t → goodP hef α S j) ∧ S (Fin.castLE hef t) = true ∧ 1 ≤ α t

def Hs {R : CRing} {f e : Nat} (hef : e ≤ f) (F : (Fin e → Nat) → (Fin f → Bool) → R.Carrier)
    (α : Fin e → Nat) (S : Fin f → Bool) : R.Carrier :=
  ∑ t : Fin e, if PP hef α S t then
    (-1 : R.Carrier) ^ (boolPos S (Fin.castLE hef t)) *
      F (multiDec α t) (maskRemove S (Fin.castLE hef t)) else 0

theorem PP_congr {f e : Nat} (hef : e ≤ f) (α α' : Fin e → Nat) (S S' : Fin f → Bool) (t : Fin e)
    (h1 : ∀ j, j ≤ t → α' j = α j) (h2 : ∀ j, j ≤ t → S' (Fin.castLE hef j) = S (Fin.castLE hef j)) :
    PP hef α' S' t ↔ PP hef α S t := by
  unfold PP goodP
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨fun j hj => ?_, by rw [← h2 t le_rfl]; exact b, by rw [← h1 t le_rfl]; exact c⟩
    obtain ⟨x, y⟩ := a j hj
    exact ⟨by rw [← h1 j hj.le]; exact x, by rw [← h2 j hj.le]; exact y⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun j hj => ?_, by rw [h2 t le_rfl]; exact b, by rw [h1 t le_rfl]; exact c⟩
    obtain ⟨x, y⟩ := a j hj
    exact ⟨by rw [h1 j hj.le]; exact x, by rw [h2 j hj.le]; exact y⟩

theorem cl_ne {f e : Nat} (hef : e ≤ f) (j t : Fin e) (h : j ≠ t) :
    Fin.castLE hef j ≠ Fin.castLE hef t := fun hh => h (Fin.castLE_inj.1 hh)

theorem key {R : CRing} {f e : Nat} (hef : e ≤ f)
    (F : (Fin e → Nat) → (Fin f → Bool) → R.Carrier) (α : Fin e → Nat) (S : Fin f → Bool)
    (j t : Fin e) :
    (if S (Fin.castLE hef j) = false then
      (-1 : R.Carrier) ^ (boolPos S (Fin.castLE hef j)) *
      (if PP hef (multiInc α j) (maskInsert S (Fin.castLE hef j)) t then
        (-1 : R.Carrier) ^ (boolPos (maskInsert S (Fin.castLE hef j)) (Fin.castLE hef t)) *
          F (multiDec (multiInc α j) t) (maskRemove (maskInsert S (Fin.castLE hef j)) (Fin.castLE hef t))
       else 0) else 0) +
    (if PP hef α S t then
      (-1 : R.Carrier) ^ (boolPos S (Fin.castLE hef t)) *
      (if maskRemove S (Fin.castLE hef t) (Fin.castLE hef j) = false then
        (-1 : R.Carrier) ^ (boolPos (maskRemove S (Fin.castLE hef t)) (Fin.castLE hef j)) *
          F (multiInc (multiDec α t) j) (maskInsert (maskRemove S (Fin.castLE hef t)) (Fin.castLE hef j))
       else 0) else 0)
    = if j = t ∧ (∀ j' : Fin e, j' < t → goodP hef α S j') ∧ ¬ goodP hef α S t then F α S else 0 := by
  by_cases hjt : j = t
  · subst hjt
    have hcg : PP hef (multiInc α j) (maskInsert S (Fin.castLE hef j)) j ↔
        ((∀ j' : Fin e, j' < j → goodP hef α S j')) := by
      unfold PP
      constructor
      · rintro ⟨a, _, _⟩ j' hj'
        obtain ⟨x, y⟩ := a j' hj'
        have hne : j' ≠ j := ne_of_lt hj'
        rw [inc_ne _ _ _ hne] at x
        rw [insert_ne _ _ _ (cl_ne hef _ _ hne)] at y
        exact ⟨x, y⟩
      · intro a
        refine ⟨fun j' hj' => ?_, insert_self _ _, by rw [inc_self]; omega⟩
        have hne : j' ≠ j := ne_of_lt hj'
        obtain ⟨x, y⟩ := a j' hj'
        exact ⟨by rw [inc_ne _ _ _ hne]; exact x, by rw [insert_ne _ _ _ (cl_ne hef _ _ hne)]; exact y⟩
    by_cases hS : S (Fin.castLE hef j) = false
    · rw [if_pos hS]
      have hY : ¬ PP hef α S j := fun h => by rw [h.2.1] at hS; exact Bool.noConfusion hS
      rw [if_neg hY, add_zero]
      by_cases hpre : ∀ j' : Fin e, j' < j → goodP hef α S j'
      · rw [if_pos (hcg.2 hpre), if_pos ⟨rfl, hpre, fun h => by rw [h.2] at hS; exact Bool.noConfusion hS⟩]
        rw [boolPos_insert _ _ _ hS, dec_inc, remove_insert _ _ hS]
        simp only [lt_self_iff_false, if_false, add_zero]
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
      · rw [if_neg (fun h => hpre (hcg.1 h)), if_neg (fun h => hpre h.2.1)]
        simp
    · have hS' : S (Fin.castLE hef j) = true := by simpa using hS
      rw [if_neg hS, zero_add]
      by_cases hP : PP hef α S j
      · rw [if_pos hP, if_pos (remove_self _ _), if_pos ⟨rfl, hP.1, fun h => by have := hP.2.2; omega⟩]
        have hp := boolPos_remove S (Fin.castLE hef j) (Fin.castLE hef j) hS'
        simp only [lt_self_iff_false, if_false, add_zero] at hp
        rw [hp, inc_dec _ _ hP.2.2, insert_remove _ _ hS']
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
      · rw [if_neg hP, if_neg]
        rintro ⟨_, a, b⟩
        apply hP
        refine ⟨a, hS', ?_⟩
        by_contra hc
        exact b ⟨by omega, hS'⟩
  · rw [if_neg (show ¬ (j = t ∧ (∀ j' : Fin e, j' < t → goodP hef α S j') ∧ ¬ goodP hef α S t) from
      fun h => hjt h.1)]
    rcases lt_or_gt_of_ne hjt with hl | hl
    · have hX : ¬ PP hef (multiInc α j) (maskInsert S (Fin.castLE hef j)) t := by
        rintro ⟨a, _, _⟩
        have := (a j hl).1
        rw [inc_self] at this; omega
      rw [if_neg hX]
      have hY : (if PP hef α S t then
          (-1 : R.Carrier) ^ (boolPos S (Fin.castLE hef t)) *
          (if maskRemove S (Fin.castLE hef t) (Fin.castLE hef j) = false then
            (-1 : R.Carrier) ^ (boolPos (maskRemove S (Fin.castLE hef t)) (Fin.castLE hef j)) *
              F (multiInc (multiDec α t) j) (maskInsert (maskRemove S (Fin.castLE hef t)) (Fin.castLE hef j))
           else 0) else 0) = 0 := by
        split_ifs with h1 h2
        · rw [remove_ne _ _ _ (cl_ne hef _ _ hjt), (h1.1 j hl).2] at h2
          exact absurd h2 (by decide)
        · simp
        · rfl
      rw [hY]; simp
    · have hcg : PP hef (multiInc α j) (maskInsert S (Fin.castLE hef j)) t ↔ PP hef α S t := by
        apply PP_congr
        · intro x hx; exact inc_ne _ _ _ (ne_of_lt (lt_of_le_of_lt hx hl))
        · intro x hx; exact insert_ne _ _ _ (cl_ne hef _ _ (ne_of_lt (lt_of_le_of_lt hx hl)))
      rw [remove_ne _ _ _ (cl_ne hef _ _ hjt)]
      by_cases hS : S (Fin.castLE hef j) = false
      · rw [if_pos hS, if_pos hS]
        by_cases hP : PP hef α S t
        · rw [if_pos (hcg.2 hP), if_pos hP]
          have hp1 := boolPos_insert S (Fin.castLE hef j) (Fin.castLE hef t) hS
          rw [if_neg (by simp; omega), add_zero] at hp1
          have hp2 := boolPos_remove S (Fin.castLE hef t) (Fin.castLE hef j) hP.2.1
          rw [if_pos (by simp; omega)] at hp2
          rw [hp1, ← hp2, inc_dec_comm _ _ _ hjt, insert_remove_comm _ _ _ (cl_ne hef _ _ hjt)]
          rw [pow_succ]; ring
        · rw [if_neg (fun h => hP (hcg.1 h)), if_neg hP]; simp
      · rw [if_neg hS, if_neg hS]; simp

end OMA.S509755

namespace OMA.S509755

theorem sum_Q {M : Type} [AddCommMonoid M] {f e : Nat} (hef : e ≤ f) (α : Fin e → Nat)
    (S : Fin f → Bool) (c : M) :
    ∑ t : Fin e, (if (∀ j' : Fin e, j' < t → goodP hef α S j') ∧ ¬ goodP hef α S t then c else 0)
      = if ∃ j, ¬ goodP hef α S j then c else 0 := by
  by_cases hex : ∃ j, ¬ goodP hef α S j
  · rw [if_pos hex]
    let s := Finset.univ.filter (fun j => ¬ goodP hef α S j)
    have hne : s.Nonempty := by obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    have ht0 : ¬ goodP hef α S (s.min' hne) := by
      have := s.min'_mem hne; simpa [s] using this
    have hpre : ∀ j' : Fin e, j' < s.min' hne → goodP hef α S j' := by
      intro j' hj'; by_contra hc
      have : s.min' hne ≤ j' := s.min'_le j' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      exact absurd hj' (not_lt.2 this)
    rw [Finset.sum_eq_single (s.min' hne)]
    · rw [if_pos ⟨hpre, ht0⟩]
    · intro t _ ht
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_trichotomy t (s.min' hne) with hl | hl | hl
      · exact h2 (hpre t hl)
      · exact ht hl
      · exact ht0 (h1 _ hl)
    · simp
  · rw [if_neg hex]
    refine Finset.sum_eq_zero (fun t _ => ?_)
    rw [if_neg]; rintro ⟨_, h2⟩; exact hex ⟨t, h2⟩

theorem ite_sum {R : CRing} {e : Nat} (c : Prop) [Decidable c] (a : R.Carrier) (g : Fin e → R.Carrier) :
    (if c then a * ∑ t, g t else 0) = ∑ t, (if c then a * g t else 0) := by
  split_ifs <;> simp [Finset.mul_sum]

theorem DH_HD {R : CRing} {f e : Nat} (hef : e ≤ f)
    (F : (Fin e → Nat) → (Fin f → Bool) → R.Carrier) (α : Fin e → Nat) (S : Fin f → Bool) :
    Di hef (Hs hef F) α S + Hs hef (Di hef F) α S =
      if ∃ j, ¬ goodP hef α S j then F α S else 0 := by
  simp only [Di, Hs, ite_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← sum_Q hef α S (F α S)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun j _ => key hef F α S j t)]
  rw [Finset.sum_eq_single t]
  · simp
  · intro j _ hj; rw [if_neg (fun h => hj h.1)]
  · simp

theorem Hs_zero {R : CRing} {f e : Nat} (hef : e ≤ f)
    (F : (Fin e → Nat) → (Fin f → Bool) → R.Carrier) (α : Fin e → Nat) (S : Fin f → Bool)
    (h : ∀ t, α t = 0) : Hs hef F α S = 0 := by
  unfold Hs
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rw [if_neg]; rintro ⟨_, _, h3⟩; rw [h t] at h3; omega

def E0 (e f : Nat) : Fin f → Bool := fun x => decide (x.val < e)

theorem sB_E0 {e f : Nat} (hef : e ≤ f) (y : Nat) : sB (E0 e f) y = decide (y < e) := by
  unfold sB E0
  split_ifs with h
  · rfl
  · simp; omega

theorem cnt_true {f : Nat} (S : Fin f → Bool) (a b : Nat) (h : ∀ y, a ≤ y → y < b → sB S y = true) :
    cnt S a b = b - a := by
  unfold cnt
  have : ∀ y ∈ Finset.Ico a b, (if sB S y = true then 1 else 0) = 1 := fun y hy => by
    rw [Finset.mem_Ico] at hy; rw [if_pos (h y hy.1 hy.2)]
  rw [Finset.sum_congr rfl this]; simp

theorem cnt_false {f : Nat} (S : Fin f → Bool) (a b : Nat) (h : ∀ y, a ≤ y → y < b → sB S y = false) :
    cnt S a b = 0 := by
  unfold cnt
  refine Finset.sum_eq_zero (fun y hy => ?_)
  rw [Finset.mem_Ico] at hy; rw [h y hy.1 hy.2]; rfl

theorem count_E0 {e f : Nat} (hef : e ≤ f) : boolCount (E0 e f) = e := by
  rw [boolCount_cnt, cnt_split _ 0 e f (Nat.zero_le _) hef,
    cnt_true _ 0 e (fun y _ hy => by rw [sB_E0 hef]; simpa using hy),
    cnt_false _ e f (fun y hy _ => by rw [sB_E0 hef]; simpa using hy)]
  omega

theorem pos_E0 {e f : Nat} (hef : e ≤ f) (j : Fin e) : boolPos (E0 e f) (Fin.castLE hef j) = j.val := by
  rw [boolPos_cnt, cnt_true _ 0 _ (fun y _ hy => by rw [sB_E0 hef]; simp at hy ⊢; omega)]
  simp

theorem nth_E0 {e f : Nat} (hef : e ≤ f) (h : boolCount (E0 e f) = e) (r : Fin e) :
    nthTrueFin (⟨E0 e f, h⟩ : SubMask f e) r = Fin.castLE hef r :=
  nth_unique _ r _ (by unfold E0; simp) (pos_E0 hef r)

theorem mask_le_eq {f : Nat} (m m' : Fin f → Bool) (hle : ∀ x, m x = true → m' x = true)
    (hc : boolCount m = boolCount m') : m = m' := by
  have hsub : Finset.univ.filter (fun i => m i = true) ⊆ Finset.univ.filter (fun i => m' i = true) := by
    intro x hx; simp at hx ⊢; exact hle x hx
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [← boolCount_card, ← boolCount_card, hc])
  funext x
  have hx : x ∈ Finset.univ.filter (fun i => m i = true) ↔ x ∈ Finset.univ.filter (fun i => m' i = true) := by
    rw [heq]
  simp at hx
  cases h1 : m x <;> cases h2 : m' x <;> simp_all

theorem minor_E0 {R : CRing} {e f : Nat} (hef : e ≤ f) (h : boolCount (E0 e f) = e) :
    minorDet (canonInclMat R f e) (⟨E0 e f, h⟩ : SubMask f e) = 1 := by
  unfold minorDet
  rw [matDet_eq]
  have : Matrix.of (subMat (canonInclMat R f e) (⟨E0 e f, h⟩ : SubMask f e)) = 1 := by
    ext i j
    simp only [Matrix.of_apply, subMat, nth_E0 hef, canonInclMat, Matrix.one_apply, Fin.val_castLE]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun hh => hij (Fin.ext hh)), if_neg hij]; rfl
  rw [this, Matrix.det_one]

theorem minor_ne {R : CRing} {e f : Nat} (hef : e ≤ f) (m : Fin f → Bool) (h : boolCount m = e)
    (hm : m ≠ E0 e f) : minorDet (canonInclMat R f e) (⟨m, h⟩ : SubMask f e) = 0 := by
  obtain ⟨x, hx, hxe⟩ : ∃ x, m x = true ∧ e ≤ x.val := by
    by_contra hc
    push Not at hc
    apply hm
    apply mask_le_eq
    · intro x hx; unfold E0; simpa using hc x hx
    · rw [h, count_E0 hef]
  have hr : boolPos m x < e := by have := pos_lt_count m x hx; omega
  have hn : nthTrueFin (⟨m, h⟩ : SubMask f e) ⟨boolPos m x, hr⟩ = x := nth_unique _ _ x hx rfl
  unfold minorDet
  rw [matDet_eq]
  apply Matrix.det_eq_zero_of_row_eq_zero ⟨boolPos m x, hr⟩
  intro j
  simp only [Matrix.of_apply, subMat, hn, canonInclMat]
  rw [if_neg (by omega)]; rfl

theorem d1_iota {R : CRing} {e f : Nat} (hef : e ≤ f) (v : ENMod R e f 1) (u : PUnit) :
    enDiff1 (canonInclMat R f e) v u =
      v (⟨fun _ => 0, natSum_zero e, ⟨E0 e f, count_E0 hef⟩⟩ : ENBasis e f 1) := by
  unfold enDiff1
  rw [enum_sum, Finset.sum_eq_single (E0 e f)]
  · rw [if_pos (count_E0 hef), dif_pos (count_E0 hef)]
    simp only [mul_eq]
    rw [minor_E0 hef, mul_one]
  · intro m _ hm
    split_ifs with h1
    · simp only [mul_eq, minor_ne hef m h1 hm, mul_zero]
    · rfl
  · simp

end OMA.S509755

namespace OMA.S509755

def hI {R : CRing} {e f : Nat} (hef : e ≤ f) : ∀ k : Nat, ENMod R e f k → ENMod R e f (k + 1)
  | 0, x => fun b => if (b : ENBasis e f 1).rows.mask = E0 e f then x PUnit.unit else 0
  | k + 1, v => fun b => Hs hef (ext (n := k + 1) v) (b : ENBasis e f (k + 2)).alpha b.rows.mask

theorem Hs_off {R : CRing} {f e : Nat} (hef : e ≤ f) (k : Nat)
    (v : ENBasis e f (k + 1) → R.Carrier) (α : Fin e → Nat) (S : Fin f → Bool)
    (h : ¬ (natSum α = k + 2 - 1 ∧ boolCount S = e + (k + 2) - 1)) :
    Hs hef (ext v) α S = 0 := by
  unfold Hs
  refine Finset.sum_eq_zero (fun t _ => ?_)
  split_ifs with hP
  · unfold ext
    rw [dif_neg]
    · simp
    · rintro ⟨h1, h2⟩
      have a1 := natSum_dec α t hP.2.2
      have a2 := boolCount_remove S _ hP.2.1
      exact h ⟨by omega, by omega⟩
  · rfl

theorem ext_Hs {R : CRing} {f e : Nat} (hef : e ≤ f) (k : Nat) (v : ENMod R e f (k + 1)) :
    ext (n := k + 2) (hI hef (k + 1) v) = Hs hef (ext (n := k + 1) v) := by
  funext α S
  by_cases h : natSum α = k + 2 - 1 ∧ boolCount S = e + (k + 2) - 1
  · conv_lhs => unfold ext
    rw [dif_pos h]; rfl
  · conv_lhs => unfold ext
    rw [dif_neg h]; exact (Hs_off hef k v α S h).symm

theorem DA_iota' {R : CRing} {f e : Nat} (hef : e ≤ f)
    (F : (Fin e → Nat) → (Fin f → Bool) → R.Carrier) :
    DA (canonInclMat R f e) F = Di hef F := by
  funext α S; exact DA_iota hef F α S

theorem alpha_zero {e : Nat} (α : Fin e → Nat) (h : natSum α = 0) : ∀ t, α t = 0 := by
  rw [natSum_eq] at h
  intro t
  exact (Finset.sum_eq_zero_iff.1 h) t (Finset.mem_univ t)

theorem alpha_ne {e : Nat} (α : Fin e → Nat) (k : Nat) (h : natSum α = k + 1) : ∃ t, α t ≠ 0 := by
  rw [natSum_eq] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := α) (by omega)
  exact ⟨t, ht⟩

theorem homotopy0 {R : CRing} {e f : Nat} (hef : e ≤ f) (v : ENMod R e f 1) :
    enAdd (enDiff (canonInclMat R f e) 1 (hI hef 1 v)) (hI hef 0 (enDiff (canonInclMat R f e) 0 v)) = v := by
  funext b
  change ENBasis e f 1 at b
  show enDiffSucc (canonInclMat R f e) 0 (hI hef 1 v) b +
    (if b.rows.mask = E0 e f then enDiff1 (canonInclMat R f e) v PUnit.unit else 0) = v b
  rw [enDiffSucc_DA]
  erw [ext_Hs hef 0 v]
  rw [DA_iota' hef]
  have hz := alpha_zero b.alpha b.alpha_sum
  have hH : Hs hef (Di hef (ext (n := 1) v)) b.alpha b.rows.mask = 0 := Hs_zero hef _ _ _ hz
  have hD := DH_HD hef (ext (n := 1) v) b.alpha b.rows.mask
  rw [hH, add_zero] at hD
  rw [hD]
  by_cases hex : ∃ j, ¬ goodP hef b.alpha b.rows.mask j
  · rw [if_pos hex, ext_b (n := 1) v b]
    obtain ⟨j, hj⟩ := hex
    have hS : b.rows.mask (Fin.castLE hef j) ≠ true := fun hh => hj ⟨hz j, hh⟩
    rw [if_neg (fun hh => hS (by rw [hh]; unfold E0; simp))]
    simp
  · rw [if_neg hex, zero_add]
    push Not at hex
    have hm : b.rows.mask = E0 e f := by
      symm
      apply mask_le_eq
      · intro x hx
        unfold E0 at hx
        have hxe : x.val < e := by simpa using hx
        have := (hex ⟨x.val, hxe⟩).2
        exact this
      · rw [count_E0 hef, b.rows.card_eq]; omega
    rw [if_pos hm, d1_iota hef]
    congr 1
    exact basis_ext _ _ (funext fun t => (hz t).symm) hm.symm

theorem homotopyS {R : CRing} {e f : Nat} (hef : e ≤ f) (k : Nat) (v : ENMod R e f (k + 2)) :
    enAdd (enDiff (canonInclMat R f e) (k + 2) (hI hef (k + 2) v))
      (hI hef (k + 1) (enDiff (canonInclMat R f e) (k + 1) v)) = v := by
  funext b
  change ENBasis e f (k + 2) at b
  show enDiffSucc (canonInclMat R f e) (k + 1) (hI hef (k + 2) v) b +
    Hs hef (ext (n := k + 1) (enDiffSucc (canonInclMat R f e) k v)) b.alpha b.rows.mask = v b
  rw [enDiffSucc_DA]
  erw [ext_Hs hef (k + 1) v]
  rw [ext_DA, DA_iota' hef, DA_iota' hef, DH_HD]
  obtain ⟨t, ht⟩ := alpha_ne b.alpha k b.alpha_sum
  rw [if_pos ⟨t, fun hh => ht hh.1⟩]
  exact ext_b (n := k + 2) v b

theorem part3 (R : CRing) (e f : Nat) (hef : e ≤ f) :
    (∃ h : ∀ k : Nat, ENMod R e f k → ENMod R e f (k + 1),
        (∀ v : ENMod R e f 0, enDiff (canonInclMat R f e) 0 (h 0 v) = v) ∧
        (∀ (k : Nat) (v : ENMod R e f (k + 1)),
          enAdd (enDiff (canonInclMat R f e) (k + 1) (h (k + 1) v))
                (h k (enDiff (canonInclMat R f e) k v)) = v)) ∧
      InMinorIdeal (canonInclMat R f e) R.one := by
  have h0 : ∀ v : ENMod R e f 0, enDiff (canonInclMat R f e) 0 (hI hef 0 v) = v := by
    intro v
    funext u
    change PUnit at u
    cases u
    refine (d1_iota hef (hI hef 0 v) PUnit.unit).trans ?_
    show (if E0 e f = E0 e f then v PUnit.unit else 0) = v PUnit.unit
    rw [if_pos rfl]
  refine ⟨⟨hI hef, h0, ?_⟩, ?_⟩
  · intro k v
    cases k with
    | zero => exact homotopy0 hef v
    | succ k => exact homotopyS hef k v
  · exact (p1c (canonInclMat R f e) R.one).1 ⟨hI hef 0 (fun _ => R.one), congrFun (h0 (fun _ => R.one)) PUnit.unit⟩

end OMA.S509755

namespace OMA.S509755

def single {f : Nat} (i : Fin f) : Fin f → Bool := fun x => decide (x = i)

theorem count_single {f : Nat} (i : Fin f) : boolCount (single i) = 1 := by
  rw [boolCount_card]
  have : Finset.univ.filter (fun x => single i x = true) = {i} := by
    ext x; simp [single]
  rw [this, Finset.card_singleton]

theorem count_one {f : Nat} (m : Fin f → Bool) (h : boolCount m = 1) : ∃ i, m = single i := by
  rw [boolCount_card, Finset.card_eq_one] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, funext fun x => ?_⟩
  have hx : x ∈ Finset.univ.filter (fun x => m x = true) ↔ x ∈ ({i} : Finset (Fin f)) := by rw [hi]
  simp at hx
  unfold single
  cases hm : m x <;> simp_all

theorem single_inj {f : Nat} (i j : Fin f) (h : single i = single j) : i = j := by
  have := congrFun h i
  unfold single at this; simpa using this

theorem minor_single {R : CRing} {f : Nat} (A : Fin f → Fin 1 → R.Carrier) (i : Fin f)
    (h : boolCount (single i) = 1) :
    minorDet A (⟨single i, h⟩ : SubMask f 1) = A i ⟨0, Nat.zero_lt_one⟩ := by
  have hn : nthTrueFin (⟨single i, h⟩ : SubMask f 1) ⟨0, Nat.zero_lt_one⟩ = i := by
    apply nth_unique
    · unfold single; simp
    · unfold boolPos; rw [natSum_eq]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg]
      rintro ⟨h1, h2⟩
      unfold single at h2
      have : j = i := by simpa using h2
      subst this; omega
  unfold minorDet
  rw [matDet_eq, Matrix.det_unique]
  simp only [Matrix.of_apply, subMat]
  have hd : (default : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
  rw [hd, hn]

theorem sum_count_one {M : Type} [AddCommMonoid M] {f : Nat} (g : (Fin f → Bool) → M) :
    ∑ m, (if boolCount m = 1 then g m else 0) = ∑ i, g (single i) := by
  have : ∀ i, g (single i) = ∑ m, (if m = single i then g m else 0) := by
    intro i; rw [Finset.sum_ite_eq']; simp
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  by_cases hm : boolCount m = 1
  · rw [if_pos hm]
    obtain ⟨i0, rfl⟩ := count_one m hm
    rw [Finset.sum_eq_single i0]
    · rw [if_pos rfl]
    · intro i _ hi; rw [if_neg (fun hh => hi (single_inj _ _ hh).symm)]
    · simp
  · rw [if_neg hm]
    refine (Finset.sum_eq_zero (fun i _ => ?_)).symm
    rw [if_neg]; rintro rfl; exact hm (count_single i)

theorem ideal_one {R : CRing} {f : Nat} (A : Fin f → Fin 1 → R.Carrier) (coeff : (Fin f → Bool) → R.Carrier) :
    listSum (enumMasks f 1) (fun m => R.mul (coeff m) (maskMinorOrZero A m)) =
      ∑ i, coeff (single i) * A i ⟨0, Nat.zero_lt_one⟩ := by
  rw [enum_sum, sum_count_one]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold maskMinorOrZero
  rw [dif_pos (count_single i), minor_single]; rfl

theorem part4a (R : CRing) (f : Nat) (A : Fin f → Fin 1 → R.Carrier) :
    (∀ k : Nat, 1 ≤ k → k ≤ f → Nonempty (FinCard (ENBasis 1 f k) (natChoose f k))) ∧
      (∀ x : R.Carrier, InMinorIdeal A x ↔
        ∃ c : Fin f → R.Carrier,
          x = finSum (fun i : Fin f => R.mul (c i) (A i ⟨0, Nat.zero_lt_one⟩))) := by
  constructor
  · intro k hk _
    have e1 : natChoose (1 + k - 2) (k - 1) * natChoose f (1 + k - 1) = natChoose f k := by
      rw [natChoose_eq, natChoose_eq, natChoose_eq, show 1 + k - 2 = k - 1 by omega,
        show 1 + k - 1 = k by omega, Nat.choose_self, one_mul]
    exact e1 ▸ card_basis 1 f k hk
  · intro x
    constructor
    · rintro ⟨coeff, rfl⟩
      refine ⟨fun i => coeff (single i), ?_⟩
      rw [ideal_one, finSum_eq]; rfl
    · rintro ⟨c, rfl⟩
      refine ⟨fun m => ∑ i, if m = single i then c i else 0, ?_⟩
      rw [ideal_one, finSum_eq]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]; rfl
      · intro j _ hj; rw [if_neg (fun hh => hj (single_inj _ _ hh).symm)]
      · simp

theorem part4b (R : CRing) (e : Nat) (A : Fin e → Fin e → R.Carrier) :
    Nonempty (FinCard (ENBasis e e 1) 1) ∧
      (∀ k : Nat, 2 ≤ k → ENBasis e e k → False) ∧
      enDiff A 0 (fun _ => R.one) PUnit.unit = matDet A := by
  refine ⟨?_, fun k hk b => basis_empty e e k le_rfl (by omega) b, ?_⟩
  · have e1 : natChoose (e + 1 - 2) (1 - 1) * natChoose e (e + 1 - 1) = 1 := by
      rw [natChoose_eq, natChoose_eq, show e + 1 - 1 = e by omega, Nat.choose_self]; simp
    have := card_basis e e 1 le_rfl
    rw [e1] at this; exact this
  · show enDiff1 A (fun _ => R.one) PUnit.unit = matDet A
    unfold enDiff1
    rw [enum_sum, Finset.sum_eq_single (E0 e e)]
    · rw [if_pos (count_E0 le_rfl), dif_pos (count_E0 le_rfl)]
      simp only [mul_eq, one_eq, one_mul]
      unfold minorDet
      congr 1
      funext i j
      unfold subMat
      rw [nth_E0 le_rfl]
      rfl
    · intro m _ hm
      rw [if_neg]
      intro hc
      apply hm
      apply mask_le_eq
      · intro x _; unfold E0; simp
      · rw [hc, count_E0 le_rfl]
    · simp

end OMA.S509755

namespace OMA.S509755

theorem sum_true {M : Type} [AddCommMonoid M] {f p : Nat} (S : SubMask f p) (Φ : Fin f → M) :
    ∑ i, (if S.mask i = true then Φ i else 0) = ∑ r : Fin p, Φ (nthTrueFin S r) := by
  have : ∀ r : Fin p, Φ (nthTrueFin S r) = ∑ i, (if nthTrueFin S r = i then Φ i else 0) := by
    intro r; rw [Finset.sum_ite_eq]; simp
  rw [Finset.sum_congr rfl (fun r _ => this r), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : S.mask i = true
  · rw [if_pos hi]
    have hlt : boolPos S.mask i < p := by have := pos_lt_count S.mask i hi; rw [S.card_eq] at this; exact this
    rw [Finset.sum_eq_single ⟨boolPos S.mask i, hlt⟩]
    · rw [if_pos (nth_unique S _ i hi rfl)]
    · intro r _ hr
      rw [if_neg]
      intro hh
      apply hr
      apply Fin.ext
      have := (nth_spec S r).2
      rw [hh] at this
      simp [this]
    · simp
  · rw [if_neg hi]
    refine (Finset.sum_eq_zero (fun r _ => ?_)).symm
    rw [if_neg]
    intro hh
    have := (nth_spec S r).1
    rw [hh] at this
    exact hi this

theorem nth_remove {f p : Nat} (T : SubMask f (p + 1)) (r : Fin (p + 1))
    (h : boolCount (maskRemove T.mask (nthTrueFin T r)) = p) (a : Fin p) :
    nthTrueFin (⟨maskRemove T.mask (nthTrueFin T r), h⟩ : SubMask f p) a = nthTrueFin T (r.succAbove a) := by
  have hx := nth_spec T r
  have hy := nth_spec T (r.succAbove a)
  have hne : nthTrueFin T (r.succAbove a) ≠ nthTrueFin T r := by
    intro hh
    apply Fin.succAbove_ne r a
    apply Fin.ext
    rw [← hy.2, ← hx.2, hh]
  apply nth_unique
  · show maskRemove T.mask (nthTrueFin T r) (nthTrueFin T (r.succAbove a)) = true
    rw [remove_ne _ _ _ hne]; exact hy.1
  · have h1 := boolPos_remove T.mask (nthTrueFin T r) (nthTrueFin T (r.succAbove a)) hx.1
    rw [hy.2] at h1
    have h2 : (nthTrueFin T r).val < (nthTrueFin T (r.succAbove a)).val ↔ r.val < (r.succAbove a).val := by
      rw [← Fin.lt_def, pos_lt_iff T.mask _ _ hx.1 hy.1, hx.2, hy.2]
    have hs : (r.succAbove a).val = if a.val < r.val then a.val else a.val + 1 := by
      by_cases hc : a.val < r.val
      · rw [if_pos hc, Fin.succAbove_of_castSucc_lt r a (Fin.lt_def.2 (by simpa using hc))]; simp
      · rw [if_neg hc, Fin.succAbove_of_le_castSucc r a (Fin.le_def.2 (by simp; omega))]; simp
    show boolPos (maskRemove T.mask (nthTrueFin T r)) (nthTrueFin T (r.succAbove a)) = a.val
    by_cases h3 : (nthTrueFin T r).val < (nthTrueFin T (r.succAbove a)).val
    · rw [if_pos h3] at h1
      have h4 := h2.1 h3
      split_ifs at hs <;> omega
    · rw [if_neg h3] at h1
      have h4 : ¬ r.val < (r.succAbove a).val := fun hh => h3 (h2.2 hh)
      split_ifs at hs <;> omega

theorem inner_zero {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (T : Fin f → Bool)
    (hT : boolCount T = e + 1) (j : Fin e) :
    ∑ i, (if T i = true then
      (-1 : R.Carrier) ^ (boolPos T i) * A i j * maskMinorOrZero A (maskRemove T i) else 0) = 0 := by
  let ST : SubMask f (e + 1) := ⟨T, hT⟩
  rw [sum_true ST]
  have hc : ∀ r, boolCount (maskRemove T (nthTrueFin ST r)) = e := by
    intro r; have := boolCount_remove T _ (nth_spec ST r).1; omega
  let M : Matrix (Fin (e + 1)) (Fin (e + 1)) R.Carrier :=
    Matrix.of (fun r c => A (nthTrueFin ST r) (Fin.cases j (fun c' => c') c))
  have hM : M.det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := 0) (j := Fin.succ j) (Fin.succ_ne_zero j).symm
    intro r; rfl
  rw [← hM, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  unfold maskMinorOrZero
  rw [dif_pos (hc r), (nth_spec ST r).2]
  unfold minorDet
  rw [matDet_eq]
  congr 2
  ext a b
  simp only [Matrix.of_apply, Matrix.submatrix_apply, subMat, M]
  rw [nth_remove ST r (hc r) a]
  rfl

def flipAt {f : Nat} (i : Fin f) (m : Fin f → Bool) : Fin f → Bool :=
  fun x => if x = i then !m x else m x

theorem flipAt_inv {f : Nat} (i : Fin f) : Function.Involutive (flipAt i) := by
  intro m; funext x; unfold flipAt
  by_cases hx : x = i <;> simp [hx]

theorem flip_sum {M : Type} [AddCommMonoid M] {f : Nat} (i : Fin f)
    (G : (Fin f → Bool) → (Fin f → Bool) → M) :
    ∑ m, (if m i = false then G m (maskInsert m i) else 0) =
      ∑ T, (if T i = true then G (maskRemove T i) T else 0) := by
  conv_rhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (flipAt_inv i))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  show _ = (if flipAt i m i = true then G (maskRemove (flipAt i m) i) (flipAt i m) else 0)
  have hfi : flipAt i m i = !m i := by unfold flipAt; simp
  by_cases hm : m i = false
  · have h1 : flipAt i m = maskInsert m i := by
      funext x; unfold flipAt maskInsert
      by_cases hx : x = i
      · subst hx; simp [hm]
      · simp [hx]
    rw [if_pos hm, if_pos (by rw [hfi, hm]; rfl), h1, remove_insert _ _ hm]
  · have hm' : m i = true := by simpa using hm
    rw [if_neg hm, if_neg (by rw [hfi, hm']; decide)]

theorem dd_zero {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (v : ENMod R e f 2) :
    enDiff A 0 (enDiff A 1 v) = enZero R e f 0 := by
  funext u
  show enDiff1 A (enDiffSucc A 0 v) u = 0
  have step1 : enDiff1 A (enDiffSucc A 0 v) u =
      ∑ m, DA A (ext (n := 0 + 2) v) (fun _ => 0) m * maskMinorOrZero A m := by
    unfold enDiff1
    rw [enum_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold maskMinorOrZero
    by_cases h : boolCount m = e
    · rw [if_pos h, dif_pos h, dif_pos h]
      simp only [mul_eq]
      rw [enDiffSucc_DA]
    · rw [if_neg h, dif_neg h]; simp
  rw [step1]
  unfold DA
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [Finset.sum_comm]
  have hflip : ∀ i : Fin f, ∑ m : Fin f → Bool, (if m i = false then
      (-1 : R.Carrier) ^ (boolPos m i) * (A i j * ext (n := 0 + 2) v (multiInc (fun _ => 0) j) (maskInsert m i))
      else 0) * maskMinorOrZero A m =
      ∑ T : Fin f → Bool, (if T i = true then
        ext (n := 0 + 2) v (multiInc (fun _ => 0) j) T *
          ((-1 : R.Carrier) ^ (boolPos T i) * A i j * maskMinorOrZero A (maskRemove T i)) else 0) := by
    intro i
    have := flip_sum i (fun m T => (-1 : R.Carrier) ^ (boolPos m i) *
      (A i j * ext (n := 0 + 2) v (multiInc (fun _ => 0) j) T) * maskMinorOrZero A m)
    beta_reduce at this
    rw [Finset.sum_congr rfl (fun m _ => by rw [ite_mul, zero_mul]), this]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    by_cases hT : T i = true
    · rw [if_pos hT, if_pos hT]
      have hp := boolPos_remove T i i hT
      simp only [lt_self_iff_false, if_false, add_zero] at hp
      rw [hp]; ring
    · rw [if_neg hT, if_neg hT]
  rw [Finset.sum_congr rfl (fun i _ => hflip i), Finset.sum_comm]
  refine Finset.sum_eq_zero (fun T _ => ?_)
  rw [show (∑ i, if T i = true then ext (n := 0 + 2) v (multiInc (fun _ => 0) j) T *
        ((-1 : R.Carrier) ^ (boolPos T i) * A i j * maskMinorOrZero A (maskRemove T i)) else 0) =
      ext (n := 0 + 2) v (multiInc (fun _ => 0) j) T *
        ∑ i, (if T i = true then (-1 : R.Carrier) ^ (boolPos T i) * A i j *
          maskMinorOrZero A (maskRemove T i) else 0) by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp]
  by_cases hT : boolCount T = e + 1
  · rw [inner_zero A T hT j, mul_zero]
  · unfold ext
    rw [dif_neg (fun hh => hT (by have := hh.2; omega)), zero_mul]

end OMA.S509755

theorem OMA.solution : type_of% @OMA.S_mo_509755.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R e f _ _ A
    refine ⟨fun k v => ?_, fun k r u v => OMA.S509755.p1b A k r u v, fun x => OMA.S509755.p1c A x⟩
    cases k with
    | zero => exact OMA.S509755.dd_zero A v
    | succ k => exact OMA.S509755.dd_succ A k v
  · intro e f he hef
    exact ⟨fun k hk _ => OMA.S509755.card_basis e f k hk,
      fun k hk b => OMA.S509755.basis_empty e f k hef hk b, OMA.S509755.euler e f he hef⟩
  · intro R e f _ hef
    exact OMA.S509755.part3 R e f hef
  · intro R f _ A
    exact OMA.S509755.part4a R f A
  · intro R e _ A
    exact OMA.S509755.part4b R e A
  · intro K e f _ _ O_D EN res
    have := OMA.S509755.k0_formula K (f - e + 1) O_D EN res
    rwa [show f - e + 1 + 1 = f - e + 2 by omega] at this
