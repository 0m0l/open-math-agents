import OMAStatements.S_mo_419193
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators

open OMA.S_mo_419193

namespace OMA.P_mo_419193

/-! ## Section 1: Basic sign, cast, and IsBicomplex lemmas -/

lemma altSign_succ (i : Nat) : altSign (i + 1) = -altSign i := by
  unfold altSign
  split_ifs with h1 h2 <;> omega

lemma altSign_mul_self (i : Nat) : altSign i * altSign i = 1 := by
  unfold altSign
  split_ifs <;> decide

lemma altSign_add_succ (i : Nat) : altSign i + altSign (i + 1) = 0 := by
  rw [altSign_succ]; omega

lemma altSign_pred_mul {i j : Nat} (hij : i < j) :
    altSign (j - 1) * altSign i = -(altSign i * altSign j) := by
  have hj : j = (j - 1) + 1 := by omega
  conv_rhs => rw [hj, altSign_succ]
  ring

lemma cast_zero {α : Nat → Type} [∀ n, AddCommGroup (α n)] {a b : Nat} (h : a = b) :
    cast (congrArg α h) (0 : α a) = 0 := by
  subst h; rfl

lemma cast_add {α : Nat → Type} [∀ n, AddCommGroup (α n)] {a b : Nat} (h : a = b) (x y : α a) :
    cast (congrArg α h) (x + y) = cast (congrArg α h) x + cast (congrArg α h) y := by
  subst h; rfl

lemma cast_neg {α : Nat → Type} [∀ n, AddCommGroup (α n)] {a b : Nat} (h : a = b) (x : α a) :
    cast (congrArg α h) (-x) = -cast (congrArg α h) x := by
  subst h; rfl

lemma cast_sub {α : Nat → Type} [∀ n, AddCommGroup (α n)] {a b : Nat} (h : a = b) (x y : α a) :
    cast (congrArg α h) (x - y) = cast (congrArg α h) x - cast (congrArg α h) y := by
  subst h; rfl

lemma cast_zsmul {α : Nat → Type} [∀ n, AddCommGroup (α n)] {a b : Nat} (h : a = b)
    (c : Int) (x : α a) :
    cast (congrArg α h) (c • x) = c • cast (congrArg α h) x := by
  subst h; rfl

lemma cast_cast_eq {α : Nat → Type} {a b c : Nat} {h1 : a = b} {h2 : b = c} (x : α a) :
    cast (congrArg α h2) (cast (congrArg α h1) x) = cast (congrArg α (h1.trans h2)) x := by
  subst h1; subst h2; rfl

lemma cast_rfl_eq {α : Nat → Type} {a : Nat} (h : a = a) (x : α a) :
    cast (congrArg α h) x = x := rfl

lemma cast_map_hom {α β : Nat → Type} [∀ n, AddCommGroup (α n)] [∀ n, AddCommGroup (β n)]
    (f : ∀ n, α n →+ β n) {a b : Nat} (h : a = b) (x : α a) :
    cast (congrArg β h) (f a x) = f b (cast (congrArg α h) x) := by
  subst h; rfl

lemma unnormBicomplex_isBicomplex (X : SemisimplicialCh) :
    IsBicomplex (unnormBicomplex X) := by
  refine ⟨X.dv_sq, ?_, ?_⟩
  · intro p q x
    change ∑ i : Fin (p + 2), altSign i.1 •
      X.d p q i (∑ j : Fin (p + 3), altSign j.1 • X.d (p + 1) q j x) = 0
    have hrew :
        (∑ i : Fin (p + 2), altSign i.1 •
          X.d p q i (∑ j : Fin (p + 3), altSign j.1 • X.d (p + 1) q j x)) =
        ∑ ij : Fin (p + 2) × Fin (p + 3),
          (altSign ij.1.1 * altSign ij.2.1) • X.d p q ij.1 (X.d (p + 1) q ij.2 x) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, smul_smul]
    rw [hrew]
    let Slt : Finset (Fin (p + 2) × Fin (p + 3)) :=
      Finset.univ.filter (fun ij => ij.1.1 < ij.2.1)
    let Sge : Finset (Fin (p + 2) × Fin (p + 3)) :=
      Finset.univ.filter (fun ij => ¬ ij.1.1 < ij.2.1)
    have hsplit :
        (∑ ij : Fin (p + 2) × Fin (p + 3),
          (altSign ij.1.1 * altSign ij.2.1) • X.d p q ij.1 (X.d (p + 1) q ij.2 x)) =
        (∑ ij ∈ Slt, (altSign ij.1.1 * altSign ij.2.1) • X.d p q ij.1 (X.d (p + 1) q ij.2 x)) +
        (∑ ij ∈ Sge, (altSign ij.1.1 * altSign ij.2.1) • X.d p q ij.1 (X.d (p + 1) q ij.2 x)) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ij : Fin (p + 2) × Fin (p + 3) => ij.1.1 < ij.2.1) _).symm
    rw [hsplit]
    have hbij :
        (∑ ij ∈ Slt, (altSign ij.1.1 * altSign ij.2.1) • X.d p q ij.1 (X.d (p + 1) q ij.2 x)) =
        -(∑ ij ∈ Sge, (altSign ij.1.1 * altSign ij.2.1) • X.d p q ij.1 (X.d (p + 1) q ij.2 x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun ij h => (⟨ij.2.1 - 1, by have := ij.2.2; simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at h; omega⟩,
                      ⟨ij.1.1, by have := ij.1.2; omega⟩)) ?_ ?_ ?_ ?_
      · intro ij h
        simp only [Slt, Sge, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        omega
      · intro a ha b hb heq
        simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have h1 := congrArg (fun z => z.1.1) heq
        have h2 := congrArg (fun z => z.2.1) heq
        dsimp only at h1 h2
        exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))
      · intro b hb
        simp only [Sge, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨(⟨b.2.1, by have := b.1.2; omega⟩, ⟨b.1.1 + 1, by have := b.1.2; omega⟩), ?_, ?_⟩
        · simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)
      · intro ij h
        simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at h
        rw [X.d_d p q ij.1 ij.2 h x, ← neg_smul, altSign_pred_mul h, neg_neg]
    rw [hbij, neg_add_cancel]
  · intro p q (x : X.obj (p + 1) (q + 1))
    change X.dv p q (∑ i : Fin (p + 2), altSign i.1 • X.d p (q + 1) i x) =
      ∑ i : Fin (p + 2), altSign i.1 • X.d p q i (X.dv (p + 1) q x)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, X.d_dv]

lemma normBicomplex_isBicomplex (X : SemisimplicialCh) :
    IsBicomplex (normBicomplex X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q x
    cases p with
    | zero => exact X.dv_sq 0 q x
    | succ p => exact Subtype.ext (X.dv_sq (p + 1) q x.1)
  · intro p q x
    cases p with
    | zero =>
      change altSign 1 • X.d 0 q ⟨1, by omega⟩ (altSign 2 • X.d 1 q ⟨2, by omega⟩ x.1) = 0
      rw [map_zsmul, X.d_d 0 q ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) x.1]
      have hx : X.d 1 q ⟨1, by decide⟩ x.1 = 0 := x.2 ⟨1, by decide⟩
      rw [hx, map_zero, zsmul_zero, zsmul_zero]
    | succ p =>
      exact Subtype.ext (by
        change altSign (p + 2) • X.d (p + 1) q ⟨p + 2, by omega⟩
          (altSign (p + 3) • X.d (p + 2) q ⟨p + 3, by omega⟩ x.1) = 0
        rw [map_zsmul, X.d_d (p + 1) q ⟨p + 2, by omega⟩ ⟨p + 3, by omega⟩ (by dsimp only; omega) x.1]
        have hx : X.d (p + 2) q ⟨p + 2, by omega⟩ x.1 = 0 := x.2 ⟨p + 2, by omega⟩
        rw [hx, map_zero, zsmul_zero, zsmul_zero])
  · intro p q x
    cases p with
    | zero =>
      change X.dv 0 q (altSign 1 • X.d 0 (q + 1) ⟨1, by omega⟩ x.1) =
        altSign 1 • X.d 0 q ⟨1, by omega⟩ (X.dv 1 q x.1)
      rw [map_zsmul, X.d_dv]
    | succ p =>
      exact Subtype.ext (by
        change X.dv (p + 1) q (altSign (p + 2) • X.d (p + 1) (q + 1) ⟨p + 2, by omega⟩ x.1) =
          altSign (p + 2) • X.d (p + 1) q ⟨p + 2, by omega⟩ (X.dv (p + 2) q x.1)
        rw [map_zsmul, X.d_dv])

/-! ## Section 2: BicomplexHom, TotObj, SpecE Functoriality, and Comparison Theorem -/

def bicomplexId (B : BicomplexData) : BicomplexHom B B where
  toFun p q := AddMonoidHom.id (B.obj p q)
  comm_dv _ _ _ := rfl
  comm_dh _ _ _ := rfl

def bicomplexComp {B₁ B₂ B₃ : BicomplexData}
    (g : BicomplexHom B₂ B₃) (f : BicomplexHom B₁ B₂) : BicomplexHom B₁ B₃ where
  toFun p q := (g.toFun p q).comp (f.toFun p q)
  comm_dv p q x := by
    change g.toFun p q (f.toFun p q (B₁.dv p q x)) = B₃.dv p q (g.toFun p (q + 1) (f.toFun p (q + 1) x))
    rw [f.comm_dv, g.comm_dv]
  comm_dh p q x := by
    change g.toFun p q (f.toFun p q (B₁.dh p q x)) = B₃.dh p q (g.toFun (p + 1) q (f.toFun (p + 1) q x))
    rw [f.comm_dh, g.comm_dh]

def totCast {B : BicomplexData} {n m : Nat} (h : n = m) (x : TotObj B n) : TotObj B m :=
  cast (congrArg (TotObj B) h) x

lemma totCast_totCast {B : BicomplexData} {n m k : Nat} (h1 : n = m) (h2 : m = k) (x : TotObj B n) :
    totCast h2 (totCast h1 x) = totCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma totCast_zero {B : BicomplexData} {n m : Nat} (h : n = m) :
    totCast h (0 : TotObj B n) = 0 := by
  subst h; rfl

lemma totCast_add {B : BicomplexData} {n m : Nat} (h : n = m) (x y : TotObj B n) :
    totCast h (x + y) = totCast h x + totCast h y := by
  subst h; rfl

lemma totCast_sub {B : BicomplexData} {n m : Nat} (h : n = m) (x y : TotObj B n) :
    totCast h (x - y) = totCast h x - totCast h y := by
  subst h; rfl

lemma totCast_inFilt {B : BicomplexData} {n m : Nat} (h : n = m) {k : Int} {x : TotObj B n}
    (hx : InFilt B n k x) : InFilt B m k (totCast h x) := by
  subst h; exact hx

lemma totCast_totMap {B B' : BicomplexData} (f : BicomplexHom B B') {n m : Nat} (h : n = m)
    (x : TotObj B n) : totCast h (totMap f n x) = totMap f m (totCast h x) := by
  subst h; rfl

lemma totCast_totDiff {B : BicomplexData} {n m : Nat} (h : n = m) (x : TotObj B (n + 1)) :
    totCast h (totDiff B n x) = totDiff B m (totCast (congrArg (· + 1) h) x) := by
  subst h; rfl

lemma totCast_totDiffAll {B : BicomplexData} {n m : Nat} (h : n = m) (x : TotObj B n) :
    totCast (congrArg (· - 1) h) (totDiffAll B n x) = totDiffAll B m (totCast h x) := by
  subst h; rfl

lemma totDiff_zero (B : BicomplexData) (n : Nat) : totDiff B n 0 = 0 := by
  funext i
  have := i.2
  have h1 : n + 1 - (i.1 + 1) = n - i.1 := by omega
  have h2 : n + 1 - i.1 = n - i.1 + 1 := by omega
  unfold totDiff
  dsimp only
  change B.dh i.1 (n - i.1) (cast (congrArg (B.obj (i.1 + 1)) h1) 0) +
    altSign i.1 • B.dv i.1 (n - i.1) (cast (congrArg (B.obj i.1) h2) 0) = 0
  rw [cast_zero (α := B.obj (i.1 + 1)) h1, cast_zero (α := B.obj i.1) h2,
    map_zero, map_zero, zsmul_zero, add_zero]

lemma totDiff_add (B : BicomplexData) (n : Nat) (x y : TotObj B (n + 1)) :
    totDiff B n (x + y) = totDiff B n x + totDiff B n y := by
  funext i
  have := i.2
  unfold totDiff
  change B.dh i.1 (n - i.1) (cast _ (x _ + y _)) +
      altSign i.1 • B.dv i.1 (n - i.1) (cast _ (x _ + y _)) =
    (B.dh i.1 (n - i.1) (cast _ (x _)) + altSign i.1 • B.dv i.1 (n - i.1) (cast _ (x _))) +
    (B.dh i.1 (n - i.1) (cast _ (y _)) + altSign i.1 • B.dv i.1 (n - i.1) (cast _ (y _)))
  rw [cast_add, cast_add, map_add, map_add, zsmul_add]
  abel
  all_goals (try dsimp only; omega)

lemma totDiff_neg (B : BicomplexData) (n : Nat) (x : TotObj B (n + 1)) :
    totDiff B n (-x) = -totDiff B n x := by
  funext i
  have := i.2
  unfold totDiff
  change B.dh i.1 (n - i.1) (cast _ (-x _)) +
      altSign i.1 • B.dv i.1 (n - i.1) (cast _ (-x _)) =
    -(B.dh i.1 (n - i.1) (cast _ (x _)) + altSign i.1 • B.dv i.1 (n - i.1) (cast _ (x _)))
  rw [cast_neg, cast_neg, map_neg, map_neg, smul_neg]
  abel
  all_goals (try dsimp only; omega)

lemma totDiff_sub (B : BicomplexData) (n : Nat) (x y : TotObj B (n + 1)) :
    totDiff B n (x - y) = totDiff B n x - totDiff B n y := by
  rw [sub_eq_add_neg, totDiff_add, totDiff_neg, sub_eq_add_neg]

lemma totDiffAll_zero (B : BicomplexData) (n : Nat) : totDiffAll B n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact totDiff_zero B n

lemma totDiffAll_add (B : BicomplexData) (n : Nat) (x y : TotObj B n) :
    totDiffAll B n (x + y) = totDiffAll B n x + totDiffAll B n y := by
  cases n with
  | zero => exact (add_zero 0).symm
  | succ n => exact totDiff_add B n x y

lemma totDiffAll_sub (B : BicomplexData) (n : Nat) (x y : TotObj B n) :
    totDiffAll B n (x - y) = totDiffAll B n x - totDiffAll B n y := by
  cases n with
  | zero => exact (sub_zero 0).symm
  | succ n => exact totDiff_sub B n x y

lemma totDiff_comp_totDiff {B : BicomplexData} (hB : IsBicomplex B) (n : Nat)
    (x : TotObj B (n + 2)) : totDiff B n (totDiff B (n + 1) x) = 0 := by
  funext i
  have := i.2
  have h1 : n + 1 - (i.1 + 1) = n - i.1 := by omega
  have h2 : n + 1 - i.1 = n - i.1 + 1 := by omega
  have h3 : n + 2 - (i.1 + 1) = n + 1 - i.1 := by omega
  have h4 : n + 2 - (i.1 + 1) = n + 1 - (i.1 + 1) + 1 := by omega
  have h5 : n + 1 - (i.1 + 1) + 1 = n - i.1 + 1 := by omega
  unfold totDiff
  dsimp only
  rw [cast_add h1, cast_add h2, cast_zsmul h1, cast_zsmul h2, map_add, map_add, map_zsmul, map_zsmul,
    zsmul_add, smul_smul, altSign_mul_self, one_zsmul]
  rw [cast_map_hom (B.dh (i.1 + 1)) h1, cast_map_hom (B.dv (i.1 + 1)) h1,
    cast_map_hom (B.dh i.1) h2, cast_map_hom (B.dv i.1) h2]
  rw [hB.2.1, hB.1, zero_add, add_zero]
  rw [cast_cast_eq (h1 := h4) (h2 := h5), cast_cast_eq (h1 := h3) (h2 := h2)]
  rw [← hB.2.2]
  rw [altSign_succ, neg_smul, neg_add_cancel]
  rfl

lemma totDiffAll_comp_totDiff {B : BicomplexData} (hB : IsBicomplex B) (n : Nat)
    (w : TotObj B (n + 1)) : totDiffAll B n (totDiff B n w) = 0 := by
  cases n with
  | zero => rfl
  | succ m => exact totDiff_comp_totDiff hB m w

lemma totMap_zero {B B' : BicomplexData} (f : BicomplexHom B B') (n : Nat) :
    totMap f n 0 = 0 := by
  funext i; exact map_zero _

lemma totMap_add {B B' : BicomplexData} (f : BicomplexHom B B') (n : Nat) (x y : TotObj B n) :
    totMap f n (x + y) = totMap f n x + totMap f n y := by
  funext i; exact map_add _ _ _

lemma totMap_sub {B B' : BicomplexData} (f : BicomplexHom B B') (n : Nat) (x y : TotObj B n) :
    totMap f n (x - y) = totMap f n x - totMap f n y := by
  funext i; exact map_sub _ _ _

lemma totMap_id (B : BicomplexData) (n : Nat) (x : TotObj B n) :
    totMap (bicomplexId B) n x = x := rfl

lemma totMap_comp {B₁ B₂ B₃ : BicomplexData}
    (g : BicomplexHom B₂ B₃) (f : BicomplexHom B₁ B₂) (n : Nat) (x : TotObj B₁ n) :
    totMap (bicomplexComp g f) n x = totMap g n (totMap f n x) := rfl

lemma totDiff_totMap {B B' : BicomplexData} (f : BicomplexHom B B') (n : Nat)
    (x : TotObj B (n + 1)) :
    totDiff B' n (totMap f (n + 1) x) = totMap f n (totDiff B n x) := by
  funext i
  unfold totDiff totMap
  dsimp only
  rw [map_add, map_zsmul, f.comm_dh, f.comm_dv]
  rw [← cast_map_hom (f.toFun (i.1 + 1)), ← cast_map_hom (f.toFun i.1)]
  all_goals (dsimp only; omega)

lemma totDiffAll_totMap {B B' : BicomplexData} (f : BicomplexHom B B') (n : Nat)
    (x : TotObj B n) :
    totDiffAll B' n (totMap f n x) = totMap f (n - 1) (totDiffAll B n x) := by
  cases n with
  | zero => exact (totMap_zero f 0).symm
  | succ n => exact totDiff_totMap f n x

lemma inFilt_zero (B : BicomplexData) (n : Nat) (k : Int) : InFilt B n k 0 := by
  intro i _; rfl

lemma inFilt_add {B : BicomplexData} {n : Nat} {k : Int} {x y : TotObj B n}
    (hx : InFilt B n k x) (hy : InFilt B n k y) : InFilt B n k (x + y) := by
  intro i hi
  change x i + y i = 0
  rw [hx i hi, hy i hi, add_zero]

lemma inFilt_neg {B : BicomplexData} {n : Nat} {k : Int} {x : TotObj B n}
    (hx : InFilt B n k x) : InFilt B n k (-x) := by
  intro i hi
  change -x i = 0
  rw [hx i hi, neg_zero]

lemma inFilt_sub {B : BicomplexData} {n : Nat} {k : Int} {x y : TotObj B n}
    (hx : InFilt B n k x) (hy : InFilt B n k y) : InFilt B n k (x - y) := by
  intro i hi
  change x i - y i = 0
  rw [hx i hi, hy i hi, sub_zero]

lemma inFilt_mono {B : BicomplexData} {n : Nat} {k₁ k₂ : Int} (hle : k₁ ≤ k₂)
    {x : TotObj B n} (hx : InFilt B n k₁ x) : InFilt B n k₂ x := by
  intro i hi
  exact hx i (lt_of_le_of_lt hle hi)

lemma inFilt_of_le {B : BicomplexData} {n : Nat} {k : Int} (hle : (n : Int) ≤ k)
    (x : TotObj B n) : InFilt B n k x := by
  intro i hi
  have := i.2
  omega

lemma inFilt_neg_one {B : BicomplexData} {n : Nat} {k : Int} (hk : k < 0)
    {x : TotObj B n} (hx : InFilt B n k x) : x = 0 := by
  funext i
  exact hx i (by omega)

lemma inFilt_totMap {B B' : BicomplexData} (f : BicomplexHom B B') {n : Nat} {k : Int}
    {x : TotObj B n} (hx : InFilt B n k x) : InFilt B' n k (totMap f n x) := by
  intro i hi
  change f.toFun i.1 (n - i.1) (x i) = 0
  rw [hx i hi, map_zero]

lemma inFilt_totDiff {B : BicomplexData} {n : Nat} {k : Int} {x : TotObj B (n + 1)}
    (hx : InFilt B (n + 1) k x) : InFilt B n k (totDiff B n x) := by
  intro i hi
  unfold totDiff
  dsimp only
  have h1 : x ⟨i.1 + 1, by omega⟩ = 0 := hx ⟨i.1 + 1, by omega⟩ (by dsimp only; omega)
  have h2 : x ⟨i.1, by omega⟩ = 0 := hx ⟨i.1, by omega⟩ (by dsimp only; omega)
  rw [h1, h2, cast_zero, cast_zero, map_zero, map_zero, zsmul_zero, add_zero]
  all_goals (dsimp only; omega)

lemma specRel_refl (B : BicomplexData) (r p q : Nat) (x : SpecZ B r p q) :
    SpecRel B r p q x x := by
  refine ⟨0, 0, inFilt_zero _ _ _, inFilt_zero _ _ _, ?_⟩
  rw [sub_self, totDiff_zero, add_zero]

lemma specRel_symm {B : BicomplexData} {r p q : Nat} {x y : SpecZ B r p q}
    (h : SpecRel B r p q x y) : SpecRel B r p q y x := by
  rcases h with ⟨z, w, hz, hw, heq⟩
  refine ⟨-z, -w, inFilt_neg hz, inFilt_neg hw, ?_⟩
  rw [totDiff_neg, ← neg_add, ← heq, neg_sub]

lemma specRel_trans {B : BicomplexData} {r p q : Nat} {x y z : SpecZ B r p q}
    (h1 : SpecRel B r p q x y) (h2 : SpecRel B r p q y z) : SpecRel B r p q x z := by
  rcases h1 with ⟨u1, w1, hu1, hw1, heq1⟩
  rcases h2 with ⟨u2, w2, hu2, hw2, heq2⟩
  refine ⟨u1 + u2, w1 + w2, inFilt_add hu1 hu2, inFilt_add hw1 hw2, ?_⟩
  rw [totDiff_add]
  have hsub : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by abel
  rw [hsub, heq1, heq2]
  abel

lemma specRel_of_quot_eq {B : BicomplexData} {r p q : Nat} {x y : SpecZ B r p q}
    (h : Quot.mk (SpecRel B r p q) x = Quot.mk (SpecRel B r p q) y) :
    SpecRel B r p q x y := by
  have heqv : Equivalence (SpecRel B r p q) :=
    ⟨specRel_refl B r p q, fun h => specRel_symm h, fun h1 h2 => specRel_trans h1 h2⟩
  exact Quotient.exact (s := ⟨SpecRel B r p q, heqv⟩) h

def specMapZ {B B' : BicomplexData} (f : BicomplexHom B B') (r p q : Nat)
    (x : SpecZ B r p q) : SpecZ B' r p q :=
  ⟨totMap f (p + q) x.1, inFilt_totMap f x.2.1,
    x.2.2.imp id (fun h => by rw [totDiffAll_totMap]; exact inFilt_totMap f h)⟩

def specMap {B B' : BicomplexData} (f : BicomplexHom B B') (r p q : Nat) :
    SpecE B r p q → SpecE B' r p q :=
  Quot.lift (fun x => Quot.mk (SpecRel B' r p q) (specMapZ f r p q x)) fun x y h => by
    apply Quot.sound
    rcases h with ⟨z, w, hz, hw, heq⟩
    refine ⟨totMap f (p + q) z, totMap f (p + q + 1) w,
      inFilt_totMap f hz, inFilt_totMap f hw, ?_⟩
    change totMap f (p + q) x.1 - totMap f (p + q) y.1 =
      totMap f (p + q) z + totDiff B' (p + q) (totMap f (p + q + 1) w)
    rw [← totMap_sub, heq, totMap_add, totDiff_totMap]

lemma specMap_isInduced {B B' : BicomplexData} (f : BicomplexHom B B') (r p q : Nat) :
    IsInducedSpecMap f r p q (specMap f r p q) := by
  intro x
  exact ⟨specMapZ f r p q x, rfl, rfl⟩

lemma specMap_unique {B B' : BicomplexData} (f : BicomplexHom B B') (r p q : Nat)
    {Phi : SpecE B r p q → SpecE B' r p q} (hPhi : IsInducedSpecMap f r p q Phi) :
    Phi = specMap f r p q := by
  funext e
  refine Quot.inductionOn e fun x => ?_
  rcases hPhi x with ⟨y, hy1, hy2⟩
  rw [hy2]
  have hy_eq : y = specMapZ f r p q x := Subtype.ext hy1
  rw [hy_eq]
  rfl

lemma specMap_id (B : BicomplexData) (r p q : Nat) :
    specMap (bicomplexId B) r p q = id := by
  funext e
  refine Quot.inductionOn e fun x => ?_
  change Quot.mk _ (specMapZ (bicomplexId B) r p q x) = Quot.mk _ x
  have h : specMapZ (bicomplexId B) r p q x = x := Subtype.ext rfl
  rw [h]

lemma specMap_comp {B₁ B₂ B₃ : BicomplexData}
    (g : BicomplexHom B₂ B₃) (f : BicomplexHom B₁ B₂) (r p q : Nat) :
    specMap (bicomplexComp g f) r p q = specMap g r p q ∘ specMap f r p q := by
  funext e
  refine Quot.inductionOn e fun x => ?_
  change Quot.mk _ (specMapZ (bicomplexComp g f) r p q x) =
    Quot.mk _ (specMapZ g r p q (specMapZ f r p q x))
  have h : specMapZ (bicomplexComp g f) r p q x = specMapZ g r p q (specMapZ f r p q x) :=
    Subtype.ext rfl
  rw [h]

lemma specMap_congr {B B' : BicomplexData} {f g : BicomplexHom B B'}
    (hfg : ∀ p q x, f.toFun p q x = g.toFun p q x) (r p q : Nat) :
    specMap f r p q = specMap g r p q := by
  funext e
  refine Quot.inductionOn e fun x => ?_
  change Quot.mk _ (specMapZ f r p q x) = Quot.mk _ (specMapZ g r p q x)
  have h : specMapZ f r p q x = specMapZ g r p q x := by
    apply Subtype.ext
    funext i
    exact hfg i.1 (p + q - i.1) (x.1 i)
  rw [h]

lemma specMap_bijective_of_inv {B B' : BicomplexData}
    (f : BicomplexHom B B') (g : BicomplexHom B' B)
    (hleft : ∀ p q x, g.toFun p q (f.toFun p q x) = x)
    (hright : ∀ p q y, f.toFun p q (g.toFun p q y) = y)
    (r p q : Nat) : Function.Bijective (specMap f r p q) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨specMap g r p q, ?_, ?_⟩
  · intro e
    have h1 : specMap (bicomplexComp g f) r p q = specMap (bicomplexId B) r p q :=
      specMap_congr hleft r p q
    rw [specMap_comp, specMap_id] at h1
    exact congrFun h1 e
  · intro e
    have h2 : specMap (bicomplexComp f g) r p q = specMap (bicomplexId B') r p q :=
      specMap_congr hright r p q
    rw [specMap_comp, specMap_id] at h2
    exact congrFun h2 e

def specZZero (B : BicomplexData) (r p q : Nat) : SpecZ B r p q :=
  ⟨0, inFilt_zero _ _ _, Or.inr (by rw [totDiffAll_zero]; exact inFilt_zero _ _ _)⟩

lemma specMap_bijective_succ {B B' : BicomplexData}
    (hB : IsBicomplex B) (hB' : IsBicomplex B')
    (f : BicomplexHom B B') (r : Nat) (hr : 1 ≤ r)
    (h : ∀ p q, Function.Bijective (specMap f r p q)) :
    ∀ p q, Function.Bijective (specMap f (r + 1) p q) := by
  intro p q
  constructor
  · -- Injectivity
    intro e1 e2 heq
    refine Quot.inductionOn e1 (fun x => Quot.inductionOn e2 (fun y hxy => ?_)) heq
    have hrel' : SpecRel B' (r + 1) p q (specMapZ f (r + 1) p q x) (specMapZ f (r + 1) p q y) :=
      specRel_of_quot_eq hxy
    rcases hrel' with ⟨z', w', hz', hw', hdiff'⟩
    change totMap f (p + q) x.1 - totMap f (p + q) y.1 = z' + totDiff B' (p + q) w' at hdiff'
    apply Quot.sound
    by_cases hqr : q + 1 < r
    · have hw'_le : InFilt B' (p + q + 1) ((p : Int) + (r : Int) - 1) w' :=
        inFilt_of_le (by omega) w'
      let x_r : SpecZ B r p q := ⟨x.1, x.2.1, x.2.2.imp id (inFilt_mono (by omega))⟩
      let y_r : SpecZ B r p q := ⟨y.1, y.2.1, y.2.2.imp id (inFilt_mono (by omega))⟩
      have h_eq_r : specMap f r p q (Quot.mk _ x_r) = specMap f r p q (Quot.mk _ y_r) :=
        Quot.sound ⟨z', w', hz', hw'_le, hdiff'⟩
      have hrel_r : SpecRel B r p q x_r y_r :=
        specRel_of_quot_eq ((h p q).1 h_eq_r)
      rcases hrel_r with ⟨z, w, hz, hw, hdiff⟩
      exact ⟨z, w, hz, inFilt_mono (by omega) hw, hdiff⟩
    · let p' : Nat := p + r
      let q' : Nat := q + 1 - r
      have hpq' : p' + q' = p + q + 1 := by omega
      have hdw'_filt : InFilt B' (p + q) (p : Int) (totDiff B' (p + q) w') := by
        have : totDiff B' (p + q) w' = totMap f (p + q) x.1 - totMap f (p + q) y.1 - z' := by
          rw [hdiff']; abel
        rw [this]
        exact inFilt_sub (inFilt_sub (inFilt_totMap f x.2.1) (inFilt_totMap f y.2.1))
          (inFilt_mono (by omega) hz')
      let w'_Z : SpecZ B' r p' q' :=
        ⟨totCast hpq'.symm w', totCast_inFilt hpq'.symm (inFilt_mono (by omega) hw'),
          Or.inr (by
            have h1 : p' + q' - 1 = p + q := by omega
            have h2 : totDiffAll B' (p' + q') (totCast hpq'.symm w') =
                totCast h1.symm (totDiff B' (p + q) w') := by
              have := totCast_totDiffAll (B := B') hpq'.symm w'
              rw [← this]
              rfl
            rw [h2]
            exact totCast_inFilt h1.symm (inFilt_mono (by omega) hdw'_filt))⟩
      rcases (h p' q').2 (Quot.mk _ w'_Z) with ⟨ew, hew⟩
      refine Quot.inductionOn ew (fun w_Z hw_eq => ?_) hew
      have hw_rel : SpecRel B' r p' q' (specMapZ f r p' q' w_Z) w'_Z :=
        specRel_of_quot_eq hw_eq
      rcases hw_rel with ⟨u', v', hu', hv', hw_diff⟩
      let w : TotObj B (p + q + 1) := totCast hpq' w_Z.1
      have hw_filt : InFilt B (p + q + 1) ((p : Int) + ((r + 1 : Nat) : Int) - 1) w :=
        totCast_inFilt hpq' (inFilt_mono (by omega) w_Z.2.1)
      have hdw_filt : InFilt B (p + q) (p : Int) (totDiff B (p + q) w) := by
        rcases w_Z.2.2 with h0 | hfilt
        · omega
        · have h1 : p' + q' - 1 = p + q := by omega
          have h2 : totDiff B (p + q) w = totCast h1 (totDiffAll B (p' + q') w_Z.1) :=
            (totCast_totDiffAll (B := B) hpq' w_Z.1).symm
          rw [h2]
          exact totCast_inFilt h1 (inFilt_mono (by omega) hfilt)
      let xy_w : SpecZ B r p q :=
        ⟨x.1 - y.1 - totDiff B (p + q) w,
          inFilt_sub (inFilt_sub x.2.1 y.2.1) hdw_filt,
          by
            by_cases hpq0 : p + q = 0
            · exact Or.inl hpq0
            · right
              have hxy_d : InFilt B (p + q - 1) ((p : Int) - (r : Int))
                  (totDiffAll B (p + q) (x.1 - y.1)) := by
                rw [totDiffAll_sub]
                exact inFilt_sub
                  (inFilt_mono (by omega) (x.2.2.resolve_left hpq0))
                  (inFilt_mono (by omega) (y.2.2.resolve_left hpq0))
              have hdw_d : totDiffAll B (p + q) (totDiff B (p + q) w) = 0 :=
                totDiffAll_comp_totDiff hB (p + q) w
              rw [totDiffAll_sub, hdw_d, sub_zero]
              exact hxy_d⟩
      have hfw_sub : totMap f (p + q + 1) w - w' =
          totCast hpq' u' + totDiff B' (p + q + 1) (totCast (congrArg (· + 1) hpq') v') := by
        have h1 := congrArg (totCast hpq') hw_diff
        rw [totCast_sub, totCast_add, totCast_totDiff] at h1
        change totCast hpq' (totMap f (p' + q') w_Z.1) - totCast hpq' (totCast hpq'.symm w') = _ at h1
        rw [totCast_totMap] at h1
        have hcc : totCast hpq' (totCast hpq'.symm w') = w' := totCast_totCast hpq'.symm hpq' w'
        rw [hcc] at h1
        exact h1
      have hdfw_sub : totDiff B' (p + q) (totMap f (p + q + 1) w) - totDiff B' (p + q) w' =
          totDiff B' (p + q) (totCast hpq' u') := by
        rw [← totDiff_sub, hfw_sub, totDiff_add, totDiff_comp_totDiff hB', add_zero]
      have h_zero_r : specMap f r p q (Quot.mk _ xy_w) =
          specMap f r p q (Quot.mk _ (specZZero B r p q)) := by
        apply Quot.sound
        refine ⟨z', -totCast hpq' u', hz',
          inFilt_neg (totCast_inFilt hpq' (inFilt_mono (by omega) hu')), ?_⟩
        change totMap f (p + q) (x.1 - y.1 - totDiff B (p + q) w) - totMap f (p + q) 0 =
          z' + totDiff B' (p + q) (-totCast hpq' u')
        rw [totMap_zero, sub_zero, totMap_sub, totMap_sub, ← totDiff_totMap, totDiff_neg]
        have : totMap f (p + q) x.1 - totMap f (p + q) y.1 -
            totDiff B' (p + q) (totMap f (p + q + 1) w) =
            (totMap f (p + q) x.1 - totMap f (p + q) y.1 - totDiff B' (p + q) w') -
            (totDiff B' (p + q) (totMap f (p + q + 1) w) - totDiff B' (p + q) w') := by abel
        rw [this, hdiff', hdfw_sub]
        abel
      have hxy_rel : SpecRel B r p q xy_w (specZZero B r p q) :=
        specRel_of_quot_eq ((h p q).1 h_zero_r)
      rcases hxy_rel with ⟨z, u, hz, hu, hxy_diff⟩
      change (x.1 - y.1 - totDiff B (p + q) w) - 0 = z + totDiff B (p + q) u at hxy_diff
      rw [sub_zero] at hxy_diff
      refine ⟨z, w + u, hz, inFilt_add hw_filt (inFilt_mono (by omega) hu), ?_⟩
      rw [totDiff_add]
      have : x.1 - y.1 = (x.1 - y.1 - totDiff B (p + q) w) + totDiff B (p + q) w := by abel
      rw [this, hxy_diff]
      abel
  · -- Surjectivity
    intro ey
    refine Quot.inductionOn ey fun y => ?_
    let y_r : SpecZ B' r p q := ⟨y.1, y.2.1, y.2.2.imp id (inFilt_mono (by omega))⟩
    rcases (h p q).2 (Quot.mk _ y_r) with ⟨ex0, hex0⟩
    refine Quot.inductionOn ex0 (fun x0 hx0 => ?_) hex0
    have hrel0 : SpecRel B' r p q (specMapZ f r p q x0) y_r := specRel_of_quot_eq hx0
    rcases hrel0 with ⟨z', w', hz', hw', hdiff0⟩
    change totMap f (p + q) x0.1 - y.1 = z' + totDiff B' (p + q) w' at hdiff0
    by_cases hpr : p < r
    · let x : SpecZ B (r + 1) p q :=
        ⟨x0.1, x0.2.1, x0.2.2.imp id (fun hfilt => by
          have hz0 : totDiffAll B (p + q) x0.1 = 0 := inFilt_neg_one (by omega) hfilt
          rw [hz0]; exact inFilt_zero _ _ _)⟩
      refine ⟨Quot.mk _ x, Quot.sound ⟨z', w', hz', inFilt_mono (by omega) hw', hdiff0⟩⟩
    · let p'' : Nat := p - r
      let q'' : Nat := q + r - 1
      have hpq_pos : p + q ≠ 0 := by omega
      have hpq'' : p'' + q'' = p + q - 1 := by omega
      have hdx0_d : p'' + q'' = 0 ∨
          InFilt B (p'' + q'' - 1) ((p'' : Int) - (r : Int))
            (totDiffAll B (p'' + q'') (totCast hpq''.symm (totDiffAll B (p + q) x0.1))) := by
        by_cases h0 : p'' + q'' = 0
        · exact Or.inl h0
        · right
          have hzero : totDiffAll B (p'' + q'') (totCast hpq''.symm (totDiffAll B (p + q) x0.1)) = 0 := by
            obtain ⟨m, hm⟩ : ∃ m, p + q = m + 2 := ⟨p + q - 2, by omega⟩
            have h1 : p'' + q'' = m + 1 := by omega
            have h2 : totCast hpq''.symm (totDiffAll B (p + q) x0.1) =
                totCast h1.symm (totDiff B (m + 1) (totCast hm x0.1)) := by
              have h2a : totDiffAll B (p + q) x0.1 =
                  totCast (by omega : m + 1 = p + q - 1) (totDiff B (m + 1) (totCast hm x0.1)) := by
                have htd := congrArg (totCast (by omega : m + 1 = p + q - 1)) (totCast_totDiffAll (B := B) hm x0.1)
                rw [totCast_totCast (congrArg (· - 1) hm) (by omega)] at htd
                exact htd
              rw [h2a]
              exact totCast_totCast (by omega : m + 1 = p + q - 1) hpq''.symm _
            rw [h2]
            have h3 := totCast_totDiffAll (B := B) h1.symm (totDiff B (m + 1) (totCast hm x0.1))
            rw [← h3]
            change totCast _ (totDiff B m (totDiff B (m + 1) (totCast hm x0.1))) = 0
            rw [totDiff_comp_totDiff hB, totCast_zero]
          rw [hzero]; exact inFilt_zero _ _ _
      let dx0_Z : SpecZ B r p'' q'' :=
        ⟨totCast hpq''.symm (totDiffAll B (p + q) x0.1),
          totCast_inFilt hpq''.symm (inFilt_mono (by omega) (x0.2.2.resolve_left hpq_pos)),
          hdx0_d⟩
      have hfdx0_zero : specMap f r p'' q'' (Quot.mk _ dx0_Z) =
          specMap f r p'' q'' (Quot.mk _ (specZZero B r p'' q'')) := by
        apply Quot.sound
        refine ⟨totCast hpq''.symm (totDiffAll B' (p + q) y.1),
          totCast (by omega : p + q = p'' + q'' + 1) z',
          totCast_inFilt hpq''.symm (inFilt_mono (by omega) (y.2.2.resolve_left hpq_pos)),
          totCast_inFilt (by omega) (inFilt_mono (by omega) hz'), ?_⟩
        change totMap f (p'' + q'') (totCast hpq''.symm (totDiffAll B (p + q) x0.1)) -
            totMap f (p'' + q'') 0 =
          totCast hpq''.symm (totDiffAll B' (p + q) y.1) +
            totDiff B' (p'' + q'') (totCast (by omega) z')
        rw [totMap_zero, sub_zero, ← totCast_totMap, ← totDiffAll_totMap]
        obtain ⟨m, hm⟩ : ∃ m, p + q = m + 1 := ⟨p + q - 1, by omega⟩
        have hdiff_d := congrArg (totDiffAll B' (p + q)) hdiff0
        rw [totDiffAll_sub, totDiffAll_add] at hdiff_d
        have hdw'0 : totDiffAll B' (p + q) (totDiff B' (p + q) w') = 0 := by
          have := totCast_totDiffAll (B := B') hm (totDiff B' (p + q) w')
          have hzero : totDiffAll B' (m + 1) (totCast hm (totDiff B' (p + q) w')) = 0 := by
            rw [totCast_totDiff hm w']
            change totDiff B' m (totDiff B' (m + 1) (totCast (congrArg (· + 1) hm) w')) = 0
            exact totDiff_comp_totDiff hB' m _
          rw [hzero] at this
          have := congrArg (totCast (congrArg (· - 1) hm).symm) this
          rw [totCast_totCast (congrArg (· - 1) hm) (congrArg (· - 1) hm).symm, totCast_zero] at this
          exact this
        rw [hdw'0, add_zero] at hdiff_d
        have hsub : totDiffAll B' (p + q) (totMap f (p + q) x0.1) =
            totDiffAll B' (p + q) y.1 + totDiffAll B' (p + q) z' := by
          rw [← hdiff_d]; abel
        rw [hsub, totCast_add]
        congr 1
        have hcast_eq : p'' + q'' + 1 = p + q := by omega
        exact totCast_totDiffAll (B := B') hcast_eq.symm z'
      have hdx0_rel : SpecRel B r p'' q'' dx0_Z (specZZero B r p'' q'') :=
        specRel_of_quot_eq ((h p'' q'').1 hfdx0_zero)
      rcases hdx0_rel with ⟨u, v, hu, hv, hdx0_eq⟩
      change totCast hpq''.symm (totDiffAll B (p + q) x0.1) - 0 = u + totDiff B (p'' + q'') v at hdx0_eq
      rw [sub_zero] at hdx0_eq
      let v0 : TotObj B (p + q) := totCast (by omega : p'' + q'' + 1 = p + q) v
      have hv0_filt : InFilt B (p + q) ((p : Int) - 1) v0 :=
        totCast_inFilt (by omega) (inFilt_mono (by omega) hv)
      have hdx0_v0 : totDiffAll B (p + q) (x0.1 - v0) = totCast hpq'' u := by
        rw [totDiffAll_sub]
        have h1 := congrArg (totCast hpq'') hdx0_eq
        rw [totCast_add] at h1
        have hcc : totCast hpq'' (totCast hpq''.symm (totDiffAll B (p + q) x0.1)) =
            totDiffAll B (p + q) x0.1 :=
          totCast_totCast hpq''.symm hpq'' _
        rw [hcc] at h1
        have hv_d : totCast hpq'' (totDiff B (p'' + q'') v) = totDiffAll B (p + q) v0 := by
          have := totCast_totDiffAll (B := B) (by omega : p'' + q'' + 1 = p + q) v
          rw [← this]
          rfl
        rw [h1, hv_d]; abel
      let x : SpecZ B (r + 1) p q :=
        ⟨x0.1 - v0,
          inFilt_sub x0.2.1 (inFilt_mono (by omega) hv0_filt),
          Or.inr (by
            rw [hdx0_v0]
            exact totCast_inFilt hpq'' (inFilt_mono (by omega) hu))⟩
      refine ⟨Quot.mk _ x, Quot.sound ⟨z' - totMap f (p + q) v0, w',
        inFilt_sub hz' (inFilt_totMap f hv0_filt), inFilt_mono (by omega) hw', ?_⟩⟩
      change totMap f (p + q) (x0.1 - v0) - y.1 = (z' - totMap f (p + q) v0) + totDiff B' (p + q) w'
      rw [totMap_sub]
      have : totMap f (p + q) x0.1 - totMap f (p + q) v0 - y.1 =
          (totMap f (p + q) x0.1 - y.1) - totMap f (p + q) v0 := by abel
      rw [this, hdiff0]
      abel

lemma specMap_bijective_of_two {B B' : BicomplexData}
    (hB : IsBicomplex B) (hB' : IsBicomplex B')
    (f : BicomplexHom B B')
    (h2 : ∀ p q, Function.Bijective (specMap f 2 p q)) :
    ∀ r p q, 2 ≤ r → Function.Bijective (specMap f r p q) := by
  intro r
  induction r with
  | zero => intro _ _ hr; omega
  | succ r ih =>
    intro p q hr
    by_cases h2r : r = 1
    · subst h2r; exact h2 p q
    · exact specMap_bijective_succ hB hB' f r (by omega) (fun p' q' => ih p' q' (by omega)) p q

/-! ## Section 3: Horizontal Chain Homotopy and Moore Normalization -/

def totHomotopy (B : BicomplexData) (h : ∀ p q, B.obj p q →+ B.obj (p + 1) q)
    (n : Nat) (x : TotObj B n) : TotObj B (n + 1) :=
  fun i =>
    match hi : i.1 with
    | 0 => 0
    | j + 1 =>
      have h1 : n + 1 - (j + 1) = n - j := by omega
      cast (congrArg (B.obj (j + 1)) h1.symm) (h j (n - j) (x ⟨j, by omega⟩))

lemma inFilt_totHomotopy (B : BicomplexData) (h : ∀ p q, B.obj p q →+ B.obj (p + 1) q)
    {n : Nat} {k : Int} {x : TotObj B n} (hx : InFilt B n k x) :
    InFilt B (n + 1) (k + 1) (totHomotopy B h n x) := by
  intro i hi
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero => rfl
  | succ j =>
    unfold totHomotopy
    dsimp only
    have hkj : k < (j : Int) := by dsimp only at hi; omega
    rw [hx ⟨j, by omega⟩ hkj, map_zero, cast_zero (α := B.obj (j + 1)) (by omega)]

lemma specMap_eq_id_of_horiz_homotopy {B : BicomplexData} (e : BicomplexHom B B)
    (h : ∀ p q, B.obj p q →+ B.obj (p + 1) q)
    (h_dv : ∀ p q x, h p q (B.dv p q x) = B.dv (p + 1) q (h p (q + 1) x))
    (h_zero : ∀ q x, x - e.toFun 0 q x = B.dh 0 q (h 0 q x))
    (h_succ : ∀ p q x, x - e.toFun (p + 1) q x =
      B.dh (p + 1) q (h (p + 1) q x) + h p q (B.dh p q x))
    (p q : Nat) : specMap e 2 p q = id := by
  funext s
  refine Quot.inductionOn s fun x => ?_
  symm
  apply Quot.sound
  by_cases hpq0 : p + q = 0
  · refine ⟨0, totHomotopy B h (p + q) x.1, inFilt_zero _ _ _,
      inFilt_mono (by omega) (inFilt_totHomotopy B h x.2.1), ?_⟩
    rw [zero_add]
    funext i
    rcases i with ⟨iv, hiv⟩
    have hi0 : iv = 0 := by omega
    subst hi0
    change x.1 ⟨0, _⟩ - e.toFun 0 (p + q - 0) (x.1 ⟨0, _⟩) =
      B.dh 0 (p + q - 0) (cast _ (totHomotopy B h (p + q) x.1 ⟨1, _⟩)) +
        altSign 0 • B.dv 0 (p + q - 0) (cast _ (totHomotopy B h (p + q) x.1 ⟨0, _⟩))
    have h0 : totHomotopy B h (p + q) x.1 ⟨0, by omega⟩ = 0 := rfl
    rw [h0, cast_zero (α := B.obj 0) (by dsimp only; omega), map_zero, zsmul_zero, add_zero]
    have h1 : cast (congrArg (B.obj 1) (by omega : p + q + 1 - 1 = p + q - 0))
        (totHomotopy B h (p + q) x.1 ⟨1, by omega⟩) = h 0 (p + q - 0) (x.1 ⟨0, by omega⟩) := by
      unfold totHomotopy; dsimp only; exact cast_cast_eq (h1 := by omega) (h2 := by omega) _
    rw [h1]
    exact h_zero (p + q - 0) (x.1 ⟨0, by omega⟩)
  · obtain ⟨m, hm⟩ : ∃ m, p + q = m + 1 := ⟨p + q - 1, by omega⟩
    let z : TotObj B (p + q) :=
      totCast hm.symm (totHomotopy B h m (totCast (by omega : p + q - 1 = m) (totDiffAll B (p + q) x.1)))
    have hz_filt : InFilt B (p + q) ((p : Int) - 1) z := by
      have hdx : InFilt B (p + q - 1) ((p : Int) - 2) (totDiffAll B (p + q) x.1) :=
        x.2.2.resolve_left hpq0
      have h1 : InFilt B m ((p : Int) - 2) (totCast (by omega) (totDiffAll B (p + q) x.1)) :=
        totCast_inFilt (by omega) hdx
      have h2 := inFilt_totHomotopy B h h1
      exact totCast_inFilt hm.symm (inFilt_mono (by omega) h2)
    refine ⟨z, totHomotopy B h (p + q) x.1, hz_filt,
      inFilt_mono (by omega) (inFilt_totHomotopy B h x.2.1), ?_⟩
    -- Prove x.1 - totMap e (p+q) x.1 = z + totDiff B (p+q) (totHomotopy B h (p+q) x.1)
    have hmain : ∀ (y : TotObj B (m + 1)),
        y - totMap e (m + 1) y =
          totHomotopy B h m (totDiff B m y) + totDiff B (m + 1) (totHomotopy B h (m + 1) y) := by
      intro y
      funext i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
        change y ⟨0, _⟩ - e.toFun 0 (m + 1 - 0) (y ⟨0, _⟩) =
          totHomotopy B h m (totDiff B m y) ⟨0, _⟩ +
          (B.dh 0 (m + 1 - 0) (cast _ (totHomotopy B h (m + 1) y ⟨1, _⟩)) +
           altSign 0 • B.dv 0 (m + 1 - 0) (cast _ (totHomotopy B h (m + 1) y ⟨0, _⟩)))
        have h00 : totHomotopy B h m (totDiff B m y) ⟨0, by omega⟩ = 0 := rfl
        have h01 : totHomotopy B h (m + 1) y ⟨0, by omega⟩ = 0 := rfl
        rw [h00, h01, zero_add, cast_zero (α := B.obj 0) (by dsimp only; omega), map_zero, zsmul_zero, add_zero]
        have h1 : cast (congrArg (B.obj 1) (by omega : m + 1 + 1 - 1 = m + 1 - 0))
            (totHomotopy B h (m + 1) y ⟨1, by omega⟩) = h 0 (m + 1 - 0) (y ⟨0, by omega⟩) := by
          unfold totHomotopy; dsimp only; exact cast_cast_eq (h1 := by omega) (h2 := by omega) _
        rw [h1]
        exact h_zero (m + 1 - 0) (y ⟨0, by omega⟩)
      | succ j =>
        change y ⟨j + 1, _⟩ - e.toFun (j + 1) (m + 1 - (j + 1)) (y ⟨j + 1, _⟩) =
          totHomotopy B h m (totDiff B m y) ⟨j + 1, _⟩ +
          (B.dh (j + 1) (m + 1 - (j + 1)) (cast _ (totHomotopy B h (m + 1) y ⟨j + 2, _⟩)) +
           altSign (j + 1) • B.dv (j + 1) (m + 1 - (j + 1)) (cast _ (totHomotopy B h (m + 1) y ⟨j + 1, _⟩)))
        have hterm1 : totHomotopy B h m (totDiff B m y) ⟨j + 1, hiv⟩ =
            h j (m + 1 - (j + 1)) (B.dh j (m + 1 - (j + 1)) (y ⟨j + 1, hiv⟩)) +
            altSign j • B.dv (j + 1) (m + 1 - (j + 1))
              (h j (m + 1 - (j + 1) + 1) (cast (congrArg (B.obj j) (by omega : m + 1 - j = m + 1 - (j + 1) + 1)) (y ⟨j, by omega⟩))) := by
          unfold totHomotopy totDiff
          dsimp only
          have hq1 : m - j = m + 1 - (j + 1) := by omega
          have hq2 : m - j + 1 = m + 1 - (j + 1) + 1 := by omega
          rw [map_add, map_zsmul, h_dv, cast_add hq1, cast_zsmul hq1]
          rw [cast_map_hom (h j) hq1, cast_map_hom (B.dh j) hq1, cast_cast_eq (h1 := by dsimp only; omega) (h2 := hq1)]
          rw [cast_map_hom (B.dv (j + 1)) hq1, cast_map_hom (h j) hq2, cast_cast_eq (h1 := by dsimp only; omega) (h2 := hq2)]
          rfl
        have hterm2 : cast (congrArg (B.obj (j + 2)) (by omega : m + 1 + 1 - (j + 2) = m + 1 - (j + 1)))
            (totHomotopy B h (m + 1) y ⟨j + 2, by omega⟩) =
            h (j + 1) (m + 1 - (j + 1)) (y ⟨j + 1, hiv⟩) := by
          unfold totHomotopy; dsimp only; exact cast_cast_eq (h1 := by omega) (h2 := by omega) _
        have hterm3 : cast (congrArg (B.obj (j + 1)) (by omega : m + 1 + 1 - (j + 1) = m + 1 - (j + 1) + 1))
            (totHomotopy B h (m + 1) y ⟨j + 1, by omega⟩) =
            h j (m + 1 - (j + 1) + 1) (cast (congrArg (B.obj j) (by omega : m + 1 - j = m + 1 - (j + 1) + 1)) (y ⟨j, by omega⟩)) := by
          unfold totHomotopy; dsimp only
          have hc : cast (congrArg (B.obj (j + 1)) (by omega : m + 1 + 1 - (j + 1) = m + 1 - (j + 1) + 1))
              (cast (congrArg (B.obj (j + 1)) (by omega : m + 1 - j = m + 1 + 1 - (j + 1))) (h j (m + 1 - j) (y ⟨j, by omega⟩))) =
              cast (congrArg (B.obj (j + 1)) (by omega : m + 1 - j = m + 1 - (j + 1) + 1)) (h j (m + 1 - j) (y ⟨j, by omega⟩)) :=
            cast_cast_eq (h1 := by omega) (h2 := by omega) _
          rw [hc]
          exact cast_map_hom (h j) (by omega : m + 1 - j = m + 1 - (j + 1) + 1) (y ⟨j, by omega⟩)
        rw [hterm1, hterm2, hterm3, altSign_succ, neg_smul, h_succ j (m + 1 - (j + 1)) (y ⟨j + 1, hiv⟩)]
        abel
    have hinst := congrArg (totCast hm.symm) (hmain (totCast hm x.1))
    rw [totCast_sub, totCast_add, ← totCast_totMap, totCast_totDiff] at hinst
    have hcc1 : totCast hm.symm (totCast hm x.1) = x.1 := totCast_totCast hm hm.symm x.1
    rw [hcc1] at hinst
    have hcc2 : totCast (congrArg (· + 1) hm.symm) (totHomotopy B h (m + 1) (totCast hm x.1)) =
        totHomotopy B h (p + q) x.1 := by
      have : ∀ (n : Nat) (hn : n = m + 1) (y : TotObj B n),
          totCast (congrArg (· + 1) hn.symm) (totHomotopy B h (m + 1) (totCast hn y)) = totHomotopy B h n y := by
        intro n hn y; subst hn; rfl
      exact this (p + q) hm x.1
    rw [hcc2] at hinst
    have hz_eq : totCast hm.symm (totHomotopy B h m (totDiff B m (totCast hm x.1))) = z := by
      have : ∀ (n : Nat) (hn : n = m + 1) (y : TotObj B n),
          totCast hn.symm (totHomotopy B h m (totDiff B m (totCast hn y))) =
            totCast hn.symm (totHomotopy B h m (totCast (by omega : n - 1 = m) (totDiffAll B n y))) := by
        intro n hn y; subst hn; rfl
      exact this (p + q) hm x.1
    rw [hz_eq] at hinst
    have hcc_e : totCast hm.symm (totCast hm (totMap e (p + q) x.1)) = totMap e (p + q) x.1 :=
      totCast_totCast hm hm.symm (totMap e (p + q) x.1)
    rw [hcc_e] at hinst
    exact hinst

-- Moore normalization projection and homotopy for a SimplicialCh

def projStep (X : SimplicialCh) (k : Nat) : (p q : Nat) → X.obj p q →+ X.obj p q
  | 0, q => AddMonoidHom.id (X.obj 0 q)
  | p + 1, q =>
    if h : k < p + 1 then
      AddMonoidHom.id (X.obj (p + 1) q) -
        (X.s p q ⟨k, h⟩).comp (X.d p q ⟨k, by omega⟩)
    else
      AddMonoidHom.id (X.obj (p + 1) q)

lemma projStep_of_le (X : SimplicialCh) {k p : Nat} (h : p ≤ k) (q : Nat) (x : X.obj p q) :
    projStep X k p q x = x := by
  cases p with
  | zero => rfl
  | succ p =>
    simp only [projStep, dif_neg (by omega : ¬ k < p + 1)]
    rfl

lemma projStep_of_lt (X : SimplicialCh) {k p : Nat} (h : k < p + 1) (q : Nat) (x : X.obj (p + 1) q) :
    projStep X k (p + 1) q x = x - X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ x) := by
  simp only [projStep, dif_pos h]
  rfl

lemma projStep_dv (X : SimplicialCh) (k p q : Nat) (x : X.obj p (q + 1)) :
    projStep X k p q (X.dv p q x) = X.dv p q (projStep X k p (q + 1) x) := by
  cases p with
  | zero =>
    rw [projStep_of_le X (by omega), projStep_of_le X (by omega)]
  | succ p =>
    by_cases h : k < p + 1
    · rw [projStep_of_lt X h, projStep_of_lt X h, map_sub, X.d_dv, X.s_dv]
    · rw [projStep_of_le X (by omega), projStep_of_le X (by omega)]

lemma projStep_d_lt (X : SimplicialCh) {k p i : Nat} (hik : i < k) (hkp : k < p + 1) (q : Nat)
    (x : X.obj (p + 1) q) (hx : X.d p q ⟨i, by omega⟩ x = 0) :
    X.d p q ⟨i, by omega⟩ (projStep X k (p + 1) q x) = 0 := by
  rw [projStep_of_lt X hkp, map_sub, hx, zero_sub, neg_eq_zero]
  cases p with
  | zero => omega
  | succ p =>
    rw [X.d_s_lt p q ⟨i, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega)]
    rw [X.d_d p q ⟨i, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega)]
    have : X.d (p + 1) q ⟨i, by omega⟩ x = 0 := hx
    rw [this, map_zero, map_zero]

lemma projStep_d_eq (X : SimplicialCh) {k p : Nat} (hkp : k < p + 1) (q : Nat)
    (x : X.obj (p + 1) q) :
    X.d p q ⟨k, by omega⟩ (projStep X k (p + 1) q x) = 0 := by
  rw [projStep_of_lt X hkp, map_sub]
  have h := X.d_s_eq p q ⟨k, hkp⟩ (X.d p q ⟨k, by omega⟩ x)
  rw [h, sub_self]

lemma projStep_comm_dh (X : SimplicialCh) (k p q : Nat) (x : X.obj (p + 1) q)
    (hx : ∀ (i : Nat), i < k → (hi : i < p + 1) → X.d p q ⟨i, by omega⟩ x = 0) :
    projStep X k p q (unnormDh X.toSemisimplicialCh p q x) =
      unnormDh X.toSemisimplicialCh p q (projStep X k (p + 1) q x) := by
  by_cases hkp : k < p
  · cases p with
    | zero => omega
    | succ p =>
      rw [projStep_of_lt X (by omega), projStep_of_lt X (by omega)]
      change (unnormDh X.toSemisimplicialCh (p + 1) q x) -
        X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (unnormDh X.toSemisimplicialCh (p + 1) q x)) =
        unnormDh X.toSemisimplicialCh (p + 1) q
          (x - X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x))
      rw [map_sub]
      congr 1
      change X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩
          (∑ i : Fin (p + 3), altSign i.1 • X.d (p + 1) q i x)) =
        ∑ i : Fin (p + 3), altSign i.1 •
          X.d (p + 1) q i (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x))
      rw [map_sum, map_sum]
      have hterm_lhs :
          (∑ i : Fin (p + 3), X.s p q ⟨k, by omega⟩
            (X.d p q ⟨k, by omega⟩ (altSign i.1 • X.d (p + 1) q i x))) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
            altSign i.1 • X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (X.d (p + 1) q i x)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p + 3) => k + 1 < i.1)]
        have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
            X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (altSign i.1 • X.d (p + 1) q i x))) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
            altSign i.1 • X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (X.d (p + 1) q i x)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul]
        rw [h1]
        have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => ¬ k + 1 < i.1),
            X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (altSign i.1 • X.d (p + 1) q i x))) = 0 := by
          let fk : Fin (p + 3) := ⟨k, by omega⟩
          let fk1 : Fin (p + 3) := ⟨k + 1, by omega⟩
          have hpair : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => ¬ k + 1 < i.1),
              X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (altSign i.1 • X.d (p + 1) q i x))) =
            X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (altSign fk.1 • X.d (p + 1) q fk x)) +
            X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (altSign fk1.1 • X.d (p + 1) q fk1 x)) := by
            rw [← Finset.sum_pair (f := fun i : Fin (p + 3) => X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (altSign i.1 • X.d (p + 1) q i x)))
              (by intro h; have := congrArg Fin.val h; dsimp only [fk, fk1] at this; omega : fk ≠ fk1)]
            symm
            refine Finset.sum_subset (by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hi with rfl | rfl <;> dsimp only [fk, fk1] <;> omega) ?_
            intro i hi hni
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
            have hilt : i.1 < k := by
              have hne1 : i.1 ≠ k := fun h => hni.1 (Fin.ext h)
              have hne2 : i.1 ≠ k + 1 := fun h => hni.2 (Fin.ext h)
              omega
            have hi_eq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
            rw [hi_eq, hx i.1 hilt (by omega), zsmul_zero, map_zero, map_zero]
          rw [hpair, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
          have hdd : X.d p q ⟨k, by omega⟩ (X.d (p + 1) q fk1 x) =
              X.d p q ⟨k, by omega⟩ (X.d (p + 1) q fk x) := by
            exact X.d_d p q ⟨k, by omega⟩ fk1 (by dsimp only [fk1]; omega) x
          rw [hdd, ← add_smul]
          change (altSign k + altSign (k + 1)) • _ = 0
          rw [altSign_add_succ, zero_zsmul]
        rw [h2, add_zero]
      have hterm_rhs :
          (∑ i : Fin (p + 3), altSign i.1 •
            X.d (p + 1) q i (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x))) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
            altSign i.1 • X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (X.d (p + 1) q i x)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p + 3) => k + 1 < i.1)]
        have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
            altSign i.1 • X.d (p + 1) q i (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x))) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
            altSign i.1 • X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ (X.d (p + 1) q i x)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [X.d_s_gt p q i ⟨k, by omega⟩ (by dsimp only; omega)]
          rw [← X.d_d p q ⟨k, by omega⟩ i (by dsimp only; omega) x]
        rw [h1]
        have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => ¬ k + 1 < i.1),
            altSign i.1 • X.d (p + 1) q i (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x))) = 0 := by
          let fk : Fin (p + 3) := ⟨k, by omega⟩
          let fk1 : Fin (p + 3) := ⟨k + 1, by omega⟩
          have hpair : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => ¬ k + 1 < i.1),
              altSign i.1 • X.d (p + 1) q i (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x))) =
            altSign fk.1 • X.d (p + 1) q fk (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x)) +
            altSign fk1.1 • X.d (p + 1) q fk1 (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x)) := by
            rw [← Finset.sum_pair (f := fun i : Fin (p + 3) => altSign i.1 • X.d (p + 1) q i (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x)))
              (by intro h; have := congrArg Fin.val h; dsimp only [fk, fk1] at this; omega : fk ≠ fk1)]
            symm
            refine Finset.sum_subset (by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hi with rfl | rfl <;> dsimp only [fk, fk1] <;> omega) ?_
            intro i hi hni
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
            have hilt : i.1 < k := by
              have hne1 : i.1 ≠ k := fun h => hni.1 (Fin.ext h)
              have hne2 : i.1 ≠ k + 1 := fun h => hni.2 (Fin.ext h)
              omega
            rw [X.d_s_lt p q i ⟨k, by omega⟩ (by dsimp only; omega)]
            rw [X.d_d p q ⟨i.1, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega)]
            rw [hx i.1 hilt (by omega), map_zero, map_zero, zsmul_zero]
          rw [hpair]
          have hd1 := X.d_s_eq (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x)
          have hd2 := X.d_s_succ (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x)
          change altSign k • X.d (p + 1) q ⟨k, by omega⟩ (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x)) +
            altSign (k + 1) • X.d (p + 1) q ⟨k + 1, by omega⟩ (X.s (p + 1) q ⟨k, by omega⟩ (X.d (p + 1) q ⟨k, by omega⟩ x)) = 0
          rw [hd1, hd2, ← add_smul, altSign_add_succ, zero_zsmul]
        rw [h2, add_zero]
      rw [hterm_lhs, hterm_rhs]
  · by_cases hkeq : k = p
    · subst hkeq
      rw [projStep_of_le X (by omega), projStep_of_lt X (by omega), map_sub]
      suffices h0 : unnormDh X.toSemisimplicialCh k q (X.s k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x)) = 0 by
        rw [h0, sub_zero]
      change ∑ i : Fin (k + 2), altSign i.1 •
        X.d k q i (X.s k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x)) = 0
      let fk : Fin (k + 2) := ⟨k, by omega⟩
      let fk1 : Fin (k + 2) := ⟨k + 1, by omega⟩
      have hpair : (∑ i : Fin (k + 2), altSign i.1 •
          X.d k q i (X.s k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x))) =
        altSign fk.1 • X.d k q fk (X.s k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x)) +
        altSign fk1.1 • X.d k q fk1 (X.s k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x)) := by
        rw [← Finset.sum_pair (f := fun i : Fin (k + 2) => altSign i.1 • X.d k q i (X.s k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x)))
          (by intro h; have := congrArg Fin.val h; dsimp only [fk, fk1] at this; omega : fk ≠ fk1)]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hni
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        have hilt : i.1 < k := by
          have := i.2
          have hne1 : i.1 ≠ k := fun h => hni.1 (Fin.ext h)
          have hne2 : i.1 ≠ k + 1 := fun h => hni.2 (Fin.ext h)
          omega
        cases k with
        | zero => omega
        | succ k' =>
          rw [X.d_s_lt k' q i ⟨k' + 1, by omega⟩ (by dsimp only; omega)]
          rw [X.d_d k' q ⟨i.1, by omega⟩ ⟨k' + 1, by omega⟩ (by dsimp only; omega)]
          rw [hx i.1 hilt (by omega), map_zero, map_zero, zsmul_zero]
      rw [hpair]
      have hd1 := X.d_s_eq k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x)
      have hd2 := X.d_s_succ k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x)
      change altSign k • X.d k q ⟨k, by omega⟩ (X.s k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x)) +
        altSign (k + 1) • X.d k q ⟨k + 1, by omega⟩ (X.s k q ⟨k, by omega⟩ (X.d k q ⟨k, by omega⟩ x)) = 0
      rw [hd1, hd2, ← add_smul, altSign_add_succ, zero_zsmul]
    · rw [projStep_of_le X (by omega), projStep_of_le X (by omega)]

def projIter (X : SimplicialCh) : (k p q : Nat) → X.obj p q →+ X.obj p q
  | 0, p, q => AddMonoidHom.id (X.obj p q)
  | k + 1, p, q => (projStep X k p q).comp (projIter X k p q)

lemma projIter_dv (X : SimplicialCh) (k p q : Nat) (x : X.obj p (q + 1)) :
    projIter X k p q (X.dv p q x) = X.dv p q (projIter X k p (q + 1) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change projStep X k p q (projIter X k p q (X.dv p q x)) =
      X.dv p q (projStep X k p (q + 1) (projIter X k p (q + 1) x))
    rw [ih, projStep_dv]

lemma projIter_of_le (X : SimplicialCh) {k p : Nat} (h : p ≤ k) (q : Nat) (x : X.obj p q) :
    projIter X (k + 1) p q x = projIter X k p q x := by
  change projStep X k p q (projIter X k p q x) = projIter X k p q x
  exact projStep_of_le X h q _

lemma projIter_ker (X : SimplicialCh) (k p q : Nat) (x : X.obj (p + 1) q) :
    ∀ (i : Nat), i < k → (hi : i < p + 1) → X.d p q ⟨i, by omega⟩ (projIter X k (p + 1) q x) = 0 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi hip
    change X.d p q ⟨i, by omega⟩ (projStep X k (p + 1) q (projIter X k (p + 1) q x)) = 0
    by_cases hik : i < k
    · by_cases hkp : k < p + 1
      · exact projStep_d_lt X hik hkp q _ (ih i hik hip)
      · rw [projStep_of_le X (by omega)]
        exact ih i hik hip
    · have hieq : i = k := by omega
      subst hieq
      exact projStep_d_eq X hip q _

lemma projIter_comm_dh (X : SimplicialCh) (k p q : Nat) (x : X.obj (p + 1) q) :
    projIter X k p q (unnormDh X.toSemisimplicialCh p q x) =
      unnormDh X.toSemisimplicialCh p q (projIter X k (p + 1) q x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change projStep X k p q (projIter X k p q (unnormDh X.toSemisimplicialCh p q x)) =
      unnormDh X.toSemisimplicialCh p q (projStep X k (p + 1) q (projIter X k (p + 1) q x))
    rw [ih]
    exact projStep_comm_dh X k p q _ (projIter_ker X k p q x)

lemma projIter_norm (X : SimplicialCh) (k p q : Nat) (x : NormObj X.toSemisimplicialCh p q) :
    projIter X k p q (normInclFun X.toSemisimplicialCh p q x) =
      normInclFun X.toSemisimplicialCh p q x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change projStep X k p q (projIter X k p q (normInclFun X.toSemisimplicialCh p q x)) =
      normInclFun X.toSemisimplicialCh p q x
    rw [ih]
    cases p with
    | zero => exact projStep_of_le X (by omega) q _
    | succ p =>
      by_cases hkp : k < p + 1
      · rw [projStep_of_lt X hkp]
        change x.1 - X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ x.1) = x.1
        rw [x.2 ⟨k, hkp⟩, map_zero, sub_zero]
      · exact projStep_of_le X (by omega) q _

lemma projStep_s_lt (X : SimplicialCh) {k p : Nat} (j : Fin (p + 1)) (hkj : k < j.1) (q : Nat)
    (x : X.obj p q) :
    projStep X k (p + 1) q (X.s p q j x) = X.s p q j (projStep X k p q x) := by
  cases p with
  | zero => have := j.2; omega
  | succ p =>
    rw [projStep_of_lt X (by have := j.2; omega), projStep_of_lt X (by have := j.2; omega)]
    rw [map_sub, X.d_s_lt p q ⟨k, by omega⟩ j (by dsimp only; omega)]
    have hss := X.s_s p q ⟨k, by omega⟩ ⟨j.1 - 1, by have := j.2; omega⟩ (by dsimp only; omega)
      (X.d p q ⟨k, by omega⟩ x)
    have hj_eq : (⟨(⟨j.1 - 1, by have := j.2; omega⟩ : Fin (p + 1)).1 + 1, by have := j.2; omega⟩ : Fin (p + 2)) = j :=
      Fin.ext (by dsimp only; omega)
    rw [hj_eq] at hss
    rw [hss]

lemma projIter_s_le (X : SimplicialCh) {k p : Nat} (j : Fin (p + 1)) (hkj : k ≤ j.1) (q : Nat)
    (x : X.obj p q) :
    projIter X k (p + 1) q (X.s p q j x) = X.s p q j (projIter X k p q x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change projStep X k (p + 1) q (projIter X k (p + 1) q (X.s p q j x)) =
      X.s p q j (projStep X k p q (projIter X k p q x))
    rw [ih (by omega), projStep_s_lt X j (by omega)]

lemma projIter_s_zero (X : SimplicialCh) {k p : Nat} (j : Fin (p + 1)) (hjk : j.1 < k) (q : Nat)
    (x : X.obj p q) :
    projIter X k (p + 1) q (X.s p q j x) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    change projStep X k (p + 1) q (projIter X k (p + 1) q (X.s p q j x)) = 0
    by_cases hlt : j.1 < k
    · rw [ih hlt, map_zero]
    · have heq : k = j.1 := by omega
      subst heq
      rw [projIter_s_le X j (le_refl j.1), projStep_of_lt X (by have := j.2; omega)]
      have hjeq : (⟨j.1, by have := j.2; omega⟩ : Fin (p + 1)) = j := Fin.ext rfl
      rw [hjeq, X.d_s_eq, sub_self]

def normProjFun (X : SimplicialCh) :
    (p q : Nat) → X.obj p q →+ NormObj X.toSemisimplicialCh p q
  | 0, q => AddMonoidHom.id (X.obj 0 q)
  | p + 1, q =>
    { toFun := fun x =>
        ⟨projIter X (p + 1) (p + 1) q x, fun i => projIter_ker X (p + 1) p q x i.1 i.2 i.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }

def normProj (X : SimplicialCh) :
    BicomplexHom (unnormBicomplex X.toSemisimplicialCh) (normBicomplex X.toSemisimplicialCh) where
  toFun := normProjFun X
  comm_dv p q x := by
    cases p with
    | zero => rfl
    | succ p => exact Subtype.ext (projIter_dv X (p + 1) (p + 1) q x)
  comm_dh p q x := by
    have hinj : ∀ a b : NormObj X.toSemisimplicialCh p q,
        normInclFun X.toSemisimplicialCh p q a = normInclFun X.toSemisimplicialCh p q b → a = b := by
      cases p with
      | zero => intro a b h; exact h
      | succ p => intro a b h; exact Subtype.ext h
    apply hinj
    have hcd := (normIncl X.toSemisimplicialCh).comm_dh p q (normProjFun X (p + 1) q x)
    refine Eq.trans ?_ hcd.symm
    change normInclFun X.toSemisimplicialCh p q (normProjFun X p q (unnormDh X.toSemisimplicialCh p q x)) =
      unnormDh X.toSemisimplicialCh p q (projIter X (p + 1) (p + 1) q x)
    rw [← projIter_comm_dh X (p + 1) p q x, projIter_of_le X (le_refl p)]
    cases p with
    | zero => rfl
    | succ p => rfl

lemma normProj_comp_normIncl (X : SimplicialCh) (p q : Nat)
    (x : NormObj X.toSemisimplicialCh p q) :
    (normProj X).toFun p q ((normIncl X.toSemisimplicialCh).toFun p q x) = x := by
  cases p with
  | zero => rfl
  | succ p => exact Subtype.ext (projIter_norm X (p + 1) (p + 1) q x)

def mooreHomotopyStep (X : SimplicialCh) (k p q : Nat) : X.obj p q →+ X.obj (p + 1) q :=
  if h : k ≤ p then
    { toFun := fun x => altSign k • X.s p q ⟨k, by omega⟩ x
      map_zero' := by rw [map_zero, zsmul_zero]
      map_add' := fun a b => by rw [map_add, zsmul_add] }
  else
    0

lemma mooreHomotopyStep_dv (X : SimplicialCh) (k p q : Nat) (x : X.obj p (q + 1)) :
    mooreHomotopyStep X k p q (X.dv p q x) =
      X.dv (p + 1) q (mooreHomotopyStep X k p (q + 1) x) := by
  unfold mooreHomotopyStep
  split_ifs with h
  · change altSign k • X.s p q ⟨k, by omega⟩ (X.dv p q x) = X.dv (p + 1) q (altSign k • X.s p (q + 1) ⟨k, by omega⟩ x)
    rw [X.s_dv, map_zsmul]
  · change 0 = X.dv (p + 1) q 0; rw [map_zero]

lemma mooreHomotopyStep_zero (X : SimplicialCh) (k q : Nat) (x : X.obj 0 q) :
    x - projStep X k 0 q x =
      unnormDh X.toSemisimplicialCh 0 q (mooreHomotopyStep X k 0 q x) := by
  rw [projStep_of_le X (by omega), sub_self]
  unfold mooreHomotopyStep
  split_ifs with h
  · have hk0 : k = 0 := by omega
    subst hk0
    change 0 = ∑ i : Fin 2, altSign i.1 • X.d 0 q i (altSign 0 • X.s 0 q ⟨0, by omega⟩ x)
    rw [Fin.sum_univ_two]
    change 0 = altSign 0 • X.d 0 q ⟨0, by omega⟩ (altSign 0 • X.s 0 q ⟨0, by omega⟩ x) +
      altSign 1 • X.d 0 q ⟨1, by omega⟩ (altSign 0 • X.s 0 q ⟨0, by omega⟩ x)
    have h1 := X.d_s_eq 0 q ⟨0, by omega⟩ x
    have h2 := X.d_s_succ 0 q ⟨0, by omega⟩ x
    rw [map_zsmul, map_zsmul, h1, h2, ← add_smul, altSign_add_succ, zero_zsmul]
  · change 0 = unnormDh X.toSemisimplicialCh 0 q 0; rw [map_zero]

lemma mooreHomotopyStep_succ (X : SimplicialCh) (k p q : Nat) (x : X.obj (p + 1) q)
    (hx : ∀ (i : Nat), i < k → (hi : i < p + 1) → X.d p q ⟨i, by omega⟩ x = 0) :
    x - projStep X k (p + 1) q x =
      unnormDh X.toSemisimplicialCh (p + 1) q (mooreHomotopyStep X k (p + 1) q x) +
      mooreHomotopyStep X k p q (unnormDh X.toSemisimplicialCh p q x) := by
  by_cases hkp : k < p + 1
  · rw [projStep_of_lt X hkp, sub_sub_cancel]
    unfold mooreHomotopyStep
    rw [dif_pos (by omega : k ≤ p + 1), dif_pos (by omega : k ≤ p)]
    change X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ x) =
      (∑ i : Fin (p + 3), altSign i.1 • X.d (p + 1) q i (altSign k • X.s (p + 1) q ⟨k, by omega⟩ x)) +
      altSign k • X.s p q ⟨k, by omega⟩ (∑ j : Fin (p + 2), altSign j.1 • X.d p q j x)
    have hsum1 :
        (∑ i : Fin (p + 3), altSign i.1 • X.d (p + 1) q i (altSign k • X.s (p + 1) q ⟨k, by omega⟩ x)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
          (altSign i.1 * altSign k) • X.s p q ⟨k, by omega⟩ (X.d p q ⟨i.1 - 1, by omega⟩ x) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p + 3) => k + 1 < i.1)]
      have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
          altSign i.1 • X.d (p + 1) q i (altSign k • X.s (p + 1) q ⟨k, by omega⟩ x)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
          (altSign i.1 * altSign k) • X.s p q ⟨k, by omega⟩ (X.d p q ⟨i.1 - 1, by omega⟩ x) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [map_zsmul, smul_smul, X.d_s_gt p q i ⟨k, by omega⟩ (by dsimp only; omega)]
      rw [h1]
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => ¬ k + 1 < i.1),
          altSign i.1 • X.d (p + 1) q i (altSign k • X.s (p + 1) q ⟨k, by omega⟩ x)) = 0 := by
        let fk : Fin (p + 3) := ⟨k, by omega⟩
        let fk1 : Fin (p + 3) := ⟨k + 1, by omega⟩
        have hpair : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => ¬ k + 1 < i.1),
            altSign i.1 • X.d (p + 1) q i (altSign k • X.s (p + 1) q ⟨k, by omega⟩ x)) =
          altSign fk.1 • X.d (p + 1) q fk (altSign k • X.s (p + 1) q ⟨k, by omega⟩ x) +
          altSign fk1.1 • X.d (p + 1) q fk1 (altSign k • X.s (p + 1) q ⟨k, by omega⟩ x) := by
          rw [← Finset.sum_pair (f := fun i : Fin (p + 3) => altSign i.1 • X.d (p + 1) q i (altSign k • X.s (p + 1) q ⟨k, by omega⟩ x))
            (by intro h; have := congrArg Fin.val h; dsimp only [fk, fk1] at this; omega : fk ≠ fk1)]
          symm
          refine Finset.sum_subset (by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hi with rfl | rfl <;> dsimp only [fk, fk1] <;> omega) ?_
          intro i hi hni
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
          have hilt : i.1 < k := by
            have hne1 : i.1 ≠ k := fun h => hni.1 (Fin.ext h)
            have hne2 : i.1 ≠ k + 1 := fun h => hni.2 (Fin.ext h)
            omega
          rw [map_zsmul, X.d_s_lt p q i ⟨k, by omega⟩ (by dsimp only; omega),
            hx i.1 hilt (by omega), map_zero, zsmul_zero, zsmul_zero]
        rw [hpair, map_zsmul, map_zsmul]
        have hd1 := X.d_s_eq (p + 1) q ⟨k, by omega⟩ x
        have hd2 := X.d_s_succ (p + 1) q ⟨k, by omega⟩ x
        change altSign k • altSign k • X.d (p + 1) q ⟨k, by omega⟩ (X.s (p + 1) q ⟨k, by omega⟩ x) +
          altSign (k + 1) • altSign k • X.d (p + 1) q ⟨k + 1, by omega⟩ (X.s (p + 1) q ⟨k, by omega⟩ x) = 0
        rw [hd1, hd2, ← add_smul, altSign_add_succ, zero_zsmul]
      rw [h2, add_zero]
    have hsum2 :
        altSign k • X.s p q ⟨k, by omega⟩ (∑ j : Fin (p + 2), altSign j.1 • X.d p q j x) =
        X.s p q ⟨k, by omega⟩ (X.d p q ⟨k, by omega⟩ x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 2) => k < j.1),
          (altSign k * altSign j.1) • X.s p q ⟨k, by omega⟩ (X.d p q j x) := by
      rw [map_sum, Finset.smul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (p + 2) => k < j.1)]
      rw [add_comm (∑ j ∈ Finset.univ.filter (fun j : Fin (p + 2) => k < j.1), _)]
      congr 1
      · let fk : Fin (p + 2) := ⟨k, by omega⟩
        rw [Finset.sum_eq_single fk]
        · rw [map_zsmul, smul_smul, altSign_mul_self, one_zsmul]
        · intro j hj hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjlt : j.1 < k := by
            have hne' : j.1 ≠ k := fun h => hne (Fin.ext h)
            omega
          have hjeq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
          rw [hjeq, hx j.1 hjlt (by omega), zsmul_zero, map_zero, zsmul_zero]
        · intro h; exact False.elim (h (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, fk]; omega))
      · refine Finset.sum_congr rfl fun j _ => by rw [map_zsmul, smul_smul]
    rw [hsum1, hsum2]
    have hcancel :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 3) => k + 1 < i.1),
          (altSign i.1 * altSign k) • X.s p q ⟨k, by omega⟩ (X.d p q ⟨i.1 - 1, by omega⟩ x)) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin (p + 2) => k < j.1),
          (altSign k * altSign j.1) • X.s p q ⟨k, by omega⟩ (X.d p q j x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun i hi => ⟨i.1 - 1, by have := i.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
        ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      · intro a ha b hb heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have := congrArg Fin.val heq; dsimp only at this
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.1 + 1, by have := j.2; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [← neg_smul]
        congr 1
        have hi_eq : i.1 = (i.1 - 1) + 1 := by omega
        conv_lhs => rw [hi_eq, altSign_succ]
        ring
    rw [hcancel]
    abel
  · by_cases hkeq : k = p + 1
    · subst hkeq
      rw [projStep_of_le X (le_refl (p + 1)), sub_self]
      unfold mooreHomotopyStep
      rw [dif_pos (le_refl (p + 1)), dif_neg (by omega : ¬ p + 1 ≤ p)]
      change 0 = (∑ i : Fin (p + 3), altSign i.1 • X.d (p + 1) q i (altSign (p + 1) • X.s (p + 1) q ⟨p + 1, by omega⟩ x)) + 0
      rw [add_zero]
      let fk : Fin (p + 3) := ⟨p + 1, by omega⟩
      let fk1 : Fin (p + 3) := ⟨p + 2, by omega⟩
      symm
      have hpair : (∑ i : Fin (p + 3), altSign i.1 • X.d (p + 1) q i (altSign (p + 1) • X.s (p + 1) q ⟨p + 1, by omega⟩ x)) =
          altSign fk.1 • X.d (p + 1) q fk (altSign (p + 1) • X.s (p + 1) q ⟨p + 1, by omega⟩ x) +
          altSign fk1.1 • X.d (p + 1) q fk1 (altSign (p + 1) • X.s (p + 1) q ⟨p + 1, by omega⟩ x) := by
        rw [← Finset.sum_pair (f := fun i : Fin (p + 3) => altSign i.1 • X.d (p + 1) q i (altSign (p + 1) • X.s (p + 1) q ⟨p + 1, by omega⟩ x))
          (by intro h; have := congrArg Fin.val h; dsimp only [fk, fk1] at this; omega : fk ≠ fk1)]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hni
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        have hilt : i.1 < p + 1 := by
          have := i.2
          have hne1 : i.1 ≠ p + 1 := fun h => hni.1 (Fin.ext h)
          have hne2 : i.1 ≠ p + 2 := fun h => hni.2 (Fin.ext h)
          omega
        rw [map_zsmul, X.d_s_lt p q i ⟨p + 1, by omega⟩ (by dsimp only; omega),
          hx i.1 hilt hilt, map_zero, zsmul_zero, zsmul_zero]
      rw [hpair, map_zsmul, map_zsmul]
      change altSign (p + 1) • altSign (p + 1) • X.d (p + 1) q ⟨p + 1, by omega⟩ (X.s (p + 1) q ⟨p + 1, by omega⟩ x) +
        altSign (p + 2) • altSign (p + 1) • X.d (p + 1) q ⟨p + 2, by omega⟩ (X.s (p + 1) q ⟨p + 1, by omega⟩ x) = 0
      have h1 := X.d_s_eq (p + 1) q ⟨p + 1, by omega⟩ x
      have h2 := X.d_s_succ (p + 1) q ⟨p + 1, by omega⟩ x
      rw [h1, h2, ← add_smul, altSign_add_succ, zero_zsmul]
    · rw [projStep_of_le X (by omega), sub_self]
      unfold mooreHomotopyStep
      rw [dif_neg (by omega : ¬ k ≤ p + 1), dif_neg (by omega : ¬ k ≤ p)]
      change 0 = unnormDh X.toSemisimplicialCh (p + 1) q 0 + 0
      rw [map_zero, add_zero]

def mooreHomotopy (X : SimplicialCh) (p q : Nat) : X.obj p q →+ X.obj (p + 1) q where
  toFun x := ∑ k : Fin (p + 1), mooreHomotopyStep X k.1 p q (projIter X k.1 p q x)
  map_zero' := Finset.sum_eq_zero fun k _ => by rw [map_zero, map_zero]
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [map_add, map_add]

lemma mooreHomotopy_dv (X : SimplicialCh) (p q : Nat) (x : X.obj p (q + 1)) :
    mooreHomotopy X p q (X.dv p q x) = X.dv (p + 1) q (mooreHomotopy X p (q + 1) x) := by
  change (∑ k : Fin (p + 1), mooreHomotopyStep X k.1 p q (projIter X k.1 p q (X.dv p q x))) =
    X.dv (p + 1) q (∑ k : Fin (p + 1), mooreHomotopyStep X k.1 p (q + 1) (projIter X k.1 p (q + 1) x))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [projIter_dv, mooreHomotopyStep_dv]

lemma specMap_normIncl_bijective_two (X : SimplicialCh) (p q : Nat) :
    Function.Bijective (specMap (normIncl X.toSemisimplicialCh) 2 p q) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨specMap (normProj X) 2 p q, ?_, ?_⟩
  · intro e
    have h1 : specMap (bicomplexComp (normProj X) (normIncl X.toSemisimplicialCh)) 2 p q =
        specMap (bicomplexId (normBicomplex X.toSemisimplicialCh)) 2 p q :=
      specMap_congr (normProj_comp_normIncl X) 2 p q
    rw [specMap_comp, specMap_id] at h1
    exact congrFun h1 e
  · intro e
    let E := bicomplexComp (normIncl X.toSemisimplicialCh) (normProj X)
    have hid : specMap E 2 p q = id := by
      refine specMap_eq_id_of_horiz_homotopy E (mooreHomotopy X) (mooreHomotopy_dv X) ?_ ?_ p q
      · intro q' (x : X.obj 0 q')
        change x - x = unnormDh X.toSemisimplicialCh 0 q' (mooreHomotopy X 0 q' x)
        rw [sub_self]
        change 0 = unnormDh X.toSemisimplicialCh 0 q' (∑ k : Fin 1, mooreHomotopyStep X k.1 0 q' (projIter X k.1 0 q' x))
        rw [Fin.sum_univ_one]
        have h0 := mooreHomotopyStep_zero X 0 q' x
        rw [projStep_of_le X (le_refl 0), sub_self] at h0
        exact h0
      · intro p' q' (x : X.obj (p' + 1) q')
        change x - projIter X (p' + 1) (p' + 1) q' x =
          unnormDh X.toSemisimplicialCh (p' + 1) q'
            (∑ k : Fin (p' + 2), mooreHomotopyStep X k.1 (p' + 1) q' (projIter X k.1 (p' + 1) q' x)) +
          ∑ k : Fin (p' + 1), mooreHomotopyStep X k.1 p' q' (projIter X k.1 p' q' (unnormDh X.toSemisimplicialCh p' q' x))
        rw [map_sum]
        have hsum_ext :
            (∑ k : Fin (p' + 1), mooreHomotopyStep X k.1 p' q' (projIter X k.1 p' q' (unnormDh X.toSemisimplicialCh p' q' x))) =
            ∑ k : Fin (p' + 2), mooreHomotopyStep X k.1 p' q' (projIter X k.1 p' q' (unnormDh X.toSemisimplicialCh p' q' x)) := by
          symm
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          have hlast : mooreHomotopyStep X (p' + 1) p' q'
              (projIter X (p' + 1) p' q' (unnormDh X.toSemisimplicialCh p' q' x)) = 0 := by
            unfold mooreHomotopyStep; rw [dif_neg (by omega)]; rfl
          rw [hlast, add_zero]
        rw [hsum_ext, ← Finset.sum_add_distrib]
        have htel :
            (∑ k : Fin (p' + 2),
              (unnormDh X.toSemisimplicialCh (p' + 1) q' (mooreHomotopyStep X k.1 (p' + 1) q' (projIter X k.1 (p' + 1) q' x)) +
               mooreHomotopyStep X k.1 p' q' (projIter X k.1 p' q' (unnormDh X.toSemisimplicialCh p' q' x)))) =
            ∑ k : Fin (p' + 2),
              (projIter X k.1 (p' + 1) q' x - projIter X (k.1 + 1) (p' + 1) q' x) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [projIter_comm_dh X k.1 p' q' x]
          exact (mooreHomotopyStep_succ X k.1 p' q' _ (projIter_ker X k.1 p' q' x)).symm
        rw [htel]
        have hfin_tel : ∀ (n : Nat) (f : Nat → X.obj (p' + 1) q'),
            (∑ k : Fin n, (f k.1 - f (k.1 + 1))) = f 0 - f n := by
          intro n f
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih]
            abel
        rw [hfin_tel (p' + 2) (fun k => projIter X k (p' + 1) q' x)]
        rw [projIter_of_le X (le_refl (p' + 1))]
        rfl
    rw [specMap_comp] at hid
    exact congrFun hid e

lemma specMap_normIncl_bijective (X : SimplicialCh) (r p q : Nat) (hr : 2 ≤ r) :
    Function.Bijective (specMap (normIncl X.toSemisimplicialCh) r p q) :=
  specMap_bijective_of_two (normBicomplex_isBicomplex X.toSemisimplicialCh)
    (unnormBicomplex_isBicomplex X.toSemisimplicialCh)
    (normIncl X.toSemisimplicialCh) (specMap_normIncl_bijective_two X) r p q hr

/-! ## Section 4: Left Kan Extension Lan(X) -/

abbrev Surj (p : Nat) :=
  { σ : (k : Fin (p + 1)) × (Fin (p + 1) → Fin (k.1 + 1)) //
    Monotone σ.2 ∧ Function.Surjective σ.2 }

lemma surj_last_val {p : Nat} (σ : Surj p) : (σ.1.2 ⟨p, by omega⟩).1 = σ.1.1.1 := by
  rcases σ.2.2 ⟨σ.1.1.1, by omega⟩ with ⟨i, hi⟩
  have hle : σ.1.2 i ≤ σ.1.2 ⟨p, by omega⟩ := σ.2.1 (by show i.1 ≤ p; have := i.2; omega)
  have hlt : (σ.1.2 ⟨p, by omega⟩).1 < σ.1.1.1 + 1 := (σ.1.2 ⟨p, by omega⟩).2
  have hi_val : (σ.1.2 i).1 = σ.1.1.1 := congrArg Fin.val hi
  have hle' : (σ.1.2 i).1 ≤ (σ.1.2 ⟨p, by omega⟩).1 := hle
  omega

lemma surj_ext {p : Nat} {σ₁ σ₂ : Surj p} (h : ∀ i, (σ₁.1.2 i).1 = (σ₂.1.2 i).1) :
    σ₁ = σ₂ := by
  have hk : σ₁.1.1 = σ₂.1.1 := by
    apply Fin.ext
    rw [← surj_last_val σ₁, ← surj_last_val σ₂]
    exact h ⟨p, by omega⟩
  cases σ₁ with | mk s1 h1 =>
  cases σ₂ with | mk s2 h2 =>
  cases s1 with | mk k1 f1 =>
  cases s2 with | mk k2 f2 =>
  dsimp only at hk h
  subst hk
  have hf : f1 = f2 := funext fun i => Fin.ext (h i)
  subst hf
  rfl

abbrev idSurj (p : Nat) : Surj p :=
  ⟨⟨⟨p, by omega⟩, id⟩, monotone_id, Function.surjective_id⟩

lemma eq_idSurj_of_k_eq {p : Nat} (σ : Surj p) (hk : σ.1.1.1 = p) : σ = idSurj p := by
  have hinj : Function.Injective σ.1.2 := by
    have hcard : Fintype.card (Fin (p + 1)) = Fintype.card (Fin (σ.1.1.1 + 1)) := by
      simp [hk]
    exact (Fintype.bijective_iff_surjective_and_card σ.1.2).mpr ⟨σ.2.2, hcard⟩ |>.1
  have hstrict : StrictMono σ.1.2 := σ.2.1.strictMono_of_injective hinj
  have hge : ∀ i : Fin (p + 1), i.1 ≤ (σ.1.2 i).1 := by
    intro i
    rcases i with ⟨n, hn⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt : σ.1.2 ⟨n, by omega⟩ < σ.1.2 ⟨n + 1, hn⟩ := hstrict (by show n < n + 1; omega)
      have h1 := ih (by omega)
      have h2 : (σ.1.2 ⟨n, by omega⟩).1 < (σ.1.2 ⟨n + 1, hn⟩).1 := hlt
      dsimp only at h1 ⊢; omega
  have hle : ∀ i : Fin (p + 1), (σ.1.2 i).1 ≤ i.1 := by
    intro i
    have : ∀ d : Nat, d ≤ p → (σ.1.2 ⟨p - d, by omega⟩).1 ≤ p - d := by
      intro d hd
      induction d with
      | zero =>
        have := surj_last_val σ
        omega
      | succ d ih =>
        have hlt : σ.1.2 ⟨p - (d + 1), by omega⟩ < σ.1.2 ⟨p - d, by omega⟩ :=
          hstrict (by show p - (d + 1) < p - d; omega)
        have h1 := ih (by omega)
        have h2 : (σ.1.2 ⟨p - (d + 1), by omega⟩).1 < (σ.1.2 ⟨p - d, by omega⟩).1 := hlt
        omega
    have hspec := this (p - i.1) (by omega)
    have heq : (⟨p - (p - i.1), by omega⟩ : Fin (p + 1)) = i := Fin.ext (by dsimp only; have := i.2; omega)
    rw [heq] at hspec
    have := i.2; omega
  apply surj_ext
  intro i
  have h1 := hge i
  have h2 := hle i
  change (σ.1.2 i).1 = i.1
  omega

def codeg (p : Nat) (j : Fin (p + 1)) (a : Fin (p + 2)) : Fin (p + 1) :=
  ⟨if a.1 ≤ j.1 then a.1 else a.1 - 1, by have := a.2; have := j.2; split_ifs <;> omega⟩

lemma succAbove_val {n : Nat} (i : Fin (n + 1)) (a : Fin n) :
    (Fin.succAbove i a).1 = if a.1 < i.1 then a.1 else a.1 + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2
  · rfl
  · exfalso; rw [Fin.lt_def, Fin.val_castSucc] at h1; omega
  · exfalso; rw [Fin.lt_def, Fin.val_castSucc] at h1; omega
  · rfl

lemma codeg_mono (p : Nat) (j : Fin (p + 1)) : Monotone (codeg p j) := by
  intro a b hab
  change (if a.1 ≤ j.1 then a.1 else a.1 - 1) ≤ (if b.1 ≤ j.1 then b.1 else b.1 - 1)
  have hab' : a.1 ≤ b.1 := hab
  split_ifs <;> omega

lemma codeg_surj (p : Nat) (j : Fin (p + 1)) : Function.Surjective (codeg p j) := by
  intro y
  by_cases hy : y.1 ≤ j.1
  · refine ⟨⟨y.1, by have := y.2; omega⟩, Fin.ext ?_⟩
    change (if y.1 ≤ j.1 then y.1 else y.1 - 1) = y.1
    rw [if_pos hy]
  · refine ⟨⟨y.1 + 1, by have := y.2; omega⟩, Fin.ext ?_⟩
    change (if y.1 + 1 ≤ j.1 then y.1 + 1 else y.1 + 1 - 1) = y.1
    rw [if_neg (by omega)]; omega

abbrev compCodeg (p : Nat) (j : Fin (p + 1)) (σ : Surj p) : Surj (p + 1) :=
  ⟨⟨⟨σ.1.1.1, by have := σ.1.1.2; omega⟩, σ.1.2 ∘ codeg p j⟩,
    σ.2.1.comp (codeg_mono p j), σ.2.2.comp (codeg_surj p j)⟩

lemma compCodeg_inj (p : Nat) (j : Fin (p + 1)) : Function.Injective (compCodeg p j) := by
  intro σ₁ σ₂ h
  apply surj_ext
  intro i
  rcases codeg_surj p j i with ⟨a, ha⟩
  have hval := congrArg (fun τ : Surj (p + 1) => (τ.1.2 a).1) h
  change (σ₁.1.2 (codeg p j a)).1 = (σ₂.1.2 (codeg p j a)).1 at hval
  rw [ha] at hval
  exact hval

lemma compCodeg_ne_idSurj (p : Nat) (j : Fin (p + 1)) (σ : Surj p) :
    compCodeg p j σ ≠ idSurj (p + 1) := by
  intro h
  have h1 := congrArg (fun τ : Surj (p + 1) => τ.1.1.1) h
  dsimp only [compCodeg, idSurj] at h1
  have := σ.1.1.2
  omega

-- Epi-mono factorization of any monotone map Fin (p + 1) -> Fin (k + 1)

lemma card_image_pos {p k : Nat} (f : Fin (p + 1) → Fin (k + 1)) :
    0 < (Finset.image f Finset.univ).card :=
  Finset.card_pos.mpr ⟨f ⟨0, by omega⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩

lemma card_image_le_dom {p k : Nat} (f : Fin (p + 1) → Fin (k + 1)) :
    (Finset.image f Finset.univ).card ≤ p + 1 := by
  calc (Finset.image f Finset.univ).card ≤ (Finset.univ : Finset (Fin (p + 1))).card :=
        Finset.card_image_le
    _ = p + 1 := by simp

lemma card_image_le_cod {p k : Nat} (f : Fin (p + 1) → Fin (k + 1)) :
    (Finset.image f Finset.univ).card ≤ k + 1 := by
  calc (Finset.image f Finset.univ).card ≤ (Finset.univ : Finset (Fin (k + 1))).card :=
        Finset.card_le_univ _
    _ = k + 1 := by simp

def epiOfMono {p k : Nat} (f : Fin (p + 1) → Fin (k + 1)) (hf : Monotone f) : Surj p :=
  let S := Finset.image f Finset.univ
  have hpos : 0 < S.card := card_image_pos f
  have hdom : S.card ≤ p + 1 := card_image_le_dom f
  let m : Nat := S.card - 1
  have hm : S.card = m + 1 := by omega
  let e : Fin (m + 1) ≃o S := S.orderIsoOfFin hm
  ⟨⟨⟨m, by omega⟩, fun i => e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩⟩,
    fun a b hab => e.symm.monotone (hf hab),
    fun y => by
      have hy : (e y).1 ∈ S := (e y).2
      rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
      refine ⟨i, ?_⟩
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext hi⟩

def monoOfMono {p k : Nat} (f : Fin (p + 1) → Fin (k + 1)) (hf : Monotone f) :
    Fin ((epiOfMono f hf).1.1.1 + 1) → Fin (k + 1) :=
  let S := Finset.image f Finset.univ
  have hpos : 0 < S.card := card_image_pos f
  have hm : S.card = (epiOfMono f hf).1.1.1 + 1 := by
    have hS : S = Finset.image f Finset.univ := rfl
    rw [hS]
    dsimp only [epiOfMono]
    have := card_image_pos f
    omega
  S.orderEmbOfFin hm

lemma monoOfMono_strictMono {p k : Nat} (f : Fin (p + 1) → Fin (k + 1)) (hf : Monotone f) :
    StrictMono (monoOfMono f hf) := by
  unfold monoOfMono
  exact (Finset.orderEmbOfFin _ _).strictMono

lemma epiMono_comp {p k : Nat} (f : Fin (p + 1) → Fin (k + 1)) (hf : Monotone f)
    (i : Fin (p + 1)) :
    monoOfMono f hf ((epiOfMono f hf).1.2 i) = f i := by
  unfold monoOfMono
  rw [Finset.orderEmbOfFin_apply]
  have hm : (Finset.image f Finset.univ).card = (epiOfMono f hf).1.1.1 + 1 := by
    dsimp only [epiOfMono]; have := card_image_pos f; omega
  change ((Finset.image f Finset.univ).orderIsoOfFin hm
    (((Finset.image f Finset.univ).orderIsoOfFin hm).symm
      ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)).1 = f i
  rw [OrderIso.apply_symm_apply]

lemma epiMono_unique {p k : Nat} {f : Fin (p + 1) → Fin (k + 1)} (hf : Monotone f)
    (τ : Surj p) (μ : Fin (τ.1.1.1 + 1) → Fin (k + 1)) (hμ : StrictMono μ)
    (hcomp : ∀ i, μ (τ.1.2 i) = f i) :
    ∃ (hk : τ = epiOfMono f hf),
      ∀ a : Fin (τ.1.1.1 + 1),
        μ a = monoOfMono f hf (cast (congrArg (fun s : Surj p => Fin (s.1.1.1 + 1)) hk) a) := by
  have himg : Finset.image μ Finset.univ = Finset.image f Finset.univ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      rcases τ.2.2 a with ⟨i, rfl⟩
      exact ⟨i, (hcomp i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨τ.1.2 i, hcomp i⟩
  have hcard : τ.1.1.1 + 1 = (Finset.image f Finset.univ).card := by
    rw [← himg, Finset.card_image_of_injective _ hμ.injective, Finset.card_univ, Fintype.card_fin]
  have hm : τ.1.1.1 = (epiOfMono f hf).1.1.1 := by
    dsimp only [epiOfMono]
    have := card_image_pos f
    omega
  have hμ_eq : ∀ a : Fin (τ.1.1.1 + 1),
      μ a = monoOfMono f hf ⟨a.1, by omega⟩ := by
    let g : Fin ((epiOfMono f hf).1.1.1 + 1) → Fin (k + 1) := fun a => μ ⟨a.1, by omega⟩
    have hg_mem : ∀ a, g a ∈ Finset.image f Finset.univ := fun a => by
      rw [← himg]
      exact Finset.mem_image_of_mem μ (Finset.mem_univ _)
    have hg_mono : StrictMono g := fun a b hab => hμ (show a.1 < b.1 from hab)
    have hge : g = monoOfMono f hf := by
      unfold monoOfMono
      exact Finset.orderEmbOfFin_unique _ hg_mem hg_mono
    intro a
    exact congrFun hge ⟨a.1, by omega⟩
  have hτ : τ = epiOfMono f hf := by
    apply surj_ext
    intro i
    have h1 : monoOfMono f hf ⟨(τ.1.2 i).1, by have := (τ.1.2 i).2; omega⟩ =
        monoOfMono f hf ((epiOfMono f hf).1.2 i) := by
      rw [← hμ_eq (τ.1.2 i), hcomp i, epiMono_comp]
    have h2 := (monoOfMono_strictMono f hf).injective h1
    exact congrArg Fin.val h2
  refine ⟨hτ, fun a => ?_⟩
  rw [hμ_eq a]
  congr 1
  apply Fin.ext
  have : (cast (congrArg (fun s : Surj p => Fin (s.1.1.1 + 1)) hτ) a).1 = a.1 := by
    cases hτ; rfl
  exact this.symm

-- Action of strictly monotone maps on SemisimplicialCh

lemma strictMono_le {m k : Nat} {μ : Fin (m + 1) → Fin (k + 1)} (hμ : StrictMono μ) : m ≤ k := by
  have hcard : Fintype.card (Fin (m + 1)) ≤ Fintype.card (Fin (k + 1)) :=
    Fintype.card_le_of_injective μ hμ.injective
  simp only [Fintype.card_fin] at hcard
  omega

lemma strictMono_eq_id {k : Nat} {μ : Fin (k + 1) → Fin (k + 1)} (hμ : StrictMono μ) : μ = id := by
  have hsurj : Function.Surjective μ :=
    (Fintype.bijective_iff_injective_and_card μ).mpr ⟨hμ.injective, rfl⟩ |>.2
  have hτ : (⟨⟨⟨k, by omega⟩, μ⟩, hμ.monotone, hsurj⟩ : Surj k) = idSurj k :=
    eq_idSurj_of_k_eq _ rfl
  funext i
  exact Fin.ext (congrArg (fun s : Surj k => (s.1.2 i).1) hτ)

def missingSet {m k : Nat} (μ : Fin (m + 1) → Fin (k + 2)) : Finset (Fin (k + 2)) :=
  Finset.univ.filter (fun j => j ∉ Finset.image μ Finset.univ)

lemma missingSet_nonempty {m k : Nat} {μ : Fin (m + 1) → Fin (k + 2)} (hμ : StrictMono μ)
    (hlt : m < k + 1) : (missingSet μ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsub : (Finset.univ : Finset (Fin (k + 2))) ⊆ Finset.image μ Finset.univ := by
    intro j hj
    by_contra hnot
    have hmem : j ∈ missingSet μ := Finset.mem_filter.mpr ⟨hj, hnot⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty j hmem
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hμ.injective,
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

def maxMissing {m k : Nat} (μ : Fin (m + 1) → Fin (k + 2)) (hμ : StrictMono μ)
    (hlt : m < k + 1) : Fin (k + 2) :=
  (missingSet μ).max' (missingSet_nonempty hμ hlt)

lemma maxMissing_not_mem {m k : Nat} {μ : Fin (m + 1) → Fin (k + 2)} (hμ : StrictMono μ)
    (hlt : m < k + 1) (i : Fin (m + 1)) : μ i ≠ maxMissing μ hμ hlt := by
  have hmem : maxMissing μ hμ hlt ∈ missingSet μ := Finset.max'_mem _ _
  have hnot := (Finset.mem_filter.mp hmem).2
  intro heq
  apply hnot
  rw [← heq]
  exact Finset.mem_image_of_mem μ (Finset.mem_univ i)

def factorSuccAbove {m k : Nat} (j : Fin (k + 2)) (μ : Fin (m + 1) → Fin (k + 2))
    (hj : ∀ i, μ i ≠ j) :
    { μ' : Fin (m + 1) → Fin (k + 1) // ∀ i, Fin.succAbove j (μ' i) = μ i } :=
  ⟨fun i => ⟨if (μ i).1 < j.1 then (μ i).1 else (μ i).1 - 1, by
    have h1 := (μ i).2; have h2 := j.2
    have hne : (μ i).1 ≠ j.1 := fun h => hj i (Fin.ext h)
    split_ifs <;> omega⟩,
   fun i => by
    apply Fin.ext
    have hne : (μ i).1 ≠ j.1 := fun h => hj i (Fin.ext h)
    rw [succAbove_val]
    dsimp only
    split_ifs <;> omega⟩

lemma factorSuccAbove_strictMono {m k : Nat} {j : Fin (k + 2)} {μ : Fin (m + 1) → Fin (k + 2)}
    (hμ : StrictMono μ) (hj : ∀ i, μ i ≠ j) :
    StrictMono (factorSuccAbove j μ hj).1 := by
  intro a b hab
  have h := hμ hab
  rw [← (factorSuccAbove j μ hj).2 a, ← (factorSuccAbove j μ hj).2 b] at h
  exact (Fin.strictMono_succAbove j).lt_iff_lt.mp h

def mapMono (X : SemisimplicialCh) (q : Nat) :
    ∀ {k m : Nat} (μ : Fin (m + 1) → Fin (k + 1)), StrictMono μ → (X.obj k q →+ X.obj m q)
  | 0, m, μ, hμ =>
    have hm : 0 = m := by have := strictMono_le hμ; omega
    { toFun := fun x => cast (congrArg (fun n => X.obj n q) hm) x
      map_zero' := cast_zero (α := fun n => X.obj n q) hm
      map_add' := fun a b => cast_add (α := fun n => X.obj n q) hm a b }
  | k + 1, m, μ, hμ =>
    if hlt : m < k + 1 then
      let j := maxMissing μ hμ hlt
      let f := factorSuccAbove j μ (maxMissing_not_mem hμ hlt)
      (mapMono X q f.1 (factorSuccAbove_strictMono hμ _)).comp (X.d k q j)
    else
      have hm : k + 1 = m := by have := strictMono_le hμ; omega
      { toFun := fun x => cast (congrArg (fun n => X.obj n q) hm) x
        map_zero' := cast_zero (α := fun n => X.obj n q) hm
        map_add' := fun a b => cast_add (α := fun n => X.obj n q) hm a b }

lemma mapMono_congr (X : SemisimplicialCh) (q : Nat) {k m : Nat}
    {μ₁ μ₂ : Fin (m + 1) → Fin (k + 1)} (h₁ : StrictMono μ₁) (h₂ : StrictMono μ₂)
    (heq : μ₁ = μ₂) : mapMono X q μ₁ h₁ = mapMono X q μ₂ h₂ := by
  subst heq; rfl

lemma mapMono_eq_cast (X : SemisimplicialCh) (q : Nat) {k m : Nat} (hkm : k = m)
    (μ : Fin (m + 1) → Fin (k + 1)) (hμ : StrictMono μ) (x : X.obj k q) :
    mapMono X q μ hμ x = cast (congrArg (fun n => X.obj n q) hkm) x := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold mapMono
    rw [dif_neg (by omega)]
    rfl

lemma mapMono_id (X : SemisimplicialCh) (q k : Nat) (x : X.obj k q) :
    mapMono X q id strictMono_id x = x := by
  rw [mapMono_eq_cast X q rfl]; rfl

lemma succAbove_comp_succAbove_of_lt {k : Nat} (j : Fin (k + 2)) (i : Fin (k + 1))
    (h : j.1 ≤ i.1) (a : Fin k) :
    Fin.succAbove j (Fin.succAbove i a) =
      Fin.succAbove ⟨i.1 + 1, by have := i.2; omega⟩ (Fin.succAbove ⟨j.1, by have := i.2; omega⟩ a) := by
  apply Fin.ext
  simp only [succAbove_val]
  split_ifs <;> omega

lemma mapMono_succAbove (X : SemisimplicialCh) (q : Nat) :
    ∀ {k m : Nat} (j : Fin (k + 2)) (μ : Fin (m + 1) → Fin (k + 1)) (hμ : StrictMono μ),
      mapMono X q (Fin.succAbove j ∘ μ) ((Fin.strictMono_succAbove j).comp hμ) =
        (mapMono X q μ hμ).comp (X.d k q j) := by
  intro k
  induction k with
  | zero =>
    intro m j μ hμ
    have hm0 : m = 0 := by have := strictMono_le hμ; omega
    subst hm0
    ext x
    unfold mapMono
    rw [dif_pos (by omega : 0 < 1)]
    have hj_eq : maxMissing (Fin.succAbove j ∘ μ) ((Fin.strictMono_succAbove j).comp hμ) (by omega) = j := by
      have hmem : j ∈ missingSet (Fin.succAbove j ∘ μ) := by
        simp only [missingSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_and]
        intro i heq
        exact Fin.succAbove_ne j (μ i) heq
      have hcard : (missingSet (Fin.succAbove j ∘ μ)).card = 1 := by
        have hdisj : Disjoint (missingSet (Fin.succAbove j ∘ μ)) (Finset.image (Fin.succAbove j ∘ μ) Finset.univ) := by
          rw [Finset.disjoint_left]
          intro a ha
          exact (Finset.mem_filter.mp ha).2
        have hunion : missingSet (Fin.succAbove j ∘ μ) ∪ Finset.image (Fin.succAbove j ∘ μ) Finset.univ = Finset.univ := by
          ext a; simp only [missingSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, or_iff_not_imp_left]
          tauto
        have hc := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ ((Fin.strictMono_succAbove j).comp hμ).injective,
          Finset.card_univ, Fintype.card_fin] at hc
        omega
      have hsing := Finset.card_eq_one.mp hcard
      rcases hsing with ⟨a, ha⟩
      have h1 : j = a := Finset.mem_singleton.mp (ha ▸ hmem)
      have h2 : maxMissing (Fin.succAbove j ∘ μ) ((Fin.strictMono_succAbove j).comp hμ) (by omega) = a :=
        Finset.mem_singleton.mp (ha ▸ Finset.max'_mem _ _)
      exact h2.trans h1.symm
    let j0 := maxMissing (Fin.succAbove j ∘ μ) ((Fin.strictMono_succAbove j).comp hμ) (by omega)
    let f0 := factorSuccAbove j0 (Fin.succAbove j ∘ μ) (maxMissing_not_mem _ (by omega))
    have hf0 : StrictMono f0.1 := factorSuccAbove_strictMono ((Fin.strictMono_succAbove j).comp hμ) _
    change mapMono X q f0.1 hf0 (X.d 0 q j0 x) = mapMono X q μ hμ (X.d 0 q j x)
    rw [mapMono_eq_cast X q rfl f0.1 hf0, mapMono_eq_cast X q rfl μ hμ]
    have hj0 : j0 = j := hj_eq
    rw [hj0]
  | succ k ih =>
    intro m j μ hμ
    have hlt : m < k + 2 := by have := strictMono_le hμ; omega
    let j0 := maxMissing (Fin.succAbove j ∘ μ) ((Fin.strictMono_succAbove j).comp hμ) hlt
    have hj_mem : j ∈ missingSet (Fin.succAbove j ∘ μ) := by
      simp only [missingSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_and]
      intro i heq
      exact Fin.succAbove_ne j (μ i) heq
    have hj_le : j ≤ j0 := Finset.le_max' _ j hj_mem
    by_cases hjeq : j = j0
    · ext x
      unfold mapMono
      rw [dif_pos hlt]
      change mapMono X q (factorSuccAbove j0 (Fin.succAbove j ∘ μ) _).1 _ (X.d (k + 1) q j0 x) =
        mapMono X q μ hμ (X.d (k + 1) q j x)
      have hf_eq : (factorSuccAbove j0 (Fin.succAbove j ∘ μ) (maxMissing_not_mem _ hlt)).1 = μ := by
        funext i
        have h1 := (factorSuccAbove j0 (Fin.succAbove j ∘ μ) (maxMissing_not_mem _ hlt)).2 i
        have h2 : Fin.succAbove j (μ i) = Fin.succAbove j0 (μ i) := congrFun (congrArg Fin.succAbove hjeq) (μ i)
        exact (Fin.strictMono_succAbove j0).injective (h1.trans h2)
      rw [mapMono_congr X q _ hμ hf_eq, hjeq]
    · have hj_lt : j < j0 := lt_of_le_of_ne hj_le hjeq
      have hmlt : m < k + 1 := by
        by_contra hge
        have hmeq : m = k + 1 := by have := strictMono_le hμ; omega
        subst hmeq
        have hμid : μ = id := strictMono_eq_id hμ
        have hmem0 : j0 ∈ missingSet (Fin.succAbove j ∘ μ) := Finset.max'_mem _ _
        have hnot0 := (Finset.mem_filter.mp hmem0).2
        have hne : j0 ≠ j := ne_of_gt hj_lt
        rcases Fin.exists_succAbove_eq hne with ⟨a, ha⟩
        apply hnot0
        rw [← ha]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [hμid]⟩
      let j0' : Fin (k + 2) := ⟨j0.1 - 1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩
      have hj0'_eq : j0' = maxMissing μ hμ hmlt := by
        have h1 : j0' ∈ missingSet μ := by
          simp only [missingSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_and]
          intro i heq
          have hmem0 := (Finset.mem_filter.mp (Finset.max'_mem _ (missingSet_nonempty ((Fin.strictMono_succAbove j).comp hμ) hlt))).2
          apply hmem0
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
          change Fin.succAbove j (μ i) = j0
          rw [heq]
          apply Fin.ext
          rw [succAbove_val]
          dsimp only [j0']
          have hlt' : j.1 < j0.1 := hj_lt
          split_ifs <;> omega
        have hle1 : j0' ≤ maxMissing μ hμ hmlt := Finset.le_max' _ j0' h1
        have h2 : Fin.succAbove j (maxMissing μ hμ hmlt) ∈ missingSet (Fin.succAbove j ∘ μ) := by
          simp only [missingSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_and]
          intro i heq
          exact maxMissing_not_mem hμ hmlt i ((Fin.strictMono_succAbove j).injective heq)
        have hle2 : Fin.succAbove j (maxMissing μ hμ hmlt) ≤ j0 := Finset.le_max' _ _ h2
        apply Fin.ext
        have hlt' : j.1 < j0.1 := hj_lt
        have hle1' : j0'.1 ≤ (maxMissing μ hμ hmlt).1 := hle1
        have hle2' : (Fin.succAbove j (maxMissing μ hμ hmlt)).1 ≤ j0.1 := hle2
        rw [succAbove_val] at hle2'
        dsimp only [j0'] at hle1' ⊢
        split_ifs at hle2' <;> omega
      let f0 := factorSuccAbove j0 (Fin.succAbove j ∘ μ) (maxMissing_not_mem _ hlt)
      let f1 := factorSuccAbove (maxMissing μ hμ hmlt) μ (maxMissing_not_mem hμ hmlt)
      have hcomp_eq : f0.1 = Fin.succAbove ⟨j.1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩ ∘ f1.1 := by
        funext i
        apply (Fin.strictMono_succAbove j0).injective
        rw [f0.2 i]
        change Fin.succAbove j (μ i) = Fin.succAbove j0 (Fin.succAbove ⟨j.1, _⟩ (f1.1 i))
        rw [← f1.2 i]
        have hj0_eq : j0 = ⟨(maxMissing μ hμ hmlt).1 + 1, by have := (maxMissing μ hμ hmlt).2; omega⟩ := by
          apply Fin.ext
          have := congrArg Fin.val hj0'_eq
          dsimp only [j0'] at this
          have : j.1 < j0.1 := hj_lt
          dsimp only; omega
        conv_rhs => rw [hj0_eq]
        exact succAbove_comp_succAbove_of_lt j (maxMissing μ hμ hmlt) (by
          have := congrArg Fin.val hj0'_eq
          dsimp only [j0'] at this
          have : j.1 < j0.1 := hj_lt
          omega) (f1.1 i)
      ext x
      conv_lhs => unfold mapMono; rw [dif_pos hlt]
      conv_rhs => unfold mapMono; rw [dif_pos hmlt]
      change mapMono X q f0.1 (factorSuccAbove_strictMono ((Fin.strictMono_succAbove j).comp hμ) _) (X.d (k + 1) q j0 x) =
        mapMono X q f1.1 (factorSuccAbove_strictMono hμ _) (X.d k q (maxMissing μ hμ hmlt) (X.d (k + 1) q j x))
      rw [mapMono_congr X q _ ((Fin.strictMono_succAbove _).comp (factorSuccAbove_strictMono hμ _)) hcomp_eq]
      rw [ih ⟨j.1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩ f1.1 (factorSuccAbove_strictMono hμ _)]
      change mapMono X q f1.1 _ (X.d k q ⟨j.1, _⟩ (X.d (k + 1) q j0 x)) = _
      rw [X.d_d k q ⟨j.1, _⟩ j0 (by dsimp only; exact hj_lt) x]
      have hjeq1 : (⟨j0.1 - 1, by omega⟩ : Fin (k + 2)) = maxMissing μ hμ hmlt := hj0'_eq
      have hjeq2 : (⟨j.1, by omega⟩ : Fin (k + 3)) = j := Fin.ext rfl
      rw [hjeq1, hjeq2]

lemma mapMono_comp (X : SemisimplicialCh) (q : Nat) :
    ∀ {k m n : Nat} (μ₁ : Fin (m + 1) → Fin (k + 1)) (h₁ : StrictMono μ₁)
      (μ₂ : Fin (n + 1) → Fin (m + 1)) (h₂ : StrictMono μ₂),
      mapMono X q (μ₁ ∘ μ₂) (h₁.comp h₂) = (mapMono X q μ₂ h₂).comp (mapMono X q μ₁ h₁) := by
  intro k
  induction k with
  | zero =>
    intro m n μ₁ h₁ μ₂ h₂
    have hm : m = 0 := by have := strictMono_le h₁; omega
    have hn : n = 0 := by have := strictMono_le h₂; omega
    subst hm; subst hn
    ext x
    change mapMono X q (μ₁ ∘ μ₂) (h₁.comp h₂) x = mapMono X q μ₂ h₂ (mapMono X q μ₁ h₁ x)
    rw [mapMono_eq_cast X q rfl, mapMono_eq_cast X q rfl, mapMono_eq_cast X q rfl]
    rfl
  | succ k ih =>
    intro m n μ₁ h₁ μ₂ h₂
    by_cases hlt : m < k + 1
    · let j := maxMissing μ₁ h₁ hlt
      let f := factorSuccAbove j μ₁ (maxMissing_not_mem h₁ hlt)
      have hcomp : μ₁ ∘ μ₂ = Fin.succAbove j ∘ (f.1 ∘ μ₂) := by
        funext i; exact (f.2 (μ₂ i)).symm
      rw [mapMono_congr X q (h₁.comp h₂) ((Fin.strictMono_succAbove j).comp ((factorSuccAbove_strictMono h₁ _).comp h₂)) hcomp]
      rw [mapMono_succAbove X q j (f.1 ∘ μ₂) ((factorSuccAbove_strictMono h₁ _).comp h₂)]
      rw [ih f.1 (factorSuccAbove_strictMono h₁ _) μ₂ h₂]
      have hstep : mapMono X q μ₁ h₁ = (mapMono X q f.1 (factorSuccAbove_strictMono h₁ _)).comp (X.d k q j) := by
        conv_lhs => unfold mapMono
        rw [dif_pos hlt]
      rw [hstep]
      rfl
    · have hm : m = k + 1 := by have := strictMono_le h₁; omega
      subst hm
      have hμ₁ : μ₁ = id := strictMono_eq_id h₁
      subst hμ₁
      ext x
      change mapMono X q μ₂ (h₁.comp h₂) x = mapMono X q μ₂ h₂ (mapMono X q id h₁ x)
      rw [mapMono_eq_cast X q rfl]
      rfl

lemma mapMono_dv (X : SemisimplicialCh) :
    ∀ {k m q : Nat} (μ : Fin (m + 1) → Fin (k + 1)) (hμ : StrictMono μ) (x : X.obj k (q + 1)),
      mapMono X q μ hμ (X.dv k q x) = X.dv m q (mapMono X (q + 1) μ hμ x) := by
  intro k
  induction k with
  | zero =>
    intro m q μ hμ x
    have hm : m = 0 := by have := strictMono_le hμ; omega
    subst hm
    rw [mapMono_eq_cast X q rfl, mapMono_eq_cast X (q + 1) rfl]; rfl
  | succ k ih =>
    intro m q μ hμ x
    by_cases hlt : m < k + 1
    · unfold mapMono
      rw [dif_pos hlt, dif_pos hlt]
      dsimp only [AddMonoidHom.comp_apply]
      rw [X.d_dv, ih]
    · have hm : m = k + 1 := by have := strictMono_le hμ; omega
      subst hm
      rw [mapMono_eq_cast X q rfl, mapMono_eq_cast X (q + 1) rfl]; rfl

lemma mapMono_comm {X Z : SemisimplicialCh} (g : SemisimplicialChHom X Z) :
    ∀ {k m q : Nat} (μ : Fin (m + 1) → Fin (k + 1)) (hμ : StrictMono μ) (x : X.obj k q),
      g.toFun m q (mapMono X q μ hμ x) = mapMono Z q μ hμ (g.toFun k q x) := by
  intro k
  induction k with
  | zero =>
    intro m q μ hμ x
    have hm : m = 0 := by have := strictMono_le hμ; omega
    subst hm
    rw [mapMono_eq_cast X q rfl, mapMono_eq_cast Z q rfl]; rfl
  | succ k ih =>
    intro m q μ hμ x
    by_cases hlt : m < k + 1
    · unfold mapMono
      rw [dif_pos hlt, dif_pos hlt]
      dsimp only [AddMonoidHom.comp_apply]
      rw [ih, g.comm_d]
    · have hm : m = k + 1 := by have := strictMono_le hμ; omega
      subst hm
      rw [mapMono_eq_cast X q rfl, mapMono_eq_cast Z q rfl]; rfl

-- Action of surjections on SimplicialCh

def repeatSet {p : Nat} (σ : Surj (p + 1)) : Finset (Fin (p + 1)) :=
  Finset.univ.filter (fun j => σ.1.2 ⟨j.1, by have := j.2; omega⟩ = σ.1.2 ⟨j.1 + 1, by have := j.2; omega⟩)

lemma repeatSet_nonempty {p : Nat} (σ : Surj (p + 1)) (hlt : σ.1.1.1 < p + 1) :
    (repeatSet σ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hstrict : StrictMono σ.1.2 := by
    intro a b hab
    have hstep : ∀ i : Fin (p + 1), σ.1.2 ⟨i.1, by have := i.2; omega⟩ < σ.1.2 ⟨i.1 + 1, by have := i.2; omega⟩ := by
      intro i
      have hle : σ.1.2 ⟨i.1, by have := i.2; omega⟩ ≤ σ.1.2 ⟨i.1 + 1, by have := i.2; omega⟩ :=
        σ.2.1 (by show i.1 ≤ i.1 + 1; omega)
      have hne : σ.1.2 ⟨i.1, by have := i.2; omega⟩ ≠ σ.1.2 ⟨i.1 + 1, by have := i.2; omega⟩ := by
        intro heq
        have hmem : i ∈ repeatSet σ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty i hmem
      exact lt_of_le_of_ne hle hne
    have hrec : ∀ (d : Nat) (hd : a.1 + d < p + 2), d > 0 → σ.1.2 a < σ.1.2 ⟨a.1 + d, hd⟩ := by
      intro d hd hpos
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hd0 : d = 0
        · subst hd0
          exact hstep ⟨a.1, by omega⟩
        · exact lt_trans (ih (by omega) (by omega)) (hstep ⟨a.1 + d, by omega⟩)
    have hspec := hrec (b.1 - a.1) (by have := b.2; omega) (by have : a.1 < b.1 := hab; omega)
    have hb_eq : (⟨a.1 + (b.1 - a.1), by have := b.2; omega⟩ : Fin (p + 2)) = b :=
      Fin.ext (by dsimp only; have : a.1 < b.1 := hab; omega)
    rw [hb_eq] at hspec
    exact hspec
  have hle := strictMono_le hstrict
  omega

def maxRepeat {p : Nat} (σ : Surj (p + 1)) (hlt : σ.1.1.1 < p + 1) : Fin (p + 1) :=
  (repeatSet σ).max' (repeatSet_nonempty σ hlt)

def factorCodeg {p : Nat} (j : Fin (p + 1)) (σ : Surj (p + 1))
    (hj : σ.1.2 ⟨j.1, by have := j.2; omega⟩ = σ.1.2 ⟨j.1 + 1, by have := j.2; omega⟩) :
    { σ' : Surj p // compCodeg p j σ' = σ ∧ σ'.1.1.1 = σ.1.1.1 } :=
  have hk_le : σ.1.1.1 ≤ p := by
    have hlt : σ.1.1.1 < p + 1 := by
      by_contra hge
      have heq : σ.1.1.1 = p + 1 := by have := σ.1.1.2; omega
      have hid := eq_idSurj_of_k_eq σ heq
      have h1 : (σ.1.2 ⟨j.1, by have := j.2; omega⟩).1 = j.1 :=
        congrArg (fun τ : Surj (p + 1) => (τ.1.2 ⟨j.1, by have := j.2; omega⟩).1) hid
      have h2 : (σ.1.2 ⟨j.1 + 1, by have := j.2; omega⟩).1 = j.1 + 1 :=
        congrArg (fun τ : Surj (p + 1) => (τ.1.2 ⟨j.1 + 1, by have := j.2; omega⟩).1) hid
      have := congrArg Fin.val hj
      omega
    omega
  let f : Fin (p + 1) → Fin (σ.1.1.1 + 1) :=
    fun i => σ.1.2 ⟨if i.1 ≤ j.1 then i.1 else i.1 + 1, by have := i.2; split_ifs <;> omega⟩
  have hf_mono : Monotone f := fun a b hab => by
    apply σ.2.1
    change (if a.1 ≤ j.1 then a.1 else a.1 + 1) ≤ (if b.1 ≤ j.1 then b.1 else b.1 + 1)
    have hab' : a.1 ≤ b.1 := hab
    split_ifs <;> omega
  have hf_comp : ∀ a : Fin (p + 2), f (codeg p j a) = σ.1.2 a := by
    intro a
    by_cases ha : a.1 = j.1 + 1
    · have h1 : (⟨if (codeg p j a).1 ≤ j.1 then (codeg p j a).1 else (codeg p j a).1 + 1,
          by have := (codeg p j a).2; split_ifs <;> omega⟩ : Fin (p + 2)) = ⟨j.1, by have := j.2; omega⟩ := by
        apply Fin.ext; unfold codeg; dsimp only; split_ifs <;> omega
      have h2 : a = ⟨j.1 + 1, by have := j.2; omega⟩ := Fin.ext ha
      exact (congrArg σ.1.2 h1).trans (hj.trans (congrArg σ.1.2 h2.symm))
    · change σ.1.2 _ = σ.1.2 a
      apply congrArg σ.1.2; apply Fin.ext; unfold codeg; dsimp only; split_ifs <;> omega
  have hf_surj : Function.Surjective f := fun y => by
    rcases σ.2.2 y with ⟨a, ha⟩
    exact ⟨codeg p j a, by rw [hf_comp, ha]⟩
  let σ' : Surj p := ⟨⟨⟨σ.1.1.1, by omega⟩, f⟩, hf_mono, hf_surj⟩
  ⟨σ', surj_ext (fun a => congrArg Fin.val (hf_comp a)), rfl⟩

def mapSurj (Z : SimplicialCh) (q : Nat) :
    ∀ {p : Nat} (σ : Surj p), (Z.obj σ.1.1.1 q →+ Z.obj p q)
  | 0, σ =>
    have hk : σ.1.1.1 = 0 := by have := σ.1.1.2; omega
    { toFun := fun x => cast (congrArg (fun n => Z.obj n q) hk) x
      map_zero' := cast_zero (α := fun n => Z.obj n q) hk
      map_add' := fun a b => cast_add (α := fun n => Z.obj n q) hk a b }
  | p + 1, σ =>
    if hlt : σ.1.1.1 < p + 1 then
      let j := maxRepeat σ hlt
      let hj := (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty σ hlt))).2
      let fac := factorCodeg j σ hj
      have hk : σ.1.1.1 = fac.1.1.1.1 := fac.2.2.symm
      { toFun := fun x => Z.s p q j (mapSurj Z q fac.1 (cast (congrArg (fun n => Z.obj n q) hk) x))
        map_zero' := by rw [cast_zero (α := fun n => Z.obj n q) hk, map_zero, map_zero]
        map_add' := fun a b => by rw [cast_add (α := fun n => Z.obj n q) hk, map_add, map_add] }
    else
      have hk : σ.1.1.1 = p + 1 := by have := σ.1.1.2; omega
      { toFun := fun x => cast (congrArg (fun n => Z.obj n q) hk) x
        map_zero' := cast_zero (α := fun n => Z.obj n q) hk
        map_add' := fun a b => cast_add (α := fun n => Z.obj n q) hk a b }

lemma mapSurj_id (Z : SimplicialCh) (q p : Nat) (x : Z.obj (idSurj p).1.1.1 q) :
    mapSurj Z q (idSurj p) x = x := by
  cases p with
  | zero => rfl
  | succ p =>
    unfold mapSurj
    rw [dif_neg (by dsimp only [idSurj]; omega)]
    rfl

lemma codeg_comp_codeg_of_le {p : Nat} (i j : Fin (p + 1)) (hij : i.1 ≤ j.1) (a : Fin (p + 3)) :
    codeg p j (codeg (p + 1) ⟨i.1, by have := i.2; omega⟩ a) =
      codeg p i (codeg (p + 1) ⟨j.1 + 1, by have := j.2; omega⟩ a) := by
  apply Fin.ext
  unfold codeg
  dsimp only
  split_ifs <;> omega

lemma mapSurj_compCodeg (Z : SimplicialCh) (q : Nat) :
    ∀ {p : Nat} (j : Fin (p + 1)) (σ : Surj p) (x : Z.obj (compCodeg p j σ).1.1.1 q),
      mapSurj Z q (compCodeg p j σ) x = Z.s p q j (mapSurj Z q σ x) := by
  intro p
  induction p with
  | zero =>
    intro j σ x
    have hk0 : σ.1.1.1 = 0 := by have := σ.1.1.2; omega
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
    subst hj0
    unfold mapSurj
    rw [dif_pos (by dsimp only [compCodeg]; omega)]
    dsimp only
    have hmax : maxRepeat (compCodeg 0 ⟨0, by omega⟩ σ) (by dsimp only [compCodeg]; omega) = ⟨0, by omega⟩ := by
      apply Fin.ext
      have h := (maxRepeat (compCodeg 0 ⟨0, by omega⟩ σ) (by dsimp only [compCodeg]; omega)).2
      dsimp only at h ⊢; omega
    have hrew : ∀ (j' : Fin 1) (σ' : Surj 0) (hj' : j' = ⟨0, by omega⟩) (hσ' : σ' = σ)
        (hk : σ.1.1.1 = σ'.1.1.1),
        Z.s 0 q j' (mapSurj Z q σ' (cast (congrArg (fun n => Z.obj n q) hk) x)) =
          Z.s 0 q ⟨0, by omega⟩ (mapSurj Z q σ x) := by
      intro j' σ' hj' hσ' hk; subst hj'; subst hσ'; rfl
    have hσ_eq : ∀ (σ' : Surj 0), σ' = σ := fun σ' => by
      rw [eq_idSurj_of_k_eq σ' (by have := σ'.1.1.2; omega), eq_idSurj_of_k_eq σ hk0]
    exact hrew _ _ hmax (hσ_eq _) (congrArg (fun s : Surj 0 => s.1.1.1) (hσ_eq _).symm)
  | succ p ih =>
    intro j σ x
    have hlt : (compCodeg (p + 1) j σ).1.1.1 < p + 2 := by
      dsimp only [compCodeg]; have := σ.1.1.2; omega
    let j0 := maxRepeat (compCodeg (p + 1) j σ) hlt
    have hj_mem : j ∈ repeatSet (compCodeg (p + 1) j σ) := by
      unfold repeatSet
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      change σ.1.2 (codeg (p + 1) j ⟨j.1, by have := j.2; omega⟩) =
        σ.1.2 (codeg (p + 1) j ⟨j.1 + 1, by have := j.2; omega⟩)
      apply congrArg σ.1.2; apply Fin.ext; unfold codeg; dsimp only; split_ifs <;> omega
    have hj_le : j ≤ j0 := Finset.le_max' _ j hj_mem
    have hj0_eq_val : σ.1.2 (codeg (p + 1) j ⟨j0.1, by have := j0.2; omega⟩) =
        σ.1.2 (codeg (p + 1) j ⟨j0.1 + 1, by have := j0.2; omega⟩) :=
      (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty (compCodeg (p + 1) j σ) hlt))).2
    by_cases hjeq : j = j0
    · unfold mapSurj
      rw [dif_pos hlt]
      dsimp only
      have hfac : (factorCodeg j0 (compCodeg (p + 1) j σ) hj0_eq_val).1 = σ := by
        apply compCodeg_inj (p + 1) j0
        rw [(factorCodeg j0 (compCodeg (p + 1) j σ) hj0_eq_val).2.1, hjeq]
      have hrew : ∀ (j' : Fin (p + 2)) (σ' : Surj (p + 1)) (hj' : j' = j) (hσ' : σ' = σ)
          (hk : σ.1.1.1 = σ'.1.1.1),
          Z.s (p + 1) q j' (mapSurj Z q σ' (cast (congrArg (fun n => Z.obj n q) hk) x)) =
            Z.s (p + 1) q j (mapSurj Z q σ x) := by
        intro j' σ' hj' hσ' hk; subst hj'; subst hσ'; rfl
      exact hrew j0 _ hjeq.symm hfac (factorCodeg j0 (compCodeg (p + 1) j σ) hj0_eq_val).2.2.symm
    · have hj_lt : j < j0 := lt_of_le_of_ne hj_le hjeq
      have hσlt : σ.1.1.1 < p + 1 := by
        by_contra hge
        have hkeq : σ.1.1.1 = p + 1 := by have := σ.1.1.2; omega
        have hid := eq_idSurj_of_k_eq σ hkeq
        have h1 : (σ.1.2 (codeg (p + 1) j ⟨j0.1, by have := j0.2; omega⟩)).1 =
            (codeg (p + 1) j ⟨j0.1, by have := j0.2; omega⟩).1 :=
          congrArg (fun τ : Surj (p + 1) => (τ.1.2 _).1) hid
        have h2 : (σ.1.2 (codeg (p + 1) j ⟨j0.1 + 1, by have := j0.2; omega⟩)).1 =
            (codeg (p + 1) j ⟨j0.1 + 1, by have := j0.2; omega⟩).1 :=
          congrArg (fun τ : Surj (p + 1) => (τ.1.2 _).1) hid
        have hval := congrArg Fin.val hj0_eq_val
        rw [h1, h2] at hval
        unfold codeg at hval; dsimp only at hval
        have : j.1 < j0.1 := hj_lt
        split_ifs at hval <;> omega
      let j0' : Fin (p + 1) := ⟨j0.1 - 1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩
      have hj0'_eq : j0' = maxRepeat σ hσlt := by
        have h1 : j0' ∈ repeatSet σ := by
          unfold repeatSet
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ j0', ?_⟩
          have hc1 : codeg (p + 1) j ⟨j0.1, by have := j0.2; omega⟩ = ⟨j0'.1, by have := j0'.2; omega⟩ := by
            apply Fin.ext; unfold codeg; dsimp only [j0']; have : j.1 < j0.1 := hj_lt; rw [if_neg (by omega)]
          have hc2 : codeg (p + 1) j ⟨j0.1 + 1, by have := j0.2; omega⟩ = ⟨j0'.1 + 1, by have := j0'.2; omega⟩ := by
            apply Fin.ext; unfold codeg; dsimp only [j0']; have : j.1 < j0.1 := hj_lt; rw [if_neg (by omega)]; omega
          have hmem0 := hj0_eq_val
          rw [hc1, hc2] at hmem0
          exact hmem0
        have hle1 : j0' ≤ maxRepeat σ hσlt := Finset.le_max' _ j0' h1
        have h2 : (⟨(maxRepeat σ hσlt).1 + 1, by have := (maxRepeat σ hσlt).2; omega⟩ : Fin (p + 2)) ∈
            repeatSet (compCodeg (p + 1) j σ) := by
          unfold repeatSet
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change σ.1.2 (codeg (p + 1) j ⟨(maxRepeat σ hσlt).1 + 1, _⟩) =
            σ.1.2 (codeg (p + 1) j ⟨(maxRepeat σ hσlt).1 + 1 + 1, _⟩)
          have hlt_j : j.1 < (maxRepeat σ hσlt).1 + 1 := by
            have : j.1 < j0.1 := hj_lt; have hle1' : j0'.1 ≤ (maxRepeat σ hσlt).1 := hle1
            dsimp only [j0'] at hle1'; omega
          have hc1 : codeg (p + 1) j ⟨(maxRepeat σ hσlt).1 + 1, by have := (maxRepeat σ hσlt).2; omega⟩ =
              ⟨(maxRepeat σ hσlt).1, by have := (maxRepeat σ hσlt).2; omega⟩ := by
            apply Fin.ext; unfold codeg; dsimp only; rw [if_neg (by omega)]; omega
          have hc2 : codeg (p + 1) j ⟨(maxRepeat σ hσlt).1 + 1 + 1, by have := (maxRepeat σ hσlt).2; omega⟩ =
              ⟨(maxRepeat σ hσlt).1 + 1, by have := (maxRepeat σ hσlt).2; omega⟩ := by
            apply Fin.ext; unfold codeg; dsimp only; rw [if_neg (by omega)]; omega
          rw [hc1, hc2]
          exact (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty σ hσlt))).2
        have hle2 : (⟨(maxRepeat σ hσlt).1 + 1, by have := (maxRepeat σ hσlt).2; omega⟩ : Fin (p + 2)) ≤ j0 :=
          Finset.le_max' _ _ h2
        apply Fin.ext
        have hle1' : j0'.1 ≤ (maxRepeat σ hσlt).1 := hle1
        have hle2' : (maxRepeat σ hσlt).1 + 1 ≤ j0.1 := hle2
        dsimp only [j0'] at hle1' ⊢; omega
      let fac0 := factorCodeg j0 (compCodeg (p + 1) j σ)
        (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty (compCodeg (p + 1) j σ) hlt))).2
      let fac1 := factorCodeg (maxRepeat σ hσlt) σ
        (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty σ hσlt))).2
      have hj0'_val : j0.1 - 1 = (maxRepeat σ hσlt).1 := congrArg Fin.val hj0'_eq
      have hj0_eq : j0 = ⟨(maxRepeat σ hσlt).1 + 1, by have := (maxRepeat σ hσlt).2; omega⟩ := by
        apply Fin.ext; dsimp only; have : j.1 < j0.1 := hj_lt; omega
      have hfac_eq : fac0.1 = compCodeg p ⟨j.1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩ fac1.1 := by
        apply compCodeg_inj (p + 1) j0
        rw [fac0.2.1]
        apply surj_ext
        intro a
        change (σ.1.2 (codeg (p + 1) j a)).1 = (fac1.1.1.2 (codeg p ⟨j.1, _⟩ (codeg (p + 1) j0 a))).1
        rw [hj0_eq]
        rw [← codeg_comp_codeg_of_le ⟨j.1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩ (maxRepeat σ hσlt)
          (by dsimp only; have : j.1 < j0.1 := hj_lt; omega) a]
        have hcomp1 := congrArg (fun τ : Surj (p + 1) => (τ.1.2 (codeg (p + 1) j a)).1) fac1.2.1
        change (fac1.1.1.2 (codeg p (maxRepeat σ hσlt) (codeg (p + 1) j a))).1 =
          (σ.1.2 (codeg (p + 1) j a)).1 at hcomp1
        rw [hcomp1]
      conv_lhs => unfold mapSurj; rw [dif_pos hlt]
      conv_rhs => unfold mapSurj; rw [dif_pos hσlt]
      dsimp only
      have hrew : ∀ (σ' : Surj (p + 1)) (hσ' : σ' = compCodeg p ⟨j.1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩ fac1.1)
          (hk1 : σ.1.1.1 = σ'.1.1.1) (hk2 : σ.1.1.1 = fac1.1.1.1.1),
          Z.s (p + 1) q j0 (mapSurj Z q σ' (cast (congrArg (fun n => Z.obj n q) hk1) x)) =
          Z.s (p + 1) q j (Z.s p q (maxRepeat σ hσlt) (mapSurj Z q fac1.1 (cast (congrArg (fun n => Z.obj n q) hk2) x))) := by
        intro σ' hσ' hk1 hk2
        subst hσ'
        have h_ih := ih ⟨j.1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩ fac1.1
          (cast (congrArg (fun n => Z.obj n q) hk2) x)
        have hcast_eq : cast (congrArg (fun n => Z.obj n q) hk1) x =
            cast (congrArg (fun n => Z.obj n q) hk2) x := rfl
        rw [hcast_eq, h_ih]
        have hs := Z.s_s p q ⟨j.1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩ (maxRepeat σ hσlt)
          (by dsimp only; have : j.1 < j0.1 := hj_lt; omega)
          (mapSurj Z q fac1.1 (cast (congrArg (fun n => Z.obj n q) hk2) x))
        have hj_eq' : (⟨(⟨j.1, by have := j0.2; have : j.1 < j0.1 := hj_lt; omega⟩ : Fin (p + 1)).1, by omega⟩ : Fin (p + 2)) = j :=
          Fin.ext rfl
        rw [hj_eq', ← hj0_eq] at hs
        exact hs.symm
      exact hrew fac0.1 hfac_eq fac0.2.2.symm fac1.2.2.symm

lemma mapSurj_dv (Z : SimplicialCh) :
    ∀ {p q : Nat} (σ : Surj p) (x : Z.obj σ.1.1.1 (q + 1)),
      mapSurj Z q σ (Z.dv σ.1.1.1 q x) = Z.dv p q (mapSurj Z (q + 1) σ x) := by
  intro p
  induction p with
  | zero =>
    intro q σ x
    have hσ : σ = idSurj 0 := eq_idSurj_of_k_eq σ (by have := σ.1.1.2; omega)
    subst hσ
    rw [mapSurj_id, mapSurj_id]
  | succ p ih =>
    intro q σ x
    by_cases hlt : σ.1.1.1 < p + 1
    · let j := maxRepeat σ hlt
      let hj := (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty σ hlt))).2
      let fac := factorCodeg j σ hj
      have hstep : ∀ (τ : Surj (p + 1)) (σ' : Surj p) (hτ : τ = compCodeg p j σ') (y : Z.obj τ.1.1.1 (q + 1)),
          mapSurj Z q τ (Z.dv τ.1.1.1 q y) = Z.dv (p + 1) q (mapSurj Z (q + 1) τ y) := by
        intro τ σ' hτ y; subst hτ
        rw [mapSurj_compCodeg, mapSurj_compCodeg, ih σ' y, Z.s_dv]
      exact hstep σ fac.1 fac.2.1.symm x
    · have hσ : σ = idSurj (p + 1) := eq_idSurj_of_k_eq σ (by have := σ.1.1.2; omega)
      subst hσ
      rw [mapSurj_id, mapSurj_id]

lemma mapSurj_d (Z : SimplicialCh) (q : Nat) :
    ∀ {p : Nat} (σ : Surj (p + 1)) (i : Fin (p + 2)) (x : Z.obj σ.1.1.1 q),
      let f := σ.1.2 ∘ Fin.succAbove i
      let hf : Monotone f := σ.2.1.comp (Fin.strictMono_succAbove i).monotone
      Z.d p q i (mapSurj Z q σ x) =
        mapSurj Z q (epiOfMono f hf)
          (mapMono Z.toSemisimplicialCh q (monoOfMono f hf) (monoOfMono_strictMono f hf) x) := by
  intro p
  induction p with
  | zero =>
    intro σ i x
    dsimp only
    by_cases hlt : σ.1.1.1 < 1
    · have hk0 : σ.1.1.1 = 0 := by omega
      have hσ : σ = compCodeg 0 ⟨0, by omega⟩ (idSurj 0) := by
        apply surj_ext; intro a
        have h1 := (σ.1.2 a).2
        have h2 : ((compCodeg 0 ⟨0, by omega⟩ (idSurj 0)).1.2 a).1 < 0 + 1 :=
          ((compCodeg 0 ⟨0, by omega⟩ (idSurj 0)).1.2 a).2
        omega
      have hstep : ∀ (τ : Surj 1) (hτ : τ = compCodeg 0 ⟨0, by omega⟩ (idSurj 0)) (y : Z.obj τ.1.1.1 q),
          Z.d 0 q i (mapSurj Z q τ y) =
            mapSurj Z q (epiOfMono (τ.1.2 ∘ Fin.succAbove i) (τ.2.1.comp (Fin.strictMono_succAbove i).monotone))
              (mapMono Z.toSemisimplicialCh q
                (monoOfMono (τ.1.2 ∘ Fin.succAbove i) (τ.2.1.comp (Fin.strictMono_succAbove i).monotone))
                (monoOfMono_strictMono _ _) y) := by
        intro τ hτ y
        subst hτ
        rw [mapSurj_compCodeg, mapSurj_id]
        have hd : Z.d 0 q i (Z.s 0 q ⟨0, by omega⟩ y) = y := by
          rcases i with ⟨iv, hiv⟩
          match iv, hiv with
          | 0, _ => exact Z.d_s_eq 0 q ⟨0, by omega⟩ y
          | 1, _ => exact Z.d_s_succ 0 q ⟨0, by omega⟩ y
        rw [hd]
        have hepi : epiOfMono ((compCodeg 0 ⟨0, by omega⟩ (idSurj 0)).1.2 ∘ Fin.succAbove i)
            ((compCodeg 0 ⟨0, by omega⟩ (idSurj 0)).2.1.comp (Fin.strictMono_succAbove i).monotone) = idSurj 0 := by
          apply eq_idSurj_of_k_eq
          have := (epiOfMono ((compCodeg 0 ⟨0, by omega⟩ (idSurj 0)).1.2 ∘ Fin.succAbove i)
            ((compCodeg 0 ⟨0, by omega⟩ (idSurj 0)).2.1.comp (Fin.strictMono_succAbove i).monotone)).1.1.2
          omega
        have hrew : ∀ (e : Surj 0) (he : e = idSurj 0) (μ : Fin (e.1.1.1 + 1) → Fin 1) (hμ : StrictMono μ),
            y = mapSurj Z q e (mapMono Z.toSemisimplicialCh q μ hμ y) := by
          intro e he μ hμ; subst he
          rw [mapSurj_id, mapMono_eq_cast Z.toSemisimplicialCh q rfl]; rfl
        exact hrew _ hepi _ _
      exact hstep σ hσ x
    · have hk1 : σ.1.1.1 = 1 := by have := σ.1.1.2; omega
      have hσ : σ = idSurj 1 := eq_idSurj_of_k_eq σ hk1
      have hstep : ∀ (τ : Surj 1) (hτ : τ = idSurj 1) (y : Z.obj τ.1.1.1 q),
          Z.d 0 q i (mapSurj Z q τ y) =
            mapSurj Z q (epiOfMono (τ.1.2 ∘ Fin.succAbove i) (τ.2.1.comp (Fin.strictMono_succAbove i).monotone))
              (mapMono Z.toSemisimplicialCh q
                (monoOfMono (τ.1.2 ∘ Fin.succAbove i) (τ.2.1.comp (Fin.strictMono_succAbove i).monotone))
                (monoOfMono_strictMono _ _) y) := by
        intro τ hτ y
        subst hτ
        rw [mapSurj_id]
        have huniq := epiMono_unique (f := id ∘ Fin.succAbove i)
          (monotone_id.comp (Fin.strictMono_succAbove i).monotone)
          (idSurj 0) (Fin.succAbove i) (Fin.strictMono_succAbove i) (fun _ => rfl)
        rcases huniq with ⟨hepi, hmono⟩
        have hrew : ∀ (e : Surj 0) (he : idSurj 0 = e)
            (μ : Fin (e.1.1.1 + 1) → Fin 2) (hμ : StrictMono μ)
            (hμ_eq : ∀ a, Fin.succAbove i a = μ (cast (congrArg (fun s : Surj 0 => Fin (s.1.1.1 + 1)) he) a)),
            Z.d 0 q i y = mapSurj Z q e (mapMono Z.toSemisimplicialCh q μ hμ y) := by
          intro e he μ hμ hμ_eq
          subst he
          rw [mapSurj_id]
          have hfeq : μ = Fin.succAbove i ∘ id := by funext a; exact (hμ_eq a).symm
          rw [mapMono_congr Z.toSemisimplicialCh q hμ ((Fin.strictMono_succAbove i).comp strictMono_id) hfeq]
          rw [mapMono_succAbove Z.toSemisimplicialCh q i id strictMono_id, AddMonoidHom.comp_apply, mapMono_id]
        exact hrew _ hepi _ _ hmono
      exact hstep σ hσ x
  | succ p ih =>
    intro σ i x
    dsimp only
    by_cases hlt : σ.1.1.1 < p + 2
    · let j := maxRepeat σ hlt
      let hj := (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty σ hlt))).2
      let fac := factorCodeg j σ hj
      have hstep : ∀ (τ : Surj (p + 2)) (σ' : Surj (p + 1)) (hτ : τ = compCodeg (p + 1) j σ')
          (y : Z.obj τ.1.1.1 q),
          Z.d (p + 1) q i (mapSurj Z q τ y) =
            mapSurj Z q (epiOfMono (τ.1.2 ∘ Fin.succAbove i) (τ.2.1.comp (Fin.strictMono_succAbove i).monotone))
              (mapMono Z.toSemisimplicialCh q
                (monoOfMono (τ.1.2 ∘ Fin.succAbove i) (τ.2.1.comp (Fin.strictMono_succAbove i).monotone))
                (monoOfMono_strictMono _ _) y) := by
        intro τ σ' hτ y
        subst hτ
        rw [mapSurj_compCodeg]
        by_cases hilt : i.1 < j.1
        · rw [Z.d_s_lt p q i j hilt]
          rw [ih σ' ⟨i.1, by have := j.2; omega⟩ y]
          rw [← mapSurj_compCodeg]
          have hcomp_eq : ∀ a : Fin (p + 2),
              codeg (p + 1) j (Fin.succAbove i a) =
                Fin.succAbove ⟨i.1, by have := j.2; omega⟩ (codeg p ⟨j.1 - 1, by have := j.2; omega⟩ a) := by
            intro a; apply Fin.ext; simp only [codeg, succAbove_val]; split_ifs <;> omega
          let hfm : Monotone (σ'.1.2 ∘ Fin.succAbove ⟨i.1, by have := j.2; omega⟩) :=
            σ'.2.1.comp (Fin.strictMono_succAbove _).monotone
          have huniq := epiMono_unique
            (f := (compCodeg (p + 1) j σ').1.2 ∘ Fin.succAbove i)
            ((compCodeg (p + 1) j σ').2.1.comp (Fin.strictMono_succAbove i).monotone)
            (compCodeg p ⟨j.1 - 1, by have := j.2; omega⟩ (epiOfMono _ hfm))
            (monoOfMono _ hfm)
            (monoOfMono_strictMono _ hfm)
            (fun a => by
              change monoOfMono _ hfm ((epiOfMono _ hfm).1.2 (codeg p ⟨j.1 - 1, _⟩ a)) = σ'.1.2 (codeg (p + 1) j (Fin.succAbove i a))
              rw [epiMono_comp, hcomp_eq]; rfl)
          rcases huniq with ⟨hepi, hmono⟩
          have hrew : ∀ (e1 e2 : Surj (p + 1)) (he : e1 = e2)
              (μ1 : Fin (e1.1.1.1 + 1) → Fin (σ'.1.1.1 + 1)) (hμ1 : StrictMono μ1)
              (μ2 : Fin (e2.1.1.1 + 1) → Fin (σ'.1.1.1 + 1)) (hμ2 : StrictMono μ2)
              (hμ_eq : ∀ a, μ1 a = μ2 (cast (congrArg (fun s : Surj (p + 1) => Fin (s.1.1.1 + 1)) he) a)),
              mapSurj Z q e1 (mapMono Z.toSemisimplicialCh q μ1 hμ1 y) =
                mapSurj Z q e2 (mapMono Z.toSemisimplicialCh q μ2 hμ2 y) := by
            intro e1 e2 he μ1 hμ1 μ2 hμ2 hμ_eq
            subst he
            congr 1
            rw [mapMono_congr Z.toSemisimplicialCh q hμ1 hμ2 (funext hμ_eq)]
          exact hrew _ _ hepi _ _ _ _ hmono
        · by_cases hjeq : i.1 = j.1 ∨ i.1 = j.1 + 1
          · have hd : Z.d (p + 1) q i (Z.s (p + 1) q j (mapSurj Z q σ' y)) = mapSurj Z q σ' y := by
              rcases hjeq with h1 | h2
              · have hi_eq : i = ⟨j.1, by have := j.2; omega⟩ := Fin.ext h1
                rw [hi_eq]; exact Z.d_s_eq (p + 1) q j _
              · have hi_eq : i = ⟨j.1 + 1, by have := j.2; omega⟩ := Fin.ext h2
                rw [hi_eq]; exact Z.d_s_succ (p + 1) q j _
            rw [hd]
            have hcomp_eq : ∀ a : Fin (p + 2), codeg (p + 1) j (Fin.succAbove i a) = a := by
              intro a; apply Fin.ext; simp only [codeg, succAbove_val]
              rcases hjeq with h1 | h2 <;> split_ifs <;> omega
            have huniq := epiMono_unique
              (f := (compCodeg (p + 1) j σ').1.2 ∘ Fin.succAbove i)
              ((compCodeg (p + 1) j σ').2.1.comp (Fin.strictMono_succAbove i).monotone)
              σ' id strictMono_id
              (fun a => by
                change σ'.1.2 a = σ'.1.2 (codeg (p + 1) j (Fin.succAbove i a))
                rw [hcomp_eq])
            rcases huniq with ⟨hepi, hmono⟩
            have hrew : ∀ (e : Surj (p + 1)) (he : σ' = e)
                (μ : Fin (e.1.1.1 + 1) → Fin (σ'.1.1.1 + 1)) (hμ : StrictMono μ)
                (hμ_eq : ∀ a, id a = μ (cast (congrArg (fun s : Surj (p + 1) => Fin (s.1.1.1 + 1)) he) a)),
                mapSurj Z q σ' y = mapSurj Z q e (mapMono Z.toSemisimplicialCh q μ hμ y) := by
              intro e he μ hμ hμ_eq
              subst he
              congr 1
              rw [mapMono_congr Z.toSemisimplicialCh q hμ strictMono_id (funext fun a => (hμ_eq a).symm),
                mapMono_id]
            exact hrew _ hepi _ _ hmono
          · have higt : j.1 + 1 < i.1 := by omega
            rw [Z.d_s_gt p q i j higt]
            rw [ih σ' ⟨i.1 - 1, by have := i.2; omega⟩ y]
            rw [← mapSurj_compCodeg]
            have hcomp_eq : ∀ a : Fin (p + 2),
                codeg (p + 1) j (Fin.succAbove i a) =
                  Fin.succAbove ⟨i.1 - 1, by have := i.2; omega⟩ (codeg p ⟨j.1, by have := j.2; omega⟩ a) := by
              intro a; apply Fin.ext; simp only [codeg, succAbove_val]; split_ifs <;> omega
            let hfm : Monotone (σ'.1.2 ∘ Fin.succAbove ⟨i.1 - 1, by have := i.2; omega⟩) :=
              σ'.2.1.comp (Fin.strictMono_succAbove _).monotone
            have huniq := epiMono_unique
              (f := (compCodeg (p + 1) j σ').1.2 ∘ Fin.succAbove i)
              ((compCodeg (p + 1) j σ').2.1.comp (Fin.strictMono_succAbove i).monotone)
              (compCodeg p ⟨j.1, by have := j.2; omega⟩ (epiOfMono _ hfm))
              (monoOfMono _ hfm)
              (monoOfMono_strictMono _ hfm)
              (fun a => by
                change monoOfMono _ hfm ((epiOfMono _ hfm).1.2 (codeg p ⟨j.1, _⟩ a)) = σ'.1.2 (codeg (p + 1) j (Fin.succAbove i a))
                rw [epiMono_comp, hcomp_eq]; rfl)
            rcases huniq with ⟨hepi, hmono⟩
            have hrew : ∀ (e1 e2 : Surj (p + 1)) (he : e1 = e2)
                (μ1 : Fin (e1.1.1.1 + 1) → Fin (σ'.1.1.1 + 1)) (hμ1 : StrictMono μ1)
                (μ2 : Fin (e2.1.1.1 + 1) → Fin (σ'.1.1.1 + 1)) (hμ2 : StrictMono μ2)
                (hμ_eq : ∀ a, μ1 a = μ2 (cast (congrArg (fun s : Surj (p + 1) => Fin (s.1.1.1 + 1)) he) a)),
                mapSurj Z q e1 (mapMono Z.toSemisimplicialCh q μ1 hμ1 y) =
                  mapSurj Z q e2 (mapMono Z.toSemisimplicialCh q μ2 hμ2 y) := by
              intro e1 e2 he μ1 hμ1 μ2 hμ2 hμ_eq
              subst he
              congr 1
              rw [mapMono_congr Z.toSemisimplicialCh q hμ1 hμ2 (funext hμ_eq)]
            exact hrew _ _ hepi _ _ _ _ hmono
      exact hstep σ fac.1 fac.2.1.symm x
    · have hk : σ.1.1.1 = p + 2 := by have := σ.1.1.2; omega
      have hσ : σ = idSurj (p + 2) := eq_idSurj_of_k_eq σ hk
      have hstep : ∀ (τ : Surj (p + 2)) (hτ : τ = idSurj (p + 2)) (y : Z.obj τ.1.1.1 q),
          Z.d (p + 1) q i (mapSurj Z q τ y) =
            mapSurj Z q (epiOfMono (τ.1.2 ∘ Fin.succAbove i) (τ.2.1.comp (Fin.strictMono_succAbove i).monotone))
              (mapMono Z.toSemisimplicialCh q
                (monoOfMono (τ.1.2 ∘ Fin.succAbove i) (τ.2.1.comp (Fin.strictMono_succAbove i).monotone))
                (monoOfMono_strictMono _ _) y) := by
        intro τ hτ y
        subst hτ
        rw [mapSurj_id]
        have huniq := epiMono_unique (f := id ∘ Fin.succAbove i)
          (monotone_id.comp (Fin.strictMono_succAbove i).monotone)
          (idSurj (p + 1)) (Fin.succAbove i) (Fin.strictMono_succAbove i) (fun _ => rfl)
        rcases huniq with ⟨hepi, hmono⟩
        have hrew : ∀ (e : Surj (p + 1)) (he : idSurj (p + 1) = e)
            (μ : Fin (e.1.1.1 + 1) → Fin (p + 3)) (hμ : StrictMono μ)
            (hμ_eq : ∀ a, Fin.succAbove i a = μ (cast (congrArg (fun s : Surj (p + 1) => Fin (s.1.1.1 + 1)) he) a)),
            Z.d (p + 1) q i y = mapSurj Z q e (mapMono Z.toSemisimplicialCh q μ hμ y) := by
          intro e he μ hμ hμ_eq
          subst he
          rw [mapSurj_id]
          have hfeq : μ = Fin.succAbove i ∘ id := by funext a; exact (hμ_eq a).symm
          rw [mapMono_congr Z.toSemisimplicialCh q hμ ((Fin.strictMono_succAbove i).comp strictMono_id) hfeq]
          rw [mapMono_succAbove Z.toSemisimplicialCh q i id strictMono_id, AddMonoidHom.comp_apply, mapMono_id]
        exact hrew _ hepi _ _ hmono
      exact hstep σ hσ x

-- Construction of Lan(X)

noncomputable section LanDef

open Classical

abbrev lanObj (X : SemisimplicialCh) (p q : Nat) : Type :=
  (σ : Surj p) → X.obj σ.1.1.1 q

instance instAddCommGroupLanObj (X : SemisimplicialCh) (p q : Nat) :
    AddCommGroup (lanObj X p q) := Pi.addCommGroup

def lanSingle (X : SemisimplicialCh) {p q : Nat} (σ : Surj p) (x : X.obj σ.1.1.1 q) :
    lanObj X p q :=
  fun τ => if h : σ = τ then cast (congrArg (fun s : Surj p => X.obj s.1.1.1 q) h) x else 0

lemma lanSingle_self (X : SemisimplicialCh) {p q : Nat} (σ : Surj p) (x : X.obj σ.1.1.1 q) :
    lanSingle X σ x σ = x := by
  unfold lanSingle; rw [dif_pos rfl]; rfl

lemma lanSingle_ne (X : SemisimplicialCh) {p q : Nat} {σ τ : Surj p} (h : σ ≠ τ)
    (x : X.obj σ.1.1.1 q) : lanSingle X σ x τ = 0 := by
  unfold lanSingle; rw [dif_neg h]

lemma pi_sum_apply {ι : Type*} {α : Type*} {β : α → Type*} [∀ a, AddCommMonoid (β a)]
    (s : Finset ι) (f : ι → ∀ a, β a) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

lemma lan_eq_sum_single (X : SemisimplicialCh) {p q : Nat} (y : lanObj X p q) :
    y = ∑ σ : Surj p, lanSingle X σ (y σ) := by
  funext τ
  rw [pi_sum_apply, Finset.sum_eq_single τ]
  · exact (lanSingle_self X τ (y τ)).symm
  · intro σ _ hne; exact lanSingle_ne X hne (y σ)
  · intro h; exact False.elim (h (Finset.mem_univ _))

def lanDv (X : SemisimplicialCh) (p q : Nat) : lanObj X p (q + 1) →+ lanObj X p q where
  toFun y σ := X.dv σ.1.1.1 q (y σ)
  map_zero' := by funext σ; exact map_zero _
  map_add' a b := by funext σ; exact map_add _ _ _

def lanD (X : SemisimplicialCh) (p q : Nat) (i : Fin (p + 2)) :
    lanObj X (p + 1) q →+ lanObj X p q where
  toFun y τ :=
    ∑ σ : Surj (p + 1),
      if h : epiOfMono (σ.1.2 ∘ Fin.succAbove i) (σ.2.1.comp (Fin.strictMono_succAbove i).monotone) = τ then
        cast (congrArg (fun s : Surj p => X.obj s.1.1.1 q) h)
          (mapMono X q (monoOfMono (σ.1.2 ∘ Fin.succAbove i) (σ.2.1.comp (Fin.strictMono_succAbove i).monotone))
            (monoOfMono_strictMono _ _) (y σ))
      else 0
  map_zero' := by
    funext τ
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with h
    · cases h; change mapMono X q _ _ 0 = 0; rw [map_zero]
    · rfl
  map_add' a b := by
    funext τ
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · cases h; simp only [cast_eq, map_add]
    · rw [add_zero]

def lanS (X : SemisimplicialCh) (p q : Nat) (j : Fin (p + 1)) :
    lanObj X p q →+ lanObj X (p + 1) q where
  toFun y τ :=
    ∑ σ : Surj p,
      if h : compCodeg p j σ = τ then
        cast (congrArg (fun s : Surj (p + 1) => X.obj s.1.1.1 q) h) (y σ)
      else 0
  map_zero' := by
    funext τ
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with h
    · cases h; rfl
    · rfl
  map_add' a b := by
    funext τ
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · cases h; rfl
    · rw [add_zero]

lemma lanS_single (X : SemisimplicialCh) {p q : Nat} (j : Fin (p + 1))
    (σ : Surj p) (x : X.obj σ.1.1.1 q) :
    lanS X p q j (lanSingle X σ x) = lanSingle X (compCodeg p j σ) x := by
  funext τ
  change (∑ σ' : Surj p, if h : compCodeg p j σ' = τ then
      cast (congrArg (fun s : Surj (p + 1) => X.obj s.1.1.1 q) h) (lanSingle X σ x σ') else 0) =
    lanSingle X (compCodeg p j σ) x τ
  rw [Finset.sum_eq_single σ]
  · rw [lanSingle_self]; rfl
  · intro σ' _ hne
    rw [lanSingle_ne X hne.symm]
    split_ifs with h
    · cases h; rfl
    · rfl
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma lanD_single (X : SemisimplicialCh) {p q : Nat} (i : Fin (p + 2))
    (σ : Surj (p + 1)) (x : X.obj σ.1.1.1 q) :
    lanD X p q i (lanSingle X σ x) =
      lanSingle X (epiOfMono (σ.1.2 ∘ Fin.succAbove i) (σ.2.1.comp (Fin.strictMono_succAbove i).monotone))
        (mapMono X q (monoOfMono (σ.1.2 ∘ Fin.succAbove i) (σ.2.1.comp (Fin.strictMono_succAbove i).monotone))
          (monoOfMono_strictMono _ _) x) := by
  funext τ
  change (∑ σ' : Surj (p + 1), if h : epiOfMono (σ'.1.2 ∘ Fin.succAbove i) _ = τ then
      cast _ (mapMono X q (monoOfMono (σ'.1.2 ∘ Fin.succAbove i) _) _ (lanSingle X σ x σ')) else 0) = _
  rw [Finset.sum_eq_single σ]
  · rw [lanSingle_self]; rfl
  · intro σ' _ hne
    rw [lanSingle_ne X hne.symm, map_zero]
    split_ifs with h
    · cases h; rfl
    · rfl
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma lan_ext_single {X : SemisimplicialCh} {p q : Nat} {A : Type} [AddCommGroup A]
    (f g : lanObj X p q →+ A)
    (h : ∀ (σ : Surj p) (x : X.obj σ.1.1.1 q), f (lanSingle X σ x) = g (lanSingle X σ x))
    (y : lanObj X p q) : f y = g y := by
  rw [lan_eq_sum_single X y, map_sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ => h σ (y σ)

lemma lanSingle_congr (X : SemisimplicialCh) {p q : Nat} {σ₁ σ₂ : Surj p} (h : σ₁ = σ₂)
    (x : X.obj σ₁.1.1.1 q) :
    lanSingle X σ₁ x = lanSingle X σ₂ (cast (congrArg (fun s : Surj p => X.obj s.1.1.1 q) h) x) := by
  subst h; rfl

set_option maxHeartbeats 800000 in
lemma lanD_comp_lanD_single (X : SemisimplicialCh) {p q : Nat}
    (i : Fin (p + 2)) (j : Fin (p + 3)) (hij : i.1 < j.1)
    (σ : Surj (p + 2)) (x : X.obj σ.1.1.1 q) :
    lanD X p q i (lanD X (p + 1) q j (lanSingle X σ x)) =
      lanD X p q ⟨j.1 - 1, by omega⟩ (lanD X (p + 1) q ⟨i.1, by omega⟩ (lanSingle X σ x)) := by
  rw [lanD_single, lanD_single, lanD_single, lanD_single]
  let f : Fin (p + 1) → Fin (σ.1.1.1 + 1) := σ.1.2 ∘ Fin.succAbove j ∘ Fin.succAbove i
  have hf : Monotone f := σ.2.1.comp ((Fin.strictMono_succAbove j).comp (Fin.strictMono_succAbove i)).monotone
  have hcomp_cosimp : ∀ a : Fin (p + 1),
      Fin.succAbove j (Fin.succAbove i a) =
        Fin.succAbove ⟨i.1, by have := i.2; omega⟩ (Fin.succAbove ⟨j.1 - 1, by have := j.2; omega⟩ a) := by
    intro a
    have h1 := succAbove_comp_succAbove_of_lt ⟨i.1, by have := i.2; omega⟩ ⟨j.1 - 1, by have := j.2; omega⟩
      (by dsimp only; omega) a
    have hj_eq : (⟨(⟨j.1 - 1, by have := j.2; omega⟩ : Fin (p + 2)).1 + 1, by have := j.2; omega⟩ : Fin (p + 3)) = j :=
      Fin.ext (by dsimp only; omega)
    have hi_eq : (⟨(⟨i.1, by have := i.2; omega⟩ : Fin (p + 3)).1, by have := i.2; omega⟩ : Fin (p + 2)) = i :=
      Fin.ext rfl
    rw [hj_eq, hi_eq] at h1
    exact h1.symm
  let hfj : Monotone (σ.1.2 ∘ Fin.succAbove j) := σ.2.1.comp (Fin.strictMono_succAbove j).monotone
  let hfji : Monotone ((epiOfMono _ hfj).1.2 ∘ Fin.succAbove i) :=
    (epiOfMono _ hfj).2.1.comp (Fin.strictMono_succAbove i).monotone
  have hL := epiMono_unique hf
    (epiOfMono _ hfji)
    (monoOfMono _ hfj ∘ monoOfMono _ hfji)
    ((monoOfMono_strictMono _ hfj).comp (monoOfMono_strictMono _ hfji))
    (fun a => by
      change monoOfMono _ hfj (monoOfMono _ hfji ((epiOfMono _ hfji).1.2 a)) = σ.1.2 (Fin.succAbove j (Fin.succAbove i a))
      rw [epiMono_comp _ hfji, Function.comp_apply, epiMono_comp _ hfj]; rfl)
  let hfi : Monotone (σ.1.2 ∘ Fin.succAbove ⟨i.1, by omega⟩) :=
    σ.2.1.comp (Fin.strictMono_succAbove _).monotone
  let hfij : Monotone ((epiOfMono _ hfi).1.2 ∘ Fin.succAbove ⟨j.1 - 1, by omega⟩) :=
    (epiOfMono _ hfi).2.1.comp (Fin.strictMono_succAbove _).monotone
  have hR := epiMono_unique hf
    (epiOfMono _ hfij)
    (monoOfMono _ hfi ∘ monoOfMono _ hfij)
    ((monoOfMono_strictMono _ hfi).comp (monoOfMono_strictMono _ hfij))
    (fun a => by
      change monoOfMono _ hfi (monoOfMono _ hfij ((epiOfMono _ hfij).1.2 a)) = σ.1.2 (Fin.succAbove j (Fin.succAbove i a))
      rw [epiMono_comp _ hfij, Function.comp_apply, epiMono_comp _ hfi, Function.comp_apply, hcomp_cosimp])
  rcases hL with ⟨heL, hmL⟩
  rcases hR with ⟨heR, hmR⟩
  rw [← AddMonoidHom.comp_apply, ← mapMono_comp, ← AddMonoidHom.comp_apply, ← mapMono_comp]
  have hrew : ∀ (e : Surj p) (he : e = epiOfMono f hf)
      (μ : Fin (e.1.1.1 + 1) → Fin (σ.1.1.1 + 1)) (hμ : StrictMono μ)
      (hm : ∀ a, μ a = monoOfMono f hf (cast (congrArg (fun s : Surj p => Fin (s.1.1.1 + 1)) he) a)),
      lanSingle X e (mapMono X q μ hμ x) =
        lanSingle X (epiOfMono f hf) (mapMono X q (monoOfMono f hf) (monoOfMono_strictMono f hf) x) := by
    intro e he μ hμ hm; subst he
    congr 1; rw [mapMono_congr X q hμ (monoOfMono_strictMono f hf) (funext hm)]
  rw [hrew _ heL _ _ hmL, hrew _ heR _ _ hmR]

def lan (X : SemisimplicialCh) : SimplicialCh where
  obj := lanObj X
  inst := instAddCommGroupLanObj X
  dv := lanDv X
  dv_sq p q y := by funext σ; exact X.dv_sq σ.1.1.1 q (y σ)
  d := lanD X
  d_dv p q i y := by
    refine lan_ext_single ((lanD X p q i).comp (lanDv X (p + 1) q)) ((lanDv X p q).comp (lanD X p (q + 1) i)) ?_ y
    intro σ x
    change lanD X p q i (lanDv X (p + 1) q (lanSingle X σ x)) = lanDv X p q (lanD X p (q + 1) i (lanSingle X σ x))
    have hdv_single : ∀ {r : Nat} (τ : Surj r) (z : X.obj τ.1.1.1 (q + 1)),
        lanDv X r q (lanSingle X τ z) = lanSingle X τ (X.dv τ.1.1.1 q z) := by
      intro r τ z; funext τ'
      change X.dv τ'.1.1.1 q (lanSingle X τ z τ') = lanSingle X τ (X.dv τ.1.1.1 q z) τ'
      unfold lanSingle; split_ifs with h
      · subst h; rfl
      · exact map_zero _
    rw [hdv_single, lanD_single, lanD_single, hdv_single, mapMono_dv]
  d_d p q i j hij y := by
    refine lan_ext_single ((lanD X p q i).comp (lanD X (p + 1) q j))
      ((lanD X p q ⟨j.1 - 1, by omega⟩).comp (lanD X (p + 1) q ⟨i.1, by omega⟩)) ?_ y
    intro σ x
    exact lanD_comp_lanD_single X i j hij σ x
  s := lanS X
  s_dv p q j y := by
    refine lan_ext_single ((lanS X p q j).comp (lanDv X p q)) ((lanDv X (p + 1) q).comp (lanS X p (q + 1) j)) ?_ y
    intro σ x
    change lanS X p q j (lanDv X p q (lanSingle X σ x)) = lanDv X (p + 1) q (lanS X p (q + 1) j (lanSingle X σ x))
    have hdv_single : ∀ {r : Nat} (τ : Surj r) (z : X.obj τ.1.1.1 (q + 1)),
        lanDv X r q (lanSingle X τ z) = lanSingle X τ (X.dv τ.1.1.1 q z) := by
      intro r τ z; funext τ'
      change X.dv τ'.1.1.1 q (lanSingle X τ z τ') = lanSingle X τ (X.dv τ.1.1.1 q z) τ'
      unfold lanSingle; split_ifs with h
      · subst h; rfl
      · exact map_zero _
    rw [hdv_single, lanS_single, lanS_single, hdv_single]
  s_s p q i j hij y := by
    refine lan_ext_single ((lanS X (p + 1) q ⟨i.1, by omega⟩).comp (lanS X p q j))
      ((lanS X (p + 1) q ⟨j.1 + 1, by omega⟩).comp (lanS X p q i)) ?_ y
    intro σ x
    change lanS X (p + 1) q ⟨i.1, by omega⟩ (lanS X p q j (lanSingle X σ x)) =
      lanS X (p + 1) q ⟨j.1 + 1, by omega⟩ (lanS X p q i (lanSingle X σ x))
    rw [lanS_single, lanS_single, lanS_single, lanS_single]
    have hcomp : compCodeg (p + 1) ⟨i.1, by omega⟩ (compCodeg p j σ) =
        compCodeg (p + 1) ⟨j.1 + 1, by omega⟩ (compCodeg p i σ) := by
      apply surj_ext; intro a
      change (σ.1.2 (codeg p j (codeg (p + 1) ⟨i.1, by omega⟩ a))).1 =
        (σ.1.2 (codeg p i (codeg (p + 1) ⟨j.1 + 1, by omega⟩ a))).1
      rw [codeg_comp_codeg_of_le i j hij a]
    exact lanSingle_congr X hcomp x
  d_s_lt p q i j hij y := by
    refine lan_ext_single ((lanD X (p + 1) q i).comp (lanS X (p + 1) q j))
      ((lanS X p q ⟨j.1 - 1, by omega⟩).comp (lanD X p q ⟨i.1, by omega⟩)) ?_ y
    intro σ x
    change lanD X (p + 1) q i (lanS X (p + 1) q j (lanSingle X σ x)) =
      lanS X p q ⟨j.1 - 1, by omega⟩ (lanD X p q ⟨i.1, by omega⟩ (lanSingle X σ x))
    rw [lanS_single, lanD_single, lanD_single, lanS_single]
    have hcomp_eq : ∀ a : Fin (p + 2),
        codeg (p + 1) j (Fin.succAbove i a) =
          Fin.succAbove ⟨i.1, by have := j.2; omega⟩ (codeg p ⟨j.1 - 1, by have := j.2; omega⟩ a) := by
      intro a; apply Fin.ext; simp only [codeg, succAbove_val]; split_ifs <;> omega
    let hfm : Monotone (σ.1.2 ∘ Fin.succAbove ⟨i.1, by omega⟩) :=
      σ.2.1.comp (Fin.strictMono_succAbove _).monotone
    have huniq := epiMono_unique
      (f := (compCodeg (p + 1) j σ).1.2 ∘ Fin.succAbove i)
      ((compCodeg (p + 1) j σ).2.1.comp (Fin.strictMono_succAbove i).monotone)
      (compCodeg p ⟨j.1 - 1, by omega⟩ (epiOfMono _ hfm))
      (monoOfMono _ hfm)
      (monoOfMono_strictMono _ hfm)
      (fun a => by
        change monoOfMono _ hfm ((epiOfMono _ hfm).1.2 (codeg p ⟨j.1 - 1, _⟩ a)) = σ.1.2 (codeg (p + 1) j (Fin.succAbove i a))
        rw [epiMono_comp, hcomp_eq]; rfl)
    rcases huniq with ⟨hepi, hmono⟩
    have hrew : ∀ (e1 e2 : Surj (p + 1)) (he : e1 = e2)
        (μ1 : Fin (e1.1.1.1 + 1) → Fin (σ.1.1.1 + 1)) (hμ1 : StrictMono μ1)
        (μ2 : Fin (e2.1.1.1 + 1) → Fin (σ.1.1.1 + 1)) (hμ2 : StrictMono μ2)
        (hm : ∀ a, μ1 a = μ2 (cast (congrArg (fun s : Surj (p + 1) => Fin (s.1.1.1 + 1)) he) a)),
        lanSingle X e2 (mapMono X q μ2 hμ2 x) = lanSingle X e1 (mapMono X q μ1 hμ1 x) := by
      intro e1 e2 he μ1 hμ1 μ2 hμ2 hm; subst he
      congr 1; rw [mapMono_congr X q hμ2 hμ1 (funext fun a => (hm a).symm)]
    exact hrew _ _ hepi _ _ _ _ hmono
  d_s_eq p q j y := by
    refine lan_ext_single ((lanD X p q ⟨j.1, by omega⟩).comp (lanS X p q j)) (AddMonoidHom.id _) ?_ y
    intro σ x
    change lanD X p q ⟨j.1, by omega⟩ (lanS X p q j (lanSingle X σ x)) = lanSingle X σ x
    rw [lanS_single, lanD_single]
    have hcomp_eq : ∀ a : Fin (p + 1), codeg p j (Fin.succAbove ⟨j.1, by omega⟩ a) = a := by
      intro a; apply Fin.ext; simp only [codeg, succAbove_val]; split_ifs <;> omega
    have huniq := epiMono_unique
      (f := (compCodeg p j σ).1.2 ∘ Fin.succAbove ⟨j.1, by omega⟩)
      ((compCodeg p j σ).2.1.comp (Fin.strictMono_succAbove _).monotone)
      σ id strictMono_id
      (fun a => by change σ.1.2 a = σ.1.2 (codeg p j (Fin.succAbove ⟨j.1, by omega⟩ a)); rw [hcomp_eq])
    rcases huniq with ⟨hepi, hmono⟩
    have hrew : ∀ (e : Surj p) (he : σ = e)
        (μ : Fin (e.1.1.1 + 1) → Fin (σ.1.1.1 + 1)) (hμ : StrictMono μ)
        (hm : ∀ a, id a = μ (cast (congrArg (fun s : Surj p => Fin (s.1.1.1 + 1)) he) a)),
        lanSingle X e (mapMono X q μ hμ x) = lanSingle X σ x := by
      intro e he μ hμ hm; subst he
      congr 1; rw [mapMono_congr X q hμ strictMono_id (funext fun a => (hm a).symm), mapMono_id]
    exact hrew _ hepi _ _ hmono
  d_s_succ p q j y := by
    refine lan_ext_single ((lanD X p q ⟨j.1 + 1, by omega⟩).comp (lanS X p q j)) (AddMonoidHom.id _) ?_ y
    intro σ x
    change lanD X p q ⟨j.1 + 1, by omega⟩ (lanS X p q j (lanSingle X σ x)) = lanSingle X σ x
    rw [lanS_single, lanD_single]
    have hcomp_eq : ∀ a : Fin (p + 1), codeg p j (Fin.succAbove ⟨j.1 + 1, by omega⟩ a) = a := by
      intro a; apply Fin.ext; simp only [codeg, succAbove_val]; split_ifs <;> omega
    have huniq := epiMono_unique
      (f := (compCodeg p j σ).1.2 ∘ Fin.succAbove ⟨j.1 + 1, by omega⟩)
      ((compCodeg p j σ).2.1.comp (Fin.strictMono_succAbove _).monotone)
      σ id strictMono_id
      (fun a => by change σ.1.2 a = σ.1.2 (codeg p j (Fin.succAbove ⟨j.1 + 1, by omega⟩ a)); rw [hcomp_eq])
    rcases huniq with ⟨hepi, hmono⟩
    have hrew : ∀ (e : Surj p) (he : σ = e)
        (μ : Fin (e.1.1.1 + 1) → Fin (σ.1.1.1 + 1)) (hμ : StrictMono μ)
        (hm : ∀ a, id a = μ (cast (congrArg (fun s : Surj p => Fin (s.1.1.1 + 1)) he) a)),
        lanSingle X e (mapMono X q μ hμ x) = lanSingle X σ x := by
      intro e he μ hμ hm; subst he
      congr 1; rw [mapMono_congr X q hμ strictMono_id (funext fun a => (hm a).symm), mapMono_id]
    exact hrew _ hepi _ _ hmono
  d_s_gt p q i j hij y := by
    refine lan_ext_single ((lanD X (p + 1) q i).comp (lanS X (p + 1) q j))
      ((lanS X p q ⟨j.1, by omega⟩).comp (lanD X p q ⟨i.1 - 1, by omega⟩)) ?_ y
    intro σ x
    change lanD X (p + 1) q i (lanS X (p + 1) q j (lanSingle X σ x)) =
      lanS X p q ⟨j.1, by omega⟩ (lanD X p q ⟨i.1 - 1, by omega⟩ (lanSingle X σ x))
    rw [lanS_single, lanD_single, lanD_single, lanS_single]
    have hcomp_eq : ∀ a : Fin (p + 2),
        codeg (p + 1) j (Fin.succAbove i a) =
          Fin.succAbove ⟨i.1 - 1, by have := i.2; omega⟩ (codeg p ⟨j.1, by have := j.2; omega⟩ a) := by
      intro a; apply Fin.ext; simp only [codeg, succAbove_val]; split_ifs <;> omega
    let hfm : Monotone (σ.1.2 ∘ Fin.succAbove ⟨i.1 - 1, by omega⟩) :=
      σ.2.1.comp (Fin.strictMono_succAbove _).monotone
    have huniq := epiMono_unique
      (f := (compCodeg (p + 1) j σ).1.2 ∘ Fin.succAbove i)
      ((compCodeg (p + 1) j σ).2.1.comp (Fin.strictMono_succAbove i).monotone)
      (compCodeg p ⟨j.1, by omega⟩ (epiOfMono _ hfm))
      (monoOfMono _ hfm)
      (monoOfMono_strictMono _ hfm)
      (fun a => by
        change monoOfMono _ hfm ((epiOfMono _ hfm).1.2 (codeg p ⟨j.1, _⟩ a)) = σ.1.2 (codeg (p + 1) j (Fin.succAbove i a))
        rw [epiMono_comp, hcomp_eq]; rfl)
    rcases huniq with ⟨hepi, hmono⟩
    have hrew : ∀ (e1 e2 : Surj (p + 1)) (he : e1 = e2)
        (μ1 : Fin (e1.1.1.1 + 1) → Fin (σ.1.1.1 + 1)) (hμ1 : StrictMono μ1)
        (μ2 : Fin (e2.1.1.1 + 1) → Fin (σ.1.1.1 + 1)) (hμ2 : StrictMono μ2)
        (hm : ∀ a, μ1 a = μ2 (cast (congrArg (fun s : Surj (p + 1) => Fin (s.1.1.1 + 1)) he) a)),
        lanSingle X e2 (mapMono X q μ2 hμ2 x) = lanSingle X e1 (mapMono X q μ1 hμ1 x) := by
      intro e1 e2 he μ1 hμ1 μ2 hμ2 hm; subst he
      congr 1; rw [mapMono_congr X q hμ2 hμ1 (funext fun a => (hm a).symm)]
    exact hrew _ _ hepi _ _ _ _ hmono

def lanEta (X : SemisimplicialCh) : SemisimplicialChHom X (lan X).toSemisimplicialCh where
  toFun p q :=
    { toFun := fun x => lanSingle X (idSurj p) x
      map_zero' := by
        funext τ
        change lanSingle X (idSurj p) 0 τ = 0
        unfold lanSingle
        split_ifs with h
        · cases h; rfl
        · rfl
      map_add' := fun a b => by
        funext τ; change lanSingle X (idSurj p) (a + b) τ = lanSingle X (idSurj p) a τ + lanSingle X (idSurj p) b τ
        unfold lanSingle; split_ifs with h
        · cases h; rfl
        · exact (add_zero (0 : X.obj τ.1.1.1 q)).symm }
  comm_dv p q x := by
    funext τ; change lanSingle X (idSurj p) (X.dv p q x) τ = X.dv τ.1.1.1 q (lanSingle X (idSurj p) x τ)
    unfold lanSingle; split_ifs with h
    · subst h; rfl
    · exact (map_zero _).symm
  comm_d p q i x := by
    change lanSingle X (idSurj p) (X.d p q i x) = lanD X p q i (lanSingle X (idSurj (p + 1)) x)
    rw [lanD_single]
    have huniq := epiMono_unique
      (f := (idSurj (p + 1)).1.2 ∘ Fin.succAbove i)
      ((idSurj (p + 1)).2.1.comp (Fin.strictMono_succAbove i).monotone)
      (idSurj p) (Fin.succAbove i) (Fin.strictMono_succAbove i) (fun _ => rfl)
    rcases huniq with ⟨hepi, hmono⟩
    have hrew : ∀ (e : Surj p) (he : idSurj p = e)
        (μ : Fin (e.1.1.1 + 1) → Fin (p + 2)) (hμ : StrictMono μ)
        (hm : ∀ a, Fin.succAbove i a = μ (cast (congrArg (fun s : Surj p => Fin (s.1.1.1 + 1)) he) a)),
        lanSingle X (idSurj p) (X.d p q i x) = lanSingle X e (mapMono X q μ hμ x) := by
      intro e he μ hμ hm; subst he
      congr 1
      have hfeq : μ = Fin.succAbove i ∘ id := by funext a; exact (hm a).symm
      rw [mapMono_congr X q hμ ((Fin.strictMono_succAbove i).comp strictMono_id) hfeq,
        mapMono_succAbove X q i id strictMono_id, AddMonoidHom.comp_apply, mapMono_id]
    exact hrew _ hepi _ _ hmono

lemma lan_mapSurj_single (X : SemisimplicialCh) :
    ∀ {p q : Nat} (σ : Surj p) (x : X.obj σ.1.1.1 q),
      mapSurj (lan X) q σ (lanEta X |>.toFun σ.1.1.1 q x) = lanSingle X σ x := by
  intro p
  induction p with
  | zero =>
    intro q σ x
    have hk : σ.1.1.1 = 0 := by have := σ.1.1.2; omega
    have hσ : σ = idSurj 0 := eq_idSurj_of_k_eq σ hk
    subst hσ
    rw [mapSurj_id]; rfl
  | succ p ih =>
    intro q σ x
    by_cases hlt : σ.1.1.1 < p + 1
    · let j := maxRepeat σ hlt
      let hj := (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty σ hlt))).2
      let fac := factorCodeg j σ hj
      have hstep : ∀ (τ : Surj (p + 1)) (σ' : Surj p) (hτ : τ = compCodeg p j σ') (z : X.obj τ.1.1.1 q),
          mapSurj (lan X) q τ ((lanEta X).toFun τ.1.1.1 q z) = lanSingle X τ z := by
        intro τ σ' hτ z; subst hτ
        rw [mapSurj_compCodeg, ih σ' z]
        exact lanS_single X j σ' z
      exact hstep σ fac.1 fac.2.1.symm x
    · have hk : σ.1.1.1 = p + 1 := by have := σ.1.1.2; omega
      have hσ : σ = idSurj (p + 1) := eq_idSurj_of_k_eq σ hk
      subst hσ
      rw [mapSurj_id]; rfl

lemma mapSurj_comm_hom {Y Z : SimplicialCh} (f : SimplicialChHom Y Z) :
    ∀ {p q : Nat} (σ : Surj p) (x : Y.obj σ.1.1.1 q),
      f.toFun p q (mapSurj Y q σ x) = mapSurj Z q σ (f.toFun σ.1.1.1 q x) := by
  intro p
  induction p with
  | zero =>
    intro q σ x
    have hk : σ.1.1.1 = 0 := by have := σ.1.1.2; omega
    have hσ : σ = idSurj 0 := eq_idSurj_of_k_eq σ hk
    subst hσ
    rw [mapSurj_id, mapSurj_id]
  | succ p ih =>
    intro q σ x
    by_cases hlt : σ.1.1.1 < p + 1
    · let j := maxRepeat σ hlt
      let hj := (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty σ hlt))).2
      let fac := factorCodeg j σ hj
      have hstep : ∀ (τ : Surj (p + 1)) (σ' : Surj p) (hτ : τ = compCodeg p j σ') (z : Y.obj τ.1.1.1 q),
          f.toFun (p + 1) q (mapSurj Y q τ z) = mapSurj Z q τ (f.toFun τ.1.1.1 q z) := by
        intro τ σ' hτ z; subst hτ
        rw [mapSurj_compCodeg, mapSurj_compCodeg, f.comm_s, ih σ' z]
      exact hstep σ fac.1 fac.2.1.symm x
    · have hk : σ.1.1.1 = p + 1 := by have := σ.1.1.2; omega
      have hσ : σ = idSurj (p + 1) := eq_idSurj_of_k_eq σ hk
      subst hσ
      rw [mapSurj_id, mapSurj_id]

lemma lan_isLeftKanExtension (X : SemisimplicialCh) :
    IsLeftKanExtension X (lan X) (lanEta X) := by
  intro Z g
  let fFun : ∀ p q, lanObj X p q →+ Z.obj p q := fun p q =>
    { toFun := fun y => ∑ σ : Surj p, mapSurj Z q σ (g.toFun σ.1.1.1 q (y σ))
      map_zero' := Finset.sum_eq_zero fun σ _ => by change mapSurj Z q σ (g.toFun _ _ 0) = 0; rw [map_zero, map_zero]
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => by change mapSurj Z q σ (g.toFun _ _ (a σ + b σ)) = _; rw [map_add, map_add] }
  have hfFun_single : ∀ {p q : Nat} (σ : Surj p) (x : X.obj σ.1.1.1 q),
      fFun p q (lanSingle X σ x) = mapSurj Z q σ (g.toFun σ.1.1.1 q x) := by
    intro p q σ x
    change (∑ τ : Surj p, mapSurj Z q τ (g.toFun τ.1.1.1 q (lanSingle X σ x τ))) = _
    rw [Finset.sum_eq_single σ]
    · rw [lanSingle_self]
    · intro τ _ hne; rw [lanSingle_ne X hne.symm, map_zero, map_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  let f : SimplicialChHom (lan X) Z :=
    { toFun := fFun
      comm_dv := fun p q y => by
        change (∑ σ : Surj p, mapSurj Z q σ (g.toFun σ.1.1.1 q (X.dv σ.1.1.1 q (y σ)))) =
          Z.dv p q (∑ σ : Surj p, mapSurj Z (q + 1) σ (g.toFun σ.1.1.1 (q + 1) (y σ)))
        rw [map_sum]
        refine Finset.sum_congr rfl fun σ _ => by rw [g.comm_dv, mapSurj_dv]
      comm_d := fun p q i y => by
        refine lan_ext_single ((fFun p q).comp (lanD X p q i)) ((Z.d p q i).comp (fFun (p + 1) q)) ?_ y
        intro σ x
        change fFun p q (lanD X p q i (lanSingle X σ x)) = Z.d p q i (fFun (p + 1) q (lanSingle X σ x))
        rw [lanD_single, hfFun_single, hfFun_single, mapSurj_d, mapMono_comm g]
      comm_s := fun p q j y => by
        refine lan_ext_single ((fFun (p + 1) q).comp (lanS X p q j)) ((Z.s p q j).comp (fFun p q)) ?_ y
        intro σ x
        change fFun (p + 1) q (lanS X p q j (lanSingle X σ x)) = Z.s p q j (fFun p q (lanSingle X σ x))
        rw [lanS_single, hfFun_single, hfFun_single, mapSurj_compCodeg] }
  refine ⟨f, ?_, ?_⟩
  · intro p q x
    change fFun p q (lanSingle X (idSurj p) x) = g.toFun p q x
    rw [hfFun_single, mapSurj_id]
  · intro f' hf' p q y
    refine lan_ext_single (f'.toFun p q) (f.toFun p q) ?_ y
    intro σ x
    rw [hfFun_single, ← lan_mapSurj_single X σ x]
    exact (mapSurj_comm_hom f' σ ((lanEta X).toFun σ.1.1.1 q x)).trans
      (congrArg (mapSurj Z q σ) (hf' σ.1.1.1 q x))

-- Quotient map C(Lan(X)) -> C(X) and isomorphism N(Lan(X)) ~= C(X)

def lanQuot (X : SemisimplicialCh) :
    BicomplexHom (unnormBicomplex (lan X).toSemisimplicialCh) (unnormBicomplex X) where
  toFun p q :=
    { toFun := fun y => y (idSurj p)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm_dv _ _ _ := rfl
  comm_dh p q y := by
    refine lan_ext_single
      ((AddMonoidHom.mk' (fun z : lanObj X p q => z (idSurj p)) (fun _ _ => rfl)).comp
        (unnormDh (lan X).toSemisimplicialCh p q))
      ((unnormDh X p q).comp
        (AddMonoidHom.mk' (fun z : lanObj X (p + 1) q => z (idSurj (p + 1))) (fun _ _ => rfl)))
      ?_ y
    intro σ x
    change (unnormDh (lan X).toSemisimplicialCh p q (lanSingle X σ x)) (idSurj p) =
      unnormDh X p q (lanSingle X σ x (idSurj (p + 1)))
    by_cases hσ : σ = idSurj (p + 1)
    · subst hσ
      rw [lanSingle_self]
      change (∑ i : Fin (p + 2), altSign i.1 • lanD X p q i (lanSingle X (idSurj (p + 1)) x)) (idSurj p) =
        ∑ i : Fin (p + 2), altSign i.1 • X.d p q i x
      rw [pi_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change altSign i.1 • (lanD X p q i (lanSingle X (idSurj (p + 1)) x) (idSurj p)) = _
      have hd := (lanEta X).comm_d p q i x
      change lanSingle X (idSurj p) (X.d p q i x) = lanD X p q i (lanSingle X (idSurj (p + 1)) x) at hd
      rw [← hd, lanSingle_self]
    · rw [lanSingle_ne X hσ, map_zero]
      change (∑ i : Fin (p + 2), altSign i.1 • lanD X p q i (lanSingle X σ x)) (idSurj p) = 0
      rw [pi_sum_apply]
      by_cases hklt : σ.1.1.1 < p
      · refine Finset.sum_eq_zero fun i _ => ?_
        change altSign i.1 • (lanD X p q i (lanSingle X σ x) (idSurj p)) = 0
        rw [lanD_single]
        have hne : epiOfMono (σ.1.2 ∘ Fin.succAbove i) (σ.2.1.comp (Fin.strictMono_succAbove i).monotone) ≠ idSurj p := by
          intro heq
          have h1 := congrArg (fun s : Surj p => s.1.1.1) heq
          dsimp only [epiOfMono, idSurj] at h1
          have h2 := card_image_le_cod (σ.1.2 ∘ Fin.succAbove i)
          have h3 := card_image_pos (σ.1.2 ∘ Fin.succAbove i)
          omega
        rw [lanSingle_ne X hne, zsmul_zero]
      · have hkeq : σ.1.1.1 = p := by
          have := σ.1.1.2
          have hne : σ.1.1.1 ≠ p + 1 := fun h => hσ (eq_idSurj_of_k_eq σ h)
          omega
        let j := maxRepeat σ (by omega)
        let hj := (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty σ (by omega)))).2
        let fac := factorCodeg j σ hj
        have hfac_id : fac.1 = idSurj p := eq_idSurj_of_k_eq fac.1 (by rw [fac.2.2, hkeq])
        have hσ_eq : σ = compCodeg p j (idSurj p) := by rw [← fac.2.1, hfac_id]
        have hstep : ∀ (τ : Surj (p + 1)) (hτ : τ = compCodeg p j (idSurj p)) (z : X.obj τ.1.1.1 q),
            (∑ i : Fin (p + 2), (altSign i.1 • lanD X p q i (lanSingle X τ z)) (idSurj p)) = 0 := by
          intro τ hτ z; subst hτ
          let fj : Fin (p + 2) := ⟨j.1, by have := j.2; omega⟩
          let fj1 : Fin (p + 2) := ⟨j.1 + 1, by have := j.2; omega⟩
          have hpair : (∑ i : Fin (p + 2), (altSign i.1 • lanD X p q i (lanSingle X (compCodeg p j (idSurj p)) z)) (idSurj p)) =
              (altSign fj.1 • lanD X p q fj (lanSingle X (compCodeg p j (idSurj p)) z)) (idSurj p) +
              (altSign fj1.1 • lanD X p q fj1 (lanSingle X (compCodeg p j (idSurj p)) z)) (idSurj p) := by
            rw [← Finset.sum_pair (f := fun i : Fin (p + 2) => (altSign i.1 • lanD X p q i (lanSingle X (compCodeg p j (idSurj p)) z)) (idSurj p))
              (by intro h; have := congrArg Fin.val h; dsimp only [fj, fj1] at this; omega : fj ≠ fj1)]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro i _ hni
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
            have hne1 : i.1 ≠ j.1 := fun h => hni.1 (Fin.ext h)
            have hne2 : i.1 ≠ j.1 + 1 := fun h => hni.2 (Fin.ext h)
            change altSign i.1 • (lanD X p q i (lanSingle X (compCodeg p j (idSurj p)) z) (idSurj p)) = 0
            rw [lanD_single]
            let f_ij := (compCodeg p j (idSurj p)).1.2 ∘ Fin.succAbove i
            let hf_ij : Monotone f_ij := (compCodeg p j (idSurj p)).2.1.comp (Fin.strictMono_succAbove i).monotone
            have hne_id : epiOfMono f_ij hf_ij ≠ idSurj p := by
              intro heq
              have hinj : Function.Injective f_ij := by
                intro a b hab
                have h1 : monoOfMono f_ij hf_ij ((epiOfMono f_ij hf_ij).1.2 a) =
                    monoOfMono f_ij hf_ij ((epiOfMono f_ij hf_ij).1.2 b) := by
                  rw [epiMono_comp f_ij hf_ij, epiMono_comp f_ij hf_ij]; exact hab
                have h2 := (monoOfMono_strictMono f_ij hf_ij).injective h1
                have h3 : (idSurj p).1.2 a = (idSurj p).1.2 b := by
                  have h4 := congrArg (fun s : Surj p => (s.1.2 a).1) heq
                  have h5 := congrArg (fun s : Surj p => (s.1.2 b).1) heq
                  exact Fin.ext (by rw [← h4, ← h5]; exact congrArg Fin.val h2)
                exact h3
              by_cases hilt : i.1 < j.1
              · have heq_ab : ((compCodeg p j (idSurj p)).1.2 ∘ Fin.succAbove i) ⟨j.1 - 1, by have := j.2; omega⟩ =
                    ((compCodeg p j (idSurj p)).1.2 ∘ Fin.succAbove i) ⟨j.1, by have := j.2; omega⟩ := by
                  apply Fin.ext; change (codeg p j (Fin.succAbove i ⟨j.1 - 1, _⟩)).1 = (codeg p j (Fin.succAbove i ⟨j.1, _⟩)).1
                  simp only [codeg, succAbove_val]; split_ifs <;> omega
                have := congrArg Fin.val (hinj heq_ab); dsimp only at this; omega
              · have higt : j.1 + 1 < i.1 := by omega
                have heq_ab : ((compCodeg p j (idSurj p)).1.2 ∘ Fin.succAbove i) ⟨j.1, by have := j.2; omega⟩ =
                    ((compCodeg p j (idSurj p)).1.2 ∘ Fin.succAbove i) ⟨j.1 + 1, by have := i.2; omega⟩ := by
                  apply Fin.ext; change (codeg p j (Fin.succAbove i ⟨j.1, _⟩)).1 = (codeg p j (Fin.succAbove i ⟨j.1 + 1, _⟩)).1
                  simp only [codeg, succAbove_val]; split_ifs <;> omega
                have := congrArg Fin.val (hinj heq_ab); dsimp only at this; omega
            rw [lanSingle_ne X hne_id, zsmul_zero]
          rw [hpair]
          have hd1 : lanD X p q fj (lanSingle X (compCodeg p j (idSurj p)) z) = lanSingle X (idSurj p) z := by
            rw [← lanS_single X j (idSurj p) z]
            exact (lan X).d_s_eq p q j (lanSingle X (idSurj p) z)
          have hd2 : lanD X p q fj1 (lanSingle X (compCodeg p j (idSurj p)) z) = lanSingle X (idSurj p) z := by
            rw [← lanS_single X j (idSurj p) z]
            exact (lan X).d_s_succ p q j (lanSingle X (idSurj p) z)
          change altSign fj.1 • (lanD X p q fj _ (idSurj p)) +
            altSign fj1.1 • (lanD X p q fj1 _ (idSurj p)) = 0
          rw [hd1, hd2, lanSingle_self, ← add_zsmul]
          change (altSign j.1 + altSign (j.1 + 1)) • z = 0
          rw [altSign_add_succ, zero_zsmul]
        exact hstep σ hσ_eq x

lemma lanQuot_s_zero (X : SemisimplicialCh) (p q : Nat) (j : Fin (p + 1)) (y : lanObj X p q) :
    (lanQuot X).toFun (p + 1) q ((lan X).s p q j y) = 0 := by
  refine lan_ext_single (((lanQuot X).toFun (p + 1) q).comp ((lan X).s p q j)) 0 ?_ y
  intro σ x
  change (lanS X p q j (lanSingle X σ x)) (idSurj (p + 1)) = 0
  rw [lanS_single, lanSingle_ne X (compCodeg_ne_idSurj p j σ)]

lemma lanQuot_projIter (X : SemisimplicialCh) (k p q : Nat) (y : (lan X).obj p q) :
    (lanQuot X).toFun p q (projIter (lan X) k p q y) = (lanQuot X).toFun p q y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (lanQuot X).toFun p q (projStep (lan X) k p q (projIter (lan X) k p q y)) = _
    cases p with
    | zero => rw [projStep_of_le (lan X) (by omega), ih]
    | succ p =>
      by_cases hkp : k < p + 1
      · rw [projStep_of_lt (lan X) hkp]
        change (lanQuot X).toFun (p + 1) q (projIter (lan X) k (p + 1) q y) -
          (lanQuot X).toFun (p + 1) q ((lan X).s p q ⟨k, hkp⟩ ((lan X).d p q ⟨k, by omega⟩ (projIter (lan X) k (p + 1) q y))) =
          (lanQuot X).toFun (p + 1) q y
        have hz := lanQuot_s_zero X p q ⟨k, hkp⟩ ((lan X).d p q ⟨k, by omega⟩ (projIter (lan X) k (p + 1) q y))
        rw [hz, sub_zero, ih]
      · rw [projStep_of_le (lan X) (by omega), ih]

lemma lan_normIso_left (X : SemisimplicialCh) (p q : Nat) (x : X.obj p q) :
    (bicomplexComp (lanQuot X) (normIncl (lan X).toSemisimplicialCh)).toFun p q
      ((bicomplexComp (normProj (lan X)) (unnormMap (lanEta X))).toFun p q x) = x := by
  cases p with
  | zero => exact lanSingle_self X (idSurj 0) x
  | succ p =>
    exact (lanQuot_projIter X (p + 1) (p + 1) q (lanSingle X (idSurj (p + 1)) x)).trans
      (lanSingle_self X (idSurj (p + 1)) x)

lemma lan_normIso_right (X : SemisimplicialCh) (p q : Nat)
    (y : NormObj (lan X).toSemisimplicialCh p q) :
    (bicomplexComp (normProj (lan X)) (unnormMap (lanEta X))).toFun p q
      ((bicomplexComp (lanQuot X) (normIncl (lan X).toSemisimplicialCh)).toFun p q y) = y := by
  cases p with
  | zero =>
    funext τ
    have hτ : τ = idSurj 0 := eq_idSurj_of_k_eq τ (by have := τ.1.1.2; omega)
    subst hτ
    exact lanSingle_self X (idSurj 0) (y (idSurj 0))
  | succ p =>
    apply Subtype.ext
    change projIter (lan X) (p + 1) (p + 1) q (lanSingle X (idSurj (p + 1)) (y.1 (idSurj (p + 1)))) = y.1
    have hy_norm : projIter (lan X) (p + 1) (p + 1) q y.1 = y.1 :=
      projIter_norm (lan X) (p + 1) (p + 1) q y
    trans (∑ σ : Surj (p + 1), projIter (lan X) (p + 1) (p + 1) q (lanSingle X σ (y.1 σ)))
    · symm
      refine Finset.sum_eq_single (idSurj (p + 1)) ?_ ?_
      · intro σ _ hne
        have hklt : σ.1.1.1 < p + 1 := by
          have := σ.1.1.2
          have hne' : σ.1.1.1 ≠ p + 1 := fun h => hne (eq_idSurj_of_k_eq σ h)
          omega
        let j := maxRepeat σ hklt
        let hj := (Finset.mem_filter.mp (Finset.max'_mem _ (repeatSet_nonempty σ hklt))).2
        let fac := factorCodeg j σ hj
        have hstep : ∀ (τ : Surj (p + 1)) (σ' : Surj p) (hτ : τ = compCodeg p j σ') (z : X.obj τ.1.1.1 q),
            projIter (lan X) (p + 1) (p + 1) q (lanSingle X τ z) = 0 := by
          intro τ σ' hτ z; subst hτ
          rw [← lanS_single X j σ' z]
          exact projIter_s_zero (lan X) j j.2 q _
        exact hstep σ fac.1 fac.2.1.symm (y.1 σ)
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hsum_eq : (∑ σ : Surj (p + 1), projIter (lan X) (p + 1) (p + 1) q (lanSingle X σ (y.1 σ))) =
          projIter (lan X) (p + 1) (p + 1) q (∑ σ : Surj (p + 1), lanSingle X σ (y.1 σ)) :=
        (map_sum (projIter (lan X) (p + 1) (p + 1) q) _ _).symm
      have hy_sum : (∑ σ : Surj (p + 1), lanSingle X σ (y.1 σ)) = y.1 :=
        (lan_eq_sum_single X y.1).symm
      rw [hsum_eq]
      exact (congrArg (projIter (lan X) (p + 1) (p + 1) q) hy_sum).trans hy_norm

lemma specMap_lanEps_bijective_two (X : SimplicialCh) (eps : SimplicialChHom (lan X.toSemisimplicialCh) X)
    (heps : ∀ p q x, eps.toFun p q ((lanEta X.toSemisimplicialCh).toFun p q x) = x)
    (p q : Nat) :
    Function.Bijective (specMap (normMap eps.toSemisimplicialChHom) 2 p q) := by
  let Y := lan X.toSemisimplicialCh
  have h1 : Function.Bijective (specMap (normIncl Y.toSemisimplicialCh) 2 p q) :=
    specMap_normIncl_bijective_two Y p q
  have h2 : Function.Bijective (specMap (bicomplexComp (lanQuot X.toSemisimplicialCh) (normIncl Y.toSemisimplicialCh)) 2 p q) :=
    specMap_bijective_of_inv
      (bicomplexComp (lanQuot X.toSemisimplicialCh) (normIncl Y.toSemisimplicialCh))
      (bicomplexComp (normProj Y) (unnormMap (lanEta X.toSemisimplicialCh)))
      (lan_normIso_right X.toSemisimplicialCh) (lan_normIso_left X.toSemisimplicialCh) 2 p q
  rw [specMap_comp] at h2
  have hq : Function.Bijective (specMap (lanQuot X.toSemisimplicialCh) 2 p q) := by
    constructor
    · intro a b hab
      rcases h1.2 a with ⟨a', rfl⟩
      rcases h1.2 b with ⟨b', rfl⟩
      exact congrArg (specMap (normIncl Y.toSemisimplicialCh) 2 p q) (h2.1 hab)
    · intro c
      rcases h2.2 c with ⟨a', ha'⟩
      exact ⟨specMap (normIncl Y.toSemisimplicialCh) 2 p q a', ha'⟩
  have hq_eta : specMap (lanQuot X.toSemisimplicialCh) 2 p q ∘
      specMap (unnormMap (lanEta X.toSemisimplicialCh)) 2 p q = id := by
    rw [← specMap_comp]
    have hc : specMap (bicomplexComp (lanQuot X.toSemisimplicialCh) (unnormMap (lanEta X.toSemisimplicialCh))) 2 p q =
        specMap (bicomplexId (unnormBicomplex X.toSemisimplicialCh)) 2 p q :=
      specMap_congr (fun p' q' x => lanSingle_self X.toSemisimplicialCh (idSurj p') x) 2 p q
    rw [hc, specMap_id]
  have heta : Function.Bijective (specMap (unnormMap (lanEta X.toSemisimplicialCh)) 2 p q) := by
    constructor
    · intro a b hab
      have h := congrArg (specMap (lanQuot X.toSemisimplicialCh) 2 p q) hab
      have ha := congrFun hq_eta a
      have hb := congrFun hq_eta b
      dsimp only [Function.comp_apply, id_eq] at ha hb
      rw [ha, hb] at h
      exact h
    · intro b
      refine ⟨specMap (lanQuot X.toSemisimplicialCh) 2 p q b, ?_⟩
      apply hq.1
      have h := congrFun hq_eta (specMap (lanQuot X.toSemisimplicialCh) 2 p q b)
      dsimp only [Function.comp_apply, id_eq] at h
      exact h
  have heps_eta : specMap (unnormMap eps.toSemisimplicialChHom) 2 p q ∘
      specMap (unnormMap (lanEta X.toSemisimplicialCh)) 2 p q = id := by
    rw [← specMap_comp]
    have hc : specMap (bicomplexComp (unnormMap eps.toSemisimplicialChHom) (unnormMap (lanEta X.toSemisimplicialCh))) 2 p q =
        specMap (bicomplexId (unnormBicomplex X.toSemisimplicialCh)) 2 p q :=
      specMap_congr heps 2 p q
    rw [hc, specMap_id]
  have heps_unnorm : Function.Bijective (specMap (unnormMap eps.toSemisimplicialChHom) 2 p q) := by
    constructor
    · intro a b hab
      rcases heta.2 a with ⟨a', rfl⟩
      rcases heta.2 b with ⟨b', rfl⟩
      have ha := congrFun heps_eta a'
      have hb := congrFun heps_eta b'
      dsimp only [Function.comp_apply, id_eq] at ha hb
      rw [ha, hb] at hab
      rw [hab]
    · intro c
      refine ⟨specMap (unnormMap (lanEta X.toSemisimplicialCh)) 2 p q c, ?_⟩
      exact congrFun heps_eta c
  have hX : Function.Bijective (specMap (normIncl X.toSemisimplicialCh) 2 p q) :=
    specMap_normIncl_bijective_two X p q
  have hsq : specMap (normIncl X.toSemisimplicialCh) 2 p q ∘ specMap (normMap eps.toSemisimplicialChHom) 2 p q =
      specMap (unnormMap eps.toSemisimplicialChHom) 2 p q ∘ specMap (normIncl Y.toSemisimplicialCh) 2 p q := by
    rw [← specMap_comp, ← specMap_comp]
    refine specMap_congr (fun p' q' x => ?_) 2 p q
    cases p' with
    | zero => rfl
    | succ p' => rfl
  have hcomp_bij : Function.Bijective
      (specMap (normIncl X.toSemisimplicialCh) 2 p q ∘ specMap (normMap eps.toSemisimplicialChHom) 2 p q) := by
    rw [hsq]
    exact heps_unnorm.comp h1
  constructor
  · intro a b hab
    exact hcomp_bij.1 (congrArg (specMap (normIncl X.toSemisimplicialCh) 2 p q) hab)
  · intro c
    rcases hcomp_bij.2 (specMap (normIncl X.toSemisimplicialCh) 2 p q c) with ⟨a, ha⟩
    exact ⟨a, hX.1 ha⟩

-- Uniqueness of Left Kan Extensions up to unique SimplicialCh isomorphism

lemma leftKan_iso {X : SemisimplicialCh} {Y₁ Y₂ : SimplicialCh}
    {eta₁ : SemisimplicialChHom X Y₁.toSemisimplicialCh}
    {eta₂ : SemisimplicialChHom X Y₂.toSemisimplicialCh}
    (h1 : IsLeftKanExtension X Y₁ eta₁) (h2 : IsLeftKanExtension X Y₂ eta₂) :
    ∃ (f : SimplicialChHom Y₁ Y₂) (g : SimplicialChHom Y₂ Y₁),
      (∀ p q x, f.toFun p q (eta₁.toFun p q x) = eta₂.toFun p q x) ∧
      (∀ p q x, g.toFun p q (eta₂.toFun p q x) = eta₁.toFun p q x) ∧
      (∀ p q y, g.toFun p q (f.toFun p q y) = y) ∧
      (∀ p q y, f.toFun p q (g.toFun p q y) = y) := by
  rcases h1 Y₂ eta₂ with ⟨f, hf, _⟩
  rcases h2 Y₁ eta₁ with ⟨g, hg, _⟩
  let gf : SimplicialChHom Y₁ Y₁ :=
    { toFun := fun p q => (g.toFun p q).comp (f.toFun p q)
      comm_dv := fun p q x => by dsimp only [AddMonoidHom.comp_apply]; rw [f.comm_dv, g.comm_dv]
      comm_d := fun p q i x => by dsimp only [AddMonoidHom.comp_apply]; rw [f.comm_d, g.comm_d]
      comm_s := fun p q j x => by dsimp only [AddMonoidHom.comp_apply]; rw [f.comm_s, g.comm_s] }
  let fg : SimplicialChHom Y₂ Y₂ :=
    { toFun := fun p q => (f.toFun p q).comp (g.toFun p q)
      comm_dv := fun p q x => by dsimp only [AddMonoidHom.comp_apply]; rw [g.comm_dv, f.comm_dv]
      comm_d := fun p q i x => by dsimp only [AddMonoidHom.comp_apply]; rw [g.comm_d, f.comm_d]
      comm_s := fun p q j x => by dsimp only [AddMonoidHom.comp_apply]; rw [g.comm_s, f.comm_s] }
  let id1 : SimplicialChHom Y₁ Y₁ :=
    { toFun := fun p q => AddMonoidHom.id _
      comm_dv := fun _ _ _ => rfl
      comm_d := fun _ _ _ _ => rfl
      comm_s := fun _ _ _ _ => rfl }
  let id2 : SimplicialChHom Y₂ Y₂ :=
    { toFun := fun p q => AddMonoidHom.id _
      comm_dv := fun _ _ _ => rfl
      comm_d := fun _ _ _ _ => rfl
      comm_s := fun _ _ _ _ => rfl }
  rcases h1 Y₁ eta₁ with ⟨u1, _, hu1⟩
  rcases h2 Y₂ eta₂ with ⟨u2, _, hu2⟩
  have hgf : ∀ p q y, g.toFun p q (f.toFun p q y) = y := fun p q y => by
    have h_a := hu1 gf (fun p' q' x => by change g.toFun p' q' (f.toFun p' q' (eta₁.toFun p' q' x)) = _; rw [hf, hg]) p q y
    have h_b := hu1 id1 (fun _ _ _ => rfl) p q y
    exact h_a.trans h_b.symm
  have hfg : ∀ p q y, f.toFun p q (g.toFun p q y) = y := fun p q y => by
    have h_a := hu2 fg (fun p' q' x => by change f.toFun p' q' (g.toFun p' q' (eta₂.toFun p' q' x)) = _; rw [hg, hf]) p q y
    have h_b := hu2 id2 (fun _ _ _ => rfl) p q y
    exact h_a.trans h_b.symm
  exact ⟨f, g, hf, hg, hgf, hfg⟩

lemma specMap_eps_bijective (X Y : SimplicialCh)
    (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh)
    (eps : SimplicialChHom Y X)
    (hKan : IsLeftKanExtension X.toSemisimplicialCh Y eta)
    (heps : ∀ p q x, eps.toFun p q (eta.toFun p q x) = x)
    (r p q : Nat) (hr : 2 ≤ r) :
    Function.Bijective (specMap (normMap eps.toSemisimplicialChHom) r p q) := by
  rcases leftKan_iso (lan_isLeftKanExtension X.toSemisimplicialCh) hKan with ⟨f, g, hf, hg, hgf, hfg⟩
  let eps_lan : SimplicialChHom (lan X.toSemisimplicialCh) X :=
    { toFun := fun p q => (eps.toFun p q).comp (f.toFun p q)
      comm_dv := fun p q x => by dsimp only [AddMonoidHom.comp_apply]; rw [f.comm_dv, eps.comm_dv]
      comm_d := fun p q i x => by dsimp only [AddMonoidHom.comp_apply]; rw [f.comm_d, eps.comm_d]
      comm_s := fun p q j x => by dsimp only [AddMonoidHom.comp_apply]; rw [f.comm_s, eps.comm_s] }
  have heps_lan : ∀ p q x, eps_lan.toFun p q ((lanEta X.toSemisimplicialCh).toFun p q x) = x := by
    intro p q x
    change eps.toFun p q (f.toFun p q ((lanEta X.toSemisimplicialCh).toFun p q x)) = x
    rw [hf, heps]
  have hbij_lan : ∀ p' q', Function.Bijective (specMap (normMap eps_lan.toSemisimplicialChHom) 2 p' q') :=
    specMap_lanEps_bijective_two X eps_lan heps_lan
  have hbij_f : ∀ p' q', Function.Bijective (specMap (normMap f.toSemisimplicialChHom) 2 p' q') := by
    intro p' q'
    refine specMap_bijective_of_inv (normMap f.toSemisimplicialChHom) (normMap g.toSemisimplicialChHom) ?_ ?_ 2 p' q'
    · intro p'' q'' x; cases p'' with | zero => exact hgf 0 q'' x | succ p'' => exact Subtype.ext (hgf (p'' + 1) q'' x.1)
    · intro p'' q'' y; cases p'' with | zero => exact hfg 0 q'' y | succ p'' => exact Subtype.ext (hfg (p'' + 1) q'' y.1)
  have hbij_2 : ∀ p' q', Function.Bijective (specMap (normMap eps.toSemisimplicialChHom) 2 p' q') := by
    intro p' q'
    have hcomp : specMap (normMap eps_lan.toSemisimplicialChHom) 2 p' q' =
        specMap (normMap eps.toSemisimplicialChHom) 2 p' q' ∘ specMap (normMap f.toSemisimplicialChHom) 2 p' q' := by
      rw [← specMap_comp]
      refine specMap_congr (fun p'' q'' x => ?_) 2 p' q'
      cases p'' with | zero => rfl | succ p'' => rfl
    have hbl := hbij_lan p' q'
    rw [hcomp] at hbl
    constructor
    · intro a b hab
      rcases (hbij_f p' q').2 a with ⟨a', rfl⟩
      rcases (hbij_f p' q').2 b with ⟨b', rfl⟩
      exact congrArg (specMap (normMap f.toSemisimplicialChHom) 2 p' q') (hbl.1 hab)
    · intro c
      rcases hbl.2 c with ⟨a', ha'⟩
      exact ⟨specMap (normMap f.toSemisimplicialChHom) 2 p' q' a', ha'⟩
  exact specMap_bijective_of_two (normBicomplex_isBicomplex Y.toSemisimplicialCh)
    (normBicomplex_isBicomplex X.toSemisimplicialCh)
    (normMap eps.toSemisimplicialChHom) hbij_2 r p q hr

/-! ## Section 5: Sharpness at r = 0, 1 -/

def constIntSimplicialCh : SimplicialCh where
  obj _ _ := Int
  inst _ _ := inferInstance
  dv _ _ := 0
  dv_sq _ _ _ := rfl
  d _ _ _ := AddMonoidHom.id Int
  d_dv _ _ _ _ := rfl
  d_d _ _ _ _ _ _ := rfl
  s _ _ _ := AddMonoidHom.id Int
  s_dv _ _ _ _ := rfl
  s_s _ _ _ _ _ _ := rfl
  d_s_lt _ _ _ _ _ _ := rfl
  d_s_eq _ _ _ _ := rfl
  d_s_succ _ _ _ _ := rfl
  d_s_gt _ _ _ _ _ _ := rfl

lemma constInt_norm_subsingleton (r : Nat) :
    Subsingleton (SpecE (normBicomplex constIntSimplicialCh.toSemisimplicialCh) r 1 0) := by
  constructor
  intro e1 e2
  refine Quot.inductionOn e1 fun x => Quot.inductionOn e2 fun y => ?_
  apply Quot.sound
  refine ⟨x.1 - y.1, 0, ?_, inFilt_zero _ _ _, by rw [totDiff_zero]; exact (add_zero (x.1 - y.1)).symm⟩
  intro i hi
  have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by have := i.2; dsimp only at hi ⊢; omega)
  rw [hi1]
  have hx0 : x.1 ⟨1, by omega⟩ = 0 := by
    apply Subtype.ext
    exact (x.1 ⟨1, by omega⟩).2 ⟨0, by omega⟩
  have hy0 : y.1 ⟨1, by omega⟩ = 0 := by
    apply Subtype.ext
    exact (y.1 ⟨1, by omega⟩).2 ⟨0, by omega⟩
  change x.1 ⟨1, _⟩ - y.1 ⟨1, _⟩ = 0
  rw [hx0, hy0, sub_self]

lemma constInt_unnorm_nontrivial (r : Nat) (hr : r ≤ 1) :
    ∃ a b : SpecE (unnormBicomplex constIntSimplicialCh.toSemisimplicialCh) r 1 0, a ≠ b := by
  let B := unnormBicomplex constIntSimplicialCh.toSemisimplicialCh
  let z0 : SpecZ B r 1 0 := specZZero B r 1 0
  let x1 : TotObj B (1 + 0) := fun i => if i.1 = 1 then (1 : Int) else 0
  have hx1_filt : InFilt B (1 + 0) 1 x1 := inFilt_of_le (by omega) x1
  have hx1_d : 1 + 0 = 0 ∨ InFilt B (1 + 0 - 1) ((1 : Int) - (r : Int)) (totDiffAll B (1 + 0) x1) := by
    right
    intro i hi
    have hi0 : i.1 = 0 := by have := i.2; omega
    by_cases hr0 : r = 0
    · omega
    · have hr1 : r = 1 := by omega
      subst hr1
      omega
  let z1 : SpecZ B r 1 0 := ⟨x1, hx1_filt, hx1_d⟩
  refine ⟨Quot.mk _ z0, Quot.mk _ z1, ?_⟩
  intro heq
  have hrel : SpecRel B r 1 0 z0 z1 := specRel_of_quot_eq heq
  rcases hrel with ⟨z, w, hz, hw, hdiff⟩
  have h1 := congrFun hdiff ⟨1, by omega⟩
  have hz1 : z ⟨1, by omega⟩ = 0 := hz ⟨1, by omega⟩ (by dsimp only; omega)
  have hdw1 : totDiff B (1 + 0) w ⟨1, by omega⟩ = 0 := by
    unfold totDiff
    dsimp only
    have hw2 : w ⟨2, by omega⟩ = 0 := hw ⟨2, by omega⟩ (by dsimp only; omega)
    rw [hw2, cast_zero (α := B.obj 2) (by rfl), map_zero, zero_add]
    change altSign 1 • (0 : Int) = 0
    rw [zsmul_zero]
  change (0 : Int) - (1 : Int) = z ⟨1, _⟩ + totDiff B (1 + 0) w ⟨1, _⟩ at h1
  rw [hz1, hdw1] at h1
  omega

lemma sharpness_at_01 :
    ∃ X : SimplicialCh,
      ∀ (Y : SimplicialCh) (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh)
        (eps : SimplicialChHom Y X),
        IsLeftKanExtension X.toSemisimplicialCh Y eta →
        (∀ p q x, eps.toFun p q (eta.toFun p q x) = x) →
        (∀ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) 0 1 0 →
                 SpecE (normBicomplex X.toSemisimplicialCh) 0 1 0,
          IsInducedSpecMap (normMap eps.toSemisimplicialChHom) 0 1 0 Phi →
          ¬ Function.Bijective Phi) ∧
        (∀ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) 1 1 0 →
                 SpecE (normBicomplex X.toSemisimplicialCh) 1 1 0,
          IsInducedSpecMap (normMap eps.toSemisimplicialChHom) 1 1 0 Phi →
          ¬ Function.Bijective Phi) := by
  refine ⟨constIntSimplicialCh, fun Y eta eps hKan _ => ?_⟩
  rcases leftKan_iso (lan_isLeftKanExtension constIntSimplicialCh.toSemisimplicialCh) hKan with
    ⟨f, g, _, _, hgf, hfg⟩
  have hnotbij : ∀ r, r ≤ 1 →
      ∀ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) r 1 0 →
              SpecE (normBicomplex constIntSimplicialCh.toSemisimplicialCh) r 1 0,
        ¬ Function.Bijective Phi := by
    intro r hr Phi hbij
    have hsub := constInt_norm_subsingleton r
    rcases constInt_unnorm_nontrivial r hr with ⟨a, b, hab⟩
    let iso1 := specMap (bicomplexComp (normProj (lan constIntSimplicialCh.toSemisimplicialCh))
      (unnormMap (lanEta constIntSimplicialCh.toSemisimplicialCh))) r 1 0
    let iso2 := specMap (normMap f.toSemisimplicialChHom) r 1 0
    have hbij1 : Function.Bijective iso1 :=
      specMap_bijective_of_inv
        (bicomplexComp (normProj (lan constIntSimplicialCh.toSemisimplicialCh))
          (unnormMap (lanEta constIntSimplicialCh.toSemisimplicialCh)))
        (bicomplexComp (lanQuot constIntSimplicialCh.toSemisimplicialCh)
          (normIncl (lan constIntSimplicialCh.toSemisimplicialCh).toSemisimplicialCh))
        (lan_normIso_left constIntSimplicialCh.toSemisimplicialCh)
        (lan_normIso_right constIntSimplicialCh.toSemisimplicialCh) r 1 0
    have hbij2 : Function.Bijective iso2 := by
      refine specMap_bijective_of_inv (normMap f.toSemisimplicialChHom) (normMap g.toSemisimplicialChHom) ?_ ?_ r 1 0
      · intro p'' q'' x; cases p'' with | zero => exact hgf 0 q'' x | succ p'' => exact Subtype.ext (hgf (p'' + 1) q'' x.1)
      · intro p'' q'' y; cases p'' with | zero => exact hfg 0 q'' y | succ p'' => exact Subtype.ext (hfg (p'' + 1) q'' y.1)
    have hcomp_inj : Function.Injective (Phi ∘ iso2 ∘ iso1) :=
      hbij.1.comp (hbij2.1.comp hbij1.1)
    exact hab (hcomp_inj (Subsingleton.elim _ _))
  exact ⟨fun Phi _ => hnotbij 0 (by omega) Phi, fun Phi _ => hnotbij 1 (by omega) Phi⟩

end LanDef

end OMA.P_mo_419193

theorem OMA.solution : type_of% @OMA.S_mo_419193.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    exact ⟨OMA.P_mo_419193.lan X.toSemisimplicialCh,
      OMA.P_mo_419193.lanEta X.toSemisimplicialCh,
      OMA.P_mo_419193.lan_isLeftKanExtension X.toSemisimplicialCh⟩
  · intro X Y eta eps hKan heps
    refine ⟨OMA.P_mo_419193.unnormBicomplex_isBicomplex X.toSemisimplicialCh,
      OMA.P_mo_419193.normBicomplex_isBicomplex X.toSemisimplicialCh, ?_, ?_⟩
    · intro r p q hr
      exact ⟨OMA.P_mo_419193.specMap (normMap eps.toSemisimplicialChHom) r p q,
        OMA.P_mo_419193.specMap_isInduced _ r p q,
        OMA.P_mo_419193.specMap_eps_bijective X Y eta eps hKan heps r p q hr⟩
    · intro r p q hr
      exact ⟨OMA.P_mo_419193.specMap (normIncl X.toSemisimplicialCh) r p q,
        OMA.P_mo_419193.specMap_isInduced _ r p q,
        OMA.P_mo_419193.specMap_normIncl_bijective X r p q hr⟩
  · exact OMA.P_mo_419193.sharpness_at_01
  · intro X X' iso r p q
    refine ⟨?_, ?_⟩
    · refine ⟨OMA.P_mo_419193.specMap (normMap iso.hom) r p q,
        OMA.P_mo_419193.specMap_isInduced _ r p q, ?_⟩
      refine OMA.P_mo_419193.specMap_bijective_of_inv (normMap iso.hom) (normMap iso.inv) ?_ ?_ r p q
      · intro p' q' x; cases p' with | zero => exact iso.left_inv 0 q' x | succ p' => exact Subtype.ext (iso.left_inv (p' + 1) q' x.1)
      · intro p' q' y; cases p' with | zero => exact iso.right_inv 0 q' y | succ p' => exact Subtype.ext (iso.right_inv (p' + 1) q' y.1)
    · refine ⟨OMA.P_mo_419193.specMap (unnormMap iso.hom) r p q,
        OMA.P_mo_419193.specMap_isInduced _ r p q, ?_⟩
      exact OMA.P_mo_419193.specMap_bijective_of_inv (unnormMap iso.hom) (unnormMap iso.inv)
        iso.left_inv iso.right_inv r p q
