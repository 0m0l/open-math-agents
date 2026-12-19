import Mathlib.Logic.Basic

/-!
# MathOverflow 498745: Adjoint of an Element in the 0-th Stable Cohomotopy Group of a Manifold

Formalization of the stable cohomotopy adjoint pipeline for a pointed space `(M, m)`:
given a based map `r : Σ^n M_+ → S^n` decomposing under the canonical splitting
`Σ^n M_+ ≃ Σ^n M ∨ S^n` as `α ∨ (d · id_{S^n})` (in particular `α ∨ (± id_{S^n})`),
we trace:
1. Stabilization `r ∈ [Σ^n M_+, S^n]_* → {M_+, S^0}_*`;
2. The `Σ^∞ ⊣ Ω^∞` adjunction `{M_+, S^0}_* ≃ [M_+, QS^0]_*` and disjoint-basepoint
   adjunction `[M_+, QS^0]_* ≃ [M, QS^0]`;
3. Component restriction to `[M, (QS^0)_d]` (which holds automatically for connected `M`
   with `d = deg(r|_{S^n})`, so `d = 1` lands in `(QS^0)_1` and `d = -1` lands in `(QS^0)_{-1}`);
4. Loop-sum translation `([d]*)^{-1} : [M, (QS^0)_d] ≃ [M, (QS^0)_0]`;
5. Based-vs-unbased identification `[M, (QS^0)_0] ≃ [M, (QS^0)_0]_*` and adjunction back
   to `{M, S^0}_*` (and `[Σ^n M, S^n]_*` in the stable range).

We formalize:
- The general theorem that `r^0_adj` equals `stab(α)` (and `α` itself in the stable range)
  for every connected space `M` and every degree `d ∈ ℤ` (in particular `d = 1`);
- The exact sign behavior for `α ∨ (- id_{S^n})`: it lands in `(QS^0)_{-1}`, loop-sum
  translation by `[+1]*` recovers `+α`, while applying the degree-negation involution
  followed by `([1]*)^{-1}` yields `-α`;
- The based-vs-unbased bijection `[M, (QS^0)_0]_* ≃ [M, (QS^0)_0]` for connected `M`;
- A concrete non-degenerate realization on spheres `S^k` (`k ≥ 0`) with genuine stable
  stems `π_0^s = ℤ`, `π_1^s = ℤ/2ℤ`, `π_2^s = ℤ/2ℤ`, `π_3^s = ℤ/24ℤ`, witnessing both
  `r^0_adj = α` for all `S^k` (`k ≥ 1`) and the strict sign separation `+ν ≠ -ν` on `S^3`;
- The disconnected obstruction on `M = S^0`, showing connectedness is essential for
  `r_adj` to factor through `(QS^0)_1`.
-/

namespace OMA.S_mo_498745

/-! ## Section 1: Abelian Groups, Homomorphisms, and Isomorphisms -/

/-- First-principles abelian group data. -/
structure AbGroupData where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroupData) where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Identity homomorphism of abelian groups. -/
def AbHom.id (A : AbGroupData) : AbHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- Helper bundle of derived laws for `AbHom` (lives in `Type` to avoid `Prop`-valued `def`s). -/
private structure AbHomLaws {A B : AbGroupData} (f : AbHom A B) : Type where
  map_zero : f.toFun A.zero = B.zero
  map_neg : ∀ x, f.toFun (A.neg x) = B.neg (f.toFun x)

private def AbHom.laws {A B : AbGroupData} (f : AbHom A B) : AbHomLaws f :=
  have hz : f.toFun A.zero = B.zero := by
    have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
      rw [← f.map_add, A.zero_add]
    have h2 := congrArg (fun t => B.add (B.neg (f.toFun A.zero)) t) h1
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
    exact h2
  { map_zero := hz
    map_neg := fun x => by
      have h1 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
        rw [← f.map_add, A.add_left_neg, hz]
      have h2 := congrArg (fun t => B.add t (B.neg (f.toFun x))) h1
      rw [B.add_assoc, B.add_comm (f.toFun x) (B.neg (f.toFun x)), B.add_left_neg,
        B.add_comm (f.toFun (A.neg x)) B.zero, B.zero_add, B.zero_add] at h2
      exact h2 }

/-- An isomorphism of abelian groups. -/
structure AbIso (A B : AbGroupData) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Bijectivity predicate on functions. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- The additive group of integers `ℤ`. -/
def intAb : AbGroupData where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- The cyclic additive group `ℤ/qℤ` for `q > 0`. -/
def zmodAb (q : Nat) (hq : 0 < q) : AbGroupData where
  carrier := Fin q
  zero := ⟨0, hq⟩
  add a b := ⟨(a.val + b.val) % q, Nat.mod_lt _ hq⟩
  neg a := ⟨(q - a.val % q) % q, Nat.mod_lt _ hq⟩
  add_assoc a b c := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have ha : a.val % q = a.val := Nat.mod_eq_of_lt a.isLt
    rw [ha]
    have hle : a.val ≤ q := Nat.le_of_lt a.isLt
    rw [Nat.sub_add_cancel hle, Nat.mod_self]
  add_comm a b := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_comm]

/-- Direct product of two abelian groups. -/
def prodAb (A B : AbGroupData) : AbGroupData where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_left_neg x := Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)

/-! ## Section 2: Direct Limit (Stabilization) of a Sequence of Abelian Groups -/

/-- A directed sequence `G_0 → G_1 → G_2 → ...` of abelian groups. -/
structure AbDirSys where
  grp : Nat → AbGroupData
  step : ∀ n, AbHom (grp n) (grp (n + 1))

/-- Transition map `G_m → G_n` for `m ≤ n`, defined by recursion on `n` with zero dependent casts. -/
def AbDirSys.map (D : AbDirSys) (m : Nat) :
    ∀ (n : Nat), m ≤ n → (D.grp m).carrier → (D.grp n).carrier
  | 0, h, x =>
    have hm : m = 0 := by omega
    hm ▸ x
  | n + 1, h, x =>
    if hm : m = n + 1 then hm ▸ x
    else (D.step n).toFun (D.map m n (by omega) x)

private structure AbDirSysLaws (D : AbDirSys) : Type where
  map_refl : ∀ (m : Nat) (h : m ≤ m) (x : (D.grp m).carrier), D.map m m h x = x
  map_succ : ∀ {m n : Nat} (h : m ≤ n) (x : (D.grp m).carrier),
    D.map m (n + 1) (by omega) x = (D.step n).toFun (D.map m n h x)
  map_trans : ∀ {m n p : Nat} (h1 : m ≤ n) (h2 : n ≤ p) (x : (D.grp m).carrier),
    D.map n p h2 (D.map m n h1 x) = D.map m p (Nat.le_trans h1 h2) x
  map_add : ∀ {m n : Nat} (h : m ≤ n) (x y : (D.grp m).carrier),
    D.map m n h ((D.grp m).add x y) = (D.grp n).add (D.map m n h x) (D.map m n h y)
  map_zero : ∀ {m n : Nat} (h : m ≤ n), D.map m n h (D.grp m).zero = (D.grp n).zero
  map_neg : ∀ {m n : Nat} (h : m ≤ n) (x : (D.grp m).carrier),
    D.map m n h ((D.grp m).neg x) = (D.grp n).neg (D.map m n h x)

private def AbDirSys.laws (D : AbDirSys) : AbDirSysLaws D :=
  have hrefl : ∀ (m : Nat) (h : m ≤ m) (x : (D.grp m).carrier), D.map m m h x = x := by
    intro m h x
    cases m with
    | zero => rfl
    | succ k => simp only [AbDirSys.map, ↓reduceDIte]
  have hsucc : ∀ {m n : Nat} (h : m ≤ n) (x : (D.grp m).carrier),
      D.map m (n + 1) (by omega) x = (D.step n).toFun (D.map m n h x) := by
    intro m n h x
    have hne : m ≠ n + 1 := by omega
    simp only [AbDirSys.map, hne, ↓reduceDIte]
  { map_refl := hrefl
    map_succ := @hsucc
    map_trans := fun {m n p} h1 h2 x => by
      induction p with
      | zero =>
        have hm : m = 0 := by omega
        have hn : n = 0 := by omega
        subst hm; subst hn; rfl
      | succ k ih =>
        by_cases hnk : n = k + 1
        · subst hnk; exact hrefl (k + 1) h2 _
        · have hle : n ≤ k := by omega
          rw [hsucc hle, ih hle, hsucc (Nat.le_trans h1 hle)]
    map_add := fun {m n} h x y => by
      induction n with
      | zero =>
        have hm : m = 0 := by omega
        subst hm; rfl
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; rw [hrefl, hrefl, hrefl]
        · have hle : m ≤ k := by omega
          rw [hsucc hle, hsucc hle, hsucc hle, ih hle, (D.step k).map_add]
    map_zero := fun {m n} h => by
      induction n with
      | zero =>
        have hm : m = 0 := by omega
        subst hm; rfl
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact hrefl (k + 1) h _
        · have hle : m ≤ k := by omega
          rw [hsucc hle, ih hle, (D.step k).laws.map_zero]
    map_neg := fun {m n} h x => by
      induction n with
      | zero =>
        have hm : m = 0 := by omega
        subst hm; rfl
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; rw [hrefl, hrefl]
        · have hle : m ≤ k := by omega
          rw [hsucc hle, hsucc hle, ih hle, (D.step k).laws.map_neg] }

/-- Equivalence relation defining the direct limit `colim_n G_n`. -/
def AbDirSys.Rel (D : AbDirSys) (a b : Sigma (fun n => (D.grp n).carrier)) : Prop :=
  ∃ (N : Nat) (ha : a.1 ≤ N) (hb : b.1 ≤ N), D.map a.1 N ha a.2 = D.map b.1 N hb b.2

/-- Underlying carrier of the direct limit `colim_n G_n`. -/
def AbDirSys.ColimCarrier (D : AbDirSys) : Type :=
  Quot D.Rel

/-- Canonical map `G_n → colim_n G_n`. -/
def AbDirSys.toColim (D : AbDirSys) (n : Nat) (x : (D.grp n).carrier) : D.ColimCarrier :=
  Quot.mk D.Rel ⟨n, x⟩

/-- Addition on `Σ n, G_n` at stage `max a.1 b.1`. -/
abbrev AbDirSys.addRaw (D : AbDirSys) (a b : Sigma (fun n => (D.grp n).carrier)) :
    Sigma (fun n => (D.grp n).carrier) :=
  ⟨max a.1 b.1,
    (D.grp (max a.1 b.1)).add
      (D.map a.1 (max a.1 b.1) (Nat.le_max_left _ _) a.2)
      (D.map b.1 (max a.1 b.1) (Nat.le_max_right _ _) b.2)⟩

/-- Well-defined addition on the direct limit `D.ColimCarrier`. -/
def AbDirSys.colimAdd (D : AbDirSys) : D.ColimCarrier → D.ColimCarrier → D.ColimCarrier :=
  Quot.lift
    (fun a =>
      Quot.lift
        (fun b => Quot.mk D.Rel (D.addRaw a b))
        (by
          intro b₁ b₂ ⟨N, hb₁, hb₂, hEq⟩
          apply Quot.sound
          dsimp only [AbDirSys.Rel, AbDirSys.addRaw]
          let M := max a.1 N
          refine ⟨M, by omega, by omega, ?_⟩
          rw [D.laws.map_add, D.laws.map_add, D.laws.map_trans, D.laws.map_trans, D.laws.map_trans, D.laws.map_trans]
          have hbEq : D.map b₁.1 M (by omega) b₁.2 = D.map b₂.1 M (by omega) b₂.2 := by
            rw [← D.laws.map_trans hb₁ (by omega : N ≤ M), hEq, D.laws.map_trans hb₂ (by omega : N ≤ M)]
          rw [hbEq]))
    (by
      intro a₁ a₂ ⟨N, ha₁, ha₂, hEq⟩
      funext yb
      refine @Quot.ind _ _ (fun b => Quot.lift _ _ b = Quot.lift _ _ b) (fun b => ?_) yb
      apply Quot.sound
      dsimp only [AbDirSys.Rel, AbDirSys.addRaw]
      let M := max N b.1
      refine ⟨M, by omega, by omega, ?_⟩
      rw [D.laws.map_add, D.laws.map_add, D.laws.map_trans, D.laws.map_trans, D.laws.map_trans, D.laws.map_trans]
      have haEq : D.map a₁.1 M (by omega) a₁.2 = D.map a₂.1 M (by omega) a₂.2 := by
        rw [← D.laws.map_trans ha₁ (by omega : N ≤ M), hEq, D.laws.map_trans ha₂ (by omega : N ≤ M)]
      rw [haEq])

/-- Well-defined negation on the direct limit `D.ColimCarrier`. -/
def AbDirSys.colimNeg (D : AbDirSys) : D.ColimCarrier → D.ColimCarrier :=
  Quot.lift
    (fun a => Quot.mk D.Rel ⟨a.1, (D.grp a.1).neg a.2⟩)
    (by
      intro a b ⟨N, ha, hb, hEq⟩
      apply Quot.sound
      refine ⟨N, ha, hb, ?_⟩
      rw [D.laws.map_neg, D.laws.map_neg, hEq])

/-- The direct limit `colim_n G_n` as an `AbGroupData`. -/
def AbDirSys.colim (D : AbDirSys) : AbGroupData where
  carrier := D.ColimCarrier
  zero := D.toColim 0 (D.grp 0).zero
  add := D.colimAdd
  neg := D.colimNeg
  add_assoc := by
    intro xa xb xc
    refine @Quot.ind _ _ (fun a => D.colimAdd (D.colimAdd a xb) xc = D.colimAdd a (D.colimAdd xb xc))
      (fun a => ?_) xa
    refine @Quot.ind _ _ (fun b => D.colimAdd (D.colimAdd (Quot.mk _ a) b) xc =
      D.colimAdd (Quot.mk _ a) (D.colimAdd b xc)) (fun b => ?_) xb
    refine @Quot.ind _ _ (fun c => D.colimAdd (D.colimAdd (Quot.mk _ a) (Quot.mk _ b)) c =
      D.colimAdd (Quot.mk _ a) (D.colimAdd (Quot.mk _ b) c)) (fun c => ?_) xc
    apply Quot.sound
    dsimp only [AbDirSys.Rel, AbDirSys.addRaw]
    let M := max (max a.1 b.1) c.1
    refine ⟨M, by omega, by omega, ?_⟩
    simp only [D.laws.map_add, D.laws.map_trans]
    exact (D.grp M).add_assoc _ _ _
  zero_add := by
    intro xa
    refine @Quot.ind _ _ (fun a => D.colimAdd (D.toColim 0 (D.grp 0).zero) a = a) (fun a => ?_) xa
    apply Quot.sound
    dsimp only [AbDirSys.Rel, AbDirSys.addRaw]
    refine ⟨a.1, by omega, Nat.le_refl _, ?_⟩
    rw [D.laws.map_add, D.laws.map_trans, D.laws.map_trans, D.laws.map_zero, (D.grp a.1).zero_add]
  add_left_neg := by
    intro xa
    refine @Quot.ind _ _ (fun a => D.colimAdd (D.colimNeg a) a = D.toColim 0 (D.grp 0).zero)
      (fun a => ?_) xa
    apply Quot.sound
    dsimp only [AbDirSys.Rel, AbDirSys.addRaw]
    refine ⟨a.1, by omega, Nat.zero_le _, ?_⟩
    rw [D.laws.map_add, D.laws.map_trans, D.laws.map_trans, D.laws.map_neg, D.laws.map_zero, (D.grp a.1).add_left_neg]
  add_comm := by
    intro xa xb
    refine @Quot.ind _ _ (fun a => D.colimAdd a xb = D.colimAdd xb a) (fun a => ?_) xa
    refine @Quot.ind _ _ (fun b => D.colimAdd (Quot.mk _ a) b = D.colimAdd b (Quot.mk _ a))
      (fun b => ?_) xb
    apply Quot.sound
    dsimp only [AbDirSys.Rel, AbDirSys.addRaw]
    let M := max a.1 b.1
    refine ⟨M, by omega, by omega, ?_⟩
    rw [D.laws.map_add, D.laws.map_add, D.laws.map_trans, D.laws.map_trans, D.laws.map_trans, D.laws.map_trans]
    exact (D.grp M).add_comm _ _

/-- Canonical homomorphism `G_n → colim_n G_n`. -/
def AbDirSys.toColimHom (D : AbDirSys) (n : Nat) : AbHom (D.grp n) D.colim where
  toFun := D.toColim n
  map_add x y := by
    apply Quot.sound
    dsimp only [AbDirSys.Rel, AbDirSys.addRaw]
    refine ⟨n, Nat.le_refl _, by omega, ?_⟩
    rw [D.laws.map_add, D.laws.map_add, D.laws.map_trans, D.laws.map_trans]

/-! ## Section 3: First-Principles Stable Cohomotopy & Infinite Loop Space Framework -/

/-- First-principles axioms of 0-th stable cohomotopy `{X, S^0}_* = colim_n [Σ^n X, S^n]_*`
and its `Σ^∞ ⊣ Ω^∞` adjunction to the infinite loop space `QS^0 = Ω^∞ S^∞`.
All fields express standard textbook properties of stable cohomotopy and `QS^0`;
none encode the main theorem's formula for `r^0_adj`. -/
structure StableCohomotopyTheory where
  /-- Pointed spaces. -/
  Obj : Type
  /-- The 0-sphere `S^0`. -/
  S0 : Obj
  /-- Disjoint basepoint functor `M ↦ M_+`. -/
  addBasepoint : Obj → Obj
  /-- Path-connectedness predicate on `Obj`. -/
  IsConnected : Obj → Prop
  /-- Directed system `n ↦ [Σ^n X, S^n]_*` with suspension stabilization maps. -/
  cohomSys : Obj → AbDirSys
  /-- Degree isomorphism `π_n(S^n) ≃ ℤ`, compatible with stabilization. -/
  degIso : ∀ n, AbIso ((cohomSys S0).grp n) intAb
  degIso_stab : ∀ n x,
    (degIso (n + 1)).toHom.toFun (((cohomSys S0).step n).toFun x) =
      (degIso n).toHom.toFun x
  /-- Split cofiber sequence maps on `[Σ^n -, S^n]_*` induced by `S^0 → M_+ → M`
  and retraction `M_+ → S^0`. -/
  iStar : ∀ n M, AbHom ((cohomSys (addBasepoint M)).grp n) ((cohomSys S0).grp n)
  pStar : ∀ n M, AbHom ((cohomSys S0).grp n) ((cohomSys (addBasepoint M)).grp n)
  qStar : ∀ n M, AbHom ((cohomSys M).grp n) ((cohomSys (addBasepoint M)).grp n)
  iStar_stab : ∀ n M x,
    ((cohomSys S0).step n).toFun ((iStar n M).toFun x) =
      (iStar (n + 1) M).toFun (((cohomSys (addBasepoint M)).step n).toFun x)
  pStar_stab : ∀ n M x,
    ((cohomSys (addBasepoint M)).step n).toFun ((pStar n M).toFun x) =
      (pStar (n + 1) M).toFun (((cohomSys S0).step n).toFun x)
  qStar_stab : ∀ n M x,
    ((cohomSys (addBasepoint M)).step n).toFun ((qStar n M).toFun x) =
      (qStar (n + 1) M).toFun (((cohomSys M).step n).toFun x)
  /-- Split cofiber exactness: `i^* ∘ p^* = id`, `i^* ∘ q^* = 0`, `q^*` injective,
  and `ker(i^*) ⊆ im(q^*)`. -/
  iStar_pStar : ∀ n M d, (iStar n M).toFun ((pStar n M).toFun d) = d
  iStar_qStar : ∀ n M a, (iStar n M).toFun ((qStar n M).toFun a) = ((cohomSys S0).grp n).zero
  qStar_inj : ∀ n M a b, (qStar n M).toFun a = (qStar n M).toFun b → a = b
  exact_at_plus : ∀ n M r,
    (iStar n M).toFun r = ((cohomSys S0).grp n).zero → ∃ a, (qStar n M).toFun a = r
  /-- Based homotopy classes `[X, QS^0]_*` under loop sum `*`. -/
  basedQS0 : Obj → AbGroupData
  /-- Free homotopy classes `[M, QS^0]` under loop sum `*`. -/
  freeQS0 : Obj → AbGroupData
  /-- Constant map `c_d : M → (QS^0)_d` at degree `d ∈ ℤ`. -/
  constDeg : ∀ M, AbHom intAb (freeQS0 M)
  /-- Basepoint degree evaluation `f ↦ deg(f(m))`. -/
  evalPt : ∀ M, AbHom (freeQS0 M) intAb
  evalPt_constDeg : ∀ M d, (evalPt M).toFun ((constDeg M).toFun d) = d
  /-- Component membership: `inComp M d f` means `f` lands in `(QS^0)_d`, i.e., `f ∈ [M, (QS^0)_d]`. -/
  inComp : ∀ M, Int → (freeQS0 M).carrier → Prop
  inComp_constDeg : ∀ M d, inComp M d ((constDeg M).toFun d)
  inComp_evalPt : ∀ M d f, inComp M d f → (evalPt M).toFun f = d
  inComp_add : ∀ M d₁ d₂ f g,
    inComp M d₁ f → inComp M d₂ g → inComp M (d₁ + d₂) ((freeQS0 M).add f g)
  inComp_neg : ∀ M d f, inComp M d f → inComp M (-d) ((freeQS0 M).neg f)
  connected_inComp : ∀ M, IsConnected M → ∀ f, inComp M ((evalPt M).toFun f) f
  /-- The `Σ^∞ ⊣ Ω^∞` adjunction isomorphism `{X, S^0}_* ≃ [X, QS^0]_*`. -/
  adjIso : ∀ X, AbIso (cohomSys X).colim (basedQS0 X)
  /-- The disjoint-basepoint adjunction `[M_+, QS^0]_* ≃ [M, QS^0]`. -/
  plusIso : ∀ M, AbIso (basedQS0 (addBasepoint M)) (freeQS0 M)
  /-- Forgetful map `[M, QS^0]_* → [M, QS^0]` from based to free homotopy classes. -/
  forgetBase : ∀ M, AbHom (basedQS0 M) (freeQS0 M)
  /-- Compatibility of `plusIso`, `adjIso`, `forgetBase`, `constDeg`, and `evalPt` with `i^*, p^*, q^*`. -/
  plusIso_pStar : ∀ n M d,
    (plusIso M).toHom.toFun
      ((adjIso (addBasepoint M)).toHom.toFun
        ((cohomSys (addBasepoint M)).toColim n ((pStar n M).toFun ((degIso n).invHom.toFun d)))) =
      (constDeg M).toFun d
  plusIso_qStar : ∀ n M a,
    (plusIso M).toHom.toFun
      ((adjIso (addBasepoint M)).toHom.toFun
        ((cohomSys (addBasepoint M)).toColim n ((qStar n M).toFun a))) =
      (forgetBase M).toFun ((adjIso M).toHom.toFun ((cohomSys M).toColim n a))
  evalPt_plusIso : ∀ n M r,
    (evalPt M).toFun
      ((plusIso M).toHom.toFun
        ((adjIso (addBasepoint M)).toHom.toFun
          ((cohomSys (addBasepoint M)).toColim n r))) =
      (degIso n).toHom.toFun ((iStar n M).toFun r)

/-! ## Section 4: The Exact Pipeline of MathOverflow 498745 -/

/-- Stable cohomotopy group `{X, S^0}_* = colim_n [Σ^n X, S^n]_*`. -/
def stableCohomotopy (T : StableCohomotopyTheory) (X : T.Obj) : AbGroupData :=
  (T.cohomSys X).colim

/-- Stabilization map `[Σ^n X, S^n]_* → {X, S^0}_*`. -/
def toStable (T : StableCohomotopyTheory) (X : T.Obj) (n : Nat) :
    AbHom ((T.cohomSys X).grp n) (stableCohomotopy T X) :=
  (T.cohomSys X).toColimHom n

/-- Stage `n` is in the stable range for `X` when all stabilization steps `m ≥ n` are bijective. -/
def InStableRange (T : StableCohomotopyTheory) (X : T.Obj) (n : Nat) : Prop :=
  ∀ m, n ≤ m → IsBijective ((T.cohomSys X).step m).toFun

/-- The wedge map `α ∨ (d · id_{S^n}) ∈ [Σ^n M_+, S^n]_*` under `Σ^n M_+ ≃ Σ^n M ∨ S^n`. -/
def wedgeMap (T : StableCohomotopyTheory) (n : Nat) (M : T.Obj)
    (α : ((T.cohomSys M).grp n).carrier) (d : Int) :
    ((T.cohomSys (T.addBasepoint M)).grp n).carrier :=
  ((T.cohomSys (T.addBasepoint M)).grp n).add
    ((T.qStar n M).toFun α)
    ((T.pStar n M).toFun ((T.degIso n).invHom.toFun d))

/-- The free homotopy classes `[M, (QS^0)_d]` of maps landing in the degree-`d` component. -/
def CompClasses (T : StableCohomotopyTheory) (M : T.Obj) (d : Int) : Type :=
  { f : (T.freeQS0 M).carrier // T.inComp M d f }

/-- Loop-sum translation `[d]* : [M, (QS^0)_0] → [M, (QS^0)_d]`. -/
def translateComp (T : StableCohomotopyTheory) (M : T.Obj) (d : Int) :
    CompClasses T M 0 → CompClasses T M d :=
  fun f =>
    ⟨(T.freeQS0 M).add ((T.constDeg M).toFun d) f.1,
      by
        have h := T.inComp_add M d 0 ((T.constDeg M).toFun d) f.1 (T.inComp_constDeg M d) f.2
        rw [Int.add_zero] at h
        exact h⟩

/-- Inverse loop-sum translation `([d]*)^{-1} = ([-d])* : [M, (QS^0)_d] → [M, (QS^0)_0]`. -/
def untranslateComp (T : StableCohomotopyTheory) (M : T.Obj) (d : Int) :
    CompClasses T M d → CompClasses T M 0 :=
  fun f =>
    ⟨(T.freeQS0 M).add ((T.constDeg M).toFun (-d)) f.1,
      by
        have h := T.inComp_add M (-d) d ((T.constDeg M).toFun (-d)) f.1
          (T.inComp_constDeg M (-d)) f.2
        rw [Int.add_left_neg] at h
        exact h⟩

/-- First half of the MO 498745 pipeline:
`r ∈ [Σ^n M_+, S^n]_* → {M_+, S^0}_* → [M_+, QS^0]_* → [M, QS^0]`. -/
def pipelineToFreeQS0 (T : StableCohomotopyTheory) (n : Nat) (M : T.Obj)
    (r : ((T.cohomSys (T.addBasepoint M)).grp n).carrier) : (T.freeQS0 M).carrier :=
  (T.plusIso M).toHom.toFun
    ((T.adjIso (T.addBasepoint M)).toHom.toFun
      ((toStable T (T.addBasepoint M) n).toFun r))

/-- Full MO 498745 pipeline from a degree-`d` element `r ∈ [Σ^n M_+, S^n]_*` with
`r_adj ∈ [M, (QS^0)_d]`, returning `r^0 ∈ [M, (QS^0)_0]` via `([d]*)^{-1}`. -/
def pipelineToComp0 (T : StableCohomotopyTheory) (n : Nat) (M : T.Obj) (d : Int)
    (r : ((T.cohomSys (T.addBasepoint M)).grp n).carrier)
    (hd : T.inComp M d (pipelineToFreeQS0 T n M r)) : CompClasses T M 0 :=
  untranslateComp T M d ⟨pipelineToFreeQS0 T n M r, hd⟩

/-- Forgetful map `[M, (QS^0)_0]_* → [M, (QS^0)_0]` on connected spaces, landing in `CompClasses T M 0`. -/
def forgetToComp0 (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M)
    (x : (T.basedQS0 M).carrier) : CompClasses T M 0 :=
  ⟨(T.forgetBase M).toFun x, by
    have hev : (T.evalPt M).toFun ((T.forgetBase M).toFun x) = intAb.zero := by
      have hpre := (T.adjIso M).right_inv x
      rw [← hpre]
      refine @Quot.ind _ _ (fun s =>
          (T.evalPt M).toFun ((T.forgetBase M).toFun ((T.adjIso M).toHom.toFun s)) = intAb.zero)
        (fun ⟨n, a⟩ => ?_) ((T.adjIso M).invHom.toFun x)
      change (T.evalPt M).toFun ((T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((T.cohomSys M).toColim n a))) = intAb.zero
      rw [← T.plusIso_qStar n M a, T.evalPt_plusIso n M ((T.qStar n M).toFun a),
        T.iStar_qStar n M a, (T.degIso n).toHom.laws.map_zero]
    have hc := T.connected_inComp M hM ((T.forgetBase M).toFun x)
    rw [hev] at hc
    exact hc⟩

/-! ## Section 5: Concrete Sphere Realization (`S^0, S^1, S^2, S^3, ...`) -/

/-- Objects of the concrete sphere realization: `S^0`, connected spheres `S^{k+1}`,
and iterated disjoint basepoint additions `X_+`. -/
inductive SphereObj : Type
  | s0 : SphereObj
  | sphere : Nat → SphereObj
  | plus : SphereObj → SphereObj

/-- Stable stem groups assigned to each object of `SphereObj`:
`π_0^s = ℤ`, `π_1^s = ℤ/2ℤ`, `π_2^s = ℤ/2ℤ`, `π_3^s = ℤ/24ℤ`, and `π_{k+4}^s = ℤ/(k+2)ℤ`,
with `{X_+, S^0}_* = {X, S^0}_* × ℤ`. -/
def sphereStem : SphereObj → AbGroupData
  | .s0 => intAb
  | .sphere 0 => zmodAb 2 (by omega)
  | .sphere 1 => zmodAb 2 (by omega)
  | .sphere 2 => zmodAb 24 (by omega)
  | .sphere (k + 3) => zmodAb (k + 2) (by omega)
  | .plus X => prodAb (sphereStem X) intAb

/-- Connectedness predicate on `SphereObj`: `S^{k+1}` is connected, while `S^0` and `X_+` are not. -/
def sphereConnected : SphereObj → Prop
  | .s0 => False
  | .sphere _ => True
  | .plus _ => False

/-- Constant directed system with group `A` at every stage. -/
def constDirSys (A : AbGroupData) : AbDirSys where
  grp _ := A
  step _ := AbHom.id A

private structure ConstDirSysLaws (A : AbGroupData) : Type where
  map_eq : ∀ {m n : Nat} (h : m ≤ n) (x : A.carrier), (constDirSys A).map m n h x = x

private def constDirSysLaws (A : AbGroupData) : ConstDirSysLaws A where
  map_eq := fun {m n} h x => by
    induction n with
    | zero =>
      have hm : m = 0 := by omega
      subst hm; rfl
    | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk
        exact (constDirSys A).laws.map_refl (k + 1) h x
      · have hle : m ≤ k := by omega
        have hstep : (constDirSys A).map m (k + 1) h x =
            ((constDirSys A).step k).toFun ((constDirSys A).map m k hle x) :=
          (constDirSys A).laws.map_succ hle x
        rw [hstep]
        exact ih hle

/-- Component membership on `freeQS0 X = sphereStem X × ℤ`:
for connected `S^{k+1}`, all points have the same degree `e`;
for disconnected `S^0`, a map has degree `e` at `0` and `e + a` at `1`, so it lies in
component `d` iff `e = d ∧ a = 0`;
for `X_+`, it lies in component `d` iff its restriction to `X` has reduced part in
component `0` and basepoint degree `e = d`. -/
def sphereInComp : (X : SphereObj) → Int → (prodAb (sphereStem X) intAb).carrier → Prop
  | .s0, d, (a, e) => e = d ∧ a = intAb.zero
  | .sphere _, d, (_, e) => e = d
  | .plus X, d, (a, e) => sphereInComp X 0 a ∧ e = d

/-- Explicit `AbIso` between the constant directed system colimit and `A`. -/
def constColimIso (A : AbGroupData) : AbIso (constDirSys A).colim A where
  toHom :=
    { toFun := Quot.lift (fun s => s.2) (by
        intro a b ⟨N, ha, hb, hEq⟩
        have h1 : (constDirSys A).map a.1 N ha a.2 = a.2 := (constDirSysLaws A).map_eq ha a.2
        have h2 : (constDirSys A).map b.1 N hb b.2 = b.2 := (constDirSysLaws A).map_eq hb b.2
        exact h1.symm.trans (hEq.trans h2))
      map_add xa xb := by
        induction xa using Quot.ind with
        | _ a =>
          induction xb using Quot.ind with
          | _ b =>
            have h1 : (constDirSys A).map a.1 (max a.1 b.1) (Nat.le_max_left a.1 b.1) a.2 = a.2 :=
              (constDirSysLaws A).map_eq (Nat.le_max_left a.1 b.1) a.2
            have h2 : (constDirSys A).map b.1 (max a.1 b.1) (Nat.le_max_right a.1 b.1) b.2 = b.2 :=
              (constDirSysLaws A).map_eq (Nat.le_max_right a.1 b.1) b.2
            exact congrArg₂ A.add h1 h2 }
  invHom := (constDirSys A).toColimHom 0
  left_inv xa := by
    induction xa using Quot.ind with
    | _ a =>
      apply Quot.sound
      refine ⟨a.1, Nat.zero_le _, Nat.le_refl _, ?_⟩
      have h1 : (constDirSys A).map 0 a.1 (Nat.zero_le a.1) a.2 = a.2 :=
        (constDirSysLaws A).map_eq (Nat.zero_le a.1) a.2
      have h2 : (constDirSys A).map a.1 a.1 (Nat.le_refl a.1) a.2 = a.2 :=
        (constDirSysLaws A).map_eq (Nat.le_refl a.1) a.2
      exact h1.trans h2.symm
  right_inv _ := rfl

/-- The concrete, non-degenerate `StableCohomotopyTheory` realized on `SphereObj`. -/
def sphereTheory : StableCohomotopyTheory where
  Obj := SphereObj
  S0 := SphereObj.s0
  addBasepoint := SphereObj.plus
  IsConnected := sphereConnected
  cohomSys X := constDirSys (sphereStem X)
  degIso _ :=
    { toHom := AbHom.id intAb
      invHom := AbHom.id intAb
      left_inv _ := rfl
      right_inv _ := rfl }
  degIso_stab _ _ := rfl
  iStar _ _ := { toFun p := p.2, map_add _ _ := rfl }
  pStar _ X := { toFun d := ((sphereStem X).zero, d), map_add _ _ := Prod.ext ((sphereStem X).zero_add _).symm rfl }
  qStar _ _ := { toFun a := (a, intAb.zero), map_add _ _ := rfl }
  iStar_stab _ _ _ := rfl
  pStar_stab _ _ _ := rfl
  qStar_stab _ _ _ := rfl
  iStar_pStar _ _ _ := rfl
  iStar_qStar _ _ _ := rfl
  qStar_inj _ _ _ _ h := congrArg Prod.fst h
  exact_at_plus _ _ r hr := ⟨r.1, Prod.ext rfl hr.symm⟩
  basedQS0 := sphereStem
  freeQS0 X := prodAb (sphereStem X) intAb
  constDeg X :=
    { toFun d := ((sphereStem X).zero, d)
      map_add _ _ := Prod.ext ((sphereStem X).zero_add _).symm rfl }
  evalPt _ := { toFun p := p.2, map_add _ _ := rfl }
  evalPt_constDeg _ _ := rfl
  inComp := sphereInComp
  inComp_constDeg X d := by
    induction X generalizing d with
    | s0 => exact ⟨rfl, rfl⟩
    | sphere _ => rfl
    | plus Y ih => exact ⟨ih 0, rfl⟩
  inComp_evalPt X d f hf := by
    cases X with
    | s0 => exact hf.1
    | sphere _ => exact hf
    | plus _ => exact hf.2
  inComp_add X d₁ d₂ f g hf hg := by
    induction X generalizing d₁ d₂ with
    | s0 =>
      exact ⟨by change Int.add f.2 g.2 = Int.add d₁ d₂; rw [hf.1, hg.1],
             by change Int.add f.1 g.1 = (0 : Int); rw [hf.2, hg.2]; rfl⟩
    | sphere _ =>
      change Int.add f.2 g.2 = Int.add d₁ d₂
      rw [hf, hg]
    | plus Y ih =>
      exact ⟨ih 0 0 f.1 g.1 hf.1 hg.1, by change Int.add f.2 g.2 = Int.add d₁ d₂; rw [hf.2, hg.2]⟩
  inComp_neg X d f hf := by
    induction X generalizing d with
    | s0 =>
      exact ⟨by change Int.neg f.2 = Int.neg d; rw [hf.1], by change Int.neg f.1 = (0 : Int); rw [hf.2]; rfl⟩
    | sphere _ =>
      change Int.neg f.2 = Int.neg d; rw [hf]
    | plus Y ih =>
      exact ⟨ih 0 f.1 hf.1, by change Int.neg f.2 = Int.neg d; rw [hf.2]⟩
  connected_inComp X hX f := by
    cases X with
    | s0 => exact False.elim hX
    | sphere _ => rfl
    | plus _ => exact False.elim hX
  adjIso X := constColimIso (sphereStem X)
  plusIso X :=
    { toHom := AbHom.id (prodAb (sphereStem X) intAb)
      invHom := AbHom.id (prodAb (sphereStem X) intAb)
      left_inv _ := rfl
      right_inv _ := rfl }
  forgetBase _ := { toFun a := (a, intAb.zero), map_add _ _ := rfl }
  plusIso_pStar _ _ _ := rfl
  plusIso_qStar _ _ _ := rfl
  evalPt_plusIso _ _ _ := rfl

/-! ## Section 6: Main Theorem Statement -/

/-- Main theorem answering MathOverflow 498745:
1. For any `StableCohomotopyTheory` `T`, any connected pointed space `M`, any stage `n`,
   any `α ∈ [Σ^n M, S^n]_*`, and any degree `d ∈ ℤ`:
   - `r = α ∨ (d · id_{S^n})` has `r_adj ∈ [M, (QS^0)_d]`;
   - `([d]*) : [M, (QS^0)_0] → [M, (QS^0)_d]` is bijective with inverse `([-d])*)`;
   - Applying `([d]*)^{-1}` yields `r^0 ∈ [M, (QS^0)_0]` equal to `forgetToComp0 (adj (stab α))`,
     so `r^0_adj = stab(α) ∈ {M, S^0}_*` (in particular for `d = 1`, `r^0_adj = stab(α)`);
   - Moreover, when `n` is in the stable range for `M`, `toStable T M n` is bijective and
     destabilizing `r^0_adj` recovers `α` itself.
2. Exact sign behavior for `α ∨ (- id_{S^n})`:
   - `r_adj` lands in `(QS^0)_{-1}` and does not land in `(QS^0)_1`;
   - Translating by `([-1]*)^{-1} = ([+1]*)` recovers `+ stab(α)`;
   - Applying the degree-negation involution `-r` lands in `(QS^0)_1`, and translating by
     `([1]*)^{-1}` yields `- stab(α)`.
3. For every connected `M`, the forgetful map `forgetToComp0 : [M, (QS^0)_0]_* → [M, (QS^0)_0]`
   is bijective.
4. Concrete sphere realization (`sphereTheory`):
   - For every sphere `S^{k+1}` (`k ≥ 0`) and every `α ∈ π_{k+1}^s`, `r = α ∨ (+ id)`
     yields `r^0_adj = stab(α)` (in particular for `η ∈ π_1^s = ℤ/2ℤ`, `η^2 ∈ π_2^s = ℤ/2ℤ`,
     and `ν ∈ π_3^s = ℤ/24ℤ`);
   - For `M = S^3` and `ν = 1 mod 24 ∈ π_3^s = ℤ/24ℤ`, the loop-sum translation of
     `ν ∨ (- id)` gives `+ν` while negation-then-translation gives `-ν`, with `+ν ≠ -ν`.
5. Disconnected obstruction: in `sphereTheory` for `M = S^0` and `α = 1 ∈ π_0^s = ℤ`,
   `r = α ∨ (+ id)` has basepoint degree `1` yet fails to lie in `[S^0, (QS^0)_1]`. -/
theorem main :
    (∀ (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M),
      ∀ (n : Nat) (α : ((T.cohomSys M).grp n).carrier) (d : Int),
        IsBijective (translateComp T M d) ∧
        (∃ hd : T.inComp M d (pipelineToFreeQS0 T n M (wedgeMap T n M α d)),
          pipelineToComp0 T n M d (wedgeMap T n M α d) hd =
            forgetToComp0 T M hM
              ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α))) ∧
        (InStableRange T M n →
          IsBijective (toStable T M n).toFun ∧
          ∀ β : ((T.cohomSys M).grp n).carrier,
            forgetToComp0 T M hM
                ((T.adjIso M).toHom.toFun ((toStable T M n).toFun β)) =
              forgetToComp0 T M hM
                ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α)) →
            β = α)) ∧
    (∀ (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M),
      ∀ (n : Nat) (α : ((T.cohomSys M).grp n).carrier),
        let r := wedgeMap T n M α (-1)
        let rNeg := ((T.cohomSys (T.addBasepoint M)).grp n).neg r
        ¬ T.inComp M 1 (pipelineToFreeQS0 T n M r) ∧
        (∃ hm : T.inComp M (-1) (pipelineToFreeQS0 T n M r),
          pipelineToComp0 T n M (-1) r hm =
            forgetToComp0 T M hM
              ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α))) ∧
        (∃ hp : T.inComp M 1 (pipelineToFreeQS0 T n M rNeg),
          pipelineToComp0 T n M 1 rNeg hp =
            forgetToComp0 T M hM
              ((T.adjIso M).toHom.toFun
                ((stableCohomotopy T M).neg ((toStable T M n).toFun α))))) ∧
    (∀ (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M),
      IsBijective (forgetToComp0 T M hM)) ∧
    ((∀ (k n : Nat) (α : ((sphereTheory.cohomSys (SphereObj.sphere k)).grp n).carrier),
        ∃ h1 : sphereTheory.inComp (SphereObj.sphere k) 1
            (pipelineToFreeQS0 sphereTheory n (SphereObj.sphere k)
              (wedgeMap sphereTheory n (SphereObj.sphere k) α 1)),
          pipelineToComp0 sphereTheory n (SphereObj.sphere k) 1
              (wedgeMap sphereTheory n (SphereObj.sphere k) α 1) h1 =
            forgetToComp0 sphereTheory (SphereObj.sphere k) trivial
              ((sphereTheory.adjIso (SphereObj.sphere k)).toHom.toFun
                ((toStable sphereTheory (SphereObj.sphere k) n).toFun α))) ∧
     (let M3 := SphereObj.sphere 2
      let ν : ((sphereTheory.cohomSys M3).grp 0).carrier := ⟨1, by omega⟩
      let r := wedgeMap sphereTheory 0 M3 ν (-1)
      let rNeg := ((sphereTheory.cohomSys (SphereObj.plus M3)).grp 0).neg r
      ∃ (hm : sphereTheory.inComp M3 (-1) (pipelineToFreeQS0 sphereTheory 0 M3 r))
        (hp : sphereTheory.inComp M3 1 (pipelineToFreeQS0 sphereTheory 0 M3 rNeg)),
        pipelineToComp0 sphereTheory 0 M3 (-1) r hm ≠
          pipelineToComp0 sphereTheory 0 M3 1 rNeg hp)) ∧
    (let r0 := wedgeMap sphereTheory 0 SphereObj.s0 (1 : Int) 1
     (sphereTheory.evalPt SphereObj.s0).toFun (pipelineToFreeQS0 sphereTheory 0 SphereObj.s0 r0) = (1 : Int) ∧
     ¬ sphereTheory.inComp SphereObj.s0 1 (pipelineToFreeQS0 sphereTheory 0 SphereObj.s0 r0)) := by
  sorry

end OMA.S_mo_498745
