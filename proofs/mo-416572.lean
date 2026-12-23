import OMAStatements.S_mo_416572
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

-- Credit: @evstki

namespace MO416572

open OMA.S_mo_416572

variable {F I J : Type} [Field F] {n : ℕ} {q : I → F}

abbrev Vec (F : Type) (d : ℕ) := Fin d → F

def ExactPair {U V W : Type} [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : U →ₗ[F] V) (g : V →ₗ[F] W) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧
    ∀ y, g y = 0 ↔ ∃ x, f x = y

lemma exactPair_iff {U V W : Type} [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : U →ₗ[F] V) (g : V →ₗ[F] W) :
    ExactPair f g ↔ Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.range f = LinearMap.ker g := by
  constructor
  · rintro ⟨hi, hs, h⟩
    exact ⟨hi, hs, Submodule.ext fun y => (h y).symm⟩
  · rintro ⟨hi, hs, h⟩
    exact ⟨hi, hs, fun y => (SetLike.ext_iff.mp h y).symm⟩

def Seq (X Y Z : GradedModule F n) : Prop :=
  ∃ (f : Vec F X.dim →ₗ[F] Vec F Y.dim) (g : Vec F Y.dim →ₗ[F] Vec F Z.dim),
    Intertwines X Y f ∧ Intertwines Y Z g ∧ ExactPair f g

def Iso (X Y : GradedModule F n) : Prop :=
  ∃ e : Vec F X.dim ≃ₗ[F] Vec F Y.dim, Intertwines X Y e.toLinearMap

noncomputable abbrev freeGen (X : GradedModule F n) : GradedModule F n →₀ ℤ := Finsupp.single X 1

noncomputable abbrev relations (F : Type) [Field F] (n : ℕ) := Submodule.span ℤ
  ({r | ∃ (X Y Z : GradedModule F n)
      (f : Vec F X.dim →ₗ[F] Vec F Y.dim) (g : Vec F Y.dim →ₗ[F] Vec F Z.dim),
      Intertwines X Y f ∧ Intertwines Y Z g ∧ Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.range f = LinearMap.ker g ∧ r = freeGen Y - freeGen X - freeGen Z} ∪
    Set.range (fun X : GradedModule F (n + 1) => freeGen (restrict X)))

abbrev Cok (F : Type) [Field F] (n : ℕ) := (GradedModule F n →₀ ℤ) ⧸ relations F n

noncomputable def gen (X : GradedModule F n) : Cok F n := (relations F n).mkQ (freeGen X)

lemma gen_seq {X Y Z : GradedModule F n} (h : Seq X Y Z) : gen Y = gen X + gen Z := by
  obtain ⟨f, g, hf, hg, he⟩ := h
  obtain ⟨hi, hs, hk⟩ := (exactPair_iff f g).mp he
  have hm : freeGen Y - freeGen X - freeGen Z ∈ relations F n :=
    Submodule.subset_span (Or.inl ⟨X, Y, Z, f, g, hf, hg, hi, hs, hk, rfl⟩)
  have hz := (Submodule.Quotient.mk_eq_zero _).mpr hm
  change (relations F n).mkQ (freeGen Y - freeGen X - freeGen Z) = 0 at hz
  simp only [map_sub] at hz
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hz)

lemma gen_restrict (X : GradedModule F (n + 1)) : gen (restrict X) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Or.inr ⟨X, rfl⟩))

def zeroMod (F : Type) [Field F] (n : ℕ) : GradedModule F n where
  dim := 0
  even := 0
  generator _ := 0
  projection := Subsingleton.elim _ _
  switches _ := Subsingleton.elim _ _
  squares _ := Subsingleton.elim _ _
  anticommutes _ _ _ := Subsingleton.elim _ _

lemma gen_iso {X Y : GradedModule F n} (h : Iso X Y) : gen X = gen Y := by
  obtain ⟨e, he⟩ := h
  let Z := zeroMod F n
  have hs : Seq X Y Z :=
    ⟨e, 0, he, ⟨by simp, fun _ => by simp⟩, e.injective,
      fun z => ⟨0, funext fun i => Fin.elim0 i⟩, fun y => ⟨fun _ => e.surjective y, fun _ => rfl⟩⟩
  have hz : gen Z = 0 := gen_restrict (zeroMod F (n + 1))
  simp only [gen_seq hs, hz, add_zero]

noncomputable def descend {m : ℕ} (u : GradedModule F n → Cok F m)
    (hs : ∀ X Y Z, Seq X Y Z → u Y = u X + u Z)
    (hr : ∀ X, u (restrict X) = 0) : Cok F n →ₗ[ℤ] Cok F m :=
  let L := Finsupp.linearCombination ℤ u
  (relations F n).liftQ L (by
    apply Submodule.span_le.mpr
    rintro r (⟨X, Y, Z, f, g, hf, hg, hi, hsur, hk, rfl⟩ | ⟨X, rfl⟩)
    · change L _ = 0
      simp only [L, map_sub, freeGen, Finsupp.linearCombination_single, one_smul]
      rw [hs X Y Z ⟨f, g, hf, hg, (exactPair_iff f g).mpr ⟨hi, hsur, hk⟩⟩]
      abel
    · simpa [L, freeGen] using hr X)

lemma descend_gen {m : ℕ} (u : GradedModule F n → Cok F m) (hs hr) (X) :
    descend u hs hr (gen X) = u X := by
  change Finsupp.linearCombination ℤ u (freeGen X) = _
  simp [freeGen]

lemma cok_ext {m : ℕ} {f g : Cok F n →ₗ[ℤ] Cok F m}
    (h : ∀ X, f (gen X) = g (gen X)) : f = g := by
  have he : f.comp (relations F n).mkQ = g.comp (relations F n).mkQ := by
    apply Finsupp.lhom_ext'
    intro X
    apply LinearMap.ext_ring
    exact h X
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (relations F n).mkQ_surjective x
  exact LinearMap.congr_fun he y

def repeatIndex (hn : 1 ≤ n) (i : Fin (n + 1)) : Fin n :=
  if h : i.val < n then ⟨i.val, h⟩ else ⟨0, hn⟩

def extendTwo (X : GradedModule (ZMod 2) n) (hn : 1 ≤ n) :
    GradedModule (ZMod 2) (n + 1) where
  dim := X.dim
  even := X.even
  generator i := X.generator (repeatIndex hn i)
  projection := X.projection
  switches _ := X.switches _
  squares _ := X.squares _
  anticommutes i j _ := by
    by_cases h : repeatIndex hn i = repeatIndex hn j
    · rw [h, X.squares]
      apply LinearMap.ext
      intro v
      funext k
      change -(v k) + -(v k) = 0
      exact CharTwo.add_self_eq_zero _
    · exact X.anticommutes _ _ h

lemma two_gen (X : GradedModule (ZMod 2) n) (hn : 1 ≤ n) : gen X = 0 := by
  have h : restrict (extendTwo X hn) = X := by
    cases X
    unfold restrict extendTwo
    congr 1
    funext i
    simp [Function.comp_apply, repeatIndex]
  rw [← h]
  exact gen_restrict _

lemma two_sub (hn : 1 ≤ n) : Subsingleton (Cok (ZMod 2) n) := by
  have he : (LinearMap.id : Cok (ZMod 2) n →ₗ[ℤ] _) = 0 :=
    cok_ext fun X => two_gen X hn
  exact ⟨fun x y => (LinearMap.congr_fun he x).trans (LinearMap.congr_fun he y).symm⟩

/-- A family of operators on an arbitrary finite-dimensional space. Keeping the space abstract
lets us take products and eigenspaces before choosing coordinates. -/
structure System (F I : Type) [Field F] where
  V : Type
  [group : AddCommGroup V]
  [module : Module F V]
  [finite : FiniteDimensional F V]
  op : I → Module.End F V

instance (X : System F I) : AddCommGroup X.V := X.group
instance (X : System F I) : Module F X.V := X.module
instance (X : System F I) : FiniteDimensional F X.V := X.finite

def Good (q : I → F) (X : System F I) : Prop :=
  (∀ i v, X.op i (X.op i v) = q i • v) ∧
  ∀ i j, i ≠ j → ∀ v, X.op i (X.op j v) = -X.op j (X.op i v)

def Comm (X Y : System F I) (f : X.V →ₗ[F] Y.V) : Prop :=
  ∀ i v, f (X.op i v) = Y.op i (f v)

def Same (X Y : System F I) : Prop :=
  ∃ e : X.V ≃ₗ[F] Y.V, Comm X Y e.toLinearMap

lemma Comm.comp {X Y Z : System F I} {f : X.V →ₗ[F] Y.V} {g : Y.V →ₗ[F] Z.V}
    (hg : Comm Y Z g) (hf : Comm X Y f) : Comm X Z (g.comp f) :=
  fun i v => (congrArg g (hf i v)).trans (hg i _)

lemma Comm.symm {X Y : System F I} {e : X.V ≃ₗ[F] Y.V} (h : Comm X Y e.toLinearMap) :
    Comm Y X e.symm.toLinearMap := by
  intro i v
  apply e.injective
  simpa using (h i (e.symm v)).symm

lemma Same.symm {X Y : System F I} : Same X Y → Same Y X :=
  fun ⟨e, h⟩ => ⟨e.symm, h.symm⟩

lemma Same.trans {X Y Z : System F I} : Same X Y → Same Y Z → Same X Z :=
  fun ⟨e, h⟩ ⟨d, k⟩ => ⟨e.trans d, k.comp h⟩

def Triple (X Y Z : System F I) : Prop :=
  ∃ (f : X.V →ₗ[F] Y.V) (g : Y.V →ₗ[F] Z.V), Comm X Y f ∧ Comm Y Z g ∧ ExactPair f g

lemma Triple.transport {X Y Z A B C : System F I} (s : Triple X Y Z)
    (hx : Same X A) (hy : Same Y B) (hz : Same Z C) : Triple A B C := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨c, hc⟩ := hz
  obtain ⟨f, g, hf, hg, hi, hs, he⟩ := s
  refine ⟨_, _, hb.comp (hf.comp ha.symm), hc.comp (hg.comp hb.symm),
    b.injective.comp (hi.comp a.symm.injective), c.surjective.comp (hs.comp b.symm.surjective), ?_⟩
  intro y
  change c (g (b.symm y)) = 0 ↔ ∃ x, b (f (a.symm x)) = y
  rw [map_eq_zero_iff _ c.injective, he]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨a x, by simp [hx]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨a.symm x, by simp⟩

inductive PairIndex (I : Type)
  | left | right | tail (i : I)

open PairIndex

def pairSign (q : I → F) : PairIndex I → F
  | left => -1
  | right => 1
  | tail i => q i

/-- The two new operators send $(x,y)$ to $(-y,x)$ and $(y,x)$. Each old operator acts with
opposite signs on the two coordinates. -/
abbrev doubled (X : System F I) : System F (PairIndex I) where
  V := X.V × X.V
  op
    | left => (-LinearMap.snd F X.V X.V).prod (LinearMap.fst F _ _)
    | right => (LinearMap.snd F X.V X.V).prod (LinearMap.fst F _ _)
    | tail i => (X.op i).prodMap (-X.op i)

lemma double_good {q : I → F} {X : System F I} (h : Good q X) :
    Good (pairSign q) (doubled X) := by
  obtain ⟨hs, ha⟩ := h
  constructor
  · intro i ⟨u, v⟩
    cases i <;> simp [doubled, pairSign, hs]
  · intro i j hij ⟨u, v⟩
    cases i <;> cases j <;> simp_all [doubled]

lemma double_comm {X Y : System F I} {f : X.V →ₗ[F] Y.V} (h : Comm X Y f) :
    Comm (doubled X) (doubled Y) (f.prodMap f) := by
  intro i ⟨x, y⟩
  cases i <;> simp [doubled]
  exact ⟨h _ _, h _ _⟩

lemma double_same {X Y : System F I} : Same X Y → Same (doubled X) (doubled Y) :=
  fun ⟨e, he⟩ => ⟨e.prodCongr e, double_comm he⟩

lemma double_triple {X Y Z : System F I} : Triple X Y Z → Triple (doubled X) (doubled Y) (doubled Z) := by
  rintro ⟨f, g, hf, hg, hi, hs, he⟩
  refine ⟨_, _, double_comm hf, double_comm hg, Prod.map_injective.mpr ⟨hi, hi⟩,
    Prod.map_surjective.mpr ⟨hs, hs⟩, ?_⟩
  intro ⟨x, y⟩
  simp only [LinearMap.prodMap_apply, Prod.mk.injEq,
    Prod.exists]
  aesop

lemma eq_zero_of_neg {V : Type} [AddCommGroup V] [Module F V] (ht : (2 : F) ≠ 0)
    {v : V} (h : -v = v) : v = 0 := by
  have hh : (2 : F) • v = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hh).resolve_left ht

/-- An intertwiner is determined by its first coordinate and acts the same way on both copies. -/
lemma double_full (ht : (2 : F) ≠ 0) {X Y : System F I}
    {f : (doubled X).V →ₗ[F] (doubled Y).V} (h : Comm (doubled X) (doubled Y) f) :
    ∃ k : X.V →ₗ[F] Y.V, Comm X Y k ∧ f = k.prodMap k := by
  let k := (LinearMap.fst F Y.V Y.V).comp (f.comp (LinearMap.inl F X.V X.V))
  have hz (x : X.V) : (f (x, 0)).2 = 0 := by
    have hl := h left (x, 0)
    have hr := h right (x, 0)
    simp [doubled] at hl hr
    exact eq_zero_of_neg ht (congrArg Prod.fst (hl.symm.trans hr))
  have hk (x : X.V) : f (x, 0) = (k x, 0) := Prod.ext rfl (hz x)
  have hv (x : X.V) : f (0, x) = (0, k x) := by
    simpa [doubled, hk] using h right (x, 0)
  refine ⟨k, ?_, ?_⟩
  · intro i v
    simpa [doubled, hk] using congrArg Prod.fst (h (tail i) (v, 0))
  · apply LinearMap.ext
    rintro ⟨x, y⟩
    have he : (x, y) = (x, 0) + (0, y) := by simp
    rw [he, map_add, hk, hv]
    simp

lemma undouble_triple (ht : (2 : F) ≠ 0) {X Y Z : System F I} :
    Triple (doubled X) (doubled Y) (doubled Z) → Triple X Y Z := by
  rintro ⟨f, g, hf, hg, hi, hs, he⟩
  obtain ⟨u, hu, rfl⟩ := double_full ht hf
  obtain ⟨v, hv, rfl⟩ := double_full ht hg
  refine ⟨u, v, hu, hv, ?_, ?_, ?_⟩
  · intro x y h
    exact congrArg Prod.fst (hi (a₁ := (x, 0)) (a₂ := (y, 0)) (Prod.ext h rfl))
  · intro z
    obtain ⟨x, h⟩ := hs (z, 0)
    exact ⟨x.1, congrArg Prod.fst h⟩
  · intro y
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (he (y, 0)).mp (Prod.ext h (map_zero v))
      exact ⟨x.1, congrArg Prod.fst hx⟩
    · rintro ⟨x, rfl⟩
      exact congrArg Prod.fst ((he ((u.prodMap u) (x, 0))).mpr ⟨_, rfl⟩)

lemma undouble_same (ht : (2 : F) ≠ 0) {X Y : System F I} :
    Same (doubled X) (doubled Y) → Same X Y := by
  rintro ⟨e, he⟩
  obtain ⟨u, hu, h⟩ := double_full ht he
  have hb : Function.Bijective (Prod.map u u) := by
    change Function.Bijective (u.prodMap u)
    rw [← h]
    exact e.bijective
  exact ⟨LinearEquiv.ofBijective u ⟨(Prod.map_injective.mp hb.1).1,
    (Prod.map_surjective.mp hb.2).1⟩, hu⟩

/-- For generators $j^2=-1$ and $k^2=1$, take the fixed space $W$ of $kj$. The map
$(u,v)\mapsto u+jv$ identifies $W\times W$ with the original space. -/
lemma split_pair (ht : (2 : F) ≠ 0) (Y : System F (PairIndex I)) (hy : Good (pairSign q) Y) :
    ∃ X : System F I, Good q X ∧ Same (doubled X) Y := by
  let j := Y.op left
  let k := Y.op right
  let d := k.comp j
  have jj (v) : j (j v) = -v := by simpa [j, pairSign] using hy.1 left v
  have kk (v) : k (k v) = v := by simpa [k, pairSign] using hy.1 right v
  have jk (v) : j (k v) = -k (j v) := hy.2 left right (by intro h; cases h) v
  have dd (v) : d (d v) = v := by simp [d, jk, jj, kk]
  have dj (v) : d (j v) = -j (d v) := by simp [d, jk, jj]
  have dt (i : I) (v) : d (Y.op (tail i) v) = Y.op (tail i) (d v) := by
    have hj := hy.2 left (tail i) (by intro h; cases h)
    have hk := hy.2 right (tail i) (by intro h; cases h)
    simp [d, j, k, hj, hk]
  let W := LinearMap.ker (d - LinearMap.id)
  have mem (v) : v ∈ W ↔ d v = v := sub_eq_zero
  let X : System F I := { V := W, op := fun i =>
    (Y.op (tail i)).restrict fun v hv => (mem _).mpr ((dt i v).trans (congrArg _ ((mem v).mp hv))) }
  have hx : Good q X :=
    ⟨fun i v => Subtype.ext (hy.1 (tail i) v), fun i l h v =>
      Subtype.ext (hy.2 (tail i) (tail l) (fun e => h (PairIndex.tail.inj e)) v)⟩
  let f : (W × W) →ₗ[F] Y.V := W.subtype.coprod (j.comp W.subtype)
  have fv (u v : W) : f (u, v) = u.val + j v.val := rfl
  have kw (u : W) : k u.val = j u.val := by
    have h := congrArg k ((mem _).mp u.property)
    simpa [d, kk] using h.symm
  have fj (u v : W) : f (-v, u) = j (f (u, v)) := by simp [fv, jj, add_comm]
  have fk (u v : W) : f (v, u) = k (f (u, v)) := by
    change (v : Y.V) + j u = k ((u : Y.V) + j v)
    rw [map_add, kw, show k (j (v : Y.V)) = v from (mem _).mp v.property, add_comm]
  have comm : Comm (doubled X) Y f := by
    intro i
    cases i with
    | left => exact fun z => fj z.1 z.2
    | right => exact fun z => fk z.1 z.2
    | tail i =>
      rintro ⟨u, v⟩
      change Y.op (tail i) u + j (-(Y.op (tail i) v)) = Y.op (tail i) (u.val + j v.val)
      rw [map_neg, map_add, show j (Y.op (tail i) v) = -Y.op (tail i) (j v) from
        hy.2 left (tail i) (by intro h; cases h) v, neg_neg]
  have fi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u, v⟩ h
    change u.val + j v.val = 0 at h
    have h' := congrArg d h
    rw [map_add, dj, (mem _).mp u.property, (mem _).mp v.property, map_zero] at h'
    have hneg : -j v.val = j v.val := add_left_cancel (h'.trans h.symm)
    have hv := eq_zero_of_neg ht hneg
    have hzero : (v : Y.V) = 0 := by simpa [jj] using congrArg j hv
    exact Prod.ext (Subtype.ext (by simpa [hv] using h)) (Subtype.ext hzero)
  let t := (2 : F)⁻¹
  have twice (v : Y.V) : t • (v + v) = v := by
    rw [← two_smul F, smul_smul, inv_mul_cancel₀ ht, one_smul]
  let plus (v : Y.V) : W := ⟨t • (v + d v), (mem _).mpr (by simp [dd, add_comm])⟩
  have fs : Function.Surjective f := by
    intro v
    refine ⟨(plus v, plus (-j v)), ?_⟩
    change t • (v + d v) + j (t • (-j v + d (-j v))) = v
    simp only [map_smul, map_add, map_neg, dj, neg_neg, jj]
    rw [← smul_add]
    convert twice v using 2
    abel
  exact ⟨X, hx, LinearEquiv.ofBijective f ⟨fi, fs⟩, comm⟩

def gradeSign : Option (Fin n) → F
  | none => 1
  | some _ => -1

/-- Use the grading involution $2P-1$ as an extra operator indexed by `none`. -/
abbrev packed (X : GradedModule F n) : System F (Option (Fin n)) where
  V := Vec F X.dim
  op
    | none => (2 : F) • X.even - LinearMap.id
    | some i => X.generator i

lemma pack_good (X : GradedModule F n) : Good gradeSign (packed X) := by
  have hp (v) : X.even (X.even v) = X.even v := LinearMap.congr_fun X.projection v
  have hs (i v) : X.even (X.generator i v) = X.generator i v - X.generator i (X.even v) :=
    eq_sub_of_add_eq (LinearMap.congr_fun (X.switches i) v)
  constructor
  · intro i v
    cases i with
    | none =>
      simp only [packed, gradeSign, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_sub, map_smul, hp, one_smul]
      module
    | some i =>
      simpa [gradeSign] using (show X.generator i (X.generator i v) = -v from
        LinearMap.congr_fun (X.squares i) v)
  · intro i j h v
    cases i with
    | none =>
      cases j with
      | none => exact (h rfl).elim
      | some j =>
        change (2 : F) • X.even (X.generator j v) - X.generator j v =
          -X.generator j ((2 : F) • X.even v - v)
        rw [map_sub, map_smul, hs]
        module
    | some i =>
      cases j with
      | none =>
        change X.generator i ((2 : F) • X.even v - v) =
          -((2 : F) • X.even (X.generator i v) - X.generator i v)
        rw [map_sub, map_smul, hs]
        module
      | some j =>
        exact eq_neg_of_add_eq_zero_left (LinearMap.congr_fun
          (X.anticommutes i j (fun e => h (congrArg some e))) v)

lemma pack_comm (ht : (2 : F) ≠ 0) (X Y : GradedModule F n)
    (f : Vec F X.dim →ₗ[F] Vec F Y.dim) :
    Comm (packed X) (packed Y) f ↔ Intertwines X Y f := by
  constructor
  · intro h
    refine ⟨LinearMap.ext fun v => ?_, fun i => LinearMap.ext (h (some i))⟩
    have e := h none v
    change f ((2 : F) • X.even v - v) = (2 : F) • Y.even (f v) - f v at e
    rw [map_sub, map_smul] at e
    exact (smul_right_injective _ ht) (sub_left_inj.mp e)
  · rintro ⟨hp, hg⟩ (_ | i) v
    · change f ((2 : F) • X.even v - v) = (2 : F) • Y.even (f v) - f v
      rw [map_sub, map_smul, show f (X.even v) = Y.even (f v) from LinearMap.congr_fun hp v]
    · exact LinearMap.congr_fun (hg i) v

lemma pack_seq (ht : (2 : F) ≠ 0) (X Y Z : GradedModule F n) :
    Triple (packed X) (packed Y) (packed Z) ↔ Seq X Y Z := by
  unfold Triple Seq
  simp_rw [pack_comm ht]

lemma pack_iso (ht : (2 : F) ≠ 0) (X Y : GradedModule F n) :
    Same (packed X) (packed Y) ↔ Iso X Y := by
  unfold Same Iso
  simp_rw [pack_comm ht]

lemma realize (ht : (2 : F) ≠ 0) (X : System F (Option (Fin n))) (h : Good gradeSign X) :
    ∃ Y : GradedModule F n, Same (packed Y) X := by
  let d := Module.finrank F X.V
  let e : Vec F d ≃ₗ[F] X.V := (Module.finBasis F X.V).equivFun.symm
  let T (i) := e.symm.toLinearMap.comp ((X.op i).comp e.toLinearMap)
  have et (i v) : e (T i v) = X.op i (e v) := e.apply_symm_apply _
  have tt (i v) : T i (T i v) = gradeSign i • v := e.injective (by rw [et, et, h.1, map_smul])
  have ta (i j) (hh : i ≠ j) (v) : T i (T j v) = -T j (T i v) :=
    e.injective (by rw [et, et, map_neg, et, et, h.2 i j hh])
  let t := (2 : F)⁻¹
  let P := t • (T none + LinearMap.id)
  have pp (v) : P v = t • (T none v + v) := rfl
  have hh : (2 : F) * t = 1 := mul_inv_cancel₀ ht
  have tf (v) : (2 : F) • P v - v = T none v := by
    rw [pp, smul_smul, hh, one_smul, add_sub_cancel_right]
  let Y : GradedModule F n := {
    dim := d
    even := P
    generator i := T (some i)
    projection := LinearMap.ext fun v => by
      change P (P v) = P v
      rw [pp, pp, map_smul, map_add, tt]
      simp only [gradeSign, one_smul]
      match_scalars <;> dsimp [t] <;> field_simp <;> ring
    switches i := LinearMap.ext fun v => by
      change P (T (some i) v) + T (some i) (P v) = T (some i) v
      rw [pp, pp, map_smul, map_add, ta none (some i) (by simp)]
      match_scalars <;> dsimp [t] <;> field_simp <;> ring
    squares i := LinearMap.ext fun v => by
      change T (some i) (T (some i) v) = -v
      simp [tt, gradeSign]
    anticommutes i j hij := LinearMap.ext fun v => by
      change T (some i) (T (some j) v) + T (some j) (T (some i) v) = 0
      rw [ta _ _ (by simpa using hij), neg_add_cancel] }
  refine ⟨Y, e, ?_⟩
  intro i v
  cases i with
  | none =>
    change e ((2 : F) • P v - v) = _
    rw [tf]
    exact et _ _
  | some i => exact et _ _

abbrev pre (u : J → I) (X : System F I) : System F J := { X with op := fun i => X.op (u i) }

lemma pre_good {q : I → F} {X : System F I} (h : Good q X) {u : J → I}
    (hu : Function.Injective u) : Good (q ∘ u) (pre u X) :=
  ⟨fun i => h.1 (u i), fun i j hij => h.2 (u i) (u j) (hu.ne hij)⟩

def sameSign (c : F) (q : I → F) : PairIndex I → F
  | left | right => c
  | tail i => q i

/-- Replace two generators $u,v$ by $au+bv$ and $bu-av$. If $a^2+b^2=-1$,
this reverses their common square. -/
abbrev mix (a b : F) (X : System F (PairIndex I)) : System F (PairIndex I) :=
  { X with op := fun i => match i with
    | left => a • X.op left + b • X.op right
    | right => b • X.op left - a • X.op right
    | tail j => X.op (tail j) }

lemma mix_good (a b : F) (hab : a ^ 2 + b ^ 2 = -1) {c : F} {q : I → F}
    {X : System F (PairIndex I)} (h : Good (sameSign c q) X) :
    Good (sameSign (-c) q) (mix a b X) := by
  have lr := h.2 left right (by intro e; cases e)
  have ls := h.1 left
  have rs := h.1 right
  have lt' (i : I) := h.2 left (tail i) (by intro e; cases e)
  have rt (i : I) := h.2 right (tail i) (by intro e; cases e)
  constructor
  · intro i v
    cases i with
    | tail i => exact h.1 (tail i) v
    | left | right =>
      simp only [mix, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_sub, map_smul, lr, ls, rs, sameSign]
      match_scalars <;> first | ring1 | linear_combination c * hab
  · intro i j hij v
    cases i <;> cases j
    any_goals exact (hij rfl).elim
    case tail.tail i j => exact h.2 _ _ hij v
    all_goals
      simp only [mix, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_sub, map_smul, lr, ls, rs, lt', rt, sameSign]
      module

lemma mix_comm (a b : F) {X Y : System F (PairIndex I)} {f : X.V →ₗ[F] Y.V}
    (h : Comm X Y f) : Comm (mix a b X) (mix a b Y) f := by
  intro i v
  cases i with
  | tail i => exact h _ _
  | left | right =>
    simp only [mix, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      map_add, map_sub, map_smul, h left, h right]

lemma mix_undo (a b : F) (hab : a ^ 2 + b ^ 2 = -1) (X : System F (PairIndex I)) (i v) :
    (mix (-a) (-b) (mix a b X)).op i v = X.op i v := by
  cases i with
  | tail _ => rfl
  | left | right =>
    simp only [mix, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    match_scalars <;> first | ring1 | linear_combination -hab

lemma mix_comm_iff (a b : F) (hab : a ^ 2 + b ^ 2 = -1) {X Y : System F (PairIndex I)}
    {f : X.V →ₗ[F] Y.V} : Comm (mix a b X) (mix a b Y) f ↔ Comm X Y f := by
  refine ⟨fun h i v => ?_, mix_comm _ _⟩
  simpa only [mix_undo a b hab] using mix_comm (-a) (-b) h i v

abbrev Quad (I : Type) := PairIndex (PairIndex I)

/-- Place the four new generators first, so that restriction still drops the last old generator. -/
def positions (n : ℕ) : Quad (Option (Fin n)) ≃ Option (Fin (n + 4)) where
  toFun
    | left => some ⟨0, by omega⟩
    | right => some ⟨1, by omega⟩
    | tail left => some ⟨2, by omega⟩
    | tail right => some ⟨3, by omega⟩
    | tail (tail none) => none
    | tail (tail (some i)) => some ⟨i.val + 4, by omega⟩
  invFun
    | none => tail (tail none)
    | some ⟨0, _⟩ => left
    | some ⟨1, _⟩ => right
    | some ⟨2, _⟩ => tail left
    | some ⟨3, _⟩ => tail right
    | some ⟨i + 4, h⟩ => tail (tail (some ⟨i, by omega⟩))
  left_inv := by rintro (_ | _ | (_ | _ | (_ | i))) <;> rfl
  right_inv := by rintro (_ | ⟨_ | _ | _ | _ | i, h⟩) <;> rfl

/-- Pair each of the two generators of square $+1$ with a generator of square $-1$. -/
def shuffle (I : Type) : Quad I ≃ Quad I where
  toFun
    | left => tail left
    | right => left
    | tail left => tail right
    | tail right => right
    | tail (tail i) => tail (tail i)
  invFun
    | left => right
    | right => tail right
    | tail left => left
    | tail right => tail left
    | tail (tail i) => tail (tail i)
  left_inv := by rintro (_ | _ | (_ | _ | i)) <;> rfl
  right_inv := by rintro (_ | _ | (_ | _ | i)) <;> rfl

lemma pre_cancel (e : J ≃ I) (X : System F J) : pre e (pre e.symm X) = X := by
  cases X
  simp [pre]

lemma pre_comm (e : J ≃ I) (X Y : System F I) (f : X.V →ₗ[F] Y.V) :
    Comm (pre e X) (pre e Y) f ↔ Comm X Y f :=
  ⟨fun h i => by simpa [pre] using h (e.symm i), fun h i => h (e i)⟩

lemma pre_good_sign {u : I → F} {v : J → F} (e : J ≃ I) (h : ∀ i, u (e i) = v i)
    {X : System F I} (hx : Good u X) : Good v (pre e X) := by
  rw [← show u ∘ e = v from funext h]
  exact pre_good hx e.injective

lemma position_sign (i : Quad (Option (Fin n))) : gradeSign (F := F) (positions n i) =
    sameSign (-1) (sameSign (-1) gradeSign) i := by
  rcases i with _ | _ | (_ | _ | (_ | j)) <;> rfl

lemma shuffle_sign {q : I → F} (i : Quad I) :
    sameSign 1 (sameSign (-1) q) (shuffle I i) = pairSign (pairSign q) i := by
  rcases i with _ | _ | (_ | _ | j) <;> rfl

abbrev four (a b : F) (X : System F (Option (Fin (n + 4)))) :=
  pre (shuffle _) (mix a b (pre (positions n) X))

lemma four_good {a b : F} (hab : a ^ 2 + b ^ 2 = -1)
    {X : System F (Option (Fin (n + 4)))} (hx : Good gradeSign X) :
    Good (pairSign (pairSign gradeSign)) (four a b X) := by
  apply pre_good_sign _ shuffle_sign
  have h := mix_good a b hab (pre_good_sign _ position_sign hx)
  simpa only [neg_neg] using h

lemma four_comm {a b : F} (hab : a ^ 2 + b ^ 2 = -1)
    (X Y : System F (Option (Fin (n + 4)))) (f : X.V →ₗ[F] Y.V) :
    Comm (four a b X) (four a b Y) f ↔ Comm X Y f :=
  (pre_comm _ _ _ _).trans ((mix_comm_iff a b hab).trans (pre_comm _ _ _ _))

lemma four_surj {a b : F} (hab : a ^ 2 + b ^ 2 = -1) (T : System F (Quad (Option (Fin n))))
    (ht : Good (pairSign (pairSign gradeSign)) T) :
    ∃ X : System F (Option (Fin (n + 4))), Good gradeSign X ∧ four a b X = T := by
  let e := shuffle (Option (Fin n))
  let u := positions n
  let Y := pre e.symm T
  have hY : Good (sameSign 1 (sameSign (-1) gradeSign)) Y :=
    pre_good_sign e.symm (fun i => by simpa [e] using (shuffle_sign (F := F)
      (q := gradeSign) (e.symm i)).symm) ht
  have hab' : (-a) ^ 2 + (-b) ^ 2 = -1 := by simpa only [neg_sq] using hab
  let Z := mix (-a) (-b) Y
  have hZ := mix_good (-a) (-b) hab' hY
  refine ⟨pre u.symm Z, pre_good_sign u.symm (fun i => ?_) hZ, ?_⟩
  · simpa [u] using (position_sign (F := F) (u.symm i)).symm
  · unfold four
    rw [pre_cancel]
    have hz : mix a b Z = Y := by
      have hh (i v) : (mix a b Z).op i v = Y.op i v := by
        simpa only [neg_neg] using mix_undo (-a) (-b) hab' Y i v
      change { Y with op := (mix a b Z).op } = Y
      rw [show (mix a b Z).op = Y.op from funext fun i => LinearMap.ext (hh i)]
    rw [hz]
    exact pre_cancel e T

abbrev small (X : GradedModule F n) := doubled (doubled (packed X))
abbrev large (a b : F) (Y : GradedModule F (n + 4)) := four a b (packed Y)

def Fits (a b : F) (X : GradedModule F n) (Y : GradedModule F (n + 4)) := Same (small X) (large a b Y)

lemma exists_large (ht : (2 : F) ≠ 0) {a b : F} (hab : a ^ 2 + b ^ 2 = -1)
    (X : GradedModule F n) : ∃ Y, Fits a b X Y := by
  obtain ⟨T, hg, he⟩ := four_surj hab (small X) (double_good (double_good (pack_good X)))
  obtain ⟨Y, e, hc⟩ := realize ht T hg
  refine ⟨Y, ?_⟩
  unfold Fits
  rw [← he]
  exact Same.symm ⟨e, (four_comm hab _ _ _).mpr hc⟩

lemma exists_small (ht : (2 : F) ≠ 0) {a b : F} (hab : a ^ 2 + b ^ 2 = -1)
    (Y : GradedModule F (n + 4)) : ∃ X, Fits a b X Y := by
  obtain ⟨T, hT, eT⟩ := split_pair ht _ (four_good hab (pack_good Y))
  obtain ⟨S, hS, eS⟩ := split_pair ht _ hT
  obtain ⟨X, eX⟩ := realize ht S hS
  exact ⟨X, (double_same ((double_same eX).trans eS)).trans eT⟩

lemma large_same (ht : (2 : F) ≠ 0) {a b : F} (hab : a ^ 2 + b ^ 2 = -1)
    {Y Z : GradedModule F (n + 4)} (h : Same (large a b Y) (large a b Z)) : Iso Y Z := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, (pack_comm ht _ _ _).mp ((four_comm hab _ _ _).mp he)⟩

lemma small_same (ht : (2 : F) ≠ 0) {X Y : GradedModule F n} (h : Same (small X) (small Y)) :
    Iso X Y := (pack_iso ht _ _).mp (undouble_same ht (undouble_same ht h))

lemma fits_seq (ht : (2 : F) ≠ 0) {a b : F} (hab : a ^ 2 + b ^ 2 = -1)
    {X Y Z : GradedModule F n} {A B C : GradedModule F (n + 4)}
    (hx : Fits a b X A) (hy : Fits a b Y B) (hz : Fits a b Z C) :
    Seq X Y Z ↔ Seq A B C := by
  have big : Triple (large a b A) (large a b B) (large a b C) ↔ Seq A B C := by
    rw [← pack_seq ht]
    unfold Triple
    simp_rw [four_comm hab]
  rw [← big, ← pack_seq ht]
  exact ⟨fun h => (double_triple (double_triple h)).transport hx hy hz,
    fun h => undouble_triple ht (undouble_triple ht (h.transport hx.symm hy.symm hz.symm))⟩

lemma fits_restrict {a b : F} {X : GradedModule F (n + 1)}
    {Y : GradedModule F ((n + 1) + 4)} (h : Fits a b X Y) : Fits a b (restrict X) (restrict Y) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  rintro (_ | _ | (_ | _ | (_ | i))) v
  · exact he left v
  · exact he right v
  · exact he (tail left) v
  · exact he (tail right) v
  · exact he (tail (tail none)) v
  · exact he (tail (tail (some i.castSucc))) v

/-- Descend the two constructions to the quotient. Isomorphic choices give the same class,
and the two maps are inverse on the generators. -/
lemma odd_period (ht : (2 : F) ≠ 0) {a b : F} (hab : a ^ 2 + b ^ 2 = -1) (n : ℕ) :
    Nonempty (Cok F (n + 4) ≃+ Cok F n) := by
  let up {k : ℕ} (X : GradedModule F k) := (exists_large ht hab X).choose
  let down {k : ℕ} (Y : GradedModule F (k + 4)) := (exists_small ht hab Y).choose
  have hu {k : ℕ} (X : GradedModule F k) : Fits a b X (up X) := (exists_large ht hab X).choose_spec
  have hd {k : ℕ} (Y : GradedModule F (k + 4)) : Fits a b (down Y) Y := (exists_small ht hab Y).choose_spec
  have agreeUp {k : ℕ} {X : GradedModule F k} {Y : GradedModule F (k + 4)} (h : Fits a b X Y) :
      gen (up X) = gen Y := gen_iso (large_same ht hab ((hu X).symm.trans h))
  have agreeDown {k : ℕ} {X : GradedModule F k} {Y : GradedModule F (k + 4)} (h : Fits a b X Y) :
      gen (down Y) = gen X := gen_iso (small_same ht ((hd Y).trans h.symm))
  let u : Cok F n →ₗ[ℤ] Cok F (n + 4) := descend (fun X => gen (up X))
    (fun X Y Z h => gen_seq ((fits_seq ht hab (hu X) (hu Y) (hu Z)).mp h))
    (fun X => (agreeUp (fits_restrict (hu X))).trans (gen_restrict _))
  let d : Cok F (n + 4) →ₗ[ℤ] Cok F n := descend (fun Y => gen (down Y))
    (fun X Y Z h => gen_seq ((fits_seq ht hab (hd X) (hd Y) (hd Z)).mpr h))
    (fun Y => (agreeDown (fits_restrict (hd (k := n + 1) Y))).trans (gen_restrict _))
  have ug (X) : u (gen X) = gen (up X) := descend_gen _ _ _ _
  have dg (Y) : d (gen Y) = gen (down Y) := descend_gen _ _ _ _
  have ud : u.comp d = LinearMap.id := by
    apply cok_ext
    intro Y
    change u (d (gen Y)) = gen Y
    rw [dg, ug]
    exact agreeUp (hd Y)
  have du : d.comp u = LinearMap.id := by
    apply cok_ext
    intro X
    change d (u (gen X)) = gen X
    rw [ug, dg]
    exact agreeDown (hu X)
  exact ⟨{ d.toAddMonoidHom with
    toFun := d
    invFun := u
    left_inv := LinearMap.congr_fun ud
    right_inv := LinearMap.congr_fun du }⟩

end MO416572

open MO416572 in
theorem OMA.solution : type_of% @OMA.S_mo_416572.main := by
  intro p hp
  by_cases h : p = 2
  · subst p
    refine ⟨1, by decide, fun n hn => ?_⟩
    change Nonempty (Cok (ZMod 2) (n + 1) ≃+ Cok (ZMod 2) n)
    let := two_sub (n := n + 1) (by omega)
    let := two_sub hn
    refine ⟨AddEquiv.ofBijective (0 : Cok (ZMod 2) (n + 1) →+ Cok (ZMod 2) n) ?_⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · have ht : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using hz)
      exact h ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left hp.out.ne_one)
    obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
    exact ⟨4, by decide, fun n _ => odd_period ht hab n⟩
