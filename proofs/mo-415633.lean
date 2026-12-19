import OMAStatements.S_mo_415633
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.SingleHomology
open CategoryTheory Limits Pretriangulated DirectSum
universe u
noncomputable section
namespace Milnor
section
variable {T : Type (u+1)} [Category.{u} T] [Preadditive T] [HasCoproductsOfShape ℕ T]
  {K : T}
def Compact (K : T) := ∀ Q : ℕ → T, Function.Bijective
  (DirectSum.toAddMonoid (β := fun n => K ⟶ Q n) fun n =>
    AddMonoidHom.mk' (fun α : K ⟶ Q n => α ≫ Sigma.ι Q n)
      (fun _ _ => Preadditive.add_comp _ _ _ _ _ _))

lemma finiteInd (h : Compact K) (P : ℕ → T) (D : (K ⟶ ∐ P) → Prop)
    (z : D 0) (i : ∀ n (a : K ⟶ P n), D (a ≫ Sigma.ι P n))
    (add : ∀ a b, D a → D b → D (a+b)) (x : K ⟶ ∐ P) : D x := by
  obtain ⟨y,rfl⟩ := (h P).2 x
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact z
  | of n a => rw [DirectSum.toAddMonoid_of]; exact i n a
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

lemma bound (h : Compact K) (P : ℕ → T) (G : T ⥤ T) [PreservesColimit (Discrete.functor P) G]
    (x : K ⟶ G.obj (∐ P)) :
    ∃ N : ℕ, ∀ (Y : T) (a : G.obj (∐ P) ⟶ Y),
      (∀ n < N, G.map (Sigma.ι P n) ≫ a = 0) → x ≫ a = 0 := by
  let e := sigmaComparison G P
  obtain ⟨y,rfl⟩ : ∃ y, x = y ≫ e := ⟨x ≫ inv e, by simp⟩
  induction y using finiteInd h (fun n => G.obj (P n)) with
  | z => exact ⟨0, by simp⟩
  | i n b =>
    refine ⟨n+1, fun Y a ha => ?_⟩
    rw [Category.assoc b, show Sigma.ι _ n ≫ e = _ from ι_comp_sigmaComparison G P n,
      Category.assoc, ha n (by omega), comp_zero]
  | add a b ha hb =>
    obtain ⟨n,hn⟩ := ha
    obtain ⟨m,hm⟩ := hb
    refine ⟨n+m, fun Y t ht => ?_⟩
    rw [Preadditive.add_comp, Preadditive.add_comp, hn Y t (fun j hj => ht j (by omega)),
      hm Y t (fun j hj => ht j (by omega)), add_zero]

variable (P : ℕ → T) (f : ∀ n, P n ⟶ P (n+1))
def d : ∐ P ⟶ ∐ P := 𝟙 _ - Sigma.desc fun n => f n ≫ Sigma.ι P (n+1)
lemma row (n : ℕ) : Sigma.ι P n ≫ d P f =
    Sigma.ι P n - f n ≫ Sigma.ι P (n+1) := by
  simp [d, Preadditive.comp_sub]

def back {Y : T} (a : ∀ n, P n ⟶ Y) (N n : ℕ) : P n ⟶ Y :=
  if n < N then a n + f n ≫ back a N (n+1) else a n
termination_by N-n

lemma inj (h : Compact K) (G : T ⥤ T) [G.Additive] [PreservesColimit (Discrete.functor P) G]
    (x : K ⟶ G.obj (∐ P)) (hx : x ≫ G.map (d P f) = 0) : x = 0 := by
  obtain ⟨N,hN⟩ := bound h P G x
  let r := Sigma.desc (back P f (Sigma.ι P) N)
  have he := hN _ (G.map (d P f ≫ r - 𝟙 _)) (by
    intro n hn
    rw [← G.map_comp, Preadditive.comp_sub, ← Category.assoc, row,
      Preadditive.sub_comp, Category.assoc, Category.comp_id]
    dsimp [r]
    rw [Sigma.ι_desc, Sigma.ι_desc, back, if_pos hn, add_sub_cancel_right, sub_self, G.map_zero])
  rw [G.map_sub, G.map_comp, G.map_id, Preadditive.comp_sub, ← Category.assoc, hx,
    zero_comp, Category.comp_id, zero_sub, neg_eq_zero] at he
  exact he

def iter (n : ℕ) (k : ℕ) : P n ⟶ P (n+k) :=
  Nat.rec (motive := fun k => P n ⟶ P (n+k)) (𝟙 _) (fun m a => a ≫ f (n+m)) k

omit [Preadditive T] [HasCoproductsOfShape ℕ T] in
lemma advance {Y : T} (a : ∀ n, P n ⟶ Y) (n k : ℕ)
    (ha : ∀ j < n+k, a j = f j ≫ a (j+1)) :
    a n = iter P f n k ≫ a (n+k) := by
  induction k with
  | zero => exact (Category.id_comp _).symm
  | succ k ih =>
    rw [ih (fun j hj => ha j (by omega)), ha (n+k) (by omega), ← Category.assoc]
    rfl

lemma compactResult [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] (C : T) (g : ∐ P ⟶ C) (w : C ⟶ (∐ P)⟦(1 : ℤ)⟧)
    (ht : Triangle.mk (d P f) g w ∈ distTriang T) (h : Compact K) :
    (∀ x : K ⟶ C, ∃ (n : ℕ) (a : K ⟶ P n), a ≫ Sigma.ι P n ≫ g = x) ∧
    (∀ n (a : K ⟶ P n), a ≫ Sigma.ι P n ≫ g = 0 ↔
      ∃ k, a ≫ iter P f n k = 0) := by
  have hg : d P f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ ht
  have rel (n) : Sigma.ι P n ≫ g = f n ≫ Sigma.ι P (n+1) ≫ g := by
    have q := congrArg (fun t => Sigma.ι P n ≫ t) hg
    rwa [← Category.assoc, row, Preadditive.sub_comp, Category.assoc, comp_zero,
      sub_eq_zero] at q
  have step (n k) := advance P f (fun j => Sigma.ι P j ≫ g) n k (fun j _ => rel j)
  constructor
  · intro x
    have hz : x ≫ w = 0 := inj P f h (shiftFunctor T (1 : ℤ)) _ (by
      rw [Category.assoc, show w ≫ (shiftFunctor T (1 : ℤ)).map (d P f) = 0 from comp_distTriang_mor_zero₃₁ _ ht, comp_zero])
    obtain ⟨y,ey⟩ := Triangle.coyoneda_exact₃ _ ht x hz
    change K ⟶ ∐ P at y
    change x = y ≫ g at ey
    clear hz
    subst x
    induction y using finiteInd h P with
    | z => exact ⟨0,0,by simp⟩
    | i n a => exact ⟨n,a,by simp⟩
    | add a b ha hb =>
      obtain ⟨n,t,ht'⟩ := ha
      obtain ⟨m,s,hs⟩ := hb
      have ex (i j : ℕ) (hij : i ≤ j) (v : K ⟶ P i) :
          ∃ u : K ⟶ P j, u ≫ Sigma.ι P j ≫ g = v ≫ Sigma.ι P i ≫ g := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
        exact ⟨v ≫ iter P f i k, by rw [Category.assoc, ← step]⟩
      obtain ⟨t',et⟩ := ex n (n+m) (by omega) t
      obtain ⟨s',es⟩ := ex m (n+m) (by omega) s
      exact ⟨_, t'+s', by rw [Preadditive.add_comp, et, es, ht', hs, Preadditive.add_comp]⟩
  · intro n a
    constructor
    · intro ha
      obtain ⟨y,hy⟩ := Triangle.coyoneda_exact₂ _ ht (a ≫ Sigma.ι P n) (by exact (Category.assoc a (Sigma.ι P n) g).trans ha)
      change K ⟶ ∐ P at y
      change a ≫ Sigma.ι P n = y ≫ d P f at hy
      obtain ⟨k,hk⟩ := bound h P (𝟭 T) y
      let b (i : ℕ) : P i ⟶ P (n+k) := if e : i = n+k then eqToHom (congrArg P e) else 0
      let r := back P f b (n+k)
      have hr (j) (hj : j < n+k) : r j = f j ≫ r (j+1) := by
        unfold r
        rw [back, if_pos hj, show b j = 0 from dif_neg (by omega), zero_add]
      have he : r n = iter P f n k := by
        rw [advance P f r n k hr]
        have e : r (n+k) = 𝟙 _ := by unfold r; rw [back, if_neg (by omega)]; simp [b]
        rw [e, Category.comp_id]
      refine ⟨k, ?_⟩
      rw [← he, ← Sigma.ι_desc r n, ← Category.assoc, hy, Category.assoc]
      apply hk
      intro j hj
      change Sigma.ι P j ≫ d P f ≫ Sigma.desc r = 0
      rw [← Category.assoc, row, Preadditive.sub_comp, Category.assoc, Sigma.ι_desc,
        Sigma.ι_desc, hr j (by omega), sub_self]
    · rintro ⟨k,hk⟩
      rw [step n k, ← Category.assoc, hk, zero_comp]
end

section
variable {T A : Type (u+1)} [Category.{u} T] [Preadditive T] [HasCoproductsOfShape ℕ T]
  [Category.{u} A] [Preadditive A] [HasZeroObject A] [HasCoproductsOfShape ℕ A]

omit [Preadditive T] [Preadditive A] [HasZeroObject A] [HasCoproductsOfShape ℕ A] in
lemma mappedExt (P : ℕ → T) (E : T ⥤ A) [PreservesColimit (Discrete.functor P) E]
    {Y : A} {a b : E.obj (∐ P) ⟶ Y} (h : ∀ n, E.map (Sigma.ι P n) ≫ a =
    E.map (Sigma.ι P n) ≫ b) : a = b := by
  apply (isColimitOfPreserves E (coproductIsCoproduct P)).hom_ext
  exact fun j => h j.as

set_option maxHeartbeats 800000 in
lemma split (P : ℕ → T) (f : ∀ n, P n ⟶ P (n+1)) {F : T}
    (p : ∀ n, P n ⟶ F) (hp : ∀ n, f n ≫ p (n+1) = p n)
    (E : T ⥤ A) [E.Additive] [PreservesColimit (Discrete.functor P) E]
    (N : ℕ) (hz : ∀ n < N, IsZero (E.obj (P n)))
    (q : ∀ n, E.obj F ⟶ E.obj (P n))
    (hq : ∀ n, E.map (p n) ≫ q n = 𝟙 _)
    (hq' : ∀ n ≥ N, q n ≫ E.map (p n) = 𝟙 _)
    (w : d P f ≫ Sigma.desc p = 0) :
    ((ShortComplex.mk _ _ w).map E).ShortExact := by
  let i := fun n => E.map (Sigma.ι P n)
  let D := E.map (d P f)
  let g := E.map (Sigma.desc p)
  have hi (n) : i n ≫ D = i n - E.map (f n) ≫ i (n+1) := by
    unfold i D
    rw [← E.map_comp, row, E.map_sub, E.map_comp]
  have hg (n) : i n ≫ g = E.map (p n) := by
    unfold i g
    rw [← E.map_comp, Sigma.ι_desc]
  have hf (n) : E.map (f n) ≫ E.map (p (n+1)) = E.map (p n) := by
    rw [← E.map_comp, hp]
  let t : ℕ → (E.obj F ⟶ E.obj (∐ P)) :=
    Nat.rec 0 (fun n a => a - q n ≫ i n)
  have ts (n) : t (n+1) = t n - q n ≫ i n := rfl
  let r := inv (sigmaComparison E P) ≫ Sigma.desc (fun n => E.map (p n) ≫ t n)
  have hr (n) : i n ≫ r = E.map (p n) ≫ t n := by
    unfold i r
    rw [← Category.assoc, map_ι_comp_inv_sigmaComparison, Sigma.ι_desc]
  let s := q N ≫ i N - t N ≫ D
  have invt (n) (hn : N ≤ n) : t n ≫ D + s = q n ≫ i n := by
    induction n, hn using Nat.le_induction with
    | base => exact add_sub_cancel _ _
    | succ n hn ih =>
      have e : q n ≫ E.map (f n) = q (n+1) := by
        rw [← Category.id_comp (q (n+1)), ← hq' n hn, Category.assoc,
          ← hf n, Category.assoc, hq, Category.comp_id]
      rw [ts, Preadditive.sub_comp, Category.assoc, hi, Preadditive.comp_sub,
        ← Category.assoc (q n) (E.map (f n)), e, sub_add_eq_add_sub, ih]
      abel
  apply ShortComplex.Splitting.shortExact
  refine ⟨r,s,?_,?_,?_⟩
  · change D ≫ r = 𝟙 _
    apply mappedExt P E
    intro n
    change i n ≫ D ≫ r = i n ≫ 𝟙 _
    rw [← Category.assoc, hi, Preadditive.sub_comp, Category.assoc, hr, hr,
      ← Category.assoc, hf, ts, Preadditive.comp_sub, ← Category.assoc, hq,
      Category.id_comp, Category.comp_id, sub_sub_cancel]
  · change s ≫ g = 𝟙 _
    have e : D ≫ g = 0 := by unfold D g; rw [← E.map_comp, w, E.map_zero]
    unfold s
    rw [Preadditive.sub_comp, Category.assoc, hg, hq' N le_rfl, Category.assoc, e,
      comp_zero, sub_zero]
  · change r ≫ D + g ≫ s = 𝟙 _
    apply mappedExt P E
    intro n
    by_cases hn : N ≤ n
    · change i n ≫ (r ≫ D + g ≫ s) = i n ≫ 𝟙 _
      rw [Preadditive.comp_add, ← Category.assoc, hr, ← Category.assoc (i n) g,
        hg, Category.assoc, ← Preadditive.comp_add, invt n hn, ← Category.assoc,
        hq, Category.id_comp, Category.comp_id]
    · exact (hz n (by omega)).eq_of_src _ _
end

section
variable {R : Type u} [Ring R]
abbrev CC (R : Type u) [Ring R] := CochainComplex (ModuleCat.{u} R) ℤ
def FF (M : ModuleCat.{u} R) := Module.Free R M ∧ Module.Finite R M
abbrev Z (R : Type u) [Ring R] := ModuleCat.of R (Fin 0 → R)
lemma zz : IsZero (Z R) := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
lemma zff : FF (Z R) := by
  change Module.Free R (Fin 0 → R) ∧ Module.Finite R (Fin 0 → R)
  exact ⟨inferInstance,inferInstance⟩

set_option maxHeartbeats 1200000 in
lemma trunc (F : CC R) (N : ℤ) [F.IsStrictlyLE N] (fin : ∀ i, FF (F.X i)) :
    ∃ (P : ℕ → CC R) (f : ∀ n, P n ⟶ P (n+1)) (g : ∐ P ⟶ F)
      (w : d P f ≫ g = 0),
      (∀ n, (P n).IsStrictlyGE (-(n : ℤ)) ∧ (P n).IsStrictlyLE N ∧
        ∀ i, FF ((P n).X i)) ∧ (ShortComplex.mk _ _ w).ShortExact := by
  have aux (n : ℕ) (i : ℤ) : ∃ (X : ModuleCat.{u} R) (a : X ⟶ F.X i) (b : F.X i ⟶ X),
      a ≫ b = 𝟙 _ ∧ (-(n : ℤ) ≤ i → b ≫ a = 𝟙 _) ∧
      (i < -(n : ℤ) → IsZero X) ∧ FF X := by
    by_cases h : -(n : ℤ) ≤ i
    · exact ⟨_,𝟙 _,𝟙 _,by simp,by simp,fun e => False.elim (by omega),fin i⟩
    · exact ⟨Z R,0,0,zz.eq_of_src _ _,fun e => False.elim (h e),fun _ => zz,zff⟩
  choose X a b spec using aux
  have ab n i := (spec n i).1
  have ba n i := (spec n i).2.1
  have zero n i := (spec n i).2.2.1
  let P : ℕ → CC R := fun n =>
    { X := X n
      d := fun i j => a n i ≫ F.d i j ≫ b n j
      shape := by intro i j h; rw [F.shape i j h, zero_comp, comp_zero]
      d_comp_d' := by
        intro i j k hij _
        change i + 1 = j at hij
        by_cases h : i < -(n : ℤ)
        · exact (zero n i h).eq_of_src _ _
        · rw [Category.assoc, Category.assoc, ← Category.assoc (b n j), ba n j (by omega),
            Category.id_comp, ← Category.assoc (F.d i j), F.d_comp_d, zero_comp, comp_zero] }
  let p : ∀ n, P n ⟶ F := fun n =>
    { f := a n
      comm' := by
        intro i j hij
        change i + 1 = j at hij
        by_cases h : i < -(n : ℤ)
        · exact (zero n i h).eq_of_src _ _
        · change _ = (a n i ≫ F.d i j ≫ b n j) ≫ a n j
          rw [Category.assoc, Category.assoc, ba n j (by omega), Category.comp_id] }
  have eqn (n i) : (a n i ≫ b (n+1) i) ≫ a (n+1) i = a n i := by
    by_cases h : i < -(n : ℤ)
    · exact (zero n i h).eq_of_src _ _
    · rw [Category.assoc, ba _ _ (by omega), Category.comp_id]
  let f : ∀ n, P n ⟶ P (n+1) := fun n =>
    { f := fun i => a n i ≫ b (n+1) i
      comm' := by
        intro i j hij
        change (a n i ≫ b (n+1) i) ≫ a (n+1) i ≫ F.d i j ≫ b (n+1) j =
          (P n).d i j ≫ a n j ≫ b (n+1) j
        rw [← Category.assoc, eqn, ← Category.assoc ((P n).d i j),
          show (P n).d i j ≫ a n j = a n i ≫ F.d i j from ((p n).comm i j).symm,
          Category.assoc] }
  have hp (n) : f n ≫ p (n+1) = p n := by ext i : 1; exact eqn n i
  have w : d P f ≫ Sigma.desc p = 0 := by
    apply Sigma.hom_ext
    intro n
    rw [← Category.assoc, row, Preadditive.sub_comp, Category.assoc, Sigma.ι_desc,
      Sigma.ι_desc, hp, sub_self, comp_zero]
  refine ⟨P,f,_,w,fun n => ⟨(CochainComplex.isStrictlyGE_iff _ _).mpr (zero n),
    (CochainComplex.isStrictlyLE_iff _ _).mpr ?_, fun i => (spec n i).2.2.2⟩,?_⟩
  · intro i hi
    have e := (CochainComplex.isStrictlyLE_iff F N).mp inferInstance i hi
    apply (IsZero.iff_id_eq_zero _).mpr
    change 𝟙 (X n i) = 0
    rw [← ab, e.eq_of_tgt (a n i) 0, zero_comp]
  · apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    exact split P f p hp (HomologicalComplex.eval _ _ i) (-i).toNat
      (fun n hn => zero n i (by omega)) (fun n => b n i) (fun n => ab n i)
      (fun n hn => ba n i (by omega)) w

abbrev FM (R : Type u) [Ring R] := {M : ModuleCat.{u} R // Module.Finite R M}
def size (M : FM R) : ℕ := by
  letI := M.2
  exact (Module.Finite.exists_fin' R M.1).choose
abbrev Fr (M : FM R) := ModuleCat.of R (Fin (size M) → R)
def cov (M : FM R) : Fr M ⟶ M.1 := by
  letI := M.2
  exact ModuleCat.ofHom (Module.Finite.exists_fin' R M.1).choose_spec.choose
lemma onto (M : FM R) : Function.Surjective (cov M) := by
  let _ := M.2
  exact (Module.Finite.exists_fin' R M.1).choose_spec.choose_spec
variable [IsNoetherianRing R]
def syz (M : FM R) : FM R :=
  ⟨ModuleCat.of R (LinearMap.ker (cov M).hom), by
    change Module.Finite R (LinearMap.ker (cov M).hom)
    infer_instance⟩
def inc (M : FM R) : (syz M).1 ⟶ Fr M :=
  ModuleCat.ofHom (LinearMap.ker (cov M).hom).subtype
lemma inc_inj (M : FM R) : Function.Injective (inc M) :=
  Subtype.val_injective
lemma inc_cov (M : FM R) : inc M ≫ cov M = 0 := by
  ext x
  exact x.property

open HomologicalComplex
set_option maxHeartbeats 900000 in
lemma resolve (M : FM R) :
    ∃ (L : ChainComplex (ModuleCat.{u} R) ℕ)
      (p : L ⟶ (ChainComplex.single₀ _).obj M.1), QuasiIso p ∧ ∀ n, FF (L.X n) := by
  let S : ℕ → FM R := Nat.rec M (fun _ x => syz x)
  let X := fun n => Fr (S n)
  let D : ∀ n, X (n+1) ⟶ X n := fun n => cov (syz (S n)) ≫ inc (S n)
  have dc (n) : D n ≫ cov (S n) = 0 := by
    unfold D
    rw [Category.assoc, inc_cov, comp_zero]
  have dd (n) : D (n+1) ≫ D n = 0 := by
    change D (n+1) ≫ cov (S (n+1)) ≫ inc (S n) = 0
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ inc (S n)) (dc (n+1))).trans (zero_comp))
  let L := ChainComplex.of X D dd
  have ld (n) : L.d (n+1) n = D n := ChainComplex.of_d X D n
  have w : L.d 1 0 ≫ cov M = 0 := by rw [ld 0]; exact dc 0
  let p := (ChainComplex.toSingle₀Equiv L M.1).symm ⟨cov M,w⟩
  have lift (n) (x : X n) (hx : cov (S n) x = 0) : ∃ y, D n y = x := by
    obtain ⟨y,hy⟩ := onto (syz (S n)) (⟨x,hx⟩ : LinearMap.ker (cov (S n)).hom)
    exact ⟨y, congrArg (inc (S n)) hy⟩
  refine ⟨L,p,?_,fun n => ?_⟩
  · rw [quasiIso_iff]
    rintro (_|n)
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ ?_ rfl rfl]
      · constructor
        · rw [ShortComplex.moduleCat_exact_iff]
          intro x hx
          change ∃ y, L.d 1 0 y = x
          rw [ld 0]
          exact lift 0 x hx
        · exact (ModuleCat.epi_iff_surjective (cov M)).mpr (onto M)
      · exact L.shape 0 0 (by simp)
    · rw [quasiIsoAt_iff_exactAt' p _ (ChainComplex.exactAt_succ_single_obj _ _),
        L.exactAt_iff' (n+2) (n+1) n (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
      intro x hx
      change L.d (n+1) n x = 0 at hx
      change ∃ y, L.d (n+2) (n+1) y = x
      rw [ld] at hx ⊢
      refine lift (n+1) x ?_
      exact inc_inj (S n) (hx.trans (map_zero (inc (S n)).hom).symm)
  · change Module.Free R (Fin (size (S n)) → R) ∧ Module.Finite R (Fin (size (S n)) → R)
    exact ⟨inferInstance,inferInstance⟩

lemma resolveInt [HasDerivedCategory (ModuleCat.{u} R)] (M : ModuleCat.{u} R)
    [Module.Finite R M] :
    ∃ F : CC R, F.IsStrictlyLE 0 ∧ (∀ i, FF (F.X i)) ∧
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor _ 0).obj M)) := by
  obtain ⟨L,p,hp,hL⟩ := resolve (R := R) ⟨M,inferInstance⟩
  let e := ComplexShape.embeddingUpIntLE 0
  have he (n : ℕ) : e.f n = -(n : ℤ) := by simp [e, ComplexShape.embeddingUpIntLE]
  have z (i : ℤ) (hi : 0 < i) : IsZero ((L.extend e).X i) :=
    L.isZero_extend_X e i (fun n => by rw [he]; omega)
  refine ⟨L.extend e, (CochainComplex.isStrictlyLE_iff _ _).mpr z, ?_, ?_⟩
  · intro i
    by_cases h : 0 < i
    · have := ModuleCat.isZero_iff_subsingleton.mp (z i h)
      exact ⟨inferInstance,inferInstance⟩
    · let n := (-i).toNat
      let a := (L.extendXIso e (show e.f n = i by rw [he]; unfold n; omega)).symm.toLinearEquiv
      obtain ⟨h₁,h₂⟩ := hL n
      exact ⟨Module.Free.of_equiv a,Module.Finite.equiv a⟩
  · have := (quasiIso_extendMap_iff p e).mpr hp
    exact ⟨asIso (DerivedCategory.Q.map (extendMap p e)) ≪≫
      DerivedCategory.Q.mapIso (extendSingleIso e M 0 0 (by rw [he]; simp))⟩
end

lemma move {T : Type*} [Category T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {A B C D : T} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ A⟦(1 : ℤ)⟧}
    (h : Triangle.mk a b c ∈ distTriang T) (e : C ≅ D) :
    Triangle.mk a (b ≫ e.hom) (e.inv ≫ c) ∈ distTriang T := by
  apply isomorphic_distinguished _ h
  exact Triangle.isoMk _ _ (Iso.refl A) (Iso.refl B) e.symm (by
    change a ≫ 𝟙 B = 𝟙 A ≫ a
    simp) (by
    change (b ≫ e.hom) ≫ e.inv = 𝟙 B ≫ b
    simp) (by
    change (e.inv ≫ c) ≫ (shiftFunctor T (1 : ℤ)).map (𝟙 A) = e.inv ≫ c
    simp)

lemma orth {T : Type (u+1)} [Category.{u} T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {I J : Type u} (P : I → T) (Q : J → T) [HasCoproduct P] [HasCoproduct Q]
    {C : T} {a : ∐ P ⟶ ∐ Q} {v : ∐ Q ⟶ C} {w : C ⟶ (∐ P)⟦(1 : ℤ)⟧}
    (ht : Triangle.mk a v w ∈ distTriang T) (Y : T)
    (hp : ∀ i, ∀ t : (P i)⟦(1 : ℤ)⟧ ⟶ Y, t = 0)
    (hq : ∀ j, ∀ t : Q j ⟶ Y, t = 0) (f : C ⟶ Y) : f = 0 := by
  have hv : v ≫ f = 0 := by
    apply Sigma.hom_ext
    intro j
    exact (hq j _).trans comp_zero.symm
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₃ _ ht f hv
  change (∐ P)⟦(1 : ℤ)⟧ ⟶ Y at g
  change f = w ≫ g at hg
  have e : g = 0 := by
    apply (isColimitOfPreserves (shiftFunctor T (1 : ℤ)) (coproductIsCoproduct P)).hom_ext
    intro j
    exact (hp j.as _).trans comp_zero.symm
  rw [hg,e,comp_zero]
end Milnor

open Milnor DerivedCategory

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_415633.main := by
  refine ⟨?_,?_,?_⟩
  · intro T _ _ _ _ _ _ _ P f
    refine ⟨distinguished_cocone_triangle (d P f), ?_⟩
    intro C g w ht K h
    exact compactResult P f C g w ht h
  · intro R _ _
    constructor
    · intro F N _ fin
      obtain ⟨P,f,g,w,h,s⟩ := Milnor.trunc F N fin
      exact ⟨P,f,g,triangleOfSESδ s,h,triangleOfSES_distinguished s⟩
    · intro _ M _
      obtain ⟨F,hF,fin,⟨e⟩⟩ := resolveInt M
      obtain ⟨P,f,g,w,h,s⟩ := Milnor.trunc F 0 fin
      have ht : Triangle.mk (Q.map (d P f)) (Q.map g) (triangleOfSESδ s) ∈
          distTriang (DerivedCategory (ModuleCat.{_} R)) := triangleOfSES_distinguished s
      exact ⟨P,f,_,_,h,Milnor.move ht e⟩
  · intro T _ _ _ _ _ _ I J P Q _ _ C a v w ht
    refine ⟨orth P Q ht, fun hp hq => (IsZero.iff_id_eq_zero C).mpr ?_⟩
    exact orth P Q ht C hp hq (𝟙 C)
