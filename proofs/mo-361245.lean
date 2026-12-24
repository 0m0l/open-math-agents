import OMAStatements.S_mo_361245
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Basic

open OMA.S_mo_361245 CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace OMA.P_mo_361245

def cutoff (N : ℕ) : ComplexShape (Fin (N + 1)) where
  Rel i j := i.val + 1 = j.val
  next_eq a b := Fin.ext (a.symm.trans b)
  prev_eq a b := Fin.ext (Nat.add_right_cancel (a.trans b.symm))

def emb (N : ℕ) : (cutoff N).Embedding (ComplexShape.up ℕ) :=
  ComplexShape.Embedding.mk' _ _ Fin.val Fin.val_injective (fun _ _ => Iff.rfl)

instance (N : ℕ) : (emb N).IsTruncLE where
  rel' _ _ h := h
  mem_prev {i} {j} h := ⟨⟨i, by change i + 1 = j.val at h; have := j.isLt; omega⟩, rfl⟩

universe u
variable {k : Type u} [Field k]

lemma surjBelow (K : CochainComplex (ModuleCat.{u} k) ℕ) (N n : ℕ)
    (hn : n ≤ N) (h : n < N ∨ K.d n (n + 1) = 0) :
    Function.Surjective ((K.ιTruncLE (emb N)).f n) := by
  let i : Fin (N + 1) := ⟨n, by omega⟩
  have hi : (emb N).op.f i = n := rfl
  haveI : IsIso ((K.op.πTruncGE (emb N).op).f n) := by
    apply ((emb N).op.isIso_liftExtend_f_iff (K.op.restrictionToTruncGE' (emb N).op)
      (K.op.restrictionToTruncGE'_hasLift (emb N).op) hi).mpr
    by_cases hb : (emb N).op.BoundaryGE i
    · rw [K.op.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv _ rfl hb]
      have hd : K.d n (n + 1) = 0 := h.resolve_left fun hn' =>
        hb.2 ⟨n + 1, by omega⟩ (show n + 1 = n + 1 from rfl)
      haveI : IsIso (K.op.pOpcycles ((emb N).op.f i)) :=
        K.op.isIso_pOpcycles (n + 1) n (by exact (ComplexShape.up ℕ).next_eq' rfl)
          (by exact congrArg Quiver.Hom.op hd)
      infer_instance
    · exact K.op.isIso_restrictionToTruncGE' _ i hb
  haveI : IsIso ((K.ιTruncLE (emb N)).f n) :=
    inferInstanceAs (IsIso ((K.op.πTruncGE (emb N).op).f n).unop)
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

lemma dZero (A : CDGA k) (hc : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one) :
    A.toComplex.d 0 1 = 0 := by
  let M := fun n => (A.toComplex.X n : Type u)
  let z := A.toComplex.d 0 1 A.one
  have h := congrArg (DirectSum.component k ℕ M 1) (A.d_mul 0 0 A.one A.one)
  change DirectSum.component k ℕ M 1 (DirectSum.of M 1 (A.toComplex.d 0 1 (A.mul 0 0 A.one A.one))) =
    DirectSum.component k ℕ M 1 (DirectSum.of M 1 (A.mul 1 0 z A.one) +
      (-1 : k) ^ (0 : ℕ) • DirectSum.of M 1 (A.mul 0 1 A.one z)) at h
  have hu : A.mul 0 1 A.one z = z := DirectSum.of_injective 1 (A.one_mul 1 z)
  simp only [pow_zero, one_smul, A.mul_one, hu, map_add,
    ← DirectSum.lof_eq_of k, DirectSum.component.lof_self] at h
  have h0 : z = 0 := add_left_cancel (by simpa only [add_zero] using h.symm : z + z = z + 0)
  apply ModuleCat.hom_ext
  ext x
  obtain ⟨c, rfl⟩ := hc x
  change (A.toComplex.d 0 1).hom (c • A.one) = 0
  rw [map_smul]
  change c • z = 0
  rw [h0, smul_zero]

end OMA.P_mo_361245

open OMA.P_mo_361245

theorem OMA.solution : type_of% @OMA.S_mo_361245.main := by
  classical
  intro k _ N A hc hf hh
  let K := A.toComplex
  let T := K.truncLE (emb N)
  let j : T ⟶ K := K.ιTruncLE (emb N)
  have hz (n : ℕ) (h : N < n) : Subsingleton (T.X n) :=
    ModuleCat.isZero_iff_subsingleton.mp (T.isZero_X_of_isStrictlySupported (emb N) n
      (fun i hi => by change i.val = n at hi; have := i.isLt; omega))
  have hj (n : ℕ) : Function.Injective (j.f n) :=
    (ModuleCat.mono_iff_injective _).mp (inferInstanceAs (Mono ((K.ιTruncLE (emb N)).f n)))
  let p (n : ℕ) := (j.f n).hom.leftInverse
  have pj (n : ℕ) (x : T.X n) : p n (j.f n x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (hj n)) x
  have jp (n : ℕ) (h : n < N ∨ n = 0) (x : K.X n) : j.f n (p n x) = x := by
    have hs : Function.Surjective (j.f n) := by
      rcases h with h | rfl
      · exact surjBelow K N n (by omega) (Or.inl h)
      · exact surjBelow K N 0 (Nat.zero_le _) (Or.inr (dZero A hc))
    obtain ⟨y, rfl⟩ := hs x
    rw [pj]
  let q : K ⟶ T :=
    { f := fun n => ModuleCat.ofHom (p n)
      comm' := by
        intro a b hab
        change a + 1 = b at hab
        apply ModuleCat.hom_ext
        ext x
        change T.d a b (p a x) = p b (K.d a b x)
        by_cases h : N < b
        · exact (hz b h).elim _ _
        · conv_rhs => rw [← jp a (Or.inl (by omega)) x]
          rw [← ModuleCat.comp_apply, j.comm a b, ModuleCat.comp_apply, pj] }
  let m (a b : ℕ) : T.X a →ₗ[k] T.X b →ₗ[k] T.X (a + b) :=
    LinearMap.mk₂ k (fun x y => p (a + b) (A.mul a b (j.f a x) (j.f b y)))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let P := DirectSum.toModule k ℕ (DirectSum ℕ (fun n => (T.X n : Type _)))
    (fun n => (DirectSum.lof k ℕ (fun n => (T.X n : Type _)) n).comp (p n))
  have hp n (x : A.toComplex.X n) : P (DirectSum.of (fun i => (A.toComplex.X i : Type _)) n x) = DirectSum.of _ n (p n x) := by
    change P (DirectSum.of (fun i => (K.X i : Type _)) n x) = _
    simp [P, ← DirectSum.lof_eq_of k]
  have pm (a b : ℕ) (x : A.toComplex.X a) (y : A.toComplex.X b) :
      p (a + b) (A.mul a b x y) = m a b (p a x) (p b y) := by
    change _ = p (a + b) (A.mul a b (j.f a (p a x)) (j.f b (p b y)))
    by_cases h : N < a + b
    · exact (hz _ h).elim _ _
    · by_cases ha : a = 0
      · subst a
        obtain ⟨c, rfl⟩ := hc x
        rw [jp 0 (Or.inr rfl)]
        simp only [map_smul, LinearMap.smul_apply]
        congr 1
        have oneMul (z : A.toComplex.X b) :
            DirectSum.of (fun i => (T.X i : Type _)) (0 + b) (p (0 + b) (A.mul 0 b A.one z)) =
            DirectSum.of (fun i => (T.X i : Type _)) b (p b z) := by
          simpa only [hp] using congrArg P (A.one_mul b z)
        apply DirectSum.of_injective (β := fun i => (T.X i : Type _)) (0 + b)
        rw [oneMul, oneMul, pj]
      · by_cases hb : b = 0
        · subst b
          obtain ⟨c, rfl⟩ := hc y
          rw [jp 0 (Or.inr rfl)]
          simp only [map_smul, A.mul_one]
          exact congrArg (fun z => c • z) (pj a (p a x)).symm
        · rw [jp a (by omega), jp b (by omega)]
  let B : CDGA k :=
    { toComplex := T, mul := m, one := p 0 A.one
      one_mul := by intro n x; simpa only [hp, pm, pj] using congrArg P (A.one_mul n (j.f n x))
      mul_one := by
        intro n x
        have h : p (n + 0) (A.mul n 0 (j.f n x) A.one) = p n (j.f n x) :=
          congrArg (p n) (A.mul_one n (j.f n x))
        simpa only [pm, pj] using h
      mul_assoc := by
        intro a b c x y z
        simpa only [hp, pm, pj] using congrArg P (A.mul_assoc a b c (j.f a x) (j.f b y) (j.f c z))
      mul_comm := by
        intro a b x y
        simpa only [map_smul, hp, pm, pj] using congrArg P (A.mul_comm a b (j.f a x) (j.f b y))
      d_mul := by
        have hd a b (x : A.toComplex.X a) : p b (A.toComplex.d a b x) = T.d a b (p a x) :=
          congrArg (fun f : K.X a ⟶ T.X b => f x) (q.comm a b).symm
        intro a b x y
        simpa only [map_add, map_smul, hp, hd, pm, pj] using
          congrArg P (A.d_mul a b (j.f a x) (j.f b y)) }
  let φ : CDGAHom A B := ⟨q, rfl, pm⟩
  refine ⟨B, φ, hz, ?_, fun n x => ⟨j.f n x, pj n x⟩, ?_⟩
  · letI (n : ℕ) : Module.Finite k (K.X n) := hf n
    letI (n : ℕ) : Module.Finite k (T.X n) := Module.Finite.of_surjective (p n) (fun x => ⟨_, pj n x⟩)
    let M := fun i : Fin (N + 1) => (T.X i.val : Type _)
    let e := DFinsupp.linearEquivFunOnFintype (R := k) (M := M)
    let f := DirectSum.toModule k _ _ (fun i : Fin (N + 1) =>
      DirectSum.lof k ℕ (fun n => (T.X n : Type _)) i.val)
    apply Module.Finite.of_surjective (f.comp e.symm.toLinearMap)
    change Function.Surjective (fun x => f (e.symm x))
    apply Function.Surjective.comp _ e.symm.surjective
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | of n x =>
      by_cases h : N < n
      · have := hz n h
        exact ⟨0, by rw [Subsingleton.elim x 0]; simp [← DirectSum.lof_eq_of k]⟩
      · exact ⟨DirectSum.lof k _ M ⟨n, by omega⟩ x, by simp [f, M, ← DirectSum.lof_eq_of k]⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add f a b⟩
  · letI : K.IsSupported (emb N) := ⟨fun n hn => (K.exactAt_iff_isZero_homology n).mpr
      (ModuleCat.isZero_iff_subsingleton.mpr (hh n (by
        by_contra! h
        exact hn ⟨n, by omega⟩ rfl)))⟩
    haveI : QuasiIso j := (K.quasiIso_ιTruncLE_iff_isSupported (emb N)).mpr inferInstance
    have h : j ≫ q = 𝟙 T := by
      apply HomologicalComplex.Hom.ext
      funext n
      exact ModuleCat.hom_ext (LinearMap.ext (pj n))
    exact (quasiIso_iff_comp_left j q).mp (h ▸ inferInstanceAs (QuasiIso (𝟙 T)))
