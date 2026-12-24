import OMAStatements.S_mo_1582
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_1582 WeierstrassCurve Function
namespace Proof_S_mo_1582

private lemma nonsing : W.Δ ≠ 0 := by
  have hd : W.Δ = (80:K) := by
    norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, W]
  rw [hd]
  have h : ((80:ℕ):K) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff K 3]; decide
  simpa using h

private lemma origin : W.Nonsingular 0 0 := by
  simp [Affine.nonsingular_zero, W]

private lemma distinct : (-1:K) ≠ 1 := by
  let _ : Fact (2 < (3:ℕ)) := ⟨by decide⟩
  exact CharP.neg_one_ne_one K 3

private lemma unitPt : W.Nonsingular 1 1 := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  exact ⟨by simp [W], Or.inr (by simpa [W] using distinct.symm)⟩

private lemma roots (x : K) (σ : K ≃ₐ[ZMod 3] K) :
    ∃ n : ℕ, 0 < n ∧ σ^[n] x = x := by
  let S := (minpoly (ZMod 3) x).rootSet K
  have hf : S.Finite := Polynomial.rootSet_finite _ _
  have hx : x ∈ S := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).mem_rootSet.mpr
    (minpoly.aeval _ _)
  let T : S → S := fun y => ⟨σ y, Polynomial.smul_mem_rootSet σ y.property⟩
  have hi : Injective T := fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h))
  let _ := hf.fintype
  obtain ⟨n,hn,he⟩ := hi.mem_periodicPts ⟨x,hx⟩
  have hc : Semiconj (Subtype.val : S → K) T σ := fun _ => rfl
  exact ⟨n, hn, (hc.iterate_right n _).symm.trans (congrArg Subtype.val he)⟩

private lemma preserves (σ : K ≃ₐ[ZMod 3] K) (x : X) :
    W.Nonsingular (σ x.val.1) (σ x.val.2) := by
  have hp := (W.equation_iff_nonsingular_of_Δ_ne_zero nonsing).mpr x.property
  rw [← W.equation_iff_nonsingular_of_Δ_ne_zero nonsing, Affine.equation_iff]
  rw [Affine.equation_iff] at hp
  simpa [W] using congrArg σ hp

private lemma finiteOrbit {Y : Type} {f : Y → Y} {x : Y}
    (h : ∃ n : ℕ, 0 < n ∧ f^[n] x = x) : (orb f x).Finite := by
  obtain ⟨n,hn,he⟩ := h
  have hp : IsPeriodicPt f n x := he
  apply ((Set.finite_Iio n).image (fun k => f^[k] x)).subset
  rintro _ ⟨k,rfl⟩
  exact ⟨k % n, Nat.mod_lt k hn, hp.iterate_mod_apply k⟩

open scoped Classical in
private lemma fixedLabel {F : X → X} {p : X} (hp : F p = p) :
    idealLabel (cycle F p) = Affine.Point.toClass (pt p) := by
  classical
  have he : (cycle F p).val = {p} := by
    ext q
    constructor
    · rintro ⟨n,rfl⟩
      exact (show IsFixedPt F p from hp).iterate n
    · rintro rfl
      exact ⟨0, rfl⟩
  unfold idealLabel
  simp [he]

private lemma double {F : X → X} {p : X} (hp : F p = p) :
    gen F p + gen F p ∈ principal idealLabel ↔ pt p = -(pt p) := by
  classical
  rw [principal, AddMonoidHom.mem_ker, map_add, gen,
    FreeAbelianGroup.lift_apply_of, fixedLabel hp, ← map_add,
    Affine.Point.toClass_eq_zero, add_eq_zero_iff_eq_neg]

private lemma labels : Labels := by
  constructor
  · intro Y f H
    let q := QuotientAddGroup.mk' H
    refine ⟨fun o => q (FreeAbelianGroup.of o), ?_⟩
    unfold principal
    have he : FreeAbelianGroup.lift (fun o => q (FreeAbelianGroup.of o)) = q :=
      FreeAbelianGroup.lift_ext _ _ (fun _ => FreeAbelianGroup.lift_apply_of _ _)
    rw [he]
    exact QuotientAddGroup.ker_mk' H
  · intro Y f A _ ℓ
    exact ⟨QuotientAddGroup.quotientKerEquivRange (FreeAbelianGroup.lift ℓ)⟩

private lemma obstruction : Obstruction := by
  classical
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K
  let F : X → X := fun p => ⟨(σ p.val.1, σ p.val.2), preserves σ p⟩
  have hi : Injective F := by
    intro p q h
    exact Subtype.ext (Prod.ext (σ.injective (congrArg (fun x : X => x.val.1) h))
      (σ.injective (congrArg (fun x : X => x.val.2) h)))
  have hp (p : X) : ∃ n : ℕ, 0 < n ∧ F^[n] p = p := by
    obtain ⟨m,hm,hex⟩ := roots p.val.1 σ
    obtain ⟨n,hn,hey⟩ := roots p.val.2 σ
    have hx : Semiconj (fun q : X => q.val.1) F σ := fun _ => rfl
    have hy : Semiconj (fun q : X => q.val.2) F σ := fun _ => rfl
    refine ⟨m*n,Nat.mul_pos hm hn,Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (hx.iterate_right (m*n) p).trans
        ((show IsPeriodicPt σ m p.val.1 from hex).mul_const n).eq
    · exact (hy.iterate_right (m*n) p).trans
        ((show IsPeriodicPt σ n p.val.2 from hey).const_mul m).eq
  refine ⟨nonsing,F,?_,hp,fun p => finiteOrbit (hp p),?_⟩
  · intro p
    change (σ p.val.1, σ p.val.2) = _
    simp [σ, ZMod.card]
  let p : X := ⟨(0,0),origin⟩
  let q : X := ⟨(1,1),unitPt⟩
  have fp : F p = p := Subtype.ext (Prod.ext (map_zero σ) (map_zero σ))
  have fq : F q = q := Subtype.ext (Prod.ext (map_one σ) (map_one σ))
  refine ⟨Equiv.swap p q, p, ?_, fp, ?_, ?_⟩
  · intro x
    by_cases h : x = p
    · rw [h, fp, Equiv.swap_apply_left, fq]
    by_cases k : x = q
    · rw [k, fq, Equiv.swap_apply_right, fp]
    have h' : F x ≠ p := fun he => h (hi (he.trans fp.symm))
    have k' : F x ≠ q := fun he => k (hi (he.trans fq.symm))
    rw [Equiv.swap_apply_of_ne_of_ne h' k', Equiv.swap_apply_of_ne_of_ne h k]
  · rw [double fp]
    rw [pt, Affine.Point.neg_some, Affine.Point.some.injEq]
    simp [p, Affine.negY, W]
  · rw [Equiv.swap_apply_left, double fq]
    rw [pt, Affine.Point.neg_some, Affine.Point.some.injEq]
    simpa [q, Affine.negY, W] using distinct.symm

private lemma same : SameLabels := by
  intro Y f A B _ _ ℓ m
  let L := FreeAbelianGroup.lift ℓ
  let M := FreeAbelianGroup.lift m
  constructor
  · intro h
    let a := QuotientAddGroup.quotientKerEquivRange L
    let b := QuotientAddGroup.quotientKerEquivRange M
    let c := QuotientAddGroup.quotientAddEquivOfEq (show L.ker = M.ker from h)
    refine ⟨a.symm.trans (c.trans b), ?_⟩
    intro o
    let d : Divisors f := FreeAbelianGroup.of o
    change b (c (a.symm (a (QuotientAddGroup.mk d)))) = M.rangeRestrict d
    rw [a.symm_apply_apply]
    rfl
  · rintro ⟨e,he⟩
    have hh : e.toAddMonoidHom.comp L.rangeRestrict = M.rangeRestrict :=
      FreeAbelianGroup.lift_ext _ _ he
    change L.ker = M.ker
    rw [← AddMonoidHom.ker_rangeRestrict, ← AddMonoidHom.ker_rangeRestrict M, ← hh]
    ext d
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
    exact (map_eq_zero_iff e e.injective).symm

section Walks
variable {E V : Type} {src dst : E → V}

private def rotate (w : Walk src dst) : Walk src dst where
  len := w.len
  pos := w.pos
  atEdge := fun i => w.atEdge (i+1)
  path i := w.path (i+1)
  repeats i := by rw [Nat.add_right_comm, w.repeats]
  primitive k hk h := by
    apply w.primitive k hk
    intro i
    have hp := w.pos
    have he := h (i + w.len - 1)
    change w.atEdge (i+w.len-1+k+1) = w.atEdge (i+w.len-1+1) at he
    rw [show i+w.len-1+k+1 = i+k+w.len by omega,
      show i+w.len-1+1 = i+w.len by omega, w.repeats, w.repeats] at he
    exact he

private lemma turn (w : Walk src dst) (n : ℕ) :
    (rotate^[n] w).len = w.len ∧ ∀ i, (rotate^[n] w).atEdge i = w.atEdge (i+n) := by
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    refine ⟨ih.1, fun i => (ih.2 (i+1)).trans ?_⟩
    rw [show i+1+n = i+(n+1) by omega]

private lemma turnsBack (w : Walk src dst) : rotate^[w.len] w = w := by
  have ext (a b : Walk src dst) (hn : a.len = b.len) (h : ∀ i, a.atEdge i = b.atEdge i) :
      a = b := by
    cases a
    cases b
    simp only at hn h
    obtain rfl := hn
    obtain rfl := funext h
    rfl
  obtain ⟨hn,he⟩ := turn w w.len
  exact ext _ _ hn fun i => (he i).trans (w.repeats i)

private lemma shift (n : ℕ) (g : ℕ → ℤ) (hg : g n = g 0) :
    (∑ i ∈ Finset.range n, g (i+1)) = ∑ i ∈ Finset.range n, g i := by
  have h := (Finset.sum_range_succ' g n).symm.trans (Finset.sum_range_succ g n)
  rw [hg] at h
  exact add_right_cancel h

variable [DecidableEq E]

private def counts (w : Walk src dst) (e : E) : ℤ :=
  ∑ i ∈ Finset.range w.len, if w.atEdge i = e then 1 else 0

private lemma counts_rot (w : Walk src dst) (e : E) : counts (rotate w) e = counts w e := by
  apply shift w.len (fun i => if w.atEdge i = e then 1 else 0)
  rw [show w.atEdge w.len = w.atEdge 0 from by simpa using w.repeats 0]

private lemma counts_orbit {w u : Walk src dst} (h : orb rotate u = orb rotate w) :
    counts u = counts w := by
  have hm : u ∈ orb rotate w := h ▸ (show u ∈ orb rotate u from ⟨0,rfl⟩)
  clear h
  obtain ⟨n,rfl⟩ := hm
  change counts (rotate^[n] w) = counts w
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (funext (counts_rot _)).trans ih

private lemma counts_nonzero (w : Walk src dst) : counts w ≠ 0 := by
  intro h
  have hp : 0 < counts w (w.atEdge 0) := by
    apply Finset.sum_pos'
    · intro i _
      split <;> simp
    · exact ⟨0, Finset.mem_range.mpr w.pos, by simp⟩
  rw [h] at hp
  exact lt_irrefl (0:ℤ) hp

variable [Fintype E] [DecidableEq V]
private def traffic (s : E → V) (v : V) : (E → ℤ) →+ ℤ where
  toFun x := ∑ e, if s e = v then x e else 0
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by by_cases h : s e = v <;> simp [h])

private lemma evalTraffic (s : E → V) (v : V) (w : Walk src dst) :
    traffic s v (counts w) = ∑ i ∈ Finset.range w.len, if s (w.atEdge i) = v then 1 else 0 := by
  change (∑ e, if s e = v then counts w e else 0) = _
  calc
    _ = ∑ e, ∑ i ∈ Finset.range w.len,
        if w.atEdge i = e then (if s e = v then (1:ℤ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : s e = v <;> simp [counts,h]
    _ = _ := by
        rw [Finset.sum_comm]
        simp

private lemma balanced (w : Walk src dst) (v : V) :
    traffic src v (counts w) = traffic dst v (counts w) := by
  rw [evalTraffic, evalTraffic]
  simp_rw [w.path]
  symm
  apply shift w.len (fun i => if src (w.atEdge i) = v then 1 else 0)
  rw [show w.atEdge w.len = w.atEdge 0 from by simpa using w.repeats 0]

end Walks

private lemma graph : GraphLabels := by
  intro E V _ _ _ _ src dst
  let ℓ : Orbits (@rotate E V src dst) → E → ℤ := fun o => counts o.property.choose
  have hℓ (w : Walk src dst) : ℓ (cycle rotate w) = counts w :=
    counts_orbit (cycle rotate w).property.choose_spec
  refine ⟨rotate, ℓ, fun w => ⟨rfl,fun _ => rfl⟩, turnsBack, ?_, ?_, ?_⟩
  · exact fun w e => congrFun (hℓ w) e
  · intro w
    rw [principal, AddMonoidHom.mem_ker, gen, FreeAbelianGroup.lift_apply_of, hℓ]
    exact counts_nonzero w
  · intro D v
    have he : (traffic src v).comp (FreeAbelianGroup.lift ℓ) =
        (traffic dst v).comp (FreeAbelianGroup.lift ℓ) := by
      apply FreeAbelianGroup.lift_ext
      intro o
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, FreeAbelianGroup.lift_apply_of]
      exact balanced o.property.choose v
    exact DFunLike.congr_fun he D

end Proof_S_mo_1582
open Proof_S_mo_1582

theorem OMA.solution : type_of% @OMA.S_mo_1582.main := by
  exact ⟨obstruction, labels, same, graph⟩
