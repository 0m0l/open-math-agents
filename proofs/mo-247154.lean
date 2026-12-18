import OMAStatements.S_mo_247154
import Mathlib
open scoped TensorProduct
open OMA.S_mo_247154
namespace D
variable {G A M : Type} [Group G] [Fintype G] [CommRing A] [MulSemiringAction G A]
  [AddCommGroup M] [Module A M] [DistribMulAction G M] (h : IsEquivariant G A M)
noncomputable section
abbrev R (G A : Type) [Group G] [CommRing A] [MulSemiringAction G A] := invSubring G A
abbrev V := invSubmodule G A M h
abbrev d := descentMap G A M h

def tr (x : M) : V h :=
  ⟨∑ g : G, g • x, fun b => by
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft b) (fun g : G => g • x)⟩

def tw (g : G) : A ⊗[R G A] V h →ₗ[R G A] A ⊗[R G A] V h :=
  TensorProduct.map (show A →ₗ[R G A] A from
    { toFun := (g • ·)
      map_add' := smul_add g
      map_smul' := fun r a => by
        change g • ((r : A) * a) = (r : A) * (g • a)
        rw [smul_mul', r.2 g] }) LinearMap.id

lemma twist (g : G) (a : A) (t : A ⊗[R G A] V h) :
    tw h g (a • t) = (g • a) • tw h g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b v =>
    change (g • (a * b)) ⊗ₜ[R G A] v = ((g • a) * (g • b)) ⊗ₜ[R G A] v
    rw [smul_mul']

lemma trace_t (t : A ⊗[R G A] V h) :
    ∑ g : G, tw h g t = (1 : A) ⊗ₜ[R G A] tr h (d h t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    have hz : tr h 0 = 0 := Subtype.ext (by simp [tr])
    simp [hz]
  | add x y hx hy =>
    have ha (u v : M) : tr h (u + v) = tr h u + tr h v :=
      Subtype.ext (by simp [tr, smul_add, Finset.sum_add_distrib])
    simp only [map_add, Finset.sum_add_distrib, hx, hy, ha, TensorProduct.tmul_add]
  | tmul a v =>
    let r : R G A := ⟨∑ g : G, g • a, fun b => by
      rw [Finset.smul_sum]
      simp_rw [smul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft b) (fun g : G => g • a)⟩
    have hr : tr h (a • (v : M)) = r • v := by
      apply Subtype.ext
      change ∑ g : G, g • (a • (v : M)) = (∑ g : G, g • a) • (v : M)
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun g _ => by rw [h, v.2 g]
    change ∑ g : G, (g • a) ⊗ₜ[R G A] v = (1 : A) ⊗ₜ[R G A] tr h (a • (v : M))
    rw [hr, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    change (r : A) ⊗ₜ[R G A] v = ((r : A) * 1) ⊗ₜ[R G A] v
    rw [mul_one]

lemma split_bij (hu : IsUnit (Fintype.card G : A))
    (s : M →ₗ[A] A ⊗[R G A] V h) (hs : ∀ x, d h (s x) = x) :
    Function.Bijective (d h) := by
  refine ⟨?_, fun x => ⟨s x, hs x⟩⟩
  let f (x : M) := ∑ g : G, tw h g (s (g⁻¹ • x))
  have hf (t : A ⊗[R G A] V h) : f (d h t) = (Fintype.card G : A) • t := by
    induction t using TensorProduct.induction_on with
    | zero => simp [f]
    | add x y hx hy =>
      rw [map_add, smul_add, ← hx, ← hy]
      simp only [f, smul_add, map_add, Finset.sum_add_distrib]
    | tmul a v =>
      have he : tr h v = (Fintype.card G : R G A) • v := by
        rw [Nat.cast_smul_eq_nsmul]
        apply Subtype.ext
        change ∑ g : G, g • (v : M) = Fintype.card G • (v : M)
        simp [show ∀ g : G, g • (v : M) = v from v.2]
      change ∑ g : G, tw h g (s (g⁻¹ • (a • (v : M)))) = _
      simp_rw [show ∀ g : G, g • (a • (v : M)) = (g • a) • (v : M) from fun g => by rw [h, v.2 g], map_smul, twist, smul_inv_smul]
      rw [← Finset.smul_sum, trace_t, hs, he, Nat.cast_smul_eq_nsmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, Nat.cast_smul_eq_nsmul]
      rw [TensorProduct.tmul_smul]
  intro x y e
  apply hu.smul_left_cancel.mp
  rw [← hf, ← hf, e]

lemma desc (hb : Function.Bijective (d h)) : Descends G A M := by
  refine ⟨V h, inferInstance, inferInstance, LinearEquiv.ofBijective (d h) hb, ?_⟩
  intro g a v
  change (g • a) • (v : M) = g • (a • (v : M))
  rw [h, v.2 g]

lemma section_of_desc (hd : Descends G A M) :
    ∃ s : M →ₗ[A] A ⊗[R G A] V h, ∀ x, d h (s x) = x := by
  obtain ⟨N, _, _, e, he⟩ := hd
  let u : N →ₗ[R G A] M := (e.toLinearMap.restrictScalars (R G A)).comp
    (TensorProduct.mk (R G A) A N 1)
  let v : N →ₗ[R G A] V h := u.codRestrict _ (fun n g => by
    change g • e ((1 : A) ⊗ₜ[R G A] n) = _
    rw [← he, smul_one]
    rfl)
  refine ⟨(v.baseChange A).comp e.symm.toLinearMap, ?_⟩
  intro x
  obtain ⟨t, rfl⟩ := e.surjective x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a n =>
    change a • e ((1 : A) ⊗ₜ[R G A] n) = _
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

omit [DistribMulAction G M] in
lemma isolate (free : ∀ g : G, g ≠ 1 → Ideal.span {a : A | ∃ b : A, a = g • b - b} = ⊤)
    (P : Submodule A M) (y : G → M) (s : Finset G) (ho : 1 ∈ s)
    (hy : ∀ b : A, ∑ g ∈ s, (g • b) • y g ∈ P) : y 1 ∈ P := by
  classical
  induction s using Finset.strongInductionOn generalizing y with
  | _ s ih =>
    by_cases e : ∀ g ∈ s, g = (1 : G)
    · have es : s = {1} := Finset.ext fun g => by
        simp only [Finset.mem_singleton]
        exact ⟨e g, fun eg => eg.symm ▸ ho⟩
      simpa [es] using hy 1
    push Not at e
    obtain ⟨g, hg, ne⟩ := e
    have le : Ideal.span {a : A | ∃ b : A, a = g • b - b} ≤
        P.comap (LinearMap.toSpanSingleton A M (y 1)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨b, rfl⟩
      let z (i : G) := (g • b - i • b) • y i
      have hz : z 1 ∈ P := by
        apply ih (s.erase g) (Finset.erase_ssubset hg) z (Finset.mem_erase.mpr ⟨Ne.symm ne, ho⟩)
        intro a
        have eq : ∑ i ∈ s.erase g, (i • a) • z i =
            (g • b) • (∑ i ∈ s, (i • a) • y i) - ∑ i ∈ s, (i • (a * b)) • y i := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_erase_add _ _ hg]
          simp only [smul_mul', mul_smul, smul_comm (g • b) (g • a), sub_self, add_zero]
          apply Finset.sum_congr rfl
          intro i _
          rw [show z i = (g • b - i • b) • y i from rfl, sub_smul, smul_sub, smul_comm (i • a) (g • b)]
        rw [eq]
        exact P.sub_mem (P.smul_mem _ (hy _)) (hy _)
      change (g • b - b) • y 1 ∈ P
      simpa [z] using hz
    rw [free g ne] at le
    have hu : (1 : A) • y 1 ∈ P := le Submodule.mem_top
    simpa using hu

lemma free_bij (free : ∀ g : G, g ≠ 1 → Ideal.span {a : A | ∃ b : A, a = g • b - b} = ⊤) :
    Function.Bijective (d h) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    have ht' : tw h 1 t = t := by
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy]
      | tmul a v =>
        change ((1 : G) • a) ⊗ₜ[R G A] v = _
        rw [one_smul]
    rw [← ht']
    apply isolate free ⊥ (fun g => tw h g t) Finset.univ (Finset.mem_univ _)
    intro b
    change ∑ g : G, (g • b) • tw h g t = 0
    simp_rw [← twist]
    have hz : tr h 0 = 0 := Subtype.ext (by simp [tr])
    rw [trace_t, map_smul, ht, smul_zero, hz, TensorProduct.tmul_zero]
  · intro x
    suffices x ∈ LinearMap.range (d h) from this
    have hx : (1 : G) • x ∈ LinearMap.range (d h) := by
      apply isolate free _ (fun g => g • x) Finset.univ (Finset.mem_univ _)
      intro b
      refine ⟨(1 : A) ⊗ₜ[R G A] tr h (b • x), ?_⟩
      change (1 : A) • (∑ g : G, g • (b • x)) = _
      rw [one_smul]
      exact Finset.sum_congr rfl fun g _ => h g b x
    simpa using hx

lemma inertia (hd : Descends G A M) (I : Ideal A) (g : G) (hg : ∀ a : A, g • a - a ∈ I)
    (x : M) : g • x - x ∈ idealSmul I := by
  obtain ⟨N, _, _, e, he⟩ := hd
  obtain ⟨t, rfl⟩ := e.surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | tmul a n =>
    rw [← he, ← map_sub, ← TensorProduct.sub_tmul]
    apply Submodule.subset_span
    refine ⟨_, hg a, e ((1 : A) ⊗ₜ[R G A] n), ?_⟩
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

open scoped Pointwise

def stab (G : Type) [Group G] [MulSemiringAction G A] (m : Ideal A) : Subgroup G where
  carrier := {g | ∀ a : A, a ∈ m ↔ g • a ∈ m}
  one_mem' := fun a => by simp
  mul_mem' {g i} hg hi a := by rw [mul_smul]; exact (hi a).trans (hg _)
  inv_mem' {g} hg a := by simpa using (hg (g⁻¹ • a)).symm

lemma cutoff (m : Ideal A) (hm : m.IsMaximal) :
    ∃ b : A, b - 1 ∈ m ∧ ∀ g : G, g ∉ stab G m → g • b ∈ m := by
  classical
  have aux (g : G) : ∃ a : A, a - 1 ∈ m ∧ (g ∉ stab G m → g • a ∈ m) := by
    by_cases e : g ∈ stab G m
    · exact ⟨1, by simp, fun hn => (hn e).elim⟩
    let J := m.comap (MulSemiringAction.toRingEquiv G A g)
    have hj : J.IsMaximal := Ideal.comap_isMaximal_of_equiv _
    have hn : ¬ J ≤ m := fun le => e (fun a => by
      change a ∈ m ↔ a ∈ J
      rw [hj.eq_of_le hm.ne_top le])
    obtain ⟨x, hx, nx⟩ := Set.not_subset.mp hn
    obtain ⟨y, i, hi, he⟩ := hm.exists_inv nx
    refine ⟨y*x, ?_, fun _ => J.mul_mem_left y hx⟩
    rw [show y*x - 1 = -i by linear_combination he]
    exact m.neg_mem hi
  choose a ha hb using aux
  refine ⟨∏ g, a g, Ideal.Quotient.eq.mp ?_, fun g hg => ?_⟩
  · rw [map_prod, map_one]
    exact Finset.prod_eq_one fun i _ => by simpa using Ideal.Quotient.eq.mpr (ha i)
  · apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change Ideal.Quotient.mk m ((MulSemiringAction.toRingHom G A g) (∏ i, a i)) = 0
    rw [map_prod, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ g) (Ideal.Quotient.eq_zero_iff_mem.mpr (hb g hg))

lemma local_gen (hu : IsUnit (Fintype.card G : A)) (m : Ideal A) (hm : m.IsMaximal)
    (hf : ∀ g : G, (∀ a : A, a ∈ m ↔ g • a ∈ m) → ∀ x : M, g • x - x ∈ idealSmul m) :
    (⊤ : Submodule A M) ≤ LinearMap.range (d h) ⊔ m • (⊤ : Submodule A M) := by
  classical
  let P := LinearMap.range (d h) ⊔ m • (⊤ : Submodule A M)
  have mem (a : A) (ha : a ∈ m) (x : M) : a • x ∈ P :=
    le_sup_right (b := m • (⊤ : Submodule A M)) (Submodule.smul_mem_smul ha Submodule.mem_top)
  have le : idealSmul m ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, x, rfl⟩
    exact mem a ha x
  obtain ⟨b, hb, hg⟩ := cutoff (G := G) m hm
  let H := stab G m
  have unit : IsUnit (Fintype.card H : A) := by
    apply isUnit_of_dvd_unit _ hu
    exact Nat.cast_dvd_cast (show Fintype.card H ∣ Fintype.card G by
      simpa only [Nat.card_eq_fintype_card] using H.card_subgroup_dvd_card)
  intro x _
  change x ∈ P
  rw [← Submodule.Quotient.mk_eq_zero]
  apply unit.smul_left_cancel.mp
  rw [smul_zero]
  have eq (g : G) : P.mkQ (g • (b • x)) = if g ∈ H then P.mkQ x else 0 := by
    rw [h]
    split
    next e =>
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply (Submodule.Quotient.mk_eq_zero P).mpr
      have eb : g • b - 1 ∈ m := by
        simpa only [smul_sub, smul_one] using ((show ∀ a : A, a ∈ m ↔ g • a ∈ m from e) _).mp hb
      have hh := P.add_mem (mem _ eb (g • x)) (le (hf g e x))
      rwa [sub_smul, one_smul, sub_add_sub_cancel] at hh
    next e => exact (Submodule.Quotient.mk_eq_zero P).mpr (mem _ (hg g e) _)
  have ht : (tr h (b • x) : M) ∈ P := by
    apply le_sup_left (a := LinearMap.range (d h))
    exact ⟨(1 : A) ⊗ₜ[R G A] tr h (b • x), one_smul A _⟩
  have he : P.mkQ (∑ g : G, g • (b • x)) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr ht
  rw [map_sum] at he
  simp_rw [eq] at he
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun g => g ∈ H) (by simp)] at he
  rw [Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_const, Finset.card_univ] at he
  exact he

lemma project (hu : IsUnit (Fintype.card G : A))
    (fg : (⊤ : Submodule A M).FG) [Module.Projective A M]
    (hf : ∀ m : Ideal A, m.IsMaximal → ∀ g : G, (∀ a : A, a ∈ m ↔ g • a ∈ m) →
      ∀ x : M, g • x - x ∈ idealSmul m) : Function.Bijective (d h) := by
  let P := LinearMap.range (d h)
  have sur : Function.Surjective (d h) := by
    rw [← LinearMap.range_eq_top]
    by_contra hn
    have ne : P.colon ⊤ ≠ ⊤ := by
      intro e
      apply hn
      apply top_unique
      intro x hx
      have hh : (1 : A) ∈ P.colon ⊤ := e.symm ▸ Submodule.mem_top
      change x ∈ P
      simpa using Submodule.mem_colon.mp hh x hx
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ ne
    obtain ⟨r, hr, hl⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg
      le_rfl (local_gen h hu m hm (hf m hm))
    have hr' : r ∈ m := le (Submodule.mem_colon.mpr fun x hx =>
      hl ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, hx, rfl⟩))
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr (by simpa using m.sub_mem hr' hr))
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (d h) LinearMap.id sur
  exact split_bij h hu s fun x => DFunLike.congr_fun hs x

open Polynomial
abbrev B := Multiplicative (Fin 2)
def σ : B := Multiplicative.ofAdd 1

lemma pair (g i : B) (hg : g ≠ 1) (hi : i ≠ 1) : g*i = 1 := by
  revert g i
  decide

variable {k : Type} [Field k]

noncomputable abbrev act (k : Type) [Field k] : MulSemiringAction B k[X] where
  smul g p := if g = 1 then p else p.comp (-X)
  one_smul := by simp [HSMul.hSMul, SMul.smul]
  mul_smul g i p := by
    dsimp only [HSMul.hSMul, SMul.smul]
    by_cases hg : g = 1
    · simp [hg]
    by_cases hi : i = 1
    · simp [hi]
    simp [pair g i hg hi, hg, hi, comp_assoc]
  smul_zero g := by simp [HSMul.hSMul, SMul.smul]
  smul_one g := by simp [HSMul.hSMul, SMul.smul]
  smul_add g a b := by dsimp only [HSMul.hSMul, SMul.smul]; split <;> simp [add_comp]
  smul_mul g a b := by dsimp only [HSMul.hSMul, SMul.smul]; split <;> simp [mul_comp]

scoped instance : MulSemiringAction B k[X] := act k

lemma act_eq (g : B) (p : k[X]) :
    g • p = if g = 1 then p else p.comp (-X) := rfl

lemma at_zero (g : B) (p : k[X]) : eval 0 (g • p) = eval 0 p := by
  rw [act_eq]
  split <;> simp [eval_comp]

lemma memX (p : k[X]) : p ∈ Ideal.span ({X} : Set k[X]) ↔ eval 0 p = 0 := by
  rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]

abbrev L (k : Type) [Field k] := ULift.{0} k[X]

noncomputable abbrev signAct (k : Type) [Field k] : DistribMulAction B (L k) where
  smul g p := if g = 1 then p else ULift.up (-(p.down.comp (-X)))
  one_smul := by simp [HSMul.hSMul, SMul.smul]
  mul_smul g i p := by
    dsimp only [HSMul.hSMul, SMul.smul]
    by_cases hg : g = 1
    · simp [hg]
    by_cases hi : i = 1
    · simp [hi]
    simp [pair g i hg hi, hg, hi, comp_assoc]
  smul_zero g := by
    apply ULift.ext
    simp [HSMul.hSMul, SMul.smul]
    split <;> rfl
  smul_add g a b := by
    dsimp only [HSMul.hSMul, SMul.smul]
    split
    · simp_all
    · apply ULift.ext
      simp_all [add_comp, add_comm]

scoped instance (priority := high) : DistribMulAction B (L k) := signAct k
scoped instance (priority := high) : SMul B (L k) := (signAct k).toSMul

lemma signEq : IsEquivariant B k[X] (L k) := by
  intro g a p
  by_cases e : g = 1
  · subst g; rfl
  have hs (q : L k) : g • q = ULift.up (-(q.down.comp (-X))) := by
    change (if g = 1 then q else ULift.up (-(q.down.comp (-X)))) = _
    rw [if_neg e]
  rw [hs, hs, act_eq, if_neg e]
  apply ULift.ext
  change -((a * p.down).comp (-X)) = a.comp (-X) * -(p.down.comp (-X))
  rw [mul_comp, mul_neg]

lemma bad (hk : (2 : k) ≠ 0) :
    σ • (ULift.up (1 : k[X]) : L k) - ULift.up (1 : k[X]) ∉
      idealSmul (Ideal.span ({X} : Set k[X])) := by
  let P : Submodule k[X] (L k) :=
    { carrier := {p | eval 0 p.down = 0}
      zero_mem' := by change eval 0 (0 : k[X]) = 0; simp
      add_mem' := fun {x y} hx hy => by
        change eval 0 (x.down + y.down) = 0
        rw [eval_add, show eval 0 x.down = 0 from hx, show eval 0 y.down = 0 from hy, add_zero]
      smul_mem' := fun a x hx => by
        change eval 0 (a * x.down) = 0
        rw [eval_mul, show eval 0 x.down = 0 from hx, mul_zero] }
  have le : idealSmul (Ideal.span ({X} : Set k[X])) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, x, rfl⟩
    change eval 0 (a * x.down) = 0
    rw [eval_mul, (memX a).mp ha, zero_mul]
  intro hx
  have he := le hx
  change eval 0 (-((1 : k[X]).comp (-X)) - 1) = 0 at he
  simp only [one_comp, eval_sub, eval_neg, eval_one] at he
  apply hk
  linear_combination -he

scoped instance (priority := high) sky : Module k[X] k := Module.compHom k (evalRingHom (0 : k))
scoped instance (priority := high) trivialAct : DistribMulAction B k where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

scoped instance (priority := high) : Module (R B k[X]) k[X] := Algebra.toModule
scoped instance (priority := high) : SMul (R B k[X]) k[X] := (Algebra.toModule (R := R B k[X]) (A := k[X])).toSMul
scoped instance (priority := high) : SMul B k := (trivialAct (k := k)).toSMul
scoped instance (priority := high) : SMul k[X] k := (sky (k := k)).toSMul
lemma skyEq : IsEquivariant B k[X] k := by
  intro g a x
  have hs (p : k[X]) (y : k) : p • y = eval 0 p * y := rfl
  have ht (y : k) : g • y = y := rfl
  rw [ht, ht, hs, hs]
  rw [at_zero]

lemma skyBad (hk : (2 : k) ≠ 0) : ¬ Descends B k[X] k := by
  intro hd
  let h := skyEq (k := k)
  obtain ⟨s, hs⟩ := section_of_desc h hd
  have vanish (r : R B k[X]) : eval 0 (derivative (r : k[X])) = 0 := by
    have e := r.2 σ
    rw [act_eq, if_neg (show σ ≠ 1 by decide)] at e
    have e' := congrArg (fun p : k[X] => eval 0 (derivative p)) e
    simp [derivative_comp, eval_comp] at e'
    apply (mul_eq_zero.mp (show (2 : k) * eval 0 (derivative (r : k[X])) = 0 by
      linear_combination -e')).resolve_left hk
  let f : k[X] →ₗ[R B k[X]] k :=
    { toFun := fun p => eval 0 (derivative p)
      map_add' := fun p q => by simp
      map_smul' := fun r p => by
        change eval 0 (derivative ((r : k[X]) * p)) =
          eval 0 (r : k[X]) * eval 0 (derivative p)
        rw [derivative_mul, eval_add, eval_mul, eval_mul, vanish, zero_mul, zero_add] }
  let F : k[X] ⊗[R B k[X]] V h →ₗ[R B k[X]] k :=
    TensorProduct.lift
      { toFun := fun p =>
          { toFun := fun v => f p * (v : k)
            map_add' := fun x y => mul_add _ _ _
            map_smul' := fun r v => by
              change f p * (eval 0 (r : k[X]) * (v : k)) = eval 0 (r : k[X]) * (f p * (v : k))
              exact mul_left_comm _ _ _ }
        map_add' := fun p q => by
          ext v
          change f (p+q) * (v : k) = f p * (v : k) + f q * (v : k)
          rw [map_add, add_mul]
        map_smul' := fun r p => by
          ext v
          change f (r • p) * (v : k) = eval 0 (r : k[X]) * (f p * (v : k))
          rw [map_smul]
          exact mul_assoc _ _ _ }
  have key (t : k[X] ⊗[R B k[X]] V h) : F ((X : k[X]) • t) = d h t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add]
    | tmul p v =>
      change eval 0 (derivative (X * p)) * (v : k) = eval 0 p * (v : k)
      simp [derivative_mul]
  have z : (X : k[X]) • (1 : k) = 0 := by
    change eval 0 (X : k[X]) * 1 = 0
    simp
  have he := key (s 1)
  rw [← map_smul, z, map_zero, map_zero, hs] at he
  exact zero_ne_one he

end
end D
open D Polynomial

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_247154.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G A M _ _ _ _ _ _ _ h hu
    refine ⟨fun hd => ?_, desc h⟩
    obtain ⟨s, hs⟩ := section_of_desc h hd
    exact split_bij h hu s hs
  · intro G A M _ _ _ _ _ _ _ h free
    have hb := free_bij h free
    exact ⟨hb, desc h hb⟩
  · intro G A M _ _ _ _ _ _ _ h hu fg proj
    refine ⟨inertia, fun hf => ?_, fun hi => ⟨?_, ?_⟩⟩
    · have hb := project h hu fg hf
      exact ⟨hb, desc h hb⟩
    · intro hd m hm g hg
      exact inertia hd m g (hi m hm g hg)
    · exact fun hf => desc h (project h hu fg hf)
  · intro k _ hk
    refine ⟨B, inferInstance, inferInstance, act k, by decide, ?_, ?_, ?_, ?_⟩
    · intro g c
      rw [act_eq]
      split <;> simp
    · intro g hg
      rw [act_eq, if_neg hg, X_comp]
    · refine ⟨L k, inferInstance, inferInstance, signAct k, signEq, ?_, inferInstance, ?_, ?_⟩
      · exact Module.Finite.fg_top
      · intro hd
        apply bad hk
        apply inertia hd
        intro a
        rw [memX, eval_sub, at_zero, sub_self]
      · refine ⟨σ, ULift.up 1, ?_, bad hk⟩
        intro a
        rw [memX, memX, at_zero]
    · refine ⟨k, inferInstance, sky, trivialAct, skyEq, ?_, ?_, skyBad hk⟩
      · refine ⟨{1}, top_unique ?_⟩
        intro x _
        have he : (C x : k[X]) • (1 : k) = x := by
          change eval 0 (C x) * 1 = x
          simp
        rw [← he]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · intro m hm g hg x
        have he : g • x = x := rfl
        rw [he, sub_self]
        exact Submodule.zero_mem _
