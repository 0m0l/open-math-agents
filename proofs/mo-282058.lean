/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @dzako (upstream commit 83eb967f83f96cbfd3bf5af9772f3f026db2b5e3).
Proof from @bufoproover (PR #195952, commit 6c16acebeb9a62d8b94169a709e0e9276dd9f0ac).
Source: https://github.com/bufoproover/open-math-agents/blob/6c16acebeb9a62d8b94169a709e0e9276dd9f0ac/proofs/mo-282058.lean
Changes: added source attribution, normalized line endings, and updated a deprecated lemma name.
-/

import OMAStatements.S_mo_282058

open Set Filter Function Topology OMA.S_mo_282058

namespace OMA.Mo282058

abbrev A := ℕ →₀ ZMod 2
abbrev G := Multiplicative A
abbrev Key := Fin 3 × Bool

def height (a : A) : ℕ := a.support.sup id

theorem height_le (a : A) (n : ℕ) : height a ≤ n ↔ ∀ k, n < k → a k = 0 := by
  constructor
  · intro h k hk
    by_contra h0
    have h' : k ≤ height a := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h0)
    omega
  · intro h
    apply Finset.sup_le
    intro k hk
    exact le_of_not_gt (fun hlt => (Finsupp.mem_support_iff.mp hk) (h k hlt))

theorem finite_height (n : ℕ) : Set.Finite {a : A | height a ≤ n} := by
  change Finite {a : A // height a ≤ n}
  apply Finite.of_injective (fun a : {a : A // height a ≤ n} => fun k : Fin (n+1) => a.val k)
  intro a b h
  apply Subtype.ext
  ext k
  by_cases hk : k < n+1
  · exact congrFun h ⟨k, hk⟩
  · rw [(height_le _ _).mp a.property k (by omega), (height_le _ _).mp b.property k (by omega)]

theorem height_add (a b : A) (h : height b < height a) : height (a+b) = height a := by
  have hu : height (a+b) ≤ height a := by
    apply (height_le _ _).mpr
    intro k hk
    rw [Finsupp.add_apply, (height_le _ _).mp le_rfl k hk,
      (height_le _ _).mp le_rfl k (lt_trans h hk), add_zero]
  refine le_antisymm hu (le_of_not_gt ?_)
  intro hlt
  have hv : height a ≤ max (height (a+b)) (height b) := by
    apply (height_le _ _).mpr
    intro k hk
    have hs := (height_le (a+b) _).mp le_rfl k (lt_of_le_of_lt (le_max_left _ _) hk)
    have hb := (height_le b _).mp le_rfl k (lt_of_le_of_lt (le_max_right _ _) hk)
    simpa [Finsupp.add_apply, hb] using hs
  omega

def color (a : A) : Fin 3 := ⟨height a % 3, Nat.mod_lt _ (by decide)⟩

theorem height_single (n : ℕ) : height (Finsupp.single n (1 : ZMod 2)) = n := by
  rw [height, Finsupp.support_single n (one_ne_zero : (1 : ZMod 2) ≠ 0)]
  simp

abbrev Hue (i : Fin 3) := {a : A // color a = i}

instance (i : Fin 3) : Infinite (Hue i) := by
  have hc (n : ℕ) : color (Finsupp.single (3*n+i.val) (1 : ZMod 2)) = i := by
    apply Fin.ext
    change height (Finsupp.single (3*n+i.val) (1 : ZMod 2)) % 3 = i.val
    rw [height_single]
    omega
  apply Infinite.of_injective (fun n => (⟨Finsupp.single (3*n+i.val) 1, hc n⟩ : Hue i))
  intro n m h
  have h' := congrArg (fun x : Hue i => height x.val) h
  change height (Finsupp.single (3*n+i.val) (1 : ZMod 2)) = height (Finsupp.single (3*m+i.val) (1 : ZMod 2)) at h'
  rw [height_single, height_single] at h'
  omega

instance : Infinite G := Infinite.of_injective
  (fun a : Hue 0 => (Multiplicative.ofAdd a.val : G)) Subtype.val_injective

theorem eventually_add {D : Type} (f : D → A) (hf : Injective f) (a : A) :
    ∀ᶠ d in cofinite, color (f d + a) = color (f d) := by
  have hb : ∀ᶠ d in cofinite, f d ∈ {x : A | height x ≤ height a}ᶜ :=
    hf.tendsto_cofinite (Filter.mem_cofinite.mpr (by simpa using finite_height (height a)))
  filter_upwards [hb] with d hd
  have hlt : height a < height (f d) := lt_of_not_ge hd
  simp only [color, height_add _ _ hlt]

def cut (j : Fin 3) (a : A) : Bool := decide (color a = j)

abbrev Bits (k : Key) := {a : A // cut k.1 a = k.2}

instance : TopologicalSpace A := ⊥
instance : DiscreteTopology A := ⟨rfl⟩

abbrev X := Σ k : Key, OnePoint (Bits k)
abbrev P := Σ i : Fin 3, OnePoint (Hue i)

def pt (j : Fin 3) (a : A) : X := ⟨(j, cut j a), OnePoint.some ⟨a, rfl⟩⟩
def bd (k : Key) : X := ⟨k, OnePoint.infty⟩

theorem pt_eq (k : Key) (a : Bits k) : pt k.1 a.val = ⟨k, OnePoint.some a⟩ := by
  rcases k with ⟨j, b⟩
  rcases a with ⟨a, ha⟩
  dsimp at ha
  subst b
  rfl

theorem tendsto_pt {D : Type} (f : D → A) (hf : Injective f) (k : Key)
    (hk : ∀ᶠ d in cofinite, cut k.1 (f d) = k.2) :
    Tendsto (fun d => pt k.1 (f d)) cofinite (𝓝 (bd k)) := by
  have hcont := continuous_sigmaMk (σ := fun k : Key => OnePoint (Bits k)) (i := k)
  intro U hU
  have hu : Sigma.mk k ⁻¹' U ∈ 𝓝 (OnePoint.infty : OnePoint (Bits k)) :=
    hcont.continuousAt hU
  have ht := OnePoint.tendsto_coe_infty (X := Bits k)
  have hco : Tendsto (OnePoint.some : Bits k → OnePoint (Bits k)) cofinite (𝓝 OnePoint.infty) := by
    simpa [cocompact_eq_cofinite] using ht
  have hgood := hco hu
  change {a : Bits k | Sigma.mk k (OnePoint.some a) ∉ U}.Finite at hgood
  simp_rw [← pt_eq] at hgood
  have hh : (Subtype.val '' {a : Bits k | pt k.1 a.val ∉ U})ᶜ ∈ cofinite :=
    Filter.mem_cofinite.mpr (by simpa using hgood.image Subtype.val)
  have hbad : ∀ᶠ d in cofinite, f d ∉ Subtype.val '' {a : Bits k | pt k.1 a.val ∉ U} :=
    hf.tendsto_cofinite hh
  change ∀ᶠ d in cofinite, pt k.1 (f d) ∈ U
  filter_upwards [hk, hbad] with d hd hdb
  by_contra hn
  exact hdb ⟨⟨f d, hd⟩, hn, rfl⟩

theorem cases_X {Q : X → Prop} (hb : ∀ k, Q (bd k)) (hp : ∀ j a, Q (pt j a))
    (x : X) : Q x := by
  rcases x with ⟨k, x⟩
  induction x using OnePoint.rec with
  | infty => exact hb k
  | coe a => rw [← pt_eq]; exact hp _ _

noncomputable def tr (a : A) : X → X :=
  fun ⟨k, x⟩ => x.elim (bd k) (fun g => pt k.1 (a + g.val))

def p (i : Fin 3) : X → X :=
  fun ⟨k, x⟩ => x.elim (bd k) (fun _ => bd (k.1, decide (i = k.1)))

@[simp] theorem tr_pt (a : A) (j : Fin 3) (b : A) : tr a (pt j b) = pt j (a+b) := rfl
@[simp] theorem tr_bd (a : A) (k : Key) : tr a (bd k) = bd k := rfl
@[simp] theorem p_pt (i j : Fin 3) (a : A) : p i (pt j a) = bd (j, decide (i = j)) := rfl
@[simp] theorem p_bd (i : Fin 3) (k : Key) : p i (bd k) = bd k := rfl

noncomputable instance : MulAction G X where
  smul g x := tr g.toAdd x
  one_smul x := by
    change tr 0 x = x
    induction x using cases_X <;> simp
  mul_smul g h x := by
    change tr (g.toAdd + h.toAdd) x = tr g.toAdd (tr h.toAdd x)
    induction x using cases_X <;> simp [add_assoc]

instance : ContinuousConstSMul G X where
  continuous_const_smul g := by
    change Continuous (tr g.toAdd : X → X)
    refine continuous_sigma fun k => (OnePoint.continuous_iff_from_discrete _).mpr ?_
    change Tendsto (fun a : Bits k => tr g.toAdd (Sigma.mk k (OnePoint.some a))) cofinite
      (𝓝 (tr g.toAdd (bd k)))
    simp only [← pt_eq, tr_pt, tr_bd]
    apply tendsto_pt (fun a : Bits k => g.toAdd + a.val) (fun a b h => Subtype.ext (add_left_cancel h))
    filter_upwards [eventually_add (fun a : Bits k => a.val) Subtype.val_injective g.toAdd] with a ha
    simp only [cut, add_comm g.toAdd a.val, ha]
    exact a.property

def readPt (x : X) : A := x.2.elim 0 Subtype.val

instance : FaithfulSMul G X where
  eq_of_smul_eq_smul := by
    intro g h hh
    have he := hh (pt 0 0)
    change tr g.toAdd (pt 0 0) = tr h.toAdd (pt 0 0) at he
    simp only [tr_pt, add_zero] at he
    exact congrArg readPt he

theorem tendsto_tr (i : Fin 3) :
    Tendsto (fun a : Hue i => tr a.val) cofinite (𝓝 (p i)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  induction x using cases_X with
  | hb k => simpa only [tr_bd, p_bd] using (tendsto_const_nhds (x := bd k) (f := (cofinite : Filter (Hue i))))
  | hp j b =>
    simp only [tr_pt, p_pt]
    apply tendsto_pt (fun a : Hue i => a.val + b) (fun a c h => Subtype.ext (add_right_cancel h))
    filter_upwards [eventually_add (fun a : Hue i => a.val) Subtype.val_injective b] with a ha
    simp [cut, ha, a.property]

noncomputable def rho (z : P) : X → X :=
  z.2.elim (p z.1) (fun a => tr a.val)

theorem continuous_rho : Continuous rho := by
  refine continuous_sigma (f := rho) fun i => (OnePoint.continuous_iff_from_discrete _).mpr ?_
  exact tendsto_tr i

theorem ellis_eq : EllisSemigroup X G = closure (Set.range tr) := by
  unfold EllisSemigroup
  congr 1
  ext f
  exact ⟨fun ⟨g, hg⟩ => ⟨g.toAdd, hg.symm⟩,
    fun ⟨a, ha⟩ => ⟨Multiplicative.ofAdd a, ha.symm⟩⟩

theorem p_mem (i : Fin 3) : p i ∈ EllisSemigroup X G := by
  rw [ellis_eq]
  apply mem_closure_of_tendsto (tendsto_tr i)
  exact Eventually.of_forall fun a => ⟨a.val, rfl⟩

theorem ellis_cases (s : X → X) (hs : s ∈ EllisSemigroup X G) :
    (∃ a, s = tr a) ∨ (∃ i, s = p i) := by
  rw [ellis_eq] at hs
  have hc : IsClosed (Set.range rho) := (isCompact_range continuous_rho).isClosed
  have hs' : s ∈ Set.range rho := by
    apply closure_minimal _ hc hs
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨color a, OnePoint.some ⟨a, rfl⟩⟩, rfl⟩
  rcases hs' with ⟨⟨i, z⟩, rfl⟩
  induction z using OnePoint.rec with
  | infty => exact Or.inr ⟨i, rfl⟩
  | coe a => exact Or.inl ⟨a.val, rfl⟩

theorem pp (i j : Fin 3) : p i ∘ p j = p j := by
  funext x
  change p i (p j x) = p j x
  induction x using cases_X <;> simp

theorem tr_p (a : A) (i : Fin 3) : tr a ∘ p i = p i := by
  funext x
  change tr a (p i x) = p i x
  induction x using cases_X <;> simp

theorem p_tr (a : A) (i : Fin 3) : p i ∘ tr a = p i := by
  funext x
  change p i (tr a x) = p i x
  induction x using cases_X <;> simp

theorem p_inj : Injective p := by
  intro i j h
  have h' := congrArg (fun f : X → X => (f (pt i 0)).1.2) h
  have hh : j = i := by simpa [bd] using h'.symm
  exact hh.symm

def I (i : Fin 3) : Set (X → X) := {p i}

theorem I_inj : Injective I := by
  intro i j h
  have h' : p i ∈ I j := h ▸ Set.mem_singleton _
  exact p_inj (Set.mem_singleton_iff.mp h')

theorem minimal (i : Fin 3) : IsMinimalLeftIdeal (EllisSemigroup X G) (I i) := by
  refine ⟨⟨⟨p i, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro f hf
    have h : f = p i := hf
    exact h ▸ p_mem i
  · intro s hs f hf
    have h : f = p i := hf
    subst f
    rcases ellis_cases s hs with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · exact tr_p a i
    · exact pp j i
  · intro J hJ hj
    obtain ⟨f, hf⟩ := hJ.1
    have h : f = p i := hj hf
    subst f
    exact Subset.antisymm hj (by intro g hg; have h : g = p i := hg; exact h ▸ hf)

theorem all_minimal (J : Set (X → X))
    (hJ : IsMinimalLeftIdeal (EllisSemigroup X G) J) : ∃ i, J = I i := by
  have aux (i : Fin 3) (hi : p i ∈ J) : J = I i := by
    apply Eq.symm
    apply hJ.2 _ (minimal i).1
    intro f hf
    have h : f = p i := hf
    exact h ▸ hi
  obtain ⟨s, hs⟩ := hJ.1.1
  rcases ellis_cases s (hJ.1.2.1 hs) with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨0, aux 0 ?_⟩
    have hh := hJ.1.2.2 _ (p_mem 0) _ hs
    rwa [p_tr] at hh
  · exact ⟨i, aux i hs⟩

theorem not_inj_eval (x : X) : ¬ Injective (fun i => p i x) := by
  induction x using cases_X with
  | hb k =>
    intro h
    have hh : (0 : Fin 3) = 1 := h (by simp)
    exact (by decide : (0 : Fin 3) ≠ 1) hh
  | hp j a =>
    intro h
    have hi : Injective (fun i : Fin 3 => decide (i = j)) := by
      intro b c hh
      apply h
      simp only [p_pt, hh]
    have hc := Fintype.card_le_of_injective _ hi
    simp at hc

theorem all_three (J : Set (X → X)) (hJ : IsMinimalLeftIdeal (EllisSemigroup X G) J) :
    J = I 0 ∨ J = I 1 ∨ J = I 2 := by
  obtain ⟨i, rfl⟩ := all_minimal J hJ
  fin_cases i <;> simp

theorem equiv_p (i j : Fin 3) : EquivIdempotents (p i) (p j) :=
  ⟨pp i i, pp j j, pp i j, pp j i⟩

end OMA.Mo282058

open OMA.Mo282058

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282058.main) := by
  intro h
  obtain ⟨x, h01, h12, h02⟩ := @h X G inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (I 0) (I 1) (I 2) (p 0) (p 1) (p 2)
    (minimal 0) (minimal 1) (minimal 2)
    (I_inj.ne (by decide)) (I_inj.ne (by decide)) (I_inj.ne (by decide)) all_three
    rfl rfl rfl (p_inj.ne (by decide)) (p_inj.ne (by decide)) (p_inj.ne (by decide))
    (equiv_p 0 1) (equiv_p 1 2) (equiv_p 0 2)
  apply not_inj_eval x
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction | exact False.elim (h01 hij.symm) | exact False.elim (h12 hij.symm) | exact False.elim (h02 hij.symm)
