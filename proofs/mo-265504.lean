import OMAStatements.S_mo_265504

-- Credit: @Cameron-Lyons (agent: Codex, model: gpt-6.3-astra)

open OMA.S_mo_265504

/-!
# Generic restriction to fibers

Jason Starr's comments at https://mathoverflow.net/questions/265504
explain the first assertion via generic flatness and an openness theorem
in EGA. Here we give a direct proof of both assertions over integral
schemes using ordered generators, Dickson's lemma and scalar extension.

On a chart with rings A → B, embed the module in B^r so that its image
contains b B^r for a nonzero b. We prove that two injections survive
arbitrary base change away from a single nonzero element of A. These are
the embedding and multiplication by b on B. This yields torsion-freeness
and an isomorphism of rank r over the total quotient ring, even if the
fiber is reducible or nonreduced. A finite cover gives one open for both.
-/

open Function Set
open scoped TensorProduct

namespace FiberRestriction
noncomputable section

section Extension

variable {A P V : Type} [CommRing A] [AddCommGroup P] [Module A P]
  [AddCommGroup V] [Module A V]

/-- Extend across one generator. Either its class is independent, or a
fixed scalar, invertible on the target, brings it into the old domain. -/
lemma extendOne (f : P →ₗ.[A] V) (x : P) {d : A}
    (c : V →ₗ[A] V) (hc : ∀ v, c (d • v) = v)
    (step : (∃ a : A, a ≠ 0 ∧ a • x ∈ f.domain) → d • x ∈ f.domain) :
    ∃ g : P →ₗ.[A] V, f ≤ g ∧ g.domain = f.domain ⊔ Submodule.span A {x} := by
  by_cases h : ∃ a : A, a ≠ 0 ∧ a • x ∈ f.domain
  · let U := f.domain ⊔ Submodule.span A {x}
    have hd (z : U) : d • (z : P) ∈ f.domain := by
      obtain ⟨b, hb, w, hw, he⟩ := Submodule.mem_sup.mp z.property
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [← he, smul_add, smul_comm d a]
      exact f.domain.add_mem (f.domain.smul_mem d hb) (f.domain.smul_mem a (step h))
    let D : U →ₗ[A] f.domain := (d • U.subtype).codRestrict f.domain hd
    refine ⟨⟨U, c.comp (f.toFun.comp D)⟩, ⟨le_sup_left, ?_⟩, rfl⟩
    intro z w hzw
    change f z = c (f (D w))
    have he : D w = d • z := Subtype.ext (congrArg (d • ·) hzw.symm)
    rw [he, f.map_smul, hc]
  · let g : P →ₗ.[A] V := ⟨Submodule.span A {x}, 0⟩
    have dis : Disjoint f.domain g.domain := by
      apply Submodule.disjoint_def.mpr
      intro z hz hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have ha : a = 0 := by_contra fun ha => h ⟨a, ha, hz⟩
      rw [ha, zero_smul]
    have ok := LinearPMap.sup_h_of_disjoint f g dis
    exact ⟨f.sup g ok, f.left_le_sup g ok, rfl⟩

variable {ι : Type} [LinearOrder ι]

/-- The old submodule together with the terms strictly preceding i. -/
def before (N : Submodule A P) (v : ι → P) (i : ι) :=
  N ⊔ Submodule.span A (v '' Iio i)

lemma extendOrdered [WellFoundedLT ι] (N : Submodule A P) (v : ι → P)
    (hv : Submodule.span A (range v) = ⊤) {d : A}
    (step : ∀ i, (∃ a : A, a ≠ 0 ∧ a • v i ∈ before N v i) → d • v i ∈ before N v i)
    (c : V →ₗ[A] V) (hc : ∀ y, c (d • y) = y) (f : N →ₗ[A] V) :
    ∃ g : P →ₗ[A] V, ∀ z : N, g z = f z := by
  classical
  let T : Set (P →ₗ.[A] V) :=
    {q | ∀ i, v i ∉ q.domain → q.domain ≤ before N v i}
  have ch : ∀ C ⊆ T, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ u ∈ T, ∀ z ∈ C, z ≤ u := by
    intro C hC hchain y hy
    have hdir := hchain.directedOn
    refine ⟨LinearPMap.sSup C hdir, ?_, fun _ hz => LinearPMap.le_sSup hdir hz⟩
    intro i hi
    rw [LinearPMap.domain_sSup]
    apply sSup_le
    rintro _ ⟨q, hq, rfl⟩
    exact hC hq i (fun h => hi ((LinearPMap.le_sSup hdir hq).1 h))
  let p : P →ₗ.[A] V := ⟨N, f⟩
  obtain ⟨q, hpq, hq, hmax⟩ := zorn_le_nonempty₀ T ch p (fun _ _ => le_sup_left)
  have allmem : ∀ j, v j ∈ q.domain := by
    by_contra! h
    let s := {j | v j ∉ q.domain}
    have hs : s.Nonempty := h
    let i := wellFounded_lt.min s hs
    have hi : v i ∉ q.domain := wellFounded_lt.min_mem s hs
    have prev : ∀ j < i, v j ∈ q.domain := by
      intro j hj
      by_contra hu
      exact wellFounded_lt.not_lt_min s (x := j) hu hj
    have he : q.domain = before N v i := by
      refine le_antisymm (hq i hi) (sup_le hpq.1 (Submodule.span_le.mpr ?_))
      rintro _ ⟨j, hj, rfl⟩
      exact prev j hj
    have can : (∃ a : A, a ≠ 0 ∧ a • v i ∈ q.domain) → d • v i ∈ q.domain := by
      rw [he]
      exact step i
    obtain ⟨q', hle, hdom⟩ := extendOne q (v i) c hc can
    have hin : v i ∈ q'.domain := by
      rw [hdom]
      exact Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))
    have hq' : q' ∈ T := by
      intro j hj
      have hij : i < j := lt_of_not_ge fun hji => by
        rcases hji.eq_or_lt with h | h
        · exact hj (h.symm ▸ hin)
        · exact hj (hle.1 (prev _ h))
      rw [hdom]
      apply sup_le (hq j fun h => hj (hle.1 h))
      exact Submodule.span_le.mpr (singleton_subset_iff.mpr
        (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hij, rfl⟩)))
    exact hi ((hmax hq' hle).1 hin)
  have top : (⊤ : Submodule A P) ≤ q.domain := by
    rw [← hv]
    exact Submodule.span_le.mpr (range_subset_iff.mpr allmem)
  let incl := (LinearMap.id : P →ₗ[A] P).codRestrict q.domain
    (fun z => top (Submodule.mem_top))
  refine ⟨q.toFun.comp incl, fun z => ?_⟩
  exact (hpq.2 (x := z) (y := incl z) rfl).symm

end Extension

section Denominators

variable {A : Type} [CommRing A] [IsDomain A]

lemma common {ι : Type} [Finite ι] (R : ι → A → Prop)
    (h : ∀ i, ∃ a, a ≠ 0 ∧ R i a)
    (hm : ∀ i a b, a ∣ b → R i a → R i b) :
    ∃ d, d ≠ 0 ∧ ∀ i, R i d := by
  classical
  let := Fintype.ofFinite ι
  choose a ha hR using h
  exact ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr fun i _ => ha i,
    fun i => hm i _ _ (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) (hR i)⟩

/-- Dickson's lemma allows the leading coefficients of *all* dependent
monomials to be replaced by a common nonzero scalar. -/
lemma dickson {σ : Type} [PartialOrder σ] [WellQuasiOrderedLE σ] (R : σ → A → Prop)
    (hm : ∀ i j a b, i ≤ j → a ∣ b → R i a → R j b) :
    ∃ d, d ≠ 0 ∧ ∀ j, (∃ a, a ≠ 0 ∧ R j a) → R j d := by
  let s : Set σ := {j | ∃ a, a ≠ 0 ∧ R j a}
  let t : Set σ := {i | Minimal (· ∈ s) i}
  have ht : IsAntichain (· ≤ ·) t :=
    fun _ hi _ hj hne hle => hne (le_antisymm hle (hj.2 hi.1 hle))
  have : Finite t := (WellQuasiOrderedLE.finite_of_isAntichain ht).to_subtype
  obtain ⟨d, hd, hr⟩ := common (fun i : t => R i) (fun i => i.2.1)
    (fun i a b => hm i i a b le_rfl)
  refine ⟨d, hd, fun j hj => ?_⟩
  obtain ⟨i, hij, hi⟩ := (isPWO_of_wellQuasiOrderedLE s).exists_le_minimal hj
  exact hm i j d d hij dvd_rfl (hr ⟨i, hi⟩)

end Denominators

section Monomials

variable {A B P : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
  {m n : ℕ}

def mon (x : Fin n → B) (e : Fin n → ℕ) := ∏ j, x j ^ e j

lemma mon_add (x : Fin n → B) (e e' : Fin n → ℕ) :
    mon x (e + e') = mon x e * mon x e' := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma mon_one (x : Fin n → B) (i : Fin n) : mon x (Pi.single i 1) = x i := by
  unfold mon
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

abbrev Index (m n : ℕ) := Fin m ×ₗ Lex (Fin n → ℕ)

def idx (i : Fin m) (e : Fin n → ℕ) : Index m n := toLex (i, toLex e)

def term (x : Fin n → B) (y : Fin m → P) (i : Index m n) : P :=
  mon x (ofLex (ofLex i).2) • y (ofLex i).1

lemma term_add (x : Fin n → B) (y : Fin m → P) (i : Fin m) (e t : Fin n → ℕ) :
    term x y (idx i (t + e)) = mon x t • term x y (idx i e) := by
  change mon x (t + e) • y i = mon x t • mon x e • y i
  rw [mon_add, mul_smul]

lemma idx_add (i j : Fin m) (e e' t : Fin n → ℕ) (h : idx i e < idx j e') :
    idx i (t + e) < idx j (t + e') := by
  change toLex (i, toLex e) < toLex (j, toLex e') at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases h with h | ⟨hi, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hi, add_lt_add_right h (toLex t)⟩

lemma term_span (x : Fin n → B) (y : Fin m → P)
    (hx : Algebra.adjoin A (range x) = ⊤) (hy : Submodule.span B (range y) = ⊤) :
    Submodule.span A (range (term x y)) = ⊤ := by
  let L := Submodule.span A (range (term x y))
  have mul (b : B) (z : P) (hz : z ∈ L) : b • z ∈ L := by
    have hb : b ∈ Algebra.adjoin A (range x) := hx.symm ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction generalizing z with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      induction hz using Submodule.span_induction with
      | mem z h =>
        obtain ⟨j, rfl⟩ := h
        rw [← mon_one x i]
        exact Submodule.subset_span ⟨idx (ofLex j).1 (Pi.single i 1 + ofLex (ofLex j).2),
          term_add x y _ _ _⟩
      | zero => simp
      | add z w _ _ hz hw => rw [smul_add]; exact L.add_mem hz hw
      | smul a z _ h => rw [smul_comm]; exact L.smul_mem a h
    | algebraMap r => rw [IsScalarTower.algebraMap_smul]; exact L.smul_mem _ hz
    | add b c _ _ hb hc => rw [add_smul]; exact L.add_mem (hb z hz) (hc z hz)
    | mul b c _ _ hb hc => rw [mul_smul]; exact hb _ (hc z hz)
  apply top_unique
  intro z htop
  clear htop
  have hz : z ∈ Submodule.span B (range y) := by rw [hy]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨i, rfl⟩ := h
    refine Submodule.subset_span ⟨idx i 0, ?_⟩
    change mon x 0 • y i = y i
    simp [mon]
  | zero => exact L.zero_mem
  | add _ _ _ _ hz hw => exact L.add_mem hz hw
  | smul b z _ hz => exact mul b z hz

/-- Multiplying a relation by a monomial preserves the leading position
and translates its exponent. -/
lemma before_shift (N : Submodule B P) (x : Fin n → B) (y : Fin m → P)
    (i : Fin m) (e t : Fin n → ℕ) {z : P}
    (hz : z ∈ before (N.restrictScalars A) (term x y) (idx i e)) :
    mon x t • z ∈ before (N.restrictScalars A) (term x y) (idx i (t + e)) := by
  obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  rw [smul_add]
  apply Submodule.add_mem
  · exact Submodule.mem_sup_left (N.smul_mem _ hb)
  apply Submodule.mem_sup_right
  clear hz
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨j, hj, rfl⟩ := h
    let u := ofLex (ofLex j).2
    exact Submodule.subset_span ⟨idx (ofLex j).1 (t + u),
      idx_add (ofLex j).1 i u e t hj, term_add x y _ _ _⟩
  | zero => simp
  | add b c _ _ hb hc => rw [smul_add]; exact Submodule.add_mem _ hb hc
  | smul a b _ h => rw [smul_comm]; exact Submodule.smul_mem _ _ h

lemma commonLeading [IsDomain A] (N : Submodule B P) (x : Fin n → B) (y : Fin m → P) :
    ∃ d : A, d ≠ 0 ∧ ∀ i, (∃ a : A, a ≠ 0 ∧ a • term x y i ∈
      before (N.restrictScalars A) (term x y) i) →
      d • term x y i ∈ before (N.restrictScalars A) (term x y) i := by
  let R (i : Fin m) (e : Fin n → ℕ) (a : A) :=
    a • term x y (idx i e) ∈ before (N.restrictScalars A) (term x y) (idx i e)
  have hm (i : Fin m) (e e' : Fin n → ℕ) (a b : A) (he : e ≤ e') (hab : a ∣ b)
      (h : R i e a) : R i e' b := by
    obtain ⟨t, rfl⟩ := exists_add_of_le he
    obtain ⟨c, rfl⟩ := hab
    unfold R
    rw [add_comm e, term_add, mul_comm a, mul_smul, smul_comm a]
    exact Submodule.smul_mem _ _ (before_shift N x y i e t h)
  obtain ⟨d, hd, hr⟩ := common (fun i a => ∀ e, (∃ b, b ≠ 0 ∧ R i e b) → R i e a)
    (fun i => dickson (R i) (hm i))
    (fun i a b hab h e he => hm i e e a b le_rfl hab (h e he))
  exact ⟨d, hd, fun i => hr (ofLex i).1 (ofLex (ofLex i).2)⟩

lemma algebraGenerators (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] : ∃ n : ℕ, ∃ x : Fin n → B, Algebra.adjoin A (range x) = ⊤ := by
  classical
  obtain ⟨s, hs, h⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := A) (A := B))
  let := hs.fintype
  refine ⟨Fintype.card s, fun j => ((Fintype.equivFin s).symm j).1, ?_⟩
  have he : range (fun j => ((Fintype.equivFin s).symm j).1) = s := by
    ext b
    constructor
    · rintro ⟨j, rfl⟩
      exact Subtype.property _
    · intro hb
      exact ⟨Fintype.equivFin s ⟨b, hb⟩, by simp⟩
  rw [he, h]

/-- A uniform extension statement over a finite type algebra. No
Noetherian hypothesis on the base domain is needed. -/
lemma genericExtension (A : Type) [CommRing A] [IsDomain A] [Algebra A B]
    [Algebra.FiniteType A B] [Module A P] [IsScalarTower A B P]
    [Module.Finite B P] (N : Submodule B P) :
    ∃ d : A, d ≠ 0 ∧ ∀ (V : Type) [AddCommGroup V] [Module A V],
      ∀ (c : V →ₗ[A] V), (∀ v, c (d • v) = v) →
      ∀ f : N →ₗ[A] V, ∃ g : P →ₗ[A] V, ∀ z : N, g z = f z := by
  obtain ⟨n, x, hx⟩ := algebraGenerators A B
  obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := B) (M := P)
  obtain ⟨d, hd, hstep⟩ := commonLeading (A := A) N x y
  refine ⟨d, hd, ?_⟩
  intro V _ _ c hc f
  exact extendOrdered (N.restrictScalars A) (term x y) (term_span x y hx hy) hstep c hc f

end Monomials

section Change

variable {A B P M : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
  [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]

/-- The specialization of an injective map stays injective after
inverting one nonzero element of the base. Extend the map that sends
f(m) to 1 ⊗ m, then use the universal property of the tensor product. -/
lemma injectiveOnBase [IsDomain A] [Algebra.FiniteType A B] [Module.Finite B P]
    (f : M →ₗ[B] P) (hf : Injective f) :
    ∃ d : A, d ≠ 0 ∧ ∀ (K : Type) [CommRing K] [Algebra A K],
      IsUnit (algebraMap A K d) → Injective ((f.restrictScalars A).baseChange K) := by
  obtain ⟨d, hd, he⟩ := genericExtension A (LinearMap.range f)
  refine ⟨d, hd, ?_⟩
  intro K _ _ hk
  obtain ⟨u, hu⟩ := hk
  let V := K ⊗[A] M
  let c : V →ₗ[A] V := (↑u⁻¹ : K) • (LinearMap.id : V →ₗ[A] V)
  have hc (v : V) : c (d • v) = v := by
    change (↑u⁻¹ : K) • d • v = v
    rw [← IsScalarTower.algebraMap_smul K d, ← hu, smul_smul, Units.inv_mul, one_smul]
  let e := LinearEquiv.ofInjective f hf
  let t : LinearMap.range f →ₗ[A] V :=
    (TensorProduct.mk A K M 1).comp (e.symm.toLinearMap.restrictScalars A)
  obtain ⟨g, hg⟩ := he V c hc t
  have hgf (m : M) : g (f m) = 1 ⊗ₜ[A] m := by
    change g (e m).val = _
    rw [hg]
    change 1 ⊗ₜ[A] e.symm (e m) = _
    rw [e.symm_apply_apply]
  apply LeftInverse.injective (g := g.liftBaseChange K)
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul k m =>
    rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.restrictScalars_apply, hgf, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Identify fiber tensors in either order, explicitly on pure tensors. -/
def expand (A B M K : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
    [CommRing K] [Algebra A K] :
    (K ⊗[A] M) ≃ₗ[A] ((B ⊗[A] K) ⊗[B] M) :=
  (TensorProduct.comm A K M).trans
    (((TensorProduct.AlgebraTensorModule.cancelBaseChange A B B M K).symm.trans
      (TensorProduct.comm B M (B ⊗[A] K))).restrictScalars A)

lemma expand_tmul (K : Type) [CommRing K] [Algebra A K] (k : K) (m : M) :
    expand A B M K (k ⊗ₜ[A] m) = ((1 : B) ⊗ₜ[A] k) ⊗ₜ[B] m := by
  simp [expand]

lemma injectiveOnFiber (K : Type) [CommRing K] [Algebra A K] (f : M →ₗ[B] P)
    (h : Injective ((f.restrictScalars A).baseChange K)) :
    Injective (f.baseChange (B ⊗[A] K)) := by
  have nat (z : K ⊗[A] M) : f.baseChange (B ⊗[A] K) (expand A B M K z) =
      expand A B P K ((f.restrictScalars A).baseChange K z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul k m => simp [expand_tmul]
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  intro u v huv
  obtain ⟨x, rfl⟩ := (expand A B M K).surjective u
  obtain ⟨y, rfl⟩ := (expand A B M K).surjective v
  rw [nat, nat] at huv
  exact congrArg _ (h ((expand A B P K).injective huv))

end Change

section Embedding

variable {B M : Type} [CommRing B] [IsDomain B] [AddCommGroup M]
  [Module B M] [Module.Finite B M] {r : ℕ}

/-- In a full independent family every vector has a nonzero multiple
in the span. A finite generating family lets us take one multiplier. -/
lemma clearDenominators (v : Fin r → M) (hv : LinearIndependent B v)
    (hr : Module.finrank B M = r) :
    ∃ b : B, b ≠ 0 ∧ ∀ z : M, b • z ∈ Submodule.span B (range v) := by
  let L := Submodule.span B (range v)
  have per (z : M) : ∃ a : B, a ≠ 0 ∧ a • z ∈ L := by
    by_contra! h
    have hi : LinearIndependent B (Fin.cons z v) := by
      refine LinearIndependent.finCons' z v hv ?_
      intro a y hy he
      by_contra ha
      apply h a ha
      rw [eq_neg_of_add_eq_zero_left he]
      exact L.neg_mem hy
    have hcard := hi.fintype_card_le_finrank
    rw [hr, Fintype.card_fin] at hcard
    exact Nat.not_succ_le_self _ hcard
  obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := B) (M := M)
  obtain ⟨b, hb, hby⟩ := common (fun i a => a • y i ∈ L) (fun i => per (y i))
    (by
      intro i a b hab hx
      obtain ⟨c, rfl⟩ := hab
      rw [mul_comm, mul_smul]
      exact L.smul_mem _ hx)
  refine ⟨b, hb, fun z => ?_⟩
  have hz : z ∈ Submodule.span B (range y) := by rw [hy]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨i, rfl⟩ := h
    exact hby i
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [smul_add]; exact L.add_mem h₁ h₂
  | smul c z _ h => rw [smul_comm]; exact L.smul_mem c h

/-- Sandwich the module between a free module and its nonzero multiple. -/
lemma sandwich [Module.IsTorsionFree B M] (hr : Module.finrank B M = r) :
    ∃ (b : B) (f : M →ₗ[B] (Fin r → B)) (g : (Fin r → B) →ₗ[B] M),
      b ≠ 0 ∧ Injective f ∧ g.comp f = b • LinearMap.id ∧ f.comp g = b • LinearMap.id := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hr.ge
  obtain ⟨b, hb, h⟩ := clearDenominators v hv hr
  let g := Fintype.linearCombination B v
  have hg : Injective g := hv.fintypeLinearCombination_injective
  let e := LinearEquiv.ofInjective g hg
  have hrange (z : M) : b • z ∈ LinearMap.range g := by
    rw [Fintype.range_linearCombination]
    exact h z
  let u := (b • (LinearMap.id : M →ₗ[B] M)).codRestrict (LinearMap.range g) hrange
  let f := e.symm.toLinearMap.comp u
  have hgf (z : M) : g (f z) = b • z := by
    change (e (e.symm (u z))).val = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨b, f, g, hb, ?_, LinearMap.ext hgf, ?_⟩
  · intro z w hzw
    apply smul_right_injective M hb
    change b • z = b • w
    rw [← hgf, ← hgf, hzw]
  · apply LinearMap.ext
    intro v
    apply hg
    change g (f (g v)) = g (b • v)
    rw [hgf, map_smul]

end Embedding

section Rank

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

lemma changeComp (S : Type) [CommRing S] [Algebra R S]
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) (b : R)
    (h : g.comp f = b • LinearMap.id) :
    (g.baseChange S).comp (f.baseChange S) = algebraMap R S b • LinearMap.id := by
  rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_smul,
    LinearMap.baseChange_id, IsScalarTower.algebraMap_smul]

lemma regularOnChange (S : Type) [CommRing S] [Algebra R S] (b : R)
    (h : Injective ((b • (LinearMap.id : R →ₗ[R] R)).baseChange S)) :
    IsRegular (algebraMap R S b) := by
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_id,
    ← IsScalarTower.algebraMap_smul S b] at h
  let e := TensorProduct.AlgebraTensorModule.rid R S S
  have hi : IsLeftRegular (algebraMap R S b) := by
    intro x y he
    apply e.symm.injective
    apply h
    change algebraMap R S b • e.symm x = algebraMap R S b • e.symm y
    rw [← map_smul, ← map_smul]
    exact congrArg e.symm he
  exact ⟨hi, fun x y hxy => hi (by simpa only [mul_comm (algebraMap R S b)] using hxy)⟩

lemma bijectiveOfComps (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (b : R) (hb : IsUnit b) (h : g.comp f = b • LinearMap.id)
    (h' : f.comp g = b • LinearMap.id) : Bijective f := by
  constructor
  · intro x y he
    apply (hb.smul_bijective (β := M)).1
    change (b • (LinearMap.id : M →ₗ[R] M)) x = (b • (LinearMap.id : M →ₗ[R] M)) y
    rw [← h, LinearMap.comp_apply, LinearMap.comp_apply, he]
  · intro y
    obtain ⟨w, hw⟩ := (hb.smul_bijective (β := N)).2 y
    exact ⟨g w, (LinearMap.congr_fun h' w).trans hw⟩

lemma fiberRank {r : ℕ} (e : N ≃ₗ[R] (Fin r → R)) (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (b : R) (hb : IsRegular b) (h : g.comp f = b • LinearMap.id)
    (h' : f.comp g = b • LinearMap.id) : HasRank R M r := by
  let Q := FractionRing R
  have hunit : IsUnit (algebraMap R Q b) :=
    IsLocalization.map_units Q (⟨b, hb.mem_nonZeroDivisors⟩ : nonZeroDivisors R)
  let iso := LinearEquiv.ofBijective _ (bijectiveOfComps (f.baseChange Q) (g.baseChange Q)
    _ hunit (changeComp Q f g b h) (changeComp Q g f b h'))
  exact ⟨iso.trans ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Q Q) e).trans (TensorProduct.piScalarRight R Q Q (Fin r)))⟩

end Rank

section Affine

variable (A B M : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra A B] [Algebra.FiniteType A B] [AddCommGroup M] [Module B M]
  [Module.Finite B M] [Module.IsTorsionFree B M]

/-- The full affine assertion, stable even for base changes to rings
in which the chosen element becomes invertible. -/
lemma affine {r : ℕ} (hr : Module.finrank B M = r) :
    ∃ d : A, d ≠ 0 ∧ ∀ (K : Type) [CommRing K] [Algebra A K],
      IsUnit (algebraMap A K d) →
      let S := B ⊗[A] K
      Module.IsTorsionFree S (S ⊗[B] M) ∧ HasRank S (S ⊗[B] M) r := by
  let : Module A M := Module.compHom M (algebraMap A B)
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨b, f, g, hb, hf, hgf, hfg⟩ := sandwich hr
  obtain ⟨d, hd, hdf⟩ := injectiveOnBase (A := A) f hf
  obtain ⟨a, ha, hab⟩ := injectiveOnBase (A := A)
    (b • (LinearMap.id : B →ₗ[B] B)) (smul_right_injective B hb)
  refine ⟨d * a, mul_ne_zero hd ha, ?_⟩
  intro K _ _ hk
  rw [map_mul] at hk
  let S := B ⊗[A] K
  have hfi : Injective (f.baseChange S) := injectiveOnFiber K f (hdf K (isUnit_of_mul_isUnit_left hk))
  have hbi : IsRegular (algebraMap B S b) := regularOnChange S b
    (injectiveOnFiber K _ (hab K (isUnit_of_mul_isUnit_right hk)))
  let e := TensorProduct.piScalarRight B S S (Fin r)
  let j := e.toLinearMap.comp (f.baseChange S)
  have hj : Injective j := e.injective.comp hfi
  exact ⟨hj.moduleIsTorsionFree _ (map_smul j),
    fiberRank e (f.baseChange S) (g.baseChange S) _ hbi
      (changeComp S f g b hgf) (changeComp S g f b hfg)⟩

end Affine

section Geometry

open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
  [LocallyOfFiniteType f] (F : X.Modules) (r : ℕ)

/-- The common denominator for one chart gives a basic open in the base. -/
lemma chartOpen (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V] (e : V ≤ f ⁻¹ᵁ U)
    (hF : Module.Finite Γ(X, V) Γ(F, V) ∧ Module.IsTorsionFree Γ(X, V) Γ(F, V) ∧
      Module.finrank Γ(X, V) Γ(F, V) = r) :
    ∃ d : Γ(Y, U), d ≠ 0 ∧ ∀ y ∈ Y.basicOpen d, ∀ hy : y ∈ U, GoodChart f F r e y hy := by
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) :=
    RingHom.finiteType_algebraMap.mp (f.finiteType_appLE hU hV e)
  obtain ⟨hf, ht, hr⟩ := hF
  obtain ⟨d, hd, h⟩ := affine Γ(Y, U) Γ(X, V) Γ(F, V) hr
  refine ⟨d, hd, fun y hdy hy => ?_⟩
  let := (Y.evaluation U y hy).hom.toAlgebra
  exact h (Y.residueField y) (isUnit_iff_ne_zero.mpr
    ((Y.evaluation_ne_zero_iff_mem_basicOpen y hy d).mpr hdy))

/-- Take the product over a finite affine cover of the preimage.
The same open therefore suffices for every point in every fiber. -/
lemma onBaseOpen [QuasiCompact f] (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (hF : ∀ V : X.Opens, IsAffineOpen V → Nonempty V →
      Module.Finite Γ(X, V) Γ(F, V) ∧ Module.IsTorsionFree Γ(X, V) Γ(F, V) ∧
      Module.finrank Γ(X, V) Γ(F, V) = r) :
    ∃ W : Y.Opens, W ≠ ⊥ ∧ ∀ y ∈ W, GoodFiber f F r y := by
  classical
  let Z := f ⁻¹ᵁ U
  have charts (x : Z) : ∃ V : X.Opens, IsAffineOpen V ∧ x.val ∈ V ∧ V ≤ Z :=
    exists_isAffineOpen_mem_and_subset x.property
  choose V hv hmem sub using charts
  have hc : (Z : Set X) ⊆ ⋃ i, (V i : Set X) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := (f.isCompact_preimage hU.isCompact).elim_finite_subcover
    (fun i => (V i : Set X)) (fun i => (V i).isOpen) hc
  have forOne (i : t) : ∃ d : Γ(Y, U), d ≠ 0 ∧ ∀ y ∈ Y.basicOpen d,
      ∀ hy : y ∈ U, GoodChart f F r (sub i.val) y hy := by
    have hne : Nonempty (V i.val) := ⟨⟨_, hmem i.val⟩⟩
    exact chartOpen f F r U hU _ (hv i.val) (sub i.val) (hF _ (hv i.val) hne)
  choose d hd good using forOne
  let a := ∏ i : t, d i
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  refine ⟨Y.basicOpen a, mt (basicOpen_eq_bot_iff a).mp ha, fun y hy => ?_⟩
  have hyU : y ∈ U := Y.basicOpen_le a hy
  refine ⟨U, hU, hyU, fun x hxy => ?_⟩
  have hx : x ∈ Z := show f x ∈ U from hxy.symm ▸ hyU
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hit, hix⟩ := mem_iUnion.mp hi
  refine ⟨V i, hv i, hix, sub i, good ⟨i, hit⟩ y ?_ hyU⟩
  apply (Y.evaluation_ne_zero_iff_mem_basicOpen y hyU _).mp
  have hne := (Y.evaluation_ne_zero_iff_mem_basicOpen y hyU a).mpr hy
  obtain ⟨c, hc⟩ : d ⟨i, hit⟩ ∣ a := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
  intro hzero
  apply hne
  rw [hc, map_mul, hzero, zero_mul]

end Geometry

end
end FiberRestriction

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_265504.main := by
  intro X Y _ _ f _ _ F _ r hF
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Y.Opens) from trivial)
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  exact FiberRestriction.onBaseOpen f F r U hU hF
