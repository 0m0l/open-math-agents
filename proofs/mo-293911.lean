import OMAStatements.S_mo_293911
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Tower

namespace OMA.Mo293911
open OMA.S_mo_293911
universe u

variable {k A H : Type u} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup H] [Module k H] [Module A H] [IsScalarTower k A H]
  {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
  {B : ℕ → Type u} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
  {E : ℕ → ℕ → ℕ → Type u} [∀ r p q, AddCommGroup (E r p q)]
  [∀ r p q, Module k (E r p q)]

variable (S : SerreSSBase gA B E)

private def RowZero (q : ℕ) :=
  ∀ r p (hr : 2 ≤ r) (hq : r ≤ q + 1), S.d r p q hr hq = 0

private def advance (r p q : ℕ) (hr : 2 ≤ r)
    (hz : ∀ hq : r ≤ q + 1, S.d r p q hr hq = 0) : E r p q →ₗ[k] E (r + 1) p q :=
  if hq : r ≤ q + 1 then
    (S.step r p q hr hq).comp
      (show E r p q →ₗ[k] LinearMap.ker (S.d r p q hr hq) from
        { toFun := fun x => ⟨x, by simp [hz hq]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl })
  else S.step_hi r p q hr (by omega)

private theorem advance_surj (r p q : ℕ) (hr : 2 ≤ r)
    (hz : ∀ hq : r ≤ q + 1, S.d r p q hr hq = 0) :
    Function.Surjective (advance S r p q hr hz) := by
  intro z
  unfold advance
  split
  · rename_i hq
    obtain ⟨y, rfl⟩ := S.step_surj r p q hr hq z
    exact ⟨y.1, rfl⟩
  · exact S.step_hi_surj r p q hr _ z

private theorem advance_zero_inj (r q : ℕ) (hr : 2 ≤ r)
    (hz : ∀ hq : r ≤ q + 1, S.d r 0 q hr hq = 0) :
    Function.Injective (advance S r 0 q hr hz) := by
  intro x y he
  unfold advance at he
  split at he
  · rename_i hq
    exact congrArg Subtype.val (S.step_zero_inj r q hr hq he)
  · exact S.step_hi_zero_inj r q hr _ he

private theorem advance_act (r p q : ℕ) (hr : 2 ≤ r)
    (h0 : ∀ hq : r ≤ q + 1, S.d r 0 q hr hq = 0)
    (hp : ∀ hq : r ≤ q + 1, S.d r p q hr hq = 0)
    (a : gA.deg p) (y : E r 0 q) :
    advance S r p q hr hp (S.actE r p q a y) =
      S.actE (r + 1) p q a (advance S r 0 q hr h0 y) := by
  by_cases hq : r ≤ q + 1
  · rw [advance, dif_pos hq, advance, dif_pos hq]
    exact S.step_actE r p q hr hq a ⟨y, by simp [h0 hq]⟩
  · simpa only [advance, dif_neg hq] using S.step_hi_actE r p q hr (by omega) a y

private def page (p q r : ℕ) (hr : 2 ≤ r) (hz : RowZero S q) :
    E 2 p q →ₗ[k] E r p q :=
  toPage S p q r hr (fun s hs _ hq => hz s p hs hq)

private theorem page_succ (p q r : ℕ) (hr : 2 ≤ r) (hz : RowZero S q) :
    page S p q (r + 1) (by omega) hz =
      (advance S r p q hr (hz r p hr)).comp (page S p q r hr hz) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
  simp only [page, toPage, advance]
  split <;> rfl

private theorem page_surj (p q r : ℕ) (hr : 2 ≤ r) (hz : RowZero S q) :
    Function.Surjective (page S p q r hr hz) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 2 ≤ r
    · rw [page_succ S p q r h hz]
      exact (advance_surj S r p q h _).comp (ih h)
    · have h' : r = 1 := by omega
      subst r
      exact fun z => ⟨z, rfl⟩

private theorem page_zero_inj (q r : ℕ) (hr : 2 ≤ r) (hz : RowZero S q) :
    Function.Injective (page S 0 q r hr hz) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 2 ≤ r
    · rw [page_succ S 0 q r h hz]
      exact (advance_zero_inj S r q h _).comp (ih h)
    · have h' : r = 1 := by omega
      subst r
      exact fun _ _ e => e

private theorem advance_inj_of_page (p q r t : ℕ) (hr : 2 ≤ r) (hrt : r < t)
    (hz : RowZero S q) (hi : Function.Injective (page S p q t (by omega) hz)) :
    Function.Injective (advance S r p q hr (hz r p hr)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have ht : 2 ≤ t := by omega
    rw [page_succ S p q t ht hz] at hi
    by_cases h : r = t
    · subst t
      intro x y he
      obtain ⟨x', rfl⟩ := page_surj S p q r hr hz x
      obtain ⟨y', rfl⟩ := page_surj S p q r hr hz y
      exact congrArg (page S p q r hr hz) (hi he)
    · exact ih (by omega) (fun _ _ he => hi (congrArg (advance S t p q ht _) he))

private theorem row_zero (q : ℕ)
    (h0 : ∀ r (hr : 2 ≤ r) (hq : r ≤ q + 1), S.d r 0 q hr hq = 0) :
    RowZero S q := by
  have gen : ∀ r, 2 ≤ r → ∀ p (z : E r p q),
      ∃ (n : ℕ) (a : Fin n → gA.deg p) (y : Fin n → E r 0 q),
        z = ∑ j : Fin n, S.actE r p q (a j) (y j) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      intro p z
      by_cases h : 2 ≤ r
      · have hp (hq : r ≤ q + 1) : S.d r p q h hq = 0 := by
          ext x
          obtain ⟨n, a, y, rfl⟩ := ih h p x
          simp only [map_sum, LinearMap.zero_apply, Finset.sum_const_zero]
          exact Finset.sum_eq_zero (fun j _ =>
            S.d_actE_eq_zero r p q h hq (a j) (y j) (by simp [h0 r h hq]))
        obtain ⟨x, rfl⟩ := advance_surj S r p q h hp z
        obtain ⟨n, a, y, rfl⟩ := ih h p x
        refine ⟨n, a, fun j => advance S r 0 q h (h0 r h) (y j), ?_⟩
        rw [map_sum]
        exact Finset.sum_congr rfl (fun j _ => advance_act S r p q h _ _ _ _)
      · have h' : r = 1 := by omega
        subst r
        obtain ⟨n, a, b, hb⟩ := S.prodE2_span p q z
        exact ⟨n, a, fun j => S.prodE2 0 q ⟨1, gA.one_mem⟩ (b j),
          by simpa only [S.actE_E2] using hb⟩
  intro r p hr hq
  ext x
  obtain ⟨n, a, y, rfl⟩ := gen r hr p x
  simp only [map_sum, LinearMap.zero_apply, Finset.sum_const_zero]
  exact Finset.sum_eq_zero (fun j _ =>
    S.d_actE_eq_zero r p q hr hq (a j) (y j) (by simp [h0 r hr hq]))

private theorem boundary_advance (r q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1)
    (hz : RowZero S (q + 1 - r)) (y : E r 0 q) :
    advance S r r (q + 1 - r) hr (hz r r hr) (S.d r 0 q hr hq y) = 0 := by
  unfold advance
  split
  · rename_i hh
    exact S.step_kill_im r q hr hq y hh (by simp [hz r r hr hh])
  · exact S.step_hi_kill_im r q hr hq y (by omega)

variable (T : ProductSerreSS gH B E) (C : HomogeneousBasis gH)

private abbrev Idx (q : ℕ) := {i : C.ι // C.bdeg i = q}

private def basisLift (q : ℕ) (i : Idx C q) : gH.F 0 q :=
  ⟨C.elem i.1, by
    rcases i with ⟨i, hi⟩
    change C.elem i ∈ gH.F 0 q
    rw [gH.F_zero, ← hi]
    exact C.elem_mem i⟩

private def lower (q : ℕ) : Submodule A H :=
  Submodule.span A (C.elem '' {i | C.bdeg i < q})

private def level (q : ℕ) : Submodule A H :=
  Submodule.span A (C.elem '' {i | C.bdeg i = q})

private theorem basis_li : LinearIndependent A C.elem := by
  rw [linearIndependent_iff'ₛ]
  intro s f g h
  have he : ∑ i ∈ s, (f i - g i) • C.elem i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  exact fun i hi => sub_eq_zero.mp (C.linIndep s (fun j => f j - g j) he i hi)

private theorem level_disjoint (q : ℕ) : Disjoint (level C q) (lower C q) := by
  apply (basis_li C).disjoint_span_image
  exact Set.disjoint_left.mpr (fun i (h : C.bdeg i = q) (h' : C.bdeg i < q) => by omega)

private theorem filt_le {p p' n : ℕ} (h : p ≤ p') : gH.F p' n ≤ gH.F p n :=
  (antitone_nat_of_succ_le (f := fun j => gH.F j n) (fun j => gH.F_antitone j n)) h

private noncomputable def edgeEquiv (q : ℕ) (hz : RowZero T.base q) : B q ≃ₗ[k] E (q + 2) 0 q :=
  LinearEquiv.ofBijective
    ((page T.base 0 q (q + 2) (by omega) hz).comp (T.base.prodE2 0 q ⟨1, gA.one_mem⟩))
    ⟨(page_zero_inj T.base q (q + 2) (by omega) hz).comp (T.base.prodE2_zero_bijective q).1,
      (page_surj T.base 0 q (q + 2) (by omega) hz).comp (T.base.prodE2_zero_bijective q).2⟩

private noncomputable def edge (q : ℕ) (hz : RowZero T.base q) : gH.F 0 q →ₗ[k] B q :=
  (edgeEquiv T q hz).symm.toLinearMap.comp (T.grProj 0 q)

private theorem edge_ker (q : ℕ) (hz : RowZero T.base q) (h : gH.F 0 q) :
    edge T q hz h = 0 ↔ h.1 ∈ gH.F 1 q := by
  change (edgeEquiv T q hz).symm (T.grProj 0 q h) = 0 ↔ _
  rw [← map_zero (edgeEquiv T q hz).symm, (edgeEquiv T q hz).symm.injective.eq_iff]
  exact T.grProj_ker 0 q h

private noncomputable def edgeBasis (q : ℕ) (hz : RowZero T.base q) (i : Idx C q) : B q :=
  edge T q hz (basisLift C q i)

private theorem edge_span (q : ℕ) (hz : RowZero T.base q) (y : B q) :
    y ∈ Submodule.span k (Set.range (edgeBasis T C q hz)) := by
  classical
  obtain ⟨h, rfl⟩ : ∃ h, edge T q hz h = y :=
    ((edgeEquiv T q hz).symm.surjective.comp (T.grProj_surj 0 q)) y
  have hd : h.1 ∈ gH.deg q := gH.F_le_deg 0 q h.2
  obtain ⟨s, a, ha, he⟩ := C.span_deg q h.1 hd
  have hm (i : C.ι) (hi : i ∈ s) : a i • C.elem i ∈ gH.F (q - C.bdeg i) q := by
    have hh := gH.F_smul (p' := 0) (ha i hi).2
      ((gH.F_zero (C.bdeg i)).symm ▸ C.elem_mem i)
    rwa [Nat.add_zero, show C.bdeg i + (q - C.bdeg i) = q by have := (ha i hi).1; omega] at hh
  let v (i : C.ι) : gH.F 0 q :=
    if hi : i ∈ s then ⟨a i • C.elem i, filt_le (Nat.zero_le _) (hm i hi)⟩ else 0
  have hv (i : C.ι) (hi : i ∈ s) : (v i).1 = a i • C.elem i := by simp [v, hi]
  have hs : h = ∑ i ∈ s, v i := by
    apply Subtype.ext
    change h.1 = (gH.F 0 q).subtype (∑ i ∈ s, v i)
    rw [map_sum]
    exact he.trans (Finset.sum_congr rfl fun i hi => (hv i hi).symm)
  rw [hs, map_sum]
  apply Submodule.sum_mem
  intro i hi
  by_cases hq : C.bdeg i = q
  · have hdeg := (ha i hi).2
    rw [hq, Nat.sub_self] at hdeg
    obtain ⟨c, hc⟩ := gA.connected (a i) hdeg
    have hh : v i = c • basisLift C q ⟨i, hq⟩ := by
      apply Subtype.ext
      rw [hv i hi, hc, IsScalarTower.algebraMap_smul A]
      rfl
    rw [hh, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hq⟩, rfl⟩)
  · have hlt : 1 ≤ q - C.bdeg i := by have := (ha i hi).1; omega
    have hz' : edge T q hz (v i) = 0 :=
      (edge_ker T q hz (v i)).2 (by rw [hv i hi]; exact filt_le hlt (hm i hi))
    rw [hz']
    exact Submodule.zero_mem _

private def mulLift (p q : ℕ) (i : Idx C q) :
    gA.deg p →ₗ[k] gH.F p (q + p) where
  toFun a := ⟨a.1 • C.elem i.1, gH.F_smul a.2 (basisLift C q i).2⟩
  map_add' a b := Subtype.ext (add_smul (a : A) (b : A) (C.elem i.1))
  map_smul' c a := Subtype.ext (smul_assoc c (a : A) (C.elem i.1))

private noncomputable def liftRow (p q : ℕ) :
    (Idx C q →₀ gA.deg p) →ₗ[k] gH.F p (q + p) :=
  Finsupp.lsum k (mulLift C p q)

private noncomputable def products (p q : ℕ) (hz : RowZero T.base q) :
    (Idx C q →₀ gA.deg p) →ₗ[k] E 2 p q :=
  Finsupp.lsum k (fun i => (T.base.prodE2 p q).flip (edgeBasis T C q hz i))

private theorem products_surj (p q : ℕ) (hz : RowZero T.base q) :
    Function.Surjective (products T C p q hz) := by
  intro z
  change z ∈ LinearMap.range (products T C p q hz)
  obtain ⟨n, a, b, rfl⟩ := T.base.prodE2_span p q z
  apply Submodule.sum_mem
  intro j _
  have hs : Submodule.span k (Set.range (edgeBasis T C q hz)) ≤
      (LinearMap.range (products T C p q hz)).comap (T.base.prodE2 p q (a j)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ∃ v, products T C p q hz v = T.base.prodE2 p q (a j) (edgeBasis T C q hz i)
    exact ⟨Finsupp.single i (a j), by rw [products, Finsupp.lsum_single]; rfl⟩
  exact hs (edge_span T C q hz (b j))

private theorem proj_lift (p q : ℕ) (hz : RowZero T.base q) (v : Idx C q →₀ gA.deg p) :
    T.grProj p q (liftRow C p q v) =
      page T.base p q (q + p + 2) (by omega) hz (products T C p q hz v) := by
  unfold liftRow products
  simp only [Finsupp.lsum_apply, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply T.grProj_prod p q (v i) (basisLift C q i) (edgeBasis T C q hz i)
    (fun s hs _ hq => hz s 0 hs hq) (fun s hs _ hq => hz s p hs hq)
  exact ((edgeEquiv T q hz).apply_symm_apply (T.grProj 0 q (basisLift C q i))).symm

private theorem lift_level (p q : ℕ) (v : Idx C q →₀ gA.deg p) :
    (liftRow C p q v).1 ∈ level C q := by
  change (gH.F p (q + p)).subtype (liftRow C p q v) ∈ level C q
  simp only [liftRow, Finsupp.lsum_apply, Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ (v i : A) (Submodule.subset_span ⟨i.1, i.2, rfl⟩)

private theorem level_le_lower {q m : ℕ} (h : q < m) : level C q ≤ lower C m := by
  apply Submodule.span_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, show C.bdeg i < m from hi.trans_lt h, rfl⟩

private theorem filt_lower (m : ℕ) (hz : ∀ q < m, RowZero T.base q) :
    ∀ q < m, ∀ p (h : gH.F p (q + p)), h.1 ∈ lower C m := by
  intro q
  induction q with
  | zero =>
    intro hq p h
    obtain ⟨z, he⟩ := page_surj T.base p 0 (0 + p + 2) (by omega) (hz 0 hq)
      (T.grProj p 0 h)
    obtain ⟨v, rfl⟩ := products_surj T C p 0 (hz 0 hq) z
    have hh := (T.grProj_ker p 0 (h - liftRow C p 0 v)).mp
      (by rw [map_sub, proj_lift T C p 0 (hz 0 hq), he, sub_self])
    have hd := gH.F_top_bot (0 + p) (h - liftRow C p 0 v).1
      (by simpa only [Nat.zero_add] using hh)
    have heq : h = liftRow C p 0 v := sub_eq_zero.mp (Subtype.ext hd)
    rw [heq]
    exact level_le_lower C hq (lift_level C p 0 v)
  | succ q ih =>
    intro hq p h
    obtain ⟨z, he⟩ := page_surj T.base p (q + 1) (q + 1 + p + 2) (by omega) (hz _ hq)
      (T.grProj p (q + 1) h)
    obtain ⟨v, rfl⟩ := products_surj T C p (q + 1) (hz _ hq) z
    have hh := (T.grProj_ker p (q + 1) (h - liftRow C p (q + 1) v)).mp
      (by rw [map_sub, proj_lift T C p (q + 1) (hz _ hq), he, sub_self])
    have hd : (h - liftRow C p (q + 1) v).1 ∈ lower C m :=
      ih (by omega) (p + 1) ⟨_, by rwa [show q + (p + 1) = q + 1 + p by omega]⟩
    have hs := (lower C m).add_mem hd (level_le_lower C hq (lift_level C p (q + 1) v))
    simpa only [Submodule.coe_sub, sub_add_cancel] using hs

private theorem next_lower (p q : ℕ) (hz : ∀ j < q, RowZero T.base j)
    (x : H) (hx : x ∈ gH.F (p + 1) (q + p)) : x ∈ lower C q := by
  cases q with
  | zero =>
    rw [gH.F_top_bot (0 + p) x (by simpa only [Nat.zero_add] using hx)]
    exact Submodule.zero_mem _
  | succ q =>
    exact filt_lower T C (q + 1) hz q (by omega) (p + 1)
      ⟨x, by rwa [show q + (p + 1) = q + 1 + p by omega]⟩

include C in
private theorem final_page_inj (p q : ℕ) (hz : RowZero T.base q)
    (hprev : ∀ j < q, RowZero T.base j) :
    Function.Injective (page T.base p q (q + p + 2) (by omega) hz) := by
  apply (injective_iff_map_eq_zero _).2
  intro z h
  obtain ⟨v, rfl⟩ := products_surj T C p q hz z
  have hh : T.grProj p q (liftRow C p q v) = 0 := (proj_lift T C p q hz v).trans h
  have hl := next_lower T C p q hprev _ ((T.grProj_ker p q _).mp hh)
  have he := (Submodule.disjoint_def.mp (level_disjoint C q)) _ (lift_level C p q v) hl
  have hlin := (basis_li C).comp (fun i : Idx C q => i.1) Subtype.val_injective
  have hsum : ∑ i ∈ v.support, (v i : A) • C.elem i.1 = 0 := by
    change (gH.F p (q + p)).subtype (liftRow C p q v) = 0 at he
    simp only [liftRow, Finsupp.lsum_apply, Finsupp.sum, map_sum] at he
    exact he
  have hv' : v = 0 := by
    apply Finsupp.ext
    intro i
    by_cases hi : i ∈ v.support
    · exact Subtype.ext (by
        have hh := (linearIndependent_iff'ₛ.mp hlin) v.support (fun j => (v j : A))
          (fun _ => 0) (by simpa using hsum) i hi
        exact hh)
    · exact Finsupp.notMem_support_iff.mp hi
  rw [hv', map_zero]

private theorem edge_indep (q : ℕ) (hz : RowZero T.base q)
    (hprev : ∀ j < q, RowZero T.base j) (s : Finset (Idx C q)) (c : Idx C q → k)
    (h : (∑ i ∈ s, c i • edgeBasis T C q hz i) = 0) : ∀ i ∈ s, c i = 0 := by
  let v : gH.F 0 q := ∑ i ∈ s, c i • basisLift C q i
  have hv : edge T q hz v = 0 := by
    simpa only [v, map_sum, map_smul, edgeBasis] using h
  have hl := next_lower T C 0 q hprev v.1 ((edge_ker T q hz v).mp hv)
  have he : v.1 = ∑ i ∈ s, algebraMap k A (c i) • C.elem i.1 := by
    change (gH.F 0 q).subtype (∑ i ∈ s, c i • basisLift C q i) = _
    simp only [map_sum, map_smul, IsScalarTower.algebraMap_smul A]
    rfl
  have hm : v.1 ∈ level C q := by
    rw [he]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩))
  have hzero := (Submodule.disjoint_def.mp (level_disjoint C q)) _ hm hl
  have hlin := (basis_li C).comp (fun i : Idx C q => i.1) Subtype.val_injective
  intro i hi
  have ha := (linearIndependent_iff'ₛ.mp hlin) s (fun j => algebraMap k A (c j))
    (fun _ => 0) (by simpa only [zero_smul, Finset.sum_const_zero, Function.comp_apply] using he.symm.trans hzero) i hi
  by_contra hn
  apply gA.one_ne_zero
  have hh := congrArg (algebraMap k A) (inv_mul_cancel₀ hn)
  rwa [map_mul, ha, mul_zero, map_one, eq_comm] at hh

include C in
private theorem collapse (q : ℕ) : RowZero T.base q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    apply row_zero T.base q
    intro r hr hq
    ext y
    let j := q + 1 - r
    have hj : j < q := by dsimp [j]; omega
    have hz := ih j hj
    have hinj := final_page_inj T C r j hz (fun l hl => ih l (hl.trans hj))
    have ha := advance_inj_of_page T.base r j r (j + r + 2) hr (by omega) hz hinj
    apply ha
    rw [LinearMap.zero_apply, map_zero]
    exact boundary_advance T.base r q hr hq hz y

end OMA.Mo293911

open OMA.Mo293911 in
theorem OMA.solution : type_of% @OMA.S_mo_293911.main := by
  intro k A H _ _ _ _ _ _ _ B _ _ E _ _ gA gH C T
  have hz : ∀ q, RowZero T.base q := collapse T C
  refine ⟨fun r p q hr hq => hz q r p hr hq, fun q => edgeBasis T C q (hz q), ?_, ?_⟩
  · intro q y
    obtain ⟨v, hv⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (edge_span T C q (hz q) y)
    exact ⟨v.support, v, by simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hv.symm⟩
  · exact fun q => edge_indep T C q (hz q) (fun j _ => hz j)
