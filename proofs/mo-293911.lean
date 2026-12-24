import OMAStatements.S_mo_293911
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Algebra.Tower

open OMA.S_mo_293911

namespace OMA.P_mo_293911

universe u
variable {k A H : Type u} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup H] [Module k H] [Module A H] [IsScalarTower k A H]
  {B : ℕ → Type u} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
  {E : ℕ → ℕ → ℕ → Type u} [∀ r p q, AddCommGroup (E r p q)]
  [∀ r p q, Module k (E r p q)]
  {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}

abbrev Clean (S : ProductSerreSS gH B E) (q : ℕ) :=
  ∀ r p (hr : 2 ≤ r) (hq : r ≤ q + 1), S.base.d r p q hr hq = 0

theorem travel (S : ProductSerreSS gH B E) (q r : ℕ) (hr : 2 ≤ r)
    (hz : ∀ s < r, ∀ p hs hq, S.base.d s p q hs hq = 0) :
    (∀ p, Function.Surjective (toPage S.base p q r hr (fun s hs hsr hq => hz s hsr p hs hq))) ∧
    Function.Injective (toPage S.base 0 q r hr (fun s hs hsr hq => hz s hsr 0 hs hq)) ∧
    (∀ p a y, toPage S.base p q r hr (fun s hs hsr hq => hz s hsr p hs hq)
       (S.base.actE 2 p q a y) = S.base.actE r p q a
         (toPage S.base 0 q r hr (fun s hs hsr hq => hz s hsr 0 hs hq) y)) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
    cases j with
    | zero => exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ h => h, fun _ _ _ => rfl⟩
    | succ j =>
      have hprev : j + 2 < j.succ + 2 := by omega
      obtain ⟨hs, hi, ha⟩ := ih (j + 2) hprev (by omega)
        (fun s h p h2 hq => hz s (lt_trans h hprev) p h2 hq)
      refine ⟨fun p z => ?_, fun x y h => ?_, fun p a y => ?_⟩
      · rw [toPage]
        split
        · rename_i hq
          obtain ⟨w, rfl⟩ := S.base.step_surj (j + 2) p q (by omega) hq z
          obtain ⟨v, hv⟩ := hs p w.1
          exact ⟨v, congrArg _ (Subtype.ext hv)⟩
        · rename_i hq
          exact (S.base.step_hi_surj (j + 2) p q (by omega) (by omega)).comp (hs p) z
      · simp only [toPage] at h
        split at h
        · exact hi (congrArg Subtype.val (S.base.step_zero_inj _ _ _ _ h))
        · exact hi (S.base.step_hi_zero_inj _ _ _ _ h)
      · simp only [toPage]
        split
        · simp only [LinearMap.comp_apply]
          simp only [ha]
          exact S.base.step_actE (j + 2) p q (by omega) ‹j + 2 ≤ q + 1› a
            ⟨toPage S.base 0 q (j + 2) (by omega)
                (fun s hs hsr hq => hz s (lt_trans hsr hprev) 0 hs hq) y,
              by
                change S.base.d (j + 2) 0 q (by omega) ‹j + 2 ≤ q + 1› _ = 0
                rw [hz (j + 2) hprev 0 (by omega) ‹j + 2 ≤ q + 1›, LinearMap.zero_apply]⟩
        · simp only [LinearMap.comp_apply]
          rw [ha]
          exact S.base.step_hi_actE _ _ _ _ _ _ _

def page (S : ProductSerreSS gH B E) (q : ℕ) (hz : Clean S q) (p : ℕ) :=
  toPage S.base p q (q + p + 2) (by omega) (fun s hs _ hq => hz s p hs hq)

theorem page_surj (S : ProductSerreSS gH B E) (q : ℕ) (hz : Clean S q) (p : ℕ) :
    Function.Surjective (page S q hz p) :=
  (travel S q _ (by omega) (fun s _ p hs hq => hz s p hs hq)).1 p

noncomputable def edge (S : ProductSerreSS gH B E) (q : ℕ) (hz : Clean S q) :
    gH.F 0 q →ₗ[k] B q :=
  (LinearEquiv.ofBijective
    ((page S q hz 0).comp (S.base.prodE2 0 q ⟨1, gA.one_mem⟩))
    ⟨(travel S q _ (by omega) (fun s _ p hs hq => hz s p hs hq)).2.1.comp
        (S.base.prodE2_zero_bijective q).1,
     (page_surj S q hz 0).comp (S.base.prodE2_zero_bijective q).2⟩).symm.toLinearMap.comp
    (S.grProj 0 q)

theorem edge_spec (S : ProductSerreSS gH B E) (q : ℕ) (hz : Clean S q) (h : gH.F 0 q) :
    page S q hz 0 (S.base.prodE2 0 q ⟨1, gA.one_mem⟩ (edge S q hz h)) = S.grProj 0 q h := by
  unfold edge
  exact LinearEquiv.apply_ofBijective_symm_apply
    ((page S q hz 0).comp (S.base.prodE2 0 q ⟨1, gA.one_mem⟩))
    (h := ⟨(travel S q (q + 2) (by omega) (fun s _ p hs hq => hz s p hs hq)).2.1.comp
        (S.base.prodE2_zero_bijective q).1,
      (page_surj S q hz 0).comp (S.base.prodE2_zero_bijective q).2⟩)
    (S.grProj 0 q h)

variable (T : HomogeneousBasis gH)

def elem (q : ℕ) (i : {i : T.ι // T.bdeg i = q}) : gH.F 0 q :=
  ⟨T.elem i, by
    rw [gH.F_zero]
    have hi := T.elem_mem i.1
    simpa only [i.property] using hi⟩

theorem term_mem {n : ℕ} {i : T.ι} (hi : T.bdeg i ≤ n) {a : A}
    (ha : a ∈ gA.deg (n - T.bdeg i)) : a • T.elem i ∈ gH.F (n - T.bdeg i) n := by
  have h := gH.F_smul ha (show T.elem i ∈ gH.F 0 (T.bdeg i) by
    rw [gH.F_zero]; exact T.elem_mem i)
  rwa [Nat.add_zero, Nat.add_sub_of_le hi] at h

theorem filt_le {p p' n : ℕ} (h : p ≤ p') : gH.F p' n ≤ gH.F p n :=
  (antitone_nat_of_succ_le (f := fun i => gH.F i n) fun i => gH.F_antitone i n) h

theorem edge_span (S : ProductSerreSS gH B E) (q : ℕ) (hz : Clean S q) (b : B q) :
    b ∈ Submodule.span k (Set.range fun i => edge S q hz (elem T q i)) := by
  classical
  obtain ⟨h, hh⟩ := S.grProj_surj 0 q (page S q hz 0 (S.base.prodE2 0 q ⟨1, gA.one_mem⟩ b))
  have hb : edge S q hz h = b :=
    (S.base.prodE2_zero_bijective q).1 ((travel S q (q + 2) (by omega)
      (fun s _ p hs hq => hz s p hs hq)).2.1 (by
        change page S q hz 0 _ = page S q hz 0 _
        rw [edge_spec, hh]))
  obtain ⟨s, a, ha, he⟩ := T.span_deg q h (gH.F_le_deg 0 q h.2)
  let f (i : T.ι) (hi : i ∈ s) : gH.F 0 q :=
    ⟨a i • T.elem i, filt_le (Nat.zero_le _) (term_mem T (ha i hi).1 (ha i hi).2)⟩
  have he' : h = ∑ i ∈ s.attach, f i i.2 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change h.1 = ∑ i ∈ s.attach, a i • T.elem i
    rw [Finset.sum_attach s (fun i => a i • T.elem i)]
    exact he
  rw [← hb, he', map_sum]
  apply Submodule.sum_mem
  intro i _
  by_cases hq : T.bdeg i = q
  · obtain ⟨c, hc⟩ := gA.connected (a i) (by simpa [hq] using (ha i i.2).2)
    have hf : f i i.2 = c • elem T q ⟨i, hq⟩ := by
      apply Subtype.ext
      change a i • T.elem i = c • T.elem i
      rw [hc, IsScalarTower.algebraMap_smul]
    rw [hf, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · have hh' : S.grProj 0 q (f i i.2) = 0 :=
      (S.grProj_ker 0 q _).2 (filt_le (by have := (ha i i.2).1; omega)
        (term_mem T (ha i i.2).1 (ha i i.2).2))
    simp [edge, hh']

def liftTerm (p q : ℕ) (i : {i : T.ι // T.bdeg i = q}) :
    gA.deg p →ₗ[k] gH.F p (q + p) where
  toFun a := ⟨a.1 • (elem T q i).1, gH.F_smul (p' := 0) a.2 (elem T q i).2⟩
  map_add' a b := Subtype.ext (add_smul a.1 b.1 _)
  map_smul' c a := Subtype.ext (smul_assoc c a.1 (elem T q i).1)

noncomputable def rowLift (p q : ℕ) :=
  Finsupp.lsum k (liftTerm T p q)

noncomputable def rowProd (S : ProductSerreSS gH B E) (q : ℕ) (hz : Clean S q) (p : ℕ) :=
  Finsupp.lsum k fun i : {i : T.ι // T.bdeg i = q} =>
    (LinearMap.applyₗ (R := k) (M₂ := E 2 p q) (edge S q hz (elem T q i))).comp (S.base.prodE2 p q)

theorem row_surj (S : ProductSerreSS gH B E) (q : ℕ) (hz : Clean S q) (p : ℕ) :
    Function.Surjective (rowProd T S q hz p) := by
  intro z
  obtain ⟨n, a, b, rfl⟩ := S.base.prodE2_span p q z
  change (∑ j, S.base.prodE2 p q (a j) (b j)) ∈ LinearMap.range (rowProd T S q hz p)
  apply Submodule.sum_mem
  intro j _
  have h := edge_span T S q hz (b j)
  generalize b j = y at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨Finsupp.single i (a j), by simp [rowProd, Finsupp.lsum_single]⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa only [map_smul] using Submodule.smul_mem _ c hx

theorem row_spec (S : ProductSerreSS gH B E) (q : ℕ) (hz : Clean S q) (p : ℕ) (x) :
    S.grProj p q (rowLift T p q x) = page S q hz p (rowProd T S q hz p x) := by
  suffices (S.grProj p q).comp (rowLift T p q) = (page S q hz p).comp (rowProd T S q hz p) from
    DFunLike.congr_fun this x
  apply Finsupp.lhom_ext
  intro i a
  simp only [LinearMap.comp_apply, rowLift, rowProd, Finsupp.lsum_single]
  exact S.grProj_prod p q a (elem T q i) _ _ _ (edge_spec S q hz _).symm

def low (q : ℕ) : Submodule A H := Submodule.span A (T.elem '' {i | T.bdeg i < q})

theorem lift_lt (p q t : ℕ) (ht : q < t) (x) :
    (rowLift T p q x).1 ∈ low T t := by
  rw [rowLift, Finsupp.lsum_apply, Finsupp.sum, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, i.2.trans_lt ht, rfl⟩)

theorem filt_low (S : ProductSerreSS gH B E) (t : ℕ) (hz : ∀ q < t, Clean S q)
    (p q : ℕ) (ht : q ≤ t) (h : H) (hh : h ∈ gH.F (p + 1) (q + p)) : h ∈ low T t := by
  induction q using Nat.strong_induction_on generalizing p h with
  | h q ih =>
    cases q with
    | zero => simpa [gH.F_top_bot p h (by simpa using hh)]
    | succ q =>
      have hsum : q + 1 + p = q + (p + 1) := by omega
      rw [hsum] at hh
      have hclean := hz q (by omega)
      obtain ⟨x, hx⟩ := (page_surj S q hclean (p + 1)).comp
        (row_surj T S q hclean (p + 1)) (S.grProj (p + 1) q ⟨h, hh⟩)
      rw [Function.comp_apply, ← row_spec] at hx
      have hker : h - (rowLift T (p + 1) q x).1 ∈ gH.F (p + 1 + 1) (q + (p + 1)) :=
        (S.grProj_ker _ _ (⟨h, hh⟩ - rowLift T (p + 1) q x)).1 (by simp [map_sub, hx])
      have hm := (low T t).add_mem (ih q (by omega) (p + 1) (by omega) _ hker)
        (lift_lt T (p + 1) q t (by omega) x)
      simpa using hm

theorem lift_eq_zero (p q : ℕ) (x) (hx : (rowLift T p q x).1 ∈ low T q) : x = 0 := by
  have hi : LinearIndependent A T.elem := linearIndependent_iff'.2 T.linIndep
  have hd := hi.disjoint_span_image (s := {i | T.bdeg i = q}) (t := {i | T.bdeg i < q})
    (Set.disjoint_left.2 (fun i hi hj => (Nat.ne_of_lt hj) hi))
  have hm : (rowLift T p q x).1 ∈ Submodule.span A (T.elem '' {i | T.bdeg i = q}) := by
    rw [rowLift, Finsupp.lsum_apply, Finsupp.sum, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, i.2, rfl⟩)
  have h0 := Submodule.disjoint_def.1 hd _ hm hx
  have hj := linearIndependent_iff.mp (hi.comp _ (Subtype.val_injective (p := fun i => T.bdeg i = q)))
  have he : Finsupp.linearCombination A (fun i : {i : T.ι // T.bdeg i = q} => T.elem i)
      (Finsupp.mapRange Subtype.val rfl x) = 0 := by
    rw [← h0]
    clear hx hm h0
    induction x using Finsupp.induction_linear with
    | zero => simp [rowLift]
    | add a b ha hb => simp [Finsupp.mapRange_add, map_add, ha, hb]
    | single i a => simp [rowLift, Finsupp.lsum_single, liftTerm, elem]
  have hz := hj _ he
  simpa using hz

theorem page_inj (T : HomogeneousBasis gH) (S : ProductSerreSS gH B E) (q : ℕ) (hz : ∀ t ≤ q, Clean S t) (p : ℕ) :
    Function.Injective (page S q (hz q le_rfl) p) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz0
  obtain ⟨x, rfl⟩ := row_surj T S q (hz q le_rfl) p z
  rw [← row_spec] at hz0
  have h := filt_low T S q (fun t ht => hz t ht.le) p q le_rfl _
    ((S.grProj_ker _ _ _).1 hz0)
  rw [lift_eq_zero T p q x h, map_zero]

end OMA.P_mo_293911

open OMA.P_mo_293911

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_293911.main := by
  classical
  intro k A H _ _ _ _ _ _ _ B _ _ E _ _ gA gH T S
  have clean : ∀ q, Clean S q := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro r
      induction r using Nat.strong_induction_on with
      | h r ir =>
        intro p hr hq
        have hz := fun s hsr p hs hq => ir s hsr p hs hq
        obtain ⟨hs, _, ha⟩ := travel S q r hr hz
        have col (y : E r 0 q) : S.base.d r 0 q hr hq y = 0 := by
          let t := q + 1 - r
          have ht : t < q := by dsimp [t]; omega
          have hc := fun s (hs : s ≤ t) => ih s (lt_of_le_of_lt hs ht)
          let z := S.base.d r 0 q hr hq y
          obtain ⟨w, hw⟩ := (travel S t r hr (fun s _ p hs hq => hc t le_rfl s p hs hq)).1 r z
          have hstep : toPage S.base r t (r + 1) (by omega)
              (fun s hs _ hq => hc t le_rfl s r hs hq) w = 0 := by
            obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
            rw [toPage]
            split
            · rename_i htq
              have hk : z ∈ LinearMap.ker (S.base.d (j + 2) (j + 2) t hr htq) := by
                rw [LinearMap.mem_ker, hc t le_rfl _ _ _ _, LinearMap.zero_apply]
              calc
                _ = S.base.step (j + 2) (j + 2) t hr htq ⟨z, hk⟩ :=
                  congrArg _ (Subtype.ext hw)
                _ = 0 := S.base.step_kill_im _ _ _ _ _ _ hk
            · exact (congrArg _ hw).trans (S.base.step_hi_kill_im _ _ _ _ _ _)
          have hzpage : ∀ n (hn : r + 1 ≤ n), toPage S.base r t n (by omega)
              (fun s hs _ hq => hc t le_rfl s r hs hq) w = 0 := by
            intro n
            induction n using Nat.strong_induction_on with
            | h n inn =>
              intro hn
              by_cases he : n = r + 1
              · subst n; exact hstep
              · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
                have hp := inn (j + 2) (by omega) (by omega)
                rw [toPage]
                split
                · simp only [LinearMap.comp_apply]
                  rename_i hq
                  calc
                    _ = S.base.step (j + 2) r t (by omega) hq 0 :=
                      congrArg _ (Subtype.ext hp)
                    _ = 0 := map_zero _
                · simpa only [LinearMap.comp_apply, hp, map_zero]
          have hw0 : w = 0 := (page_inj T S t hc r) (by
            rw [map_zero]
            exact hzpage (t + r + 2) (by omega))
          change z = 0
          rw [← hw, hw0, map_zero]
        ext x
        obtain ⟨z, rfl⟩ := hs p x
        obtain ⟨n, a, b, rfl⟩ := S.base.prodE2_span p q z
        simp only [map_sum, LinearMap.zero_apply, Finset.sum_const_zero]
        apply Finset.sum_eq_zero
        intro j _
        rw [← S.base.actE_E2, ha]
        exact S.base.d_actE_eq_zero _ _ _ _ _ _ _ (col _)
  refine ⟨fun r p q => clean q r p, fun q i => edge S q (clean q) (elem T q i), ?_, ?_⟩
  · intro q y
    obtain ⟨x, hx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (edge_span T S q (clean q) y)
    exact ⟨x.support, x, hx.symm⟩
  · intro q s c h i hi
    let x := ∑ j ∈ s, Finsupp.single j (c j • (⟨1, gA.one_mem⟩ : gA.deg 0))
    have hp : rowProd T S q (clean q) 0 x = 0 := by
      have hp' := congrArg (S.base.prodE2 0 q ⟨1, gA.one_mem⟩) h
      simp only [map_sum, map_smul, map_zero] at hp'
      rw [← hp']
      simp only [x, map_sum, rowProd, Finsupp.lsum_single, LinearMap.comp_apply, map_smul]
      rfl
    have hg : S.grProj 0 q (rowLift T 0 q x) = 0 := by
      rw [row_spec T S q (clean q) 0 x, hp, map_zero]
    have hl := filt_low T S q (fun t _ => clean t) 0 q le_rfl _ ((S.grProj_ker _ _ _).1 hg)
    have hz := congrArg (fun f => f i) (lift_eq_zero T 0 q x hl)
    have hz' : c i • (⟨1, gA.one_mem⟩ : gA.deg 0) = 0 := by
      change x i = 0 at hz
      rw [show x i = c i • (⟨1, gA.one_mem⟩ : gA.deg 0) from ?_] at hz
      · exact hz
      · simp only [x, Finset.sum_apply', Finsupp.single_apply]
        rw [Finset.sum_eq_single i (fun j _ hji => if_neg hji) (fun hh => (hh hi).elim),
          if_pos rfl]
    by_contra hc
    have hh := congrArg (fun a : gA.deg 0 => (c i)⁻¹ • a) hz'
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at hh
    exact gA.one_ne_zero (congrArg Subtype.val hh)
