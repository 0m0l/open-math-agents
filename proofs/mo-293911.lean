import OMAStatements.S_mo_293911
import Mathlib

-- Problem: mo-293911
-- Upstream: https://mathoverflow.net/questions/293911
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_293911
open OMA.S_mo_293911
universe u
variable {k A H : Type u} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup H] [Module k H] [Module A H] [IsScalarTower k A H]
  {B : ℕ → Type u} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
  {E : ℕ → ℕ → ℕ → Type u} [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module k (E r p q)]
  {G : GradedAlgebra k A} {M : FilteredGradedModule G H}
  (D : HomogeneousBasis M) (S : ProductSerreSS M B E)

abbrev ZeroTo (p q r : ℕ) : Prop :=
  ∀ s (hs : 2 ≤ s) (_ : s < r) (ht : s ≤ q + 1), S.base.d s p q hs ht = 0

def Row (q : ℕ) : Prop :=
  ∀ p r (hr : 2 ≤ r) (ht : r ≤ q + 1), S.base.d r p q hr ht = 0

theorem pageSurj (p q r : ℕ) (hr : 2 ≤ r) (h : ZeroTo S p q r) :
    Function.Surjective (toPage S.base p q r hr h) := by
  induction r, hr using Nat.le_induction with
  | base => exact fun x => ⟨x, rfl⟩
  | succ r hr ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
    specialize ih (fun s hs lt ht => h s hs (by omega) ht)
    intro x
    simp only [toPage]
    split
    · rename_i ht
      obtain ⟨y, rfl⟩ := S.base.step_surj _ p q hr ht x
      obtain ⟨z, hz⟩ := ih y.val
      exact ⟨z, congrArg (S.base.step _ p q hr ht) (Subtype.ext hz)⟩
    · rename_i ht
      obtain ⟨y, rfl⟩ := S.base.step_hi_surj _ p q hr (by omega) x
      obtain ⟨z, hz⟩ := ih y
      exact ⟨z, congrArg (S.base.step_hi _ p q hr (by omega)) hz⟩

theorem pageInj (q r : ℕ) (hr : 2 ≤ r) (h : ZeroTo S 0 q r) :
    Function.Injective (toPage S.base 0 q r hr h) := by
  induction r, hr using Nat.le_induction with
  | base => exact fun _ _ e => e
  | succ r hr ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
    specialize ih (fun s hs lt ht => h s hs (by omega) ht)
    simp only [toPage]
    split
    · rename_i ht
      exact fun _ _ e => ih (congrArg Subtype.val (S.base.step_zero_inj _ q hr ht e))
    · rename_i ht
      exact fun _ _ e => ih (S.base.step_hi_zero_inj _ q hr (by omega) e)

theorem pageAct (p q r : ℕ) (hr : 2 ≤ r) (h : ZeroTo S p q r) (h₀ : ZeroTo S 0 q r)
    (a : G.deg p) (b : B q) :
    toPage S.base p q r hr h (S.base.prodE2 p q a b) =
    S.base.actE r p q a (toPage S.base 0 q r hr h₀ (S.base.prodE2 0 q ⟨1,G.one_mem⟩ b)) := by
  induction r, hr using Nat.le_induction with
  | base => exact (S.base.actE_E2 p q a b).symm
  | succ r hr ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
    specialize ih (fun s hs lt ht => h s hs (by omega) ht) (fun s hs lt ht => h₀ s hs (by omega) ht)
    unfold toPage
    split
    · rename_i ht
      simp only [LinearMap.comp_apply]
      rw [← S.base.step_actE]
      exact congrArg (S.base.step _ p q hr ht) (Subtype.ext ih)
    · simp only [LinearMap.comp_apply, ih, S.base.step_hi_actE]

theorem combine {I J R V : Type*} [AddCommMonoid R] [AddCommMonoid V]
    (f : I → R →+ V) (t : Finset J) (v : J → V)
    (hv : ∀ j ∈ t, ∃ (s : Finset I) (a : I → R), v j = ∑ i ∈ s, f i (a i)) :
    ∃ (s : Finset I) (a : I → R), ∑ j ∈ t, v j = ∑ i ∈ s, f i (a i) := by
  classical
  choose! s a ha using hv
  refine ⟨t.biUnion s, fun i => ∑ j ∈ t, if i ∈ s j then a j i else 0, ?_⟩
  simp only [map_sum]
  rw [Finset.sum_comm (s := t.biUnion s)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ha j hj]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_biUnion_of_mem s hj) ?_)
  · exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
  · intro i _ hi
    rw [if_neg hi, map_zero]

abbrev Idx (q : ℕ) := {i : D.ι // D.bdeg i = q}

def low (q : ℕ) := Submodule.span A (D.elem '' {i | D.bdeg i < q})

theorem independent (q : ℕ) (s : Finset (Idx D q)) (a : Idx D q → A)
    (h : ∑ i ∈ s, a i • D.elem i.val ∈ low D q) : ∀ i ∈ s, a i = 0 := by
  have li : LinearIndependent A D.elem := linearIndependent_iff'.mpr D.linIndep
  have hd := li.disjoint_span_image (s := {i | D.bdeg i < q}) (t := {i | D.bdeg i = q})
    (Set.disjoint_left.mpr fun _ hl he => (ne_of_lt hl) he)
  apply linearIndependent_iff'.mp (li.comp (fun i : Idx D q => i.val) Subtype.val_injective) s a
  apply Submodule.disjoint_def.mp hd _ h
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,i.property,rfl⟩)

theorem Row.z {S : ProductSerreSS M B E} {q : ℕ} (h : Row S q) (p r : ℕ) :
    ZeroTo S p q r := fun s hs _ ht => h p s hs ht

noncomputable def edgeIso (q : ℕ) (h : Row S q) : B q ≃ₗ[k] E (q+2) 0 q :=
  LinearEquiv.ofBijective ((toPage S.base 0 q (q+2) (by omega) (h.z 0 _)).comp
    (S.base.prodE2 0 q ⟨1,G.one_mem⟩))
    (by
      have hb : Function.Bijective (toPage S.base 0 q (q+2) (by omega) (h.z 0 _)) :=
        ⟨pageInj S q (q+2) (by omega) (h.z 0 _),
         pageSurj S 0 q (q+2) (by omega) (h.z 0 _)⟩
      exact hb.comp (S.base.prodE2_zero_bijective q))

def liftElem (q : ℕ) (i : Idx D q) : M.F 0 q :=
  ⟨D.elem i.val, by rw [M.F_zero]; simpa only [i.property] using D.elem_mem i.val⟩

noncomputable def edge (q : ℕ) (h : Row S q) (i : Idx D q) : B q :=
  (edgeIso S q h).symm (S.grProj 0 q (liftElem D q i))

theorem edgeSpan (q : ℕ) (h : Row S q) (y : B q) :
    ∃ (s : Finset (Idx D q)) (c : Idx D q → k), y = ∑ i ∈ s, c i • edge D S q h i := by
  classical
  obtain ⟨x, hx⟩ := S.grProj_surj 0 q (edgeIso S q h y)
  obtain ⟨t,a,ha,he⟩ := D.span_deg q x.val (M.F_le_deg 0 q x.property)
  have hm (j : D.ι) (hj : j ∈ t) : a j • D.elem j ∈ M.F (q - D.bdeg j) q := by
    have hu := M.F_smul (ha j hj).2 (show D.elem j ∈ M.F 0 (D.bdeg j) by
      rw [M.F_zero]; exact D.elem_mem j)
    rwa [Nat.add_zero, Nat.add_sub_of_le (ha j hj).1] at hu
  have anti : Antitone (fun p => M.F p q) := antitone_nat_of_succ_le fun p => M.F_antitone p q
  let v : D.ι → M.F 0 q := fun j => if hj : j ∈ t then
    ⟨a j • D.elem j, anti (Nat.zero_le _) (hm j hj)⟩ else 0
  have hv (j) (hj : j ∈ t) : (v j).val = a j • D.elem j := by simp [v,hj]
  have ex : x = ∑ j ∈ t, v j := by
    apply Subtype.ext
    rw [Submodule.coe_sum, he]
    exact Finset.sum_congr rfl fun j hj => (hv j hj).symm
  let L := (edgeIso S q h).symm.toLinearMap.comp (S.grProj 0 q)
  have ey : y = L x := by change y = (edgeIso S q h).symm _; rw [hx]; simp
  rw [ey, ex, map_sum]
  apply combine (fun i => (LinearMap.id.smulRight (edge D S q h i) : k →ₗ[k] B q).toAddMonoidHom) t
    (fun j => L (v j))
  intro j hj
  by_cases e : D.bdeg j = q
  · have ha' := (ha j hj).2
    rw [e, Nat.sub_self] at ha'
    obtain ⟨c,hc⟩ := G.connected _ ha'
    have ev : v j = c • liftElem D q ⟨j,e⟩ := by
      apply Subtype.ext
      rw [hv j hj, hc, algebraMap_smul]
      rfl
    refine ⟨{⟨j,e⟩}, fun _ => c, ?_⟩
    rw [Finset.sum_singleton, ev, map_smul]
    rfl
  · have lt := (ha j hj).1
    have ez := (S.grProj_ker 0 q (v j)).mpr (by
      rw [hv j hj]; exact anti (show 1 ≤ q - D.bdeg j by omega) (hm j hj))
    refine ⟨∅, fun _ => 0, ?_⟩
    simp [L, ez]

theorem prodSpan (p q : ℕ) (h : Row S q) (z : E 2 p q) :
    ∃ (s : Finset (Idx D q)) (a : Idx D q → G.deg p),
      z = ∑ i ∈ s, S.base.prodE2 p q (a i) (edge D S q h i) := by
  obtain ⟨n,a,b,rfl⟩ := S.base.prodE2_span p q z
  apply combine (fun i => ((S.base.prodE2 p q).flip (edge D S q h i)).toAddMonoidHom)
    Finset.univ (fun j => S.base.prodE2 p q (a j) (b j))
  intro j _
  obtain ⟨s,c,e⟩ := edgeSpan D S q h (b j)
  refine ⟨s, fun i => c i • a j, ?_⟩
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change _ = S.base.prodE2 p q (c i • a j) _
    rw [map_smul, map_smul]; rfl

def term (p q : ℕ) (a : G.deg p) (i : Idx D q) : M.F p (q+p) :=
  ⟨a.val • D.elem i.val, M.F_smul a.property (liftElem D q i).property⟩

theorem project (p q : ℕ) (h : Row S q) (s : Finset (Idx D q)) (a : Idx D q → G.deg p) :
    S.grProj p q (∑ i ∈ s, term D p q (a i) i) =
    toPage S.base p q (q+p+2) (by omega) (h.z p _)
      (∑ i ∈ s, S.base.prodE2 p q (a i) (edge D S q h i)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply S.grProj_prod p q (a i) (liftElem D q i) _ (h.z 0 _) (h.z p _)
  exact ((edgeIso S q h).apply_symm_apply _).symm

theorem deeper (p q : ℕ) (rows : ∀ t < q, Row S t) (x : H)
    (hx : x ∈ M.F (p+1) (q+p)) : x ∈ low D q := by
  induction q generalizing p x with
  | zero =>
    rw [Nat.zero_add] at hx
    rw [M.F_top_bot p x hx]
    exact Submodule.zero_mem _
  | succ q ih =>
    rw [Nat.succ_add] at hx
    let u : M.F (p+1) (q+(p+1)) := ⟨x,hx⟩
    have h := rows q (by omega)
    obtain ⟨z,hz⟩ := pageSurj S (p+1) q (q+(p+1)+2) (by omega) (h.z _ _) (S.grProj _ _ u)
    obtain ⟨s,a,rfl⟩ := prodSpan D S (p+1) q h z
    let v := ∑ i ∈ s, term D (p+1) q (a i) i
    have hk := (S.grProj_ker (p+1) q (u-v)).mp (by
      rw [map_sub, sub_eq_zero, ← hz]; exact (project D S _ _ h s a).symm)
    have hl := ih (p+1) (fun t ht => rows t (by omega)) (x-v.val) hk
    have inc : low D q ≤ low D (q+1) :=
      Submodule.span_mono (Set.image_mono fun i (hi : D.bdeg i < q) => Nat.lt_succ_of_lt hi)
    have hv : v.val ∈ low D (q+1) := by
      unfold v
      rw [Submodule.coe_sum]
      exact Submodule.sum_mem _ fun i _ => (low D (q+1)).smul_mem (a i).val
        (Submodule.subset_span ⟨i.val, Nat.lt_succ_of_le i.property.le, rfl⟩)
    exact (sub_add_cancel x v.val) ▸ (low D (q+1)).add_mem (inc hl) hv

include D in
theorem stable (p q : ℕ) (rows : ∀ t ≤ q, Row S t) (z : E 2 p q)
    (hz : toPage S.base p q (q+p+2) (by omega) ((rows q le_rfl).z p _) z = 0) : z = 0 := by
  have h := rows q le_rfl
  obtain ⟨s,a,rfl⟩ := prodSpan D S p q h z
  rw [← project D S p q h s a] at hz
  have hl := deeper D S p q (fun t ht => rows t ht.le) _ ((S.grProj_ker p q _).mp hz)
  rw [Submodule.coe_sum] at hl
  have ha := independent D q s (fun i => (a i).val) hl
  apply Finset.sum_eq_zero
  intro i hi
  rw [show a i = 0 from Subtype.ext (ha i hi), map_zero]
  rfl

theorem persistZero (p q : ℕ) (h : Row S q) (z : E 2 p q) (r : ℕ) (hr : 2 ≤ r)
    (hz : toPage S.base p q r hr (h.z p _) z = 0) (n : ℕ) (hn : r ≤ n) :
    toPage S.base p q n (by omega) (h.z p _) z = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact hz
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (hr.trans hn)
    simp only [toPage]
    split <;> simp only [LinearMap.comp_apply, ih, map_zero]

include D in
theorem column (q : ℕ) (rows : ∀ t < q, Row S t) (r : ℕ) (hr : 2 ≤ r) (ht : r ≤ q+1)
    (y : E r 0 q) : S.base.d r 0 q hr ht y = 0 := by
  let t := q+1-r
  have h := rows t (by unfold t; omega)
  obtain ⟨z,hz⟩ := pageSurj S r t r hr (h.z r _) (S.base.d r 0 q hr ht y)
  have hk : toPage S.base r t (r+1) (by omega) (h.z r _) z = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp only [toPage]
    split
    · rename_i hn
      have hy : S.base.d (m+2) 0 q hr ht y ∈ LinearMap.ker (S.base.d (m+2) (m+2) t hr hn) := by
        rw [h _ _ hr hn]; simp
      exact (congrArg (S.base.step _ _ _ hr hn) (Subtype.ext hz)).trans
        (S.base.step_kill_im _ q hr ht y hn hy)
    · rename_i hn
      exact (congrArg (S.base.step_hi _ _ _ hr (lt_of_not_ge hn)) hz).trans
        (S.base.step_hi_kill_im _ q hr ht y (lt_of_not_ge hn))
  have ez := stable D S r t (fun i hi => rows i (by unfold t at hi; omega)) z
    (persistZero S r t h z (r+1) (by omega) hk (t+r+2) (by omega))
  rw [← hz, ez, map_zero]

include D in
theorem collapse (q : ℕ) : Row S q := by
  induction q using Nat.strong_induction_on with
  | h q rows =>
    intro p r hr ht
    induction r using Nat.strong_induction_on generalizing p with
    | h r ih =>
      have hz (j : ℕ) : ZeroTo S j q r := by
        intro s hs lt hs'
        exact ih s lt j hs hs'
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := pageSurj S p q r hr (hz p) x
      obtain ⟨n,a,b,rfl⟩ := S.base.prodE2_span p q z
      rw [map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [pageAct S p q r hr (hz p) (hz 0)]
      exact S.base.d_actE_eq_zero r p q hr ht _ _ (column D S q rows r hr ht _)

theorem edgeIndependent (q : ℕ) (rows : ∀ t, Row S t) (s : Finset (Idx D q))
    (c : Idx D q → k) (hc : ∑ i ∈ s, c i • edge D S q (rows q) i = 0) :
    ∀ i ∈ s, c i = 0 := by
  have he : S.grProj 0 q (∑ i ∈ s, c i • liftElem D q i) = 0 := by
    apply (edgeIso S q (rows q)).symm.injective
    simp only [map_sum, map_smul, map_zero]
    exact hc
  have hl := deeper D S 0 q (fun t _ => rows t) _ ((S.grProj_ker 0 q _).mp he)
  rw [Submodule.coe_sum] at hl
  have ha : ∑ i ∈ s, algebraMap k A (c i) • D.elem i.val ∈ low D q := by
    simp only [algebraMap_smul]
    exact hl
  intro i hi
  have : Nontrivial A := ⟨⟨1,0,G.one_ne_zero⟩⟩
  exact (algebraMap k A).injective ((independent D q s _ ha i hi).trans (map_zero _).symm)

end OMA.Aux_mo_293911

open OMA.Aux_mo_293911 in
theorem OMA.solution : type_of% @OMA.S_mo_293911.main := by
  intro k A H _ _ _ _ _ _ _ B _ _ E _ _ G M D S
  exact ⟨fun r p q hr ht => collapse D S q p r hr ht,
    fun q => edge D S q (collapse D S q),
    fun q => edgeSpan D S q (collapse D S q),
    fun q => edgeIndependent D S q (collapse D S)⟩
