import OMAStatements.S_mo_281247
import Mathlib
open Function Filter Set Metric Topology OMA.S_mo_281247
open scoped Classical unitInterval
namespace OMA_Helpers
universe u
variable {B E : Type u} [MetricSpace B] [TopologicalSpace E] {p : E → B}

noncomputable section
abbrev Z (B : Type u) [MetricSpace B] := C(I,B) × I

structure Patch (p : E → B) where
  U : Set B
  m : model p U
  f : C(Z B, ℝ)
  good : ∀ (z : Z B) (t : I), z.2 ≤ t → t.val ≤ f z → z.1 t ∈ U

lemma patches [SecondCountableTopology B] [Nonempty B] (h : localModel p) :
    ∃ D : ℕ → Patch p, ∀ z : Z B, ∃ n, z.2.val < (D n).f z := by
  have aux (w : Z B) : ∃ d : Patch p, w.2.val < d.f w := by
    obtain ⟨U,hw,ho,hm⟩ := h (w.1 w.2)
    have hc : Continuous (fun z : Z B => z.1 z.2) := by fun_prop
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (ho.preimage hc) w hw
    refine ⟨⟨U,hm,⟨fun z => z.2.val + (r/2 - dist z w), by fun_prop⟩, ?_⟩, ?_⟩
    · intro z t ht he
      change t.val ≤ z.2.val + (r/2 - dist z w) at he
      change z.2.val ≤ t.val at ht
      apply hb (show (z.1,t) ∈ ball w r from ?_)
      rw [mem_ball]
      apply lt_of_le_of_lt (dist_triangle _ z _)
      have hd : dist (z.1,t) z = t.val - z.2.val := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq,
          Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht)]
      rw [hd]
      linarith
    · change w.2.val < w.2.val + (r/2 - dist w w)
      rw [dist_self]
      linarith
  choose d hd using aux
  let V := fun w => {z : Z B | z.2.val < (d w).f z}
  have hv (w) : IsOpen (V w) := isOpen_lt (by fun_prop) (d w).f.continuous
  let : Nonempty (Z B) := ⟨(ContinuousMap.const I (Classical.arbitrary B),0)⟩
  obtain ⟨a,ha⟩ := isLindelof_univ.indexed_countable_subcover V hv
    (fun z _ => mem_iUnion.mpr ⟨z,hd z⟩)
  exact ⟨fun n => d (a n), fun z => mem_iUnion.mp (ha (mem_univ z))⟩

variable {Y : Type u} [TopologicalSpace Y] {H : C(Y,C(I,B))} {t : C(Y,I)}

structure Stage (p : E → B) (H : C(Y,C(I,B))) (t : C(Y,I)) where
  s : C(Y,I)
  e : C(Y,E)
  le : ∀ y, s y ≤ t y
  lift : ∀ y, p (e y) = H y (s y)

def posn (A : Stage p H t) : C(Y,Z B) := ⟨fun y => (H y,A.s y), by fun_prop⟩

lemma advance (d : Patch p) (A : Stage p H t) :
    ∃ R : Stage p H t, ∀ y, A.s y ≤ R.s y ∧
      (R.s y = t y ∨ d.f (posn A y) ≤ (R.s y).val) ∧
      (H y (R.s y) = H y (A.s y) → R.e y = A.e y) := by
  obtain ⟨T,hc,hl,hi⟩ := d.m
  let f := d.f.comp (posn A)
  let r : C(Y,I) := ⟨fun y => ⟨min (t y).val (max (A.s y).val (f y)),
    le_min (t y).property.1 (le_max_of_le_left (A.s y).property.1),
    (min_le_left _ _).trans (t y).property.2⟩, by fun_prop⟩
  have hr (y) : A.s y ≤ r y := show (A.s y).val ≤ (r y).val from le_min (show (A.s y).val ≤ (t y).val from A.le y) (le_max_left _ _ : (A.s y).val ≤ max _ (f y))
  have hs (y) (h : f y ≤ (A.s y).val) : r y = A.s y := by
    apply Subtype.ext
    exact (min_eq_right (show max (A.s y).val (f y) ≤ (t y).val by
      rw [max_eq_left h]; exact A.le y)).trans (max_eq_left h)
  have hu (y) (h : (A.s y).val ≤ f y) :
      p (A.e y) ∈ d.U ∧ H y (r y) ∈ d.U := by
    rw [A.lift]
    exact ⟨d.good (posn A y) _ le_rfl h, d.good (posn A y) _ (hr y)
      ((min_le_right _ _).trans (max_eq_right h).le)⟩
  let e := fun y => if (A.s y).val ≤ f y then T (A.e y,H y (r y)) else A.e y
  have he (y) (h : H y (r y) = H y (A.s y)) : e y = A.e y := by
    unfold e
    split
    · rename_i hy
      rw [h, ← A.lift, hi _ (hu y hy).1]
    · rfl
  have ce : Continuous e := by
    refine continuous_if_le (by fun_prop) f.continuous ?_ A.e.continuous.continuousOn ?_
    · exact hc.comp (show Continuous (fun y => (A.e y,H y (r y))) by fun_prop).continuousOn
        (fun y h => hu y h)
    · intro y h
      rw [hs y h.ge, ← A.lift, hi _ (hu y h.le).1]
  refine ⟨⟨r,⟨e,ce⟩,fun y => show (r y).val ≤ (t y).val from min_le_left _ _, ?_⟩, ?_⟩
  · intro y
    change p (e y) = _
    unfold e
    split
    · rename_i h
      exact hl _ _ (hu y h).1 (hu y h).2
    · rename_i h
      rw [hs y (not_le.mp h).le, A.lift]
  · intro y
    refine ⟨hr y, ?_, he y⟩
    rcases le_total (t y).val (max (A.s y).val (f y)) with h|h
    · exact Or.inl (Subtype.ext (min_eq_left h))
    · exact Or.inr (le_min ((le_max_right _ _).trans h) (le_max_right _ _))

lemma finishStages [SecondCountableTopology B] [Nonempty B] (h : localModel p)
    (A : Stage p H t) :
    ∃ F : C(Y,E), (∀ y, p (F y) = H y (t y)) ∧
      ∀ y, (∀ s : I, s ≤ t y → H y s = H y 0) → F y = A.e y := by
  obtain ⟨D,hD⟩ := patches h
  choose step hs using (fun n (R : Stage p H t) => advance (D (Nat.unpair n).2) R)
  let R : ℕ → Stage p H t := Nat.rec A step
  have move (n : ℕ) (y : Y) := hs n (R n) y
  have mono (y : Y) : Monotone (fun n => (R n).s y) :=
    monotone_nat_of_le_succ (fun n => (move n y).1)
  have doneAt (y : Y) : ∃ n, ∀ᶠ x in 𝓝 y, (R n).s x = t x := by
    let a := ⨆ n, (R n).s y
    obtain ⟨i,hi⟩ := hD (H y,a)
    have ht : Tendsto (fun n => posn (R n) y) atTop (𝓝 (H y,a)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_atTop_iSup (mono y))
    have ev := ((D i).f.continuous.continuousAt.tendsto.comp ht).eventually
      (lt_mem_nhds hi)
    obtain ⟨m,hm⟩ := eventually_atTop.1 ev
    let k := Nat.pair m i
    have hk : a.val < (D i).f (posn (R k) y) := hm k (Nat.left_le_pair m i)
    have bound : ((R (k+1)).s y).val ≤ a.val :=
      show (R (k+1)).s y ≤ a from le_iSup (fun n => (R n).s y) (k+1)
    refine ⟨k+1, ?_⟩
    have hc : Continuous (fun x => ((R (k+1)).s x).val) := by fun_prop
    filter_upwards [isOpen_lt hc ((D i).f.comp (posn (R k))).continuous |>.mem_nhds
      (show ((R (k+1)).s y).val < (D i).f (posn (R k) y) from bound.trans_lt hk)] with x hx
    have hx' : ((R (k+1)).s x).val < (D i).f (posn (R k) x) := hx
    apply (move k x).2.1.resolve_right
    rw [show (Nat.unpair k).2 = i by simp [k]]
    exact hx'.not_ge
  choose N hN using doneAt
  have stable (x : Y) (n m : ℕ) (hn : (R n).s x = t x) (le : n ≤ m) :
      (R m).e x = (R n).e x := by
    induction m, le using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have eq (j) (hj : n ≤ j) : (R j).s x = t x :=
        le_antisymm ((R j).le x) (hn ▸ mono x hj : t x ≤ (R j).s x)
      exact ((move m x).2.2 (congrArg (H x)
        ((eq (m+1) (by omega)).trans (eq m hm).symm))).trans ih
  let F := fun x => (R (N x)).e x
  have cF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    apply (R (N y)).e.continuous.continuousAt.congr
    filter_upwards [hN y] with x hx
    rcases le_total (N x) (N y) with l|l
    · exact stable x _ _ (hN x).self_of_nhds l
    · exact (stable x _ _ hx l).symm
  refine ⟨⟨F,cF⟩,fun y => ((R (N y)).lift y).trans
    (congrArg (H y) (hN y).self_of_nhds), ?_⟩
  intro y hy
  suffices ∀ n, (R n).e y = A.e y from this (N y)
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ((move n y).2.2 ((hy _ ((R (n+1)).le y)).trans
      (hy _ ((R n).le y)).symm)).trans ih

lemma regular [SecondCountableTopology B] (h : localModel p) : regularLifts p := by
  intro X _ H g hg
  cases isEmpty_or_nonempty B with
  | inl he =>
    exact ⟨⟨fun z => g z.1, by fun_prop⟩,fun _ => rfl,
      fun x => isEmptyElim (H x 0),fun _ _ _ => rfl⟩
  | inr he =>
    let K : C(X × I,C(I,B)) := ⟨fun z => H z.1, by fun_prop⟩
    let t : C(X × I,I) := ⟨Prod.snd, continuous_snd⟩
    let A : Stage p K t := ⟨ContinuousMap.const _ 0, ⟨fun z => g z.1, by fun_prop⟩,
      fun z => (z.2).property.1, fun z => hg z.1⟩
    obtain ⟨F,hF,hg'⟩ := finishStages h A
    refine ⟨F,fun x => hg' (x,0) ?_,fun x s => hF (x,s),fun x hx s => hg' (x,s) (fun u _ => hx u)⟩
    intro u hu
    exact congrArg (H x) (le_antisymm hu u.property.1)

lemma speed (c : C(Y × I,B)) (d : C(Y,I))
    (h : ∀ y, d y = 0 → ∀ s, c (y,s) = c (y,0)) :
    ∃ H : C(Y,C(I,B)), ∀ y, H y 0 = c (y,0) ∧ H y (d y) = c (y,1) := by
  let f := fun z : Y × I => projIcc (0:ℝ) 1 zero_le_one (z.2.val / (d z.1).val)
  let F := fun z : Y × I => c (z.1,f z)
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : d z.1 = 0
    · rw [ContinuousAt, tendsto_def]
      intro s hs
      obtain ⟨w,hw,ho,hm⟩ := _root_.mem_nhds_iff.mp hs
      have sub : ({z.1} : Set Y) ×ˢ (univ : Set I) ⊆ c ⁻¹' w := by
        rintro ⟨y,t⟩ ⟨hy,_⟩
        change y = z.1 at hy
        subst y
        change c (z.1,t) ∈ w
        rwa [(h _ hz t).trans (h _ hz (f z)).symm]
      obtain ⟨u,v,hu,_,ha,hb,hsu⟩ := generalized_tube_lemma isCompact_singleton
        isCompact_univ (ho.preimage c.continuous) sub
      exact mem_of_superset ((hu.preimage continuous_fst).mem_nhds (ha (mem_singleton _)))
        (fun x hx => hw (hsu (show (x.1,f x) ∈ u ×ˢ v from ⟨hx,hb (mem_univ _)⟩)))
    · have hn : (d z.1).val ≠ 0 := fun he => hz (Subtype.ext he)
      have cf : ContinuousAt f z := continuous_projIcc.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) hn)
      exact c.continuous.continuousAt.comp (continuousAt_fst.prodMk_nhds cf)
  refine ⟨(⟨F,hc⟩ : C(Y × I,B)).curry, fun y => ?_⟩
  change c (y,f (y,0)) = _ ∧ c (y,f (y,d y)) = _
  constructor
  · have eq : f (y,0) = 0 := by
      apply Subtype.ext
      simp [f]
    rw [eq]
  · by_cases hy : d y = 0
    · exact (h y hy _).trans (h y hy _).symm
    have hn : (d y).val ≠ 0 := fun he => hy (Subtype.ext he)
    have eq : f (y,d y) = 1 := by
      apply Subtype.ext
      simp [f,div_self hn]
    rw [eq]

lemma converse (hp : Continuous p) (paths : localPaths B) (h : hurewicz p) :
    localModel p := by
  intro b
  obtain ⟨U,hb,ho,c,hc,hd⟩ := paths b
  refine ⟨U,hb,ho,?_⟩
  let S := (p ⁻¹' U) ×ˢ U
  let g : C(S,E) := ⟨fun y => y.val.1, by fun_prop⟩
  let a : C(S,U) := ⟨fun y => ⟨p y.val.1,y.property.1⟩, by fun_prop⟩
  let q : C(S,U) := ⟨fun y => ⟨y.val.2,y.property.2⟩, by fun_prop⟩
  let d : C(S,I) := ⟨fun y => ⟨min (dist (a y) (q y)) 1,
    le_min dist_nonneg zero_le_one,min_le_right _ _⟩, by fun_prop⟩
  have dz (y : S) : d y = 0 ↔ a y = q y := by
    rw [Subtype.ext_iff]
    change min (dist (a y) (q y)) 1 = (0:ℝ) ↔ _
    constructor
    · intro he
      by_contra hn
      exact (lt_min (dist_pos.mpr hn) zero_lt_one).ne' he
    · intro he
      simp [he]
  let C' : C(S × I,B) := ⟨fun z => c ((a z.1,q z.1),z.2), by fun_prop⟩
  obtain ⟨H,hH⟩ := speed C' d (by
    intro y hy s
    change c ((a y,q y),s) = c ((a y,q y),0)
    rw [(dz y).mp hy,hd,hd])
  obtain ⟨F,hF,hpF⟩ := h S H g (fun y =>
    ((hH y).1.trans (hc (a y) (q y)).1).symm)
  let T := fun z : E × B => if hz : z ∈ S then F (⟨z,hz⟩,d ⟨z,hz⟩) else z.1
  refine ⟨T,continuousOn_iff_continuous_domRestrict.mpr ?_,?_,?_⟩
  · have eq : S.domRestrict T = fun y => F (y,d y) := by
      funext y
      change T y.val = _
      simp [T,y.property]
    rw [eq]
    fun_prop
  · intro e x he hx
    let y : S := ⟨(e,x),he,hx⟩
    rw [show T (e,x) = F (y,d y) from dif_pos y.property,hpF,(hH y).2]
    exact (hc (a y) (q y)).2
  · intro e he
    let y : S := ⟨(e,p e),he,he⟩
    rw [show T (e,p e) = F (y,d y) from dif_pos y.property,(dz y).mpr rfl,hF]
    rfl

lemma circle : Continuous Circle.exp ∧ hurewicz Circle.exp ∧ ¬ model Circle.exp univ := by
  have cov := Circle.isCoveringMap_exp
  refine ⟨cov.continuous,?_,?_⟩
  · intro X _ H g hg
    let K : C(I × X,Circle) := ⟨fun z => H z.2 z.1, by fun_prop⟩
    have hK : ∀ x, K (0,x) = Circle.exp (g x) := fun x => (hg x).symm
    let L := cov.liftHomotopy K g hK
    refine ⟨⟨fun z => L (z.2,z.1), by fun_prop⟩,cov.liftHomotopy_zero K g hK,?_⟩
    intro x s
    exact congrFun (cov.liftHomotopy_lifts K g hK) (s,x)
  · rintro ⟨T,hc,hl,hi⟩
    have ct : Continuous T := by simpa using hc
    let f := fun x : ℝ => T (0,Circle.exp x)
    have cf : Continuous f := ct.comp (continuous_const.prodMk cov.continuous)
    have eq : f = id := cov.eq_of_comp_eq cf continuous_id
      (funext fun x => hl 0 _ (mem_univ _) (mem_univ _)) 0 (hi 0 (mem_univ _))
    have per : Circle.exp (2 * Real.pi) = Circle.exp 0 :=
      Circle.exp_eq_exp.mpr ⟨1,by simp⟩
    have bad : f (2 * Real.pi) = f 0 := by unfold f; rw [per]
    rw [eq,id_eq,id_eq] at bad
    exact (by positivity : 0 < 2 * Real.pi).ne' bad

end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_281247.main := by
  refine ⟨?_,OMA_Helpers.circle⟩
  intro B E _ _ _ p hp
  refine ⟨OMA_Helpers.regular,fun paths => ⟨OMA_Helpers.converse hp paths,?_⟩⟩
  intro h X _ H g hg
  obtain ⟨F,hF,hl,_⟩ := OMA_Helpers.regular h X H g hg
  exact ⟨F,hF,hl⟩
