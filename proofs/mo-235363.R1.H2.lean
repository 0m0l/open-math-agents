import OMAReductions.R_mo_235363_R1

noncomputable section

namespace Ranks

open OMA.S_mo_235363 CantorBendixson Set Topology

/-- A clopen copy of the space of finite descending paths from t,
with infinitely many copies of each available next edge. Each node
is the center of its cylinder. The next cylinders accumulate on that
center. Only the needed cylinder properties are recorded. -/
structure Cylinders (X : Type) [TopologicalSpace X] (t : Root) where
  node : ℕ → X → Set X → Prop
  root : ∃ x U, node t.i x U
  openAt : ∀ i x U, node i x U → U ∈ 𝓝 x
  cover : ∀ i x U, node i x U → ∀ y ∈ U, y ≠ x →
    ∃ j, t.r j i ∧ ∃ z V, node j z V ∧ y ∈ V
  copies : ∀ i x U, node i x U → ∀ j, t.r j i →
    ∀ V ∈ 𝓝 x, ∃ z ∈ V, z ≠ x ∧ ∃ W, node j z W

variable {X : Type} [TopologicalSpace X]
abbrev D (X : Type) [TopologicalSpace X] (a : Ordinal.{0}) :=
  iteratedDerivedSet (univ : Set X) a

variable {t : Root} (C : Cylinders X t)

lemma excludes {A : Set X} (hp : Perfect A) {i : ℕ} (hi : Acc t.r i) :
    ∀ x U, C.node i x U → ∀ y ∈ U, y ∉ A := by
  induction hi with
  | intro i f ih =>
    intro x U hu
    have hh : ∀ y ∈ U, y ≠ x → y ∉ A := by
      intro y hy hn
      obtain ⟨j,hj,z,V,hz,hv⟩ := C.cover i x U hu y hy hn
      exact ih j hj z V hz y hv
    intro y hy hA
    by_cases h : y = x
    · subst y
      obtain ⟨w,⟨hw,hwa⟩,hne⟩ := preperfect_iff_nhds.mp hp.acc x hA U (C.openAt _ _ _ hu)
      exact hh w hw hne hwa
    exact hh y hy h hA

lemma survives (a : Ordinal.{0}) :
    ∀ i (hi : Acc t.r i), a ≤ hi.rank → ∀ x U, C.node i x U → x ∈ D X a := by
  induction a using Ordinal.limitRecOn with
  | zero => simp [D]
  | add_one a ih =>
    intro i hi h x U hx
    have hr : a < hi.rank := Order.succ_le_iff.mp h
    have ex : ∃ j, ∃ hj : t.r j i, a ≤ (hi.inv hj).rank := by
      by_contra! hno
      apply hr.not_ge
      rw [hi.rank_eq]
      exact Ordinal.iSup_le fun j => Order.succ_le_iff.mpr (hno _ j.property)
    obtain ⟨j,hj,hja⟩ := ex
    rw [D,iteratedDerivedSet_succ]
    refine ⟨accPt_iff_nhds.mpr ?_,ih i hi hr.le x U hx⟩
    intro V hv
    obtain ⟨z,hz,hne,W,hw⟩ := C.copies _ _ _ hx _ hj V hv
    exact ⟨z,⟨hz,ih _ _ hja _ _ hw⟩,hne⟩
  | limit a ha ih =>
    intro i hi h x U hx
    rw [D,iteratedDerivedSet_limit ha]
    exact mem_iInter.mpr fun b => ih _ b.property i hi (b.property.le.trans h) x U hx

lemma lower (h : ∀ t, Nonempty (Cylinders X t)) (a : Ordinal.{0}) (ha : Perfect (D X a)) :
    CK ≤ a := by
  apply Ordinal.iSup_le
  intro u
  obtain ⟨B⟩ := h u
  obtain ⟨x,U,hx⟩ := B.root
  refine Order.succ_le_iff.mpr (lt_of_not_ge ?_)
  intro hle
  exact excludes B ha u.acc x U hx x (mem_of_mem_nhds (B.openAt _ _ _ hx))
    (survives B _ _ u.acc hle _ _ hx)

open Filter

def vertex {p : Path} (h : Valid t p) : paths t :=
  ⟨bits p, p, h, rfl⟩

lemma tailValid {p q : Path} (h : Valid t (p ++ q)) : Valid t q := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    cases h with
    | extend _ hp _ => exact ih hp

lemma child {p q : Path} (h : Valid t q) (hs : p <:+ q) (hne : q ≠ p) :
    ∃ j m, t.r j (label t p) ∧ (j,m)::p <:+ q := by
  obtain ⟨w,rfl⟩ := hs
  induction w with
  | nil => exact (hne rfl).elim
  | cons a w ih =>
    cases w with
    | nil =>
      cases h with
      | extend m _ hr => exact ⟨_,m,hr,List.suffix_rfl⟩
    | cons b w =>
      have hh : Valid t ((b::w) ++ p) := tailValid (p := [a]) h
      obtain ⟨j,m,hj,hs⟩ := ih hh (by
        intro he
        have hle := congrArg List.length he
        simp at hle
        omega)
      exact ⟨j,m,hj,hs.trans (List.suffix_cons _ _)⟩

lemma distinct {p : Path} (h : Valid t p) {j : ℕ} (hj : t.r j (label t p)) (m : ℕ) :
    vertex (h.extend m hj) ≠ vertex h := by
  intro he
  have hh : bits ((j,m)::p) ((j,m)::p) = bits p ((j,m)::p) :=
    congrFun (congrArg Subtype.val he) _
  have hs : (j,m)::p <:+ p := by simpa [bits] using hh
  have hle := hs.length_le
  simp at hle

lemma converge {p : Path} (h : Valid t p) {j : ℕ} (hj : t.r j (label t p)) :
    Tendsto (fun m => vertex (h.extend m hj)) atTop (𝓝 (vertex h)) := by
  rw [tendsto_subtype_rng,tendsto_pi_nhds]
  intro q
  apply tendsto_const_nhds.congr'
  have hn : ∀ᶠ m : ℕ in atTop, q ≠ (j,m)::p := by
    cases q with
    | nil => simp
    | cons a qs =>
      filter_upwards [eventually_gt_atTop a.2] with m hm
      intro he
      have hh : a = (j,m) := (List.cons.inj he).1
      exact hm.ne (congrArg Prod.snd hh)
  filter_upwards [hn] with m hm
  change bits p q = bits ((j,m)::p) q
  simp [bits,List.suffix_cons_iff,hm]

def shell (f : paths t → Space) (p : Path) : Set Space :=
  f '' {y : paths t | y.val p = true}

lemma family (hc : Coding) (u : Root) : Nonempty (Cylinders Space u) := by
  obtain ⟨f,hf⟩ := hc u
  let node := fun (i : ℕ) (x : Space) (U : Set Space) =>
    ∃ p, ∃ h : Valid u p, i = label u p ∧ x = f (vertex h) ∧ U = shell f p
  refine ⟨⟨node,⟨_,_,[],.nil,rfl,rfl,rfl⟩,?_,?_,?_⟩⟩
  · rintro _ _ _ ⟨p,h,rfl,rfl,rfl⟩
    have ho : IsOpen {y : paths u | y.val p = true} :=
      (isOpen_discrete ({true} : Set Bool)).preimage
        (show Continuous (fun y : paths u => y.val p) from
          (continuous_apply (A := fun _ : Path => Bool) p).comp continuous_subtype_val)
    exact (hf.isOpenMap _ ho).mem_nhds ⟨vertex h,by simp [vertex,bits],rfl⟩
  · rintro _ _ _ ⟨p,h,rfl,rfl,rfl⟩ _ ⟨⟨_,q,hq,rfl⟩,hm,rfl⟩ hn
    have hs : p <:+ q := by simpa [bits] using hm
    obtain ⟨j,m,hj,hsub⟩ := child (t := u) hq hs (by rintro rfl; exact hn rfl)
    refine ⟨j,hj,_,_,⟨(j,m)::p,h.extend m hj,rfl,rfl,rfl⟩,?_⟩
    exact ⟨vertex hq,by simpa [vertex,bits] using hsub,rfl⟩
  · rintro _ _ _ ⟨p,h,rfl,rfl,rfl⟩ j hj V hv
    have hh := (hf.continuous.tendsto _).comp (converge h hj)
    obtain ⟨m,hm⟩ := (hh.eventually (show ∀ᶠ y in 𝓝 (f (vertex h)), y ∈ V from hv)).exists
    exact ⟨_,hm,fun he => distinct h hj m (hf.injective he),_,
      (j,m)::p,h.extend m hj,rfl,rfl,rfl⟩

end Ranks

theorem OMA.solution : OMA.R_mo_235363_R1.H2 := by
  intro hc a ha
  exact Ranks.lower (Ranks.family hc) a ha
