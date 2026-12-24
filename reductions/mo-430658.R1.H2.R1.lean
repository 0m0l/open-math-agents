import OMAReductions.R_mo_430658_R1

-- Reduction mo-430658.R1.H2.R1 of step mo-430658.R1.H2
-- Credit: @qixingyiguan

/-!
It suffices to code complements of sets of full alphabet cardinality
containing every finite word padded with a fixed letter. A second tag
restores the points removed by padding. The extra graph is closed
because its labels live in the discrete alphabet, even when the points
being restored are not closed. No continuity of a witness selector is
assumed.
-/
namespace OMA.R_mo_430658_R1_H2_R1
open Cardinal

/-- Closed unique witnesses for normalized deletions at aleph one. -/
def H1 : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [DiscreteTopology K], #K = ℵ₁ → #K < 𝔠 →
    ∀ (a : K) (B : Set (ℕ → K)), #B = #K →
    (∀ w : List K, (fun n => (w[n]?).getD a) ∈ B) →
    ∃ R : Set ((ℕ → K) × (ℕ → K)), IsClosed R ∧
      (∀ x, x ∉ B ↔ ∃ y, (x,y) ∈ R) ∧
      ∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z

/-- Closed unique witnesses for normalized deletions above aleph one. -/
def H2 : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [DiscreteTopology K], ℵ₁ < #K → #K < 𝔠 →
    ∀ (a : K) (B : Set (ℕ → K)), #B = #K →
    (∀ w : List K, (fun n => (w[n]?).getD a) ∈ B) →
    ∃ R : Set ((ℕ → K) × (ℕ → K)), IsClosed R ∧
      (∀ x, x ∉ B ↔ ∃ y, (x,y) ∈ R) ∧
      ∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z

theorem main : H1 → H2 → OMA.R_mo_430658_R1.H2 := by
  classical
  intro one more K _ _ lo hi A hA _
  have inf := Cardinal.aleph0_lt_aleph_one.le.trans lo
  letI : Infinite K := Cardinal.infinite_iff.mpr inf
  obtain ⟨a,b,_hab⟩ := exists_pair_ne K
  let pad (w : List K) : ℕ → K := fun n => (w[n]?).getD a
  let B := A ∪ Set.range pad
  have hp (w : List K) : pad w ∈ B := Or.inr (Set.mem_range_self w)
  have size : #B = #K := by
    apply le_antisymm
    · have h : #(Set.range pad) ≤ #K :=
        Cardinal.mk_range_le.trans_eq (Cardinal.mk_list_eq_mk K)
      exact (Cardinal.mk_union_le _ _).trans ((add_le_add hA h).trans_eq (Cardinal.add_eq_self inf))
    · let j : K → B := fun k => ⟨pad [k], hp [k]⟩
      apply Cardinal.mk_le_of_injective (f := j)
      intro k l h
      simpa [j, pad] using congrArg (fun t : B => t.val 0) h
  have code : ∃ R : Set ((ℕ → K) × (ℕ → K)), IsClosed R ∧
      (∀ x, x ∉ B ↔ ∃ y, (x,y) ∈ R) ∧
      ∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z := by
    rcases lo.lt_or_eq with h | h
    · exact more K h hi a B size hp
    · exact one K h.symm hi a B size hp
  obtain ⟨R, hr, dom, uniq⟩ := code
  let D := B \ A
  have hd : #D ≤ #K := (Cardinal.mk_le_mk_of_subset (show D ⊆ B from Set.sdiff_subset)).trans_eq size
  obtain ⟨j : D ↪ K⟩ := (Cardinal.le_def _ _).mp hd
  let g : K → (ℕ → K) := Function.extend j (fun d : D => d.val) (fun _ _ => a)
  have gj (d : D) : g (j d) = d.val :=
    j.injective.extend_apply (fun t : D => t.val) (fun _ _ => a) d
  have pair : #(K × K) = #K := by
    rw [Cardinal.mk_prod]
    simpa using Cardinal.mul_eq_self inf
  obtain ⟨e⟩ := Cardinal.eq.mp pair
  let X (s : ℕ → K) := fun n => (e.symm (s n)).1
  let tag (s : ℕ → K) := (e.symm (s 0)).2
  let Y (s : ℕ → K) := fun n => (e.symm (s (n+1))).2
  have cx : Continuous X := continuous_pi fun n =>
    (show Continuous (fun k => (e.symm k).1) from continuous_of_discreteTopology).comp (continuous_apply n)
  have c2 : Continuous (fun k => (e.symm k).2) := continuous_of_discreteTopology
  have ct : Continuous tag := c2.comp (continuous_apply 0)
  have cy : Continuous Y := continuous_pi fun n => c2.comp (continuous_apply (n+1))
  have make (x : ℕ → K) (t : K) (y : ℕ → K) : ∃ s, X s = x ∧ tag s = t ∧ Y s = y := by
    let v : ℕ → K := fun n => Nat.casesOn n t y
    refine ⟨fun n => e (x n, v n), ?_, ?_, ?_⟩
    · funext n; simp [X]
    · simp [tag, v]
    · funext n; simp [Y, v]
  have same (s t) (hx : X s = X t) (ht : tag s = tag t) (hy : Y s = Y t) : s = t := by
    funext n
    apply e.symm.injective
    apply Prod.ext (congrFun hx n)
    cases n with
    | zero => exact ht
    | succ i => exact congrFun hy i
  let F := {s | tag s = a ∧ (X s, Y s) ∈ R} ∪
    {s | tag s = b ∧ Y s 0 ∈ Set.range j ∧ X s = g (Y s 0) ∧ Y s = fun _ => Y s 0}
  have cl : IsClosed F := by
    have c0 : Continuous (fun s => Y s 0) := (continuous_apply 0).comp cy
    exact ((isClosed_eq ct continuous_const).inter (hr.preimage (cx.prodMk cy))).union
      ((isClosed_eq ct continuous_const).inter
        (((isClosed_discrete (Set.range j)).preimage c0).inter
          ((isClosed_eq cx ((show Continuous g from continuous_of_discreteTopology).comp c0)).inter
            (isClosed_eq cy (continuous_pi fun _ => c0)))))
  have extra {s} (hs : Y s 0 ∈ Set.range j) (he : X s = g (Y s 0)) : X s ∈ D := by
    obtain ⟨d, h⟩ := hs
    rw [he, ← h, gj]
    exact d.property
  have out (s : F) : X s.val ∉ A := by
    rcases s.property with ⟨_,h⟩ | ⟨_,m,h,_⟩
    · exact fun ha => (dom _).mpr ⟨_,h⟩ (Or.inl ha)
    · exact (extra m h).2
  refine ⟨F, fun s => ⟨X s.val, out s⟩, cl, (cx.comp continuous_subtype_val).subtype_mk out, ?_, ?_⟩
  · intro s t h
    have hx : X s.val = X t.val := congrArg Subtype.val h
    apply Subtype.ext
    rcases s.property with ⟨sa,sr⟩ | ⟨sb,sm,se,sy⟩ <;>
      rcases t.property with ⟨ta,tr⟩ | ⟨tb,tm,te,ty⟩
    · exact same _ _ hx (sa.trans ta.symm) (uniq _ _ _ sr (hx.symm ▸ tr))
    · exact ((dom _).mpr ⟨_,sr⟩ (hx.symm ▸ (extra tm te).1)).elim
    · exact ((dom _).mpr ⟨_,tr⟩ (hx ▸ (extra sm se).1)).elim
    · obtain ⟨d,hd'⟩ := sm
      obtain ⟨f,hf⟩ := tm
      have eq : d = f := Subtype.ext (by rw [se, te, ← hd', ← hf, gj, gj] at hx; exact hx)
      apply same _ _ hx (sb.trans tb.symm)
      exact sy.trans ((congrArg (fun k : K => fun _ : ℕ => k)
        (hd'.symm.trans ((congrArg j eq).trans hf))).trans ty.symm)
  · intro x
    by_cases h : x.val ∈ B
    · let d : D := ⟨x.val, h, x.property⟩
      obtain ⟨s,hs,ht,hy⟩ := make x.val b (fun _ => j d)
      refine ⟨⟨s, Or.inr ⟨ht, ?_, ?_, ?_⟩⟩, Subtype.ext hs⟩
      · rw [hy]; exact Set.mem_range_self d
      · rw [hs, hy]; exact (gj d).symm
      · rw [hy] <;> rfl
    · obtain ⟨y,hr'⟩ := (dom _).mp h
      obtain ⟨s,hs,ht,hy⟩ := make x.val a y
      refine ⟨⟨s, Or.inl ⟨ht, ?_⟩⟩, Subtype.ext hs⟩
      rw [hs, hy]
      exact hr'

end OMA.R_mo_430658_R1_H2_R1
