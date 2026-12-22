import OMAStatements.S_mo_300663

open OMA.S_mo_300663
open Set TopologicalSpace
open scoped unitInterval

namespace OMA.P_mo_300663

noncomputable section

lemma point_continuous (k : ℕ) :
    Continuous (fun p : LittleCube k × UnitCube k => p.1.point p.2) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  change Continuous (fun p : LittleCube k × UnitCube k =>
    ((p.1.1 : Cube k).1.1 i) + ((p.1.1 : Cube k).1.2 i) * (p.2 i : ℝ))
  fun_prop

lemma comp_point {k : ℕ} (c d : LittleCube k) (x : UnitCube k) :
    (c.comp d).point x = c.point (d.point x) := by
  funext i
  apply Subtype.ext
  change (c.1.offset i + c.1.length i * d.1.offset i) +
    (c.1.length i * d.1.length i) * (x i : ℝ) =
    c.1.offset i + c.1.length i * (d.1.offset i + d.1.length i * (x i : ℝ))
  ring

lemma ident_point {k : ℕ} (x : UnitCube k) :
    (LittleCube.ident k).point x = x := by
  funext i
  apply Subtype.ext
  change (0 : ℝ) + 1 * (x i : ℝ) = (x i : ℝ)
  simp

abbrev Hyperspace (k : ℕ) := Compacts (UnitCube k)

def movedCompact {k : ℕ} (c : LittleCube k) (s : Hyperspace k) : Hyperspace k :=
  s.map c.point ((point_continuous k).comp (continuous_const.prodMk continuous_id))

lemma movedCompact_continuous (k : ℕ) :
    Continuous (fun p : LittleCube k × Hyperspace k => movedCompact p.1 p.2) := by
  apply Continuous.compacts_map' (g := fun (p : LittleCube k × Hyperspace k) => p.1.point)
    continuous_snd
  exact (point_continuous k).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

def compactAct {k : ℕ} {ι : Type} [Finite ι] (f : Operation k ι)
    (s : ι → Hyperspace k) : Hyperspace k :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup (fun i => movedCompact (f.1 i) (s i))

lemma compactAct_continuous {k : ℕ} {ι : Type} [Finite ι] :
    Continuous (fun p : Operation k ι × (ι → Hyperspace k) => compactAct p.1 p.2) := by
  unfold compactAct
  apply Continuous.finset_sup_apply
  intro i _
  have hf : Continuous (fun p : Operation k ι × (ι → Hyperspace k) => p.1.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hs : Continuous (fun p : Operation k ι × (ι → Hyperspace k) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact (movedCompact_continuous k).comp (hf.prodMk hs)

lemma mem_compactAct {k : ℕ} {ι : Type} [Finite ι]
    (f : Operation k ι) (s : ι → Hyperspace k) (z : UnitCube k) :
    z ∈ (compactAct f s : Set (UnitCube k)) ↔
      ∃ i y, y ∈ (s i : Set (UnitCube k)) ∧ (f.1 i).point y = z := by
  simp [compactAct, Finset.sup_set_eq_biUnion, movedCompact, Compacts.coe_map]

def compactAlgebra (k : ℕ) : Algebra k (Hyperspace k) where
  act := compactAct
  continuous_act := compactAct_continuous
  unit s := by
    apply Compacts.ext
    ext z
    rw [mem_compactAct]
    simp [Operation.unary, ident_point]
  reindex f e s := by
    apply Compacts.ext
    ext z
    rw [mem_compactAct, mem_compactAct]
    constructor
    · rintro ⟨j, y, hy, rfl⟩
      exact ⟨e j, y, hy, rfl⟩
    · rintro ⟨i, y, hy, rfl⟩
      refine ⟨e.symm i, y, ?_⟩
      simpa [Operation.reindex, Function.comp_def] using hy
  comp f g h s hh := by
    apply Compacts.ext
    ext z
    rw [mem_compactAct, mem_compactAct]
    constructor
    · rintro ⟨⟨i, j⟩, y, hy, hz⟩
      rw [hh, comp_point] at hz
      refine ⟨i, ((g i).1 j).point y, ?_, hz⟩
      exact (mem_compactAct _ _ _).2 ⟨j, y, hy, rfl⟩
    · rintro ⟨i, w, hw, rfl⟩
      obtain ⟨j, y, hy, rfl⟩ := (mem_compactAct _ _ _).1 hw
      exact ⟨⟨i, j⟩, y, hy, by rw [hh, comp_point]⟩

def quarter (a : ℝ) (ha : 0 ≤ a) (hb : a + 1 / 4 ≤ 1) : LittleCube 1 :=
  ⟨⟨(fun _ => a, fun _ => 1 / 4), fun _ => by norm_num⟩, fun _ => ⟨ha, hb⟩⟩

lemma compatible_empty (g : Compatible (compactAlgebra 1)) (c : Cube 1) :
    g.1 c = ⊥ := by
  apply Compacts.coe_eq_empty.mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  let left := quarter 0 (by norm_num) (by norm_num)
  let right := quarter (3 / 4) (by norm_num) (by norm_num)
  have inRange (d : LittleCube 1) : z ∈ Set.range d.point := by
    have hg := g.2 c d
    change compactAct (Operation.unary d) (fun _ => g.1 (c.comp d.1)) = g.1 c at hg
    rw [← hg] at hz
    obtain ⟨_, y, _, hy⟩ := (mem_compactAct _ _ _).mp hz
    exact ⟨y, hy⟩
  obtain ⟨x, hx⟩ := inRange left
  obtain ⟨y, hy⟩ := inRange right
  have heq := congrArg (fun w : UnitCube 1 => (w 0 : ℝ)) (hx.trans hy.symm)
  change (0 : ℝ) + 1 / 4 * (x 0 : ℝ) = 3 / 4 + 1 / 4 * (y 0 : ℝ) at heq
  linarith [(x 0).2.2, (y 0).2.1]

lemma compatible_subsingleton : Subsingleton (Compatible (compactAlgebra 1)) := by
  constructor
  intro g h
  apply Subtype.ext
  apply ContinuousMap.ext
  intro c
  exact (compatible_empty g c).trans (compatible_empty h c).symm

lemma no_equivalence :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv (Compatible (compactAlgebra 1)) (Hyperspace 1)) := by
  rintro ⟨e⟩
  let x : UnitCube 1 := fun _ => 0
  let s : Hyperspace 1 := {x}
  let b : Hyperspace 1 := ⊥
  have hsb : s ≠ b := by
    intro he
    have hx : x ∈ (s : Set (UnitCube 1)) := by simp [s]
    rw [he] at hx
    simp [b] at hx
  obtain ⟨H⟩ := e.right_inv
  have heq : e.invFun b = e.invFun s := compatible_subsingleton.elim _ _
  let p : I → Hyperspace 1 := fun t => H (t, b)
  let q : I → Hyperspace 1 := fun t => H (t, s)
  have hp : Continuous p := H.continuous.comp (continuous_id.prodMk continuous_const)
  have hq : Continuous q := H.continuous.comp (continuous_id.prodMk continuous_const)
  have hp1 : p 1 = b := H.apply_one b
  have hq1 : q 1 = s := H.apply_one s
  have hpq : p 0 = q 0 := by
    change H (0, b) = H (0, s)
    simpa only [H.apply_zero, ContinuousMap.comp_apply] using congrArg e.toFun heq
  have hcl : IsClopen ({b} : Set (Hyperspace 1)) := Compacts.isClopen_singleton_bot
  have hpbot := (isPreconnected_range hp).subset_isClopen hcl
    ⟨p 1, ⟨1, rfl⟩, by simpa using hp1⟩
  have hqbot := (isPreconnected_range hq).subset_isClopen hcl
    ⟨q 0, ⟨0, rfl⟩, hpq ▸ hpbot ⟨0, rfl⟩⟩
  exact hsb (hq1 ▸ hqbot ⟨1, rfl⟩)

end
end OMA.P_mo_300663

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300663.main) := by
  intro h
  exact OMA.P_mo_300663.no_equivalence (h 1 _ (OMA.P_mo_300663.compactAlgebra 1))
