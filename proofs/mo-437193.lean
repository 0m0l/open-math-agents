import OMAStatements.S_mo_437193

/-!
Close a transitive set under Skolem witnesses, then descend to a
membership-minimal model of the specified finite fragment. Full
classes are available on every such model.
-/

open OMA.S_mo_437193

namespace ReflectionClass

noncomputable def pick {k : ℕ} (p : Form (k + 1)) (a : Fin k → V) : V :=
  Classical.epsilon fun x => sat Set.univ p (Fin.cons x a)

def Inputs (d : V) := Σ k : ℕ, Form (k + 1) × (Fin k → ↥d)

instance (d : V) : Small.{0} (Inputs d) := by
  unfold Inputs
  infer_instance

noncomputable def witnesses (d : V) : V :=
  ZFSet.range (fun z : Inputs d => pick z.2.1 (fun i => (z.2.2 i).val))

noncomputable def step (d : V) : V :=
  d ∪ (ZFSet.sUnion d ∪ witnesses d)

noncomputable def stages : ℕ → V
  | 0 => {∅}
  | n + 1 => step (stages n)

theorem inc (n : ℕ) : stages n ⊆ stages (n + 1) := by
  intro x hx
  exact ZFSet.mem_union.mpr (Or.inl hx)

theorem growing {m n : ℕ} (h : m ≤ n) : stages m ⊆ stages n := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun _ hx => inc _ (ih hx)

noncomputable def hull : V := ZFSet.iUnion stages

theorem mem_hull {x : V} : x ∈ hull ↔ ∃ n, x ∈ stages n :=
  ZFSet.mem_iUnion

theorem trans : hull.IsTransitive := by
  intro x hx y hy
  obtain ⟨n, hn⟩ := mem_hull.mp hx
  refine mem_hull.mpr ⟨n + 1, ?_⟩
  exact ZFSet.mem_union.mpr (.inr (ZFSet.mem_union.mpr (.inl
    (ZFSet.mem_sUnion.mpr ⟨x, hn, hy⟩))))

theorem closed {k} (p : Form (k + 1)) (a : Fin k → V)
    (ha : ∀ i, a i ∈ hull) : pick p a ∈ hull := by
  choose b hb using fun i => mem_hull.mp (ha i)
  let n := Finset.univ.sup b
  have hn : ∀ i, a i ∈ stages n :=
    fun i => growing (Finset.le_sup (f := b) (Finset.mem_univ i)) (hb i)
  refine mem_hull.mpr ⟨n + 1, ?_⟩
  apply ZFSet.mem_union.mpr
  right
  apply ZFSet.mem_union.mpr
  right
  exact ZFSet.mem_range.mpr ⟨⟨k, p, fun i => ⟨a i, hn i⟩⟩, rfl⟩

theorem absolute {k} (p : Form k) (a : Fin k → V) (ha : ∀ i, a i ∈ hull) :
    sat hull p a ↔ sat Set.univ p a := by
  induction p with
  | eq => simp [sat]
  | mem => simp [sat]
  | neg p ih => exact not_congr (ih a ha)
  | and p q ip iq => exact and_congr (ip a ha) (iq a ha)
  | @ex k p ih =>
    have extend (x : V) (hx : x ∈ hull) : ∀ i, (Fin.cons x a : Fin (k+1) → V) i ∈ hull := by
      intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ j => simpa using ha j
    rw [sat, sat]
    constructor
    · rintro ⟨x, hx, hp⟩
      exact ⟨x, Set.mem_univ _, (ih _ (extend x hx)).mp hp⟩
    · rintro ⟨x, _, hp⟩
      have hw := closed p a ha
      refine ⟨_, hw, (ih _ (extend _ hw)).mpr ?_⟩
      exact Classical.epsilon_spec (p := fun y => sat Set.univ p (Fin.cons y a)) ⟨x, hp⟩

theorem expand (d : V) (ht : d.IsTransitive) : FullClasses d := by
  let i : ↥d → Set ↥d := fun x => {y | y.val ∈ x.val}
  let E : Set ↥d → Set ↥d → Prop := fun A B => ∃ x, i x = A ∧ x ∈ B
  have inj : Function.Injective i := by
    intro x y he
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      let w : ↥d := ⟨z, ht _ x.property hz⟩
      have hw : w ∈ i x := hz
      rw [he] at hw
      exact hw
    · intro hz
      let w : ↥d := ⟨z, ht _ y.property hz⟩
      have hw : w ∈ i y := hz
      rw [← he] at hw
      exact hw
  have em (x : ↥d) (A : Set ↥d) : E (i x) A ↔ x ∈ A := by
    constructor
    · rintro ⟨y, hy, hm⟩
      exact inj hy ▸ hm
    · exact fun h => ⟨x, rfl, h⟩
  refine ⟨i, E, inj, fun x y => em x (i y), ?_, ?_, ?_⟩
  · intro A
    constructor
    · rintro ⟨_, x, h, _⟩
      exact ⟨x, h⟩
    · rintro ⟨x, h⟩
      exact ⟨Set.univ, x, h, Set.mem_univ _⟩
  · intro A B he
    exact Set.ext fun x => (em x A).symm.trans ((he x).trans (em x B))
  · exact fun P => ⟨{x | P x}, fun x => em x _⟩

end ReflectionClass

open ReflectionClass

theorem OMA.solution : type_of% @OMA.S_mo_437193.main := by
  intro F hF
  let S : Set V := {d | d.Nonempty ∧ d.IsTransitive ∧ models d F}
  have hw : S.Nonempty := by
    refine ⟨hull, ZFSet.nonempty_of_mem (x := ∅) ?_, trans, ?_⟩
    · exact mem_hull.mpr ⟨0, ZFSet.mem_singleton.mpr rfl⟩
    · intro p hp
      exact (absolute p Fin.elim0 (fun i => Fin.elim0 i)).mpr (hF p hp)
  obtain ⟨d, hd, hmin⟩ := ZFSet.mem_wf.has_min S hw
  exact ⟨d, hd.1, hd.2.1, expand d hd.2.1, hd.2.2, by
    rintro ⟨t, ht, h⟩
    exact hmin t h ht⟩
