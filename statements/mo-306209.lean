import Mathlib

/-!
# cohomology of the orbit space of a compact totally disconnected group action on a paracompact space

Source: https://mathoverflow.net/questions/306209
Credit: @bufoproover

Bredon’s Introduction to Compact Transformation Groups, Chapter III,
Theorem 7.2, gives the isomorphism π* : H⁎(X/G; k) → H⁎(X; k)^G when a
finite group G acts continuously on a paracompact Hausdorff space X and k
is a field of characteristic zero. The question asks whether the same
pullback is an isomorphism when G is a compact, Hausdorff, totally
disconnected topological group. Here π sends each point to its orbit,
X/G has the quotient topology, and the superscript G denotes the classes
fixed by the pullback of every map x ↦ g • x. Paracompactness includes
Hausdorffness, and the cohomology is ordinary unreduced Čech cohomology
with constant coefficients k.

The statement uses the naturally isomorphic Alexander–Spanier model.
In degree n ≥ 0, cochains are functions on ordered tuples of length n + 1,
indexed from 0, with repetitions allowed. A cochain is locally zero if
each point has an open neighborhood on whose tuples it vanishes. The
differential is the alternating sum of coordinate deletions, starting
with sign +1. Cocycle representatives have locally zero differential
and are taken modulo coboundaries and locally zero cochains, with no
incoming differential in degree zero. Pullback applies the continuous
map in every coordinate. The asserted isomorphism means that this linear
pullback is injective and has image exactly the fixed classes in every
degree.
-/

namespace OMA.S_mo_306209

open scoped BigOperators

abbrev TupleCochains (k : Type*) (X : Type*) (m : ℕ) := (Fin m → X) → k

variable (k : Type*) [Field k]

def locallyZero (X : Type*) [TopologicalSpace X] (m : ℕ) :
    Submodule k (TupleCochains k X m) where
  carrier := {c | ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ t : Fin m → X, (∀ i, t i ∈ U) → c t = 0}
  zero_mem' := by
    intro x
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun _ _ => rfl⟩
  add_mem' := by
    intro c d hc hd x
    obtain ⟨U, hU, hxU, hcU⟩ := hc x
    obtain ⟨V, hV, hxV, hdV⟩ := hd x
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
    intro t ht
    change c t + d t = 0
    rw [hcU t (fun i => (ht i).1), hdV t (fun i => (ht i).2), add_zero]
  smul_mem' := by
    intro a c hc x
    obtain ⟨U, hU, hxU, hcU⟩ := hc x
    refine ⟨U, hU, hxU, ?_⟩
    intro t ht
    change a * c t = 0
    rw [hcU t ht, mul_zero]

noncomputable def differential (X : Type*) (m : ℕ) :
    TupleCochains k X m →ₗ[k] TupleCochains k X (m + 1) where
  toFun c t := ∑ i : Fin (m + 1), (-1 : k) ^ i.val * c (fun j => t (i.succAbove j))
  map_add' c d := by
    funext t
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext t
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

noncomputable def incoming (X : Type*) (n : ℕ) :
    TupleCochains k X n →ₗ[k] TupleCochains k X (n + 1) :=
  if n = 0 then 0 else differential k X n

noncomputable def cocycles (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Submodule k (TupleCochains k X (n + 1)) :=
  (locallyZero k X (n + 2)).comap (differential k X (n + 1))

noncomputable def nullCochains (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Submodule k (TupleCochains k X (n + 1)) :=
  locallyZero k X (n + 1) ⊔ LinearMap.range (incoming k X n)

noncomputable def nullCocycles (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Submodule k ↥(cocycles k X n) :=
  (nullCochains k X n).comap (cocycles k X n).subtype

abbrev Cech (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  ↥(cocycles k X n) ⧸ nullCocycles k X n

def cochainPullback {X : Type*} {Y : Type*} (m : ℕ) (f : X → Y) :
    TupleCochains k Y m →ₗ[k] TupleCochains k X m :=
  LinearMap.funLeft k k (fun t : Fin m → X => fun i => f (t i))

noncomputable def cechPullback {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : ContinuousMap X Y) :
    Cech k Y n →ₗ[k] Cech k X n := by
  have hzero (m : ℕ) (c : TupleCochains k Y m) (hc : c ∈ locallyZero k Y m) :
      cochainPullback k m f c ∈ locallyZero k X m := by
    intro x
    obtain ⟨U, hU, hx, h⟩ := hc (f x)
    exact ⟨f ⁻¹' U, hU.preimage f.continuous, hx,
      fun t ht => h (fun i => f (t i)) ht⟩
  let P : ↥(cocycles k Y n) →ₗ[k] ↥(cocycles k X n) :=
    ((cochainPullback k (n + 1) f).domRestrict (cocycles k Y n)).codRestrict
      (cocycles k X n) (fun c => by
        change differential k X (n + 1) (cochainPullback k (n + 1) f c.1) ∈
          locallyZero k X (n + 2)
        exact hzero (n + 2) (differential k Y (n + 1) c.1) c.2)
  refine (nullCocycles k Y n).mapQ (nullCocycles k X n) P ?_
  intro c hc
  change c.1 ∈ nullCochains k Y n at hc
  change cochainPullback k (n + 1) f c.1 ∈ nullCochains k X n
  unfold nullCochains at hc ⊢
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hc
  obtain ⟨b, hb⟩ := LinearMap.mem_range.mp hv
  subst v
  have hcomm :
      incoming k X n (cochainPullback k n f b) =
        cochainPullback k (n + 1) f (incoming k Y n b) := by
    by_cases hn : n = 0
    · simp [incoming, hn]
    · simp only [incoming, if_neg hn]
      all_goals rfl
  refine Submodule.mem_sup.mpr
    ⟨cochainPullback k (n + 1) f u, hzero (n + 1) u hu,
      incoming k X n (cochainPullback k n f b), ⟨cochainPullback k n f b, rfl⟩, ?_⟩
  rw [hcomm]
  simpa only [map_add] using congrArg (fun z => cochainPullback k (n + 1) f z) huv

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
      (X : Type*) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
      [MulAction G X] [ContinuousSMul G X] (k : Type*) [Field k] [CharZero k] (n : ℕ),
      let π : ContinuousMap X (Quotient (MulAction.orbitRel G X)) :=
        ⟨Quotient.mk (MulAction.orbitRel G X), by
          rw [continuous_def]
          intro U hU
          exact hU⟩
      let πStar := cechPullback k n π
      Function.Injective πStar ∧
        Set.range πStar = {a : Cech k X n | ∀ g : G,
          cechPullback k n
            (⟨fun x : X => g • x, continuous_const_smul g⟩ : ContinuousMap X X) a = a} := by
  sorry

end OMA.S_mo_306209
