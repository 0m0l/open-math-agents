import OMAStatements.S_mo_513538
import Mathlib

/-!
Proof of mo-513538 (solution: the statement is TRUE).

Route (Fraisse-type construction, hand-rolled; see progress.txt):
* `exists_good`: there is a family U of finite subsets of the naturals with the empty set,
  closed under intersections, covering every natural number, directed (any two members lie
  in a common member) and with the extension property exactly as in the statement.
  Construction by stages U_0 = {empty}, each stage a finite family with a top element T_k.
  Step for an extension task (B in U_k, an iso f of a principal family F|S onto U|B):
  pick fresh points E for A minus S, put g = f on S and the fresh points on A minus S, and
  let U_(k+1) = { X subset of T_k union E : X inter T_k in U_k and X inter (B union E) in g(F) }.
  This is intersection closed, contains T_k union E (the new top), restricts to U_k on T_k
  and to g(F) on g(A) = B union E. Interleave a step adding one fresh point (T union {p},
  family U_k plus the new top) so all naturals are covered. Tasks are enumerated with a
  pairing function (task m relative to stage k is handled at a later stage).
* `homogeneous_of_good`: back and forth. Since U is directed and covers the naturals, an
  iso between U|A and U|B (A, B in U) is extended alternately forward (extension property
  applied to the family U|C, C a member containing A and the next point) and backward
  (same for the inverse); the union of the chain is a permutation preserving U.
* universality is the extension property with S = empty set (B = empty set, identity map).
`good_of_stages` enumerates the extension tasks (coded by finite data, a surjection from the
naturals, and Nat.pair) along a chain of finite stages; U is the union of the stages.
-/

namespace OMA.P_mo_513538

open OMA.S_mo_513538

/-- The extension property of the statement, for a fixed family `U`. -/
def ExtProp (U : Set (Finset ℕ)) : Prop :=
  ∀ (A : Finset ℕ) (F : Family A) (S : Finset ℕ), S ∈ F.members →
    ∀ B ∈ U, ∀ f : LocalIso (F.members : Set (Finset ℕ)) U S B,
      ∃ C ∈ U, ∃ g : LocalIso (F.members : Set (Finset ℕ)) U A C,
        Set.EqOn g.pointMap f.pointMap (S : Set ℕ)

/-- The properties produced by the stage construction. -/
structure Good (U : Set (Finset ℕ)) : Prop where
  empty_mem : ∅ ∈ U
  inter_mem : ∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U
  covers : ∀ n : ℕ, ∃ B ∈ U, n ∈ B
  directed : ∀ A ∈ U, ∀ B ∈ U, ∃ C ∈ U, A ⊆ C ∧ B ⊆ C
  ext : ExtProp U

/-- A finite stage: an intersection-closed family `V` with top element `T`. -/
structure Stage where
  T : Finset ℕ
  V : Finset (Finset ℕ)
  empty_mem : ∅ ∈ V
  top_mem : T ∈ V
  sub : ∀ X ∈ V, X ⊆ T
  inter : ∀ X ∈ V, ∀ Y ∈ V, X ∩ Y ∈ V

/-- `t` end-extends `s`: bigger top, and the same members below the old top. -/
def Extends (s t : Stage) : Prop :=
  s.T ⊆ t.T ∧ ∀ X : Finset ℕ, X ⊆ s.T → (X ∈ t.V ↔ X ∈ s.V)

/-- PART 1a (one-task amalgamation). Proof plan: let N exceed every element of s.T, put
g x = f x for x in S and g x = N + x otherwise, C = image of A under g, and
t.T = s.T ∪ C, t.V = subsets X of t.T with X ∩ s.T in s.V and X ∩ C in the image family
{image g Y : Y in F}. Intersection closed since both conditions are; top: (s.T ∪ C) ∩ C = C.
Below s.T: X ∩ C = X ∩ B = image f (Y ∩ S) is automatic since B is in s.V. The map g is a local
iso F to t.V on A, because image g Y ∩ s.T = image f (Y ∩ S), and Y ∩ S is in F. -/
theorem amalgam (s : Stage) (A : Finset ℕ) (F : Family A) (S : Finset ℕ) (hS : S ∈ F.members)
    (B : Finset ℕ) (hB : B ∈ s.V) (f : LocalIso (F.members : Set (Finset ℕ)) (s.V : Set _) S B) :
    ∃ t : Stage, Extends s t ∧ ∃ C ∈ t.V,
      ∃ g : LocalIso (F.members : Set (Finset ℕ)) (t.V : Set _) A C,
        Set.EqOn g.pointMap f.pointMap (S : Set ℕ) := by
  classical
  have hSA : S ⊆ A := F.subset_ground hS
  have hBT : B ⊆ s.T := s.sub B hB
  set N := s.T.sup id + 1 with hNdef
  have hN : ∀ x ∈ s.T, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  set g : ℕ → ℕ := fun x => if x ∈ S then f.pointMap x else N + x with hgdef
  have hfB : ∀ x ∈ S, f.pointMap x ∈ B := fun x hx => f.bijOn.mapsTo (Finset.mem_coe.2 hx)
  have hgS : ∀ x ∈ S, g x = f.pointMap x := fun x hx => by simp [hgdef, hx]
  have hgN : ∀ x, x ∉ S → g x = N + x := fun x hx => by simp [hgdef, hx]
  have hgT : ∀ x, g x ∈ s.T ↔ x ∈ S := by
    intro x
    by_cases hx : x ∈ S
    · simp only [hgS x hx, hx, iff_true]; exact hBT (hfB x hx)
    · simp only [hgN x hx, hx, iff_false]
      intro h; have := hN _ h; omega
  have hinj : Set.InjOn g (A : Set ℕ) := by
    intro x hx y hy hxy
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · rw [hgS x hxS, hgS y hyS] at hxy
      exact f.bijOn.injOn (Finset.mem_coe.2 hxS) (Finset.mem_coe.2 hyS) hxy
    · have h1 := (hgT x).2 hxS; rw [hxy, hgT] at h1; exact absurd h1 hyS
    · have h1 := (hgT y).2 hyS; rw [← hxy, hgT] at h1; exact absurd h1 hxS
    · rw [hgN x hxS, hgN y hyS] at hxy; omega
  have himgT : ∀ Y ⊆ A, Y.image g ∩ s.T = (Y ∩ S).image f.pointMap := by
    intro Y _
    ext z
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      have hxS := (hgT x).1 hz
      exact ⟨x, ⟨hx, hxS⟩, (hgS x hxS).symm⟩
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      exact ⟨⟨x, hx, hgS x hxS⟩, by rw [← hgS x hxS]; exact (hgT x).2 hxS⟩
  set C := A.image g with hCdef
  have hCT : C ∩ s.T = B := by
    rw [hCdef, himgT A le_rfl, Finset.inter_eq_right.2 hSA]
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact f.bijOn.image_eq
  set img := F.members.image (fun Y => Y.image g) with himgdef
  set T' := s.T ∪ C with hT'def
  set V' := T'.powerset.filter (fun X => X ∩ s.T ∈ s.V ∧ X ∩ C ∈ img) with hV'def
  have memV' : ∀ X, X ∈ V' ↔ X ⊆ T' ∧ X ∩ s.T ∈ s.V ∧ X ∩ C ∈ img := by
    intro X; simp [hV'def]
  have memimg : ∀ Y ⊆ A, Y ∈ F.members → Y.image g ∈ img := fun Y _ hY =>
    Finset.mem_image_of_mem _ hY
  have imgsub : ∀ X ∈ img, X ⊆ C := by
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hX
    exact Finset.image_subset_image (F.subset_ground hY)
  have hTT' : s.T ⊆ T' := Finset.subset_union_left
  have hCT' : C ⊆ T' := Finset.subset_union_right
  have img_inter : ∀ X ∈ img, ∀ Y ∈ img, X ∩ Y ∈ img := by
    intro X hX Y hY
    obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨Y1, hY1, rfl⟩ := Finset.mem_image.1 hY
    rw [← Finset.image_inter_of_injOn _ _ (hinj.mono (by
      intro z hz
      rcases hz with h | h
      · exact F.subset_ground hX1 h
      · exact F.subset_ground hY1 h))]
    exact Finset.mem_image_of_mem _ (F.inter_mem hX1 hY1)
  let t : Stage :=
    { T := T'
      V := V'
      empty_mem := by
        rw [memV']
        refine ⟨Finset.empty_subset _, by simpa using s.empty_mem, ?_⟩
        have := memimg ∅ (Finset.empty_subset _) F.empty_mem
        simpa using this
      top_mem := by
        rw [memV']
        refine ⟨le_rfl, by rw [Finset.inter_eq_right.2 hTT']; exact s.top_mem, ?_⟩
        rw [Finset.inter_eq_right.2 hCT']
        exact memimg A le_rfl F.ground_mem
      sub := fun X hX => ((memV' X).1 hX).1
      inter := by
        intro X hX Y hY
        rw [memV'] at hX hY ⊢
        refine ⟨Finset.inter_subset_left.trans hX.1, ?_, ?_⟩
        · rw [Finset.inter_inter_distrib_right]; exact s.inter _ hX.2.1 _ hY.2.1
        · rw [Finset.inter_inter_distrib_right]; exact img_inter _ hX.2.2 _ hY.2.2 }
  have hCV : C ∈ V' := by
    rw [memV', Finset.inter_self, hCT]
    exact ⟨hCT', hB, memimg A le_rfl F.ground_mem⟩
  have hext : Extends s t := by
    refine ⟨hTT', fun X hX => ?_⟩
    show X ∈ V' ↔ X ∈ s.V
    rw [memV', Finset.inter_eq_left.2 hX]
    refine ⟨fun h => h.2.1, fun h => ⟨hX.trans hTT', h, ?_⟩⟩
    have hXC : X ∩ C = X ∩ B := by
      rw [← hCT, ← Finset.inter_assoc, Finset.inter_right_comm, Finset.inter_eq_left.2 hX]
    let Y := S.filter (fun x => f.pointMap x ∈ X)
    have hYS : Y ⊆ S := Finset.filter_subset _ _
    have hYf : Y.image f.pointMap = X ∩ B := by
      ext z
      simp only [Finset.mem_image, Finset.mem_inter, Y, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxS, hxX⟩, rfl⟩
        exact ⟨hxX, hfB x hxS⟩
      · rintro ⟨hzX, hzB⟩
        obtain ⟨x, hx, rfl⟩ := f.bijOn.surjOn (Finset.mem_coe.2 hzB)
        exact ⟨x, ⟨hx, hzX⟩, rfl⟩
    have hYg : Y.image g = X ∩ B := by
      rw [← hYf]
      apply Finset.image_congr
      intro x hx
      exact hgS x (hYS hx)
    have hYF : Y ∈ F.members := by
      have := (f.mem_iff Y hYS).2 (by rw [hYf]; exact s.inter X h B hB)
      exact this
    rw [hXC, ← hYg]
    exact memimg Y (hYS.trans hSA) hYF
  refine ⟨t, hext, C, hCV, ⟨g, ?_, ?_⟩, fun x hx => hgS x hx⟩
  · rw [hCdef, Finset.coe_image]; exact hinj.bijOn_image
  · intro Y hY
    show Y ∈ F.members ↔ Y.image g ∈ V'
    rw [memV']
    constructor
    · intro hYF
      refine ⟨(Finset.image_subset_image hY).trans hCT', ?_, ?_⟩
      · rw [himgT Y hY]
        exact (f.mem_iff _ Finset.inter_subset_right).1 (F.inter_mem hYF hS)
      · rw [Finset.inter_eq_left.2 (Finset.image_subset_image hY)]
        exact memimg Y hY hYF
    · rintro ⟨-, -, h⟩
      rw [Finset.inter_eq_left.2 (Finset.image_subset_image hY)] at h
      obtain ⟨Y1, hY1, he⟩ := Finset.mem_image.1 h
      have : (Y1 : Set ℕ) = Y := by
        have he' : g '' (Y1 : Set ℕ) = g '' (Y : Set ℕ) := by
          rw [← Finset.coe_image, ← Finset.coe_image, he]
        exact (hinj.image_eq_image_iff (Finset.coe_subset.2 (F.subset_ground hY1))
          (Finset.coe_subset.2 hY)).1 he'
      rw [← Finset.coe_inj.1 this]
      exact hY1

/-- PART 1b (adding a point): if n is not in s.T take top s.T ∪ {n} and add only
this new top (its intersections with old members are the old members). -/
theorem add_point (s : Stage) (n : ℕ) : ∃ t : Stage, Extends s t ∧ n ∈ t.T := by
  by_cases hn : n ∈ s.T
  · exact ⟨s, ⟨le_rfl, fun _ _ => Iff.rfl⟩, hn⟩
  have hsub : s.T ⊆ insert n s.T := Finset.subset_insert n s.T
  refine ⟨Stage.mk (insert n s.T) (insert (insert n s.T) s.V)
      (Finset.mem_insert_of_mem s.empty_mem) (Finset.mem_insert_self _ _) ?_ ?_,
    ⟨hsub, ?_⟩, Finset.mem_insert_self _ _⟩
  · intro X hX
    rcases Finset.mem_insert.1 hX with rfl | hX
    · exact le_rfl
    · exact (s.sub X hX).trans hsub
  · intro X hX Y hY
    rcases Finset.mem_insert.1 hX with rfl | hX <;> rcases Finset.mem_insert.1 hY with rfl | hY
    · rw [Finset.inter_self]; exact Finset.mem_insert_self _ _
    · rw [Finset.inter_eq_right.2 ((s.sub Y hY).trans hsub)]
      exact Finset.mem_insert_of_mem hY
    · rw [Finset.inter_eq_left.2 ((s.sub X hX).trans hsub)]
      exact Finset.mem_insert_of_mem hX
    · exact Finset.mem_insert_of_mem (s.inter X hX Y hY)
  · intro X hX
    constructor
    · intro h
      rcases Finset.mem_insert.1 h with rfl | h
      · exact absurd (hX (Finset.mem_insert_self n s.T)) hn
      · exact h
    · exact Finset.mem_insert_of_mem

lemma Extends.trans' {s t u : Stage} (h1 : Extends s t) (h2 : Extends t u) : Extends s u :=
  ⟨h1.1.trans h2.1, fun X hX => (h2.2 X (hX.trans h1.1)).trans (h1.2 X hX)⟩

lemma image_sub_target {F G : Set (Finset ℕ)} {A C : Finset ℕ} (g : LocalIso F G A C)
    {Y : Finset ℕ} (hY : Y ⊆ A) : Y.image g.pointMap ⊆ C := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  exact g.bijOn.mapsTo (Finset.mem_coe.2 (hY hx))

/-- Transport of a local iso to a family with the same members below the target anchor. -/
def transport {F G G' : Set (Finset ℕ)} {A C : Finset ℕ} (g : LocalIso F G A C)
    (h : ∀ X ⊆ C, X ∈ G ↔ X ∈ G') : LocalIso F G' A C where
  pointMap := g.pointMap
  bijOn := g.bijOn
  mem_iff := fun Y hY => (g.mem_iff Y hY).trans (h _ (image_sub_target g hY))

/-- One combined step: handle the task coded by (A, M, S, B, P), if it is one, and add n. -/
lemma step_code
    (ham : ∀ (s : Stage) (A : Finset ℕ) (F : Family A) (S : Finset ℕ), S ∈ F.members →
      ∀ B ∈ s.V, ∀ f : LocalIso (F.members : Set (Finset ℕ)) (s.V : Set _) S B,
      ∃ t : Stage, Extends s t ∧ ∃ C ∈ t.V,
        ∃ g : LocalIso (F.members : Set (Finset ℕ)) (t.V : Set _) A C,
          Set.EqOn g.pointMap f.pointMap (S : Set ℕ))
    (hadd : ∀ (s : Stage) (n : ℕ), ∃ t : Stage, Extends s t ∧ n ∈ t.T)
    (s : Stage) (A : Finset ℕ) (M : Finset (Finset ℕ)) (S B : Finset ℕ) (P : Finset (ℕ × ℕ))
    (n : ℕ) :
    ∃ t : Stage, Extends s t ∧ n ∈ t.T ∧
      ∀ F : Family A, F.members = M → S ∈ M → B ∈ s.V →
        ∀ f : LocalIso (M : Set (Finset ℕ)) (s.V : Set _) S B,
          P = S.image (fun x => (x, f.pointMap x)) →
          ∃ C ∈ t.V, ∃ g : LocalIso (M : Set (Finset ℕ)) (t.V : Set _) A C,
            Set.EqOn g.pointMap f.pointMap (S : Set ℕ) := by
  classical
  by_cases h : ∃ F : Family A, F.members = M ∧ S ∈ M ∧ B ∈ s.V ∧
      ∃ f : LocalIso (M : Set (Finset ℕ)) (s.V : Set _) S B,
        P = S.image (fun x => (x, f.pointMap x))
  · obtain ⟨F0, rfl, hS, hB, f0, hP⟩ := h
    obtain ⟨t1, e1, C, hC, g, hg⟩ := ham s A F0 S hS B hB f0
    obtain ⟨t2, e2, hn⟩ := hadd t1 n
    have hCT : C ⊆ t1.T := t1.sub C hC
    refine ⟨t2, e1.trans' e2, hn, fun F _ _ _ f hP' => ?_⟩
    refine ⟨C, (e2.2 C hCT).2 hC,
      transport g (fun X hX => (e2.2 X (hX.trans hCT)).symm), ?_⟩
    intro x hx
    have hm : (x, f.pointMap x) ∈ P := by
      rw [hP']; exact Finset.mem_image_of_mem _ hx
    rw [hP] at hm
    obtain ⟨x', -, he⟩ := Finset.mem_image.1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    show g.pointMap x' = f.pointMap x'
    rw [hg hx, he]
  · obtain ⟨t, e, hn⟩ := hadd s n
    exact ⟨t, e, hn, fun F hF hS hB f hP => absurd ⟨F, hF, hS, hB, f, hP⟩ h⟩

/-- PART 1c (the enumeration of tasks along a chain of finite stages). -/
theorem good_of_stages
    (ham : ∀ (s : Stage) (A : Finset ℕ) (F : Family A) (S : Finset ℕ), S ∈ F.members →
      ∀ B ∈ s.V, ∀ f : LocalIso (F.members : Set (Finset ℕ)) (s.V : Set _) S B,
      ∃ t : Stage, Extends s t ∧ ∃ C ∈ t.V,
        ∃ g : LocalIso (F.members : Set (Finset ℕ)) (t.V : Set _) A C,
          Set.EqOn g.pointMap f.pointMap (S : Set ℕ))
    (hadd : ∀ (s : Stage) (n : ℕ), ∃ t : Stage, Extends s t ∧ n ∈ t.T) :
    ∃ U : Set (Finset ℕ), Good U := by
  classical
  choose nx hnx hnn htask using step_code ham hadd
  obtain ⟨e, he⟩ := exists_surjective_nat
    (Finset ℕ × Finset (Finset ℕ) × Finset ℕ × Finset ℕ × Finset (ℕ × ℕ))
  let s0 : Stage :=
    { T := ∅
      V := {∅}
      empty_mem := Finset.mem_singleton_self _
      top_mem := Finset.mem_singleton_self _
      sub := fun X hX => by rw [Finset.mem_singleton.1 hX]
      inter := fun X hX Y hY => by
        rw [Finset.mem_singleton.1 hX, Finset.mem_singleton.1 hY, Finset.inter_self]
        exact Finset.mem_singleton_self _ }
  let step : Stage → ℕ → Stage := fun s j =>
    let c := e (Nat.unpair j).2
    nx s c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 j
  let seq : ℕ → Stage := fun n => Nat.rec s0 (fun j s => step s j) n
  have seq_succ : ∀ j, seq (j + 1) = step (seq j) j := fun j => rfl
  have ext_succ : ∀ j, Extends (seq j) (seq (j + 1)) := fun j => by
    rw [seq_succ]; exact hnx _ _ _ _ _ _ _
  have ext_le : ∀ j k, j ≤ k → Extends (seq j) (seq k) := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => Iff.rfl⟩
    | succ k _ ih => exact ih.trans' (ext_succ k)
  have up : ∀ j k X, j ≤ k → X ∈ (seq j).V → X ∈ (seq k).V := fun j k X hjk hX =>
    ((ext_le j k hjk).2 X ((seq j).sub X hX)).2 hX
  let U : Set (Finset ℕ) := {X | ∃ j, X ∈ (seq j).V}
  have below : ∀ j X, X ⊆ (seq j).T → (X ∈ U ↔ X ∈ (seq j).V) := by
    intro j X hX
    refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨j, h⟩⟩
    exact ((ext_le j (max j k) (le_max_left _ _)).2 X hX).1 (up k _ X (le_max_right _ _) hk)
  refine ⟨U, ⟨⟨0, Finset.mem_singleton_self _⟩, ?_, ?_, ?_, ?_⟩⟩
  · rintro X ⟨a, ha⟩ Y ⟨b, hb⟩
    exact ⟨max a b, (seq _).inter _ (up a _ X (le_max_left _ _) ha) _
      (up b _ Y (le_max_right _ _) hb)⟩
  · intro n
    refine ⟨(seq (n + 1)).T, ⟨n + 1, (seq (n + 1)).top_mem⟩, ?_⟩
    rw [seq_succ]; exact hnn _ _ _ _ _ _ _
  · rintro X ⟨a, ha⟩ Y ⟨b, hb⟩
    exact ⟨(seq (max a b)).T, ⟨max a b, (seq _).top_mem⟩,
      (seq _).sub X (up a _ X (le_max_left _ _) ha),
      (seq _).sub Y (up b _ Y (le_max_right _ _) hb)⟩
  · intro A F S hS B hB f
    obtain ⟨k, hk⟩ := hB
    obtain ⟨m, hm⟩ := he (A, F.members, S, B, S.image (fun x => (x, f.pointMap x)))
    set j := Nat.pair k m with hj
    have hkj : k ≤ j := Nat.left_le_pair k m
    have hBj : B ∈ (seq j).V := up k j B hkj hk
    have hBT : B ⊆ (seq j).T := (seq j).sub B hBj
    let f' : LocalIso (F.members : Set (Finset ℕ)) ((seq j).V : Set _) S B :=
      transport f (fun X hX => below j X (hX.trans hBT))
    have hc : e (Nat.unpair j).2 = (A, F.members, S, B, S.image (fun x => (x, f.pointMap x))) := by
      rw [hj, Nat.unpair_pair]; exact hm
    have key := htask (seq j) A F.members S B (S.image (fun x => (x, f.pointMap x))) j F rfl hS
      hBj f' rfl
    obtain ⟨C, hC, g, hg⟩ := key
    have hstep : seq (j + 1) = nx (seq j) A F.members S B
        (S.image (fun x => (x, f.pointMap x))) j := by
      rw [seq_succ]; show nx (seq j) _ _ _ _ _ j = _; rw [hc]
    have hb : ∀ X, X ⊆ (nx (seq j) A F.members S B (S.image (fun x => (x, f.pointMap x))) j).T →
        (X ∈ U ↔ X ∈ (nx (seq j) A F.members S B
          (S.image (fun x => (x, f.pointMap x))) j).V) := by
      rw [← hstep]; exact below (j + 1)
    have hCU : C ∈ U := ⟨j + 1, by rw [hstep]; exact hC⟩
    exact ⟨C, hCU, transport g (fun X hX => (hb X (hX.trans ((nx _ _ _ _ _ _ _).sub C hC))).symm), hg⟩

theorem exists_good : ∃ U : Set (Finset ℕ), Good U :=
  good_of_stages amalgam add_point

/-- The principal family of `U` below a member `A`. -/
noncomputable def restr (U : Set (Finset ℕ)) (hU : Good U) (A : Finset ℕ) (hA : A ∈ U) :
    Family A := by
  classical
  exact
    { members := A.powerset.filter (· ∈ U)
      empty_mem := by simp [hU.empty_mem]
      ground_mem := by simp [hA]
      subset_ground := by
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        exact hS.1
      inter_mem := by
        intro S T hS hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS hT ⊢
        exact ⟨fun x hx => hS.1 (Finset.mem_inter.1 hx).1, hU.inter_mem S hS.2 T hT.2⟩ }

lemma mem_restr (U : Set (Finset ℕ)) (hU : Good U) (A : Finset ℕ) (hA : A ∈ U)
    (S : Finset ℕ) (hS : S ⊆ A) : S ∈ ((restr U hU A hA).members : Set (Finset ℕ)) ↔ S ∈ U := by
  classical
  simp [restr, hS]

/-- Forward step of the back and forth (proved): an iso between principal parts extends to a
member containing any prescribed point. -/
theorem forward (U : Set (Finset ℕ)) (hU : Good U) {A B : Finset ℕ} (hA : A ∈ U)
    (f : LocalIso U U A B) (n : ℕ) :
    ∃ A' ∈ U, ∃ B' ∈ U, A ⊆ A' ∧ n ∈ A' ∧
      ∃ g : LocalIso U U A' B', Set.EqOn g.pointMap f.pointMap (A : Set ℕ) := by
  obtain ⟨E, hE, hnE⟩ := hU.covers n
  obtain ⟨A', hA', hAA', hEA'⟩ := hU.directed A hA E hE
  have himg : A.image f.pointMap = B := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact f.bijOn.image_eq
  have hB : B ∈ U := by
    have h := (f.mem_iff A le_rfl).1 hA
    rwa [himg] at h
  let F := restr U hU A' hA'
  let f' : LocalIso (F.members : Set (Finset ℕ)) U A B :=
    { pointMap := f.pointMap
      bijOn := f.bijOn
      mem_iff := fun T hT =>
        (mem_restr U hU A' hA' T (hT.trans hAA')).trans (f.mem_iff T hT) }
  obtain ⟨C, hC, g, hg⟩ :=
    hU.ext A' F A ((mem_restr U hU A' hA' A hAA').2 hA) B hB f'
  exact ⟨A', hA', C, hC, hAA', hEA' hnE,
    ⟨g.pointMap, g.bijOn, fun T hT => (mem_restr U hU A' hA' T hT).symm.trans (g.mem_iff T hT)⟩,
    hg⟩

/-- The inverse of a local iso (proved; used for the backward steps). -/
noncomputable def liInv {U : Set (Finset ℕ)} {A B : Finset ℕ} (f : LocalIso U U A B) :
    LocalIso U U B A where
  pointMap := Function.invFunOn f.pointMap (A : Set ℕ)
  bijOn := f.bijOn.symm f.bijOn.invOn_invFunOn.symm
  mem_iff := by
    intro T hT
    have hT' : T.image (Function.invFunOn f.pointMap (A : Set ℕ)) ⊆ A := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (f.bijOn.symm f.bijOn.invOn_invFunOn.symm).mapsTo (hT hy)
    rw [f.mem_iff _ hT', Finset.image_image]
    have : T.image (f.pointMap ∘ Function.invFunOn f.pointMap (A : Set ℕ)) = T.image id := by
      apply Finset.image_congr
      intro x hx
      exact f.bijOn.invOn_invFunOn.2 (hT hx)
    rw [this, Finset.image_id]

lemma liInv_comp {U : Set (Finset ℕ)} {A B : Finset ℕ} (f : LocalIso U U A B) :
    Set.EqOn ((liInv f).pointMap ∘ f.pointMap) id (A : Set ℕ) :=
  fun _ hx => f.bijOn.invOn_invFunOn.1 hx

/-- The forward property: every local iso between principal parts (source a member) extends to
a member containing a prescribed point. Proved for good families by `forward`. -/
def Forward (U : Set (Finset ℕ)) : Prop :=
  ∀ A ∈ U, ∀ B : Finset ℕ, ∀ f : LocalIso U U A B, ∀ n : ℕ,
    ∃ A' ∈ U, ∃ B' ∈ U, A ⊆ A' ∧ n ∈ A' ∧
      ∃ g : LocalIso U U A' B', Set.EqOn g.pointMap f.pointMap (A : Set ℕ)

lemma image_sub {U : Set (Finset ℕ)} {A B A' B' : Finset ℕ} (f : LocalIso U U A B)
    (g : LocalIso U U A' B') (hA : A ⊆ A') (h : Set.EqOn g.pointMap f.pointMap (A : Set ℕ)) :
    B ⊆ B' := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := f.bijOn.surjOn (Finset.mem_coe.2 hy)
  rw [← h hx]
  exact g.bijOn.mapsTo (Finset.mem_coe.2 (hA hx))

/-- A stage of the back and forth. -/
structure St (U : Set (Finset ℕ)) where
  A : Finset ℕ
  B : Finset ℕ
  hA : A ∈ U
  hB : B ∈ U
  g : LocalIso U U A B

/-- One back-and-forth step (proved). -/
lemma step_exists (U : Set (Finset ℕ)) (hfw : Forward U) (s : St U) (k : ℕ) :
    ∃ t : St U, s.A ⊆ t.A ∧ s.B ⊆ t.B ∧ k ∈ t.A ∧ k ∈ t.B ∧
      Set.EqOn t.g.pointMap s.g.pointMap (s.A : Set ℕ) := by
  obtain ⟨A1, hA1, B1, hB1, hsA1, hkA1, g1, hg1⟩ := hfw s.A s.hA s.B s.g k
  obtain ⟨B2, hB2, A2, hA2, hB12, hkB2, h2, hh2⟩ := hfw B1 hB1 A1 (liInv g1) k
  have hA12 : A1 ⊆ A2 := image_sub (liInv g1) h2 hB12 hh2
  let t : St U := ⟨A2, B2, hA2, hB2, liInv h2⟩
  have key : Set.EqOn (liInv h2).pointMap g1.pointMap (A1 : Set ℕ) := by
    intro x hx
    have hy : g1.pointMap x ∈ (B1 : Set ℕ) := g1.bijOn.mapsTo hx
    have e1 : h2.pointMap (g1.pointMap x) = x := by
      rw [hh2 hy]
      exact liInv_comp g1 hx
    have hyB2 : g1.pointMap x ∈ (B2 : Set ℕ) := Finset.mem_coe.2 (hB12 hy)
    have hm : (liInv h2).pointMap x ∈ (B2 : Set ℕ) :=
      (liInv h2).bijOn.mapsTo (Finset.mem_coe.2 (hA12 hx))
    apply h2.bijOn.injOn hm hyB2
    rw [e1]
    exact (h2.bijOn.invOn_invFunOn.2 (Finset.mem_coe.2 (hA12 hx)))
  refine ⟨t, hsA1.trans hA12, (image_sub s.g g1 hsA1 hg1).trans hB12, hA12 hkA1, hkB2, ?_⟩
  intro x hx
  rw [← hg1 hx]
  exact key (Finset.mem_coe.2 (hsA1 hx))

/-- PART 2, proved (pure back and forth): build A_0 ⊆ A_1 ⊆ ... and B_0 ⊆ B_1 ⊆ ... in U with
compatible local isos g_k : U|A_k to U|B_k, alternately applying `Forward` to g_k (to put the
point k into A) and to liInv g_k (to put the point k into B, then invert back with
`liInv`); the limit map is a permutation sigma of the naturals extending f; every finite
S lies in some A_k (A_k exhausts the naturals), and S in U iff g_k(S) in U by `mem_iff`; the
backward direction uses the B_k side. -/
theorem perm_of_forward (U : Set (Finset ℕ)) (hfw : Forward U) :
    ∀ A ∈ U, ∀ B ∈ U, ∀ f : LocalIso U U A B,
      ∃ σ : Equiv.Perm ℕ,
        Set.EqOn σ f.pointMap (A : Set ℕ) ∧
        ∀ S : Finset ℕ, S ∈ U ↔ S.image σ ∈ U := by
  intro A hA B hB f
  classical
  choose nxt hnA hnB hkA hkB hext using step_exists U hfw
  let s0 : St U := ⟨A, B, hA, hB, f⟩
  let seq : ℕ → St U := fun n => Nat.rec s0 (fun k s => nxt s k) n
  have seq_succ : ∀ k, seq (k + 1) = nxt (seq k) k := fun k => rfl
  have monoA : ∀ k m, k ≤ m → (seq k).A ⊆ (seq m).A := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => rw [seq_succ]; exact ih.trans (hnA _ _)
  have extn : ∀ k m, k ≤ m →
      Set.EqOn (seq m).g.pointMap (seq k).g.pointMap ((seq k).A : Set ℕ) := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hkm ih =>
      intro x hx
      rw [← ih hx, seq_succ]
      exact hext (seq m) m (Finset.mem_coe.2 (monoA k m hkm hx))
  have memA : ∀ x K, x < K → x ∈ (seq K).A := fun x K h =>
    monoA (x + 1) K h (by rw [seq_succ]; exact hkA _ _)
  have monoB : ∀ k m, k ≤ m → (seq k).B ⊆ (seq m).B := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => rw [seq_succ]; exact ih.trans (hnB _ _)
  have memB : ∀ x K, x < K → x ∈ (seq K).B := fun x K h =>
    monoB (x + 1) K h (by rw [seq_succ]; exact hkB _ _)
  let sf : ℕ → ℕ := fun x => (seq (x + 1)).g.pointMap x
  let tf : ℕ → ℕ := fun y => (liInv (seq (y + 1)).g).pointMap y
  have sf_eq : ∀ x K, x < K → sf x = (seq K).g.pointMap x := fun x K h =>
    (extn (x + 1) K h (Finset.mem_coe.2 (memA x (x + 1) (Nat.lt_succ_self x)))).symm
  have tf_eq : ∀ y K, y < K → tf y = (liInv (seq K).g).pointMap y := by
    intro y K h
    have hy1 : y ∈ ((seq (y + 1)).B : Set ℕ) := memB y (y + 1) (Nat.lt_succ_self y)
    have hx0 : tf y ∈ ((seq (y + 1)).A : Set ℕ) := (liInv (seq (y + 1)).g).bijOn.mapsTo hy1
    have e0 : (seq (y + 1)).g.pointMap (tf y) = y :=
      (seq (y + 1)).g.bijOn.invOn_invFunOn.2 hy1
    have hyK : y ∈ ((seq K).B : Set ℕ) := memB y K h
    have eK : (seq K).g.pointMap (tf y) = y := by
      rw [extn (y + 1) K h hx0, e0]
    apply (seq K).g.bijOn.injOn (Finset.mem_coe.2 (monoA (y + 1) K h hx0))
      ((liInv (seq K).g).bijOn.mapsTo hyK)
    rw [eK]
    exact ((seq K).g.bijOn.invOn_invFunOn.2 hyK).symm
  let σ : Equiv.Perm ℕ :=
    { toFun := sf
      invFun := tf
      left_inv := by
        intro x
        obtain ⟨K, hK⟩ : ∃ K, K = max x (sf x) + 1 := ⟨_, rfl⟩
        have h1 : x < K := by omega
        have h2 : sf x < K := by omega
        show tf (sf x) = x
        rw [tf_eq _ _ h2, sf_eq x _ h1]
        exact (seq K).g.bijOn.invOn_invFunOn.1 (memA x _ h1)
      right_inv := by
        intro y
        obtain ⟨K, hK⟩ : ∃ K, K = max y (tf y) + 1 := ⟨_, rfl⟩
        have h1 : y < K := by omega
        have h2 : tf y < K := by omega
        show sf (tf y) = y
        rw [sf_eq _ _ h2, tf_eq y _ h1]
        exact (seq K).g.bijOn.invOn_invFunOn.2 (memB y _ h1) }
  refine ⟨σ, ?_, ?_⟩
  · intro x hx
    show sf x = f.pointMap x
    rw [sf_eq x (x + 1) (Nat.lt_succ_self x)]
    exact extn 0 (x + 1) (Nat.zero_le _) hx
  · intro S
    let K := S.sup id + 1
    have hK : ∀ x ∈ S, x < K := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    have hSK : S ⊆ (seq K).A := fun x hx => memA x K (hK x hx)
    have himg : S.image σ = S.image (seq K).g.pointMap := by
      apply Finset.image_congr
      intro x hx
      exact sf_eq x K (hK x hx)
    rw [himg]
    exact (seq K).g.mem_iff S hSK

theorem homogeneous_of_good (U : Set (Finset ℕ)) (hU : Good U) :
    ∀ A ∈ U, ∀ B ∈ U, ∀ f : LocalIso U U A B,
      ∃ σ : Equiv.Perm ℕ,
        Set.EqOn σ f.pointMap (A : Set ℕ) ∧
        ∀ S : Finset ℕ, S ∈ U ↔ S.image σ ∈ U :=
  perm_of_forward U (fun _ hA _ f n => forward U hU hA f n)

/-- Universality follows from the extension property with `S = ∅`. -/
theorem universal_of_ext (U : Set (Finset ℕ)) (h0 : ∅ ∈ U) (hU : ExtProp U)
    (A : Finset ℕ) (F : Family A) :
    ∃ B ∈ U, Nonempty (LocalIso (F.members : Set (Finset ℕ)) U A B) := by
  let f : LocalIso (F.members : Set (Finset ℕ)) U ∅ ∅ :=
    { pointMap := id
      bijOn := by simp
      mem_iff := by
        intro S hS
        rw [Finset.subset_empty] at hS
        subst hS
        simp only [Finset.image_empty]
        exact ⟨fun _ => h0, fun _ => F.empty_mem⟩ }
  obtain ⟨C, hC, g, -⟩ := hU A F ∅ F.empty_mem ∅ h0 f
  exact ⟨C, hC, ⟨g⟩⟩

end OMA.P_mo_513538

open OMA.P_mo_513538 in
theorem OMA.solution : type_of% @OMA.S_mo_513538.main := by
  obtain ⟨U, hU⟩ := exists_good
  exact ⟨U, Set.to_countable U, hU.empty_mem, hU.inter_mem,
    universal_of_ext U hU.empty_mem hU.ext, hU.ext, homogeneous_of_good U hU⟩
