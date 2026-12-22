import OMAStatements.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs
import Mathlib

-- Reduction opg-arc-disjoint-strongly-connected-spanning-subdigraphs.R1 of Arc-disjoint strongly connected spanning subdigraphs
-- Credit: @minimumnz

/-!
Structural Reduction of the Bang-Jensen and Yeo Strong Arc Decomposition Conjecture

Reference: J. Bang-Jensen and A. Yeo, Decomposing k-arc-strong tournaments into strong spanning
subdigraphs, Combinatorica 24 (2004), 275-288.

We establish the following unconditional structural theorems in Lean 4:
1. Digraph isomorphism invariance of IsStrong, k-arc-strongness (KArcStrong), and strong arc
   decompositions (HasStrongDecomp), together with monotonicity in the arc-connectivity k
   (kArcStrong_mono) and complete resolution of orders |V| <= 1.
2. Minimum semi-degree and order bounds: every k-arc-strong loopless simple digraph on |V| >= 2
   satisfies outdeg(v) >= k, indeg(v) >= k, and |V| >= k + 1, with equality |V| = k + 1 forcing D
   to be the complete bidirected digraph K^*_{k+1} (hence symmetric). Furthermore, we prove the
   strict necessity k >= 2 (not_threshold_le_one) via the directed 3-cycle C_3 on Fin 3.
3. Complete unconditional proof of Herbert Robbins's 1939 Strong Orientation Theorem
   (robbins_strong_orientation and bang_jensen_yeo_of_symmetric): every 2-arc-strong symmetric
   loopless digraph admits an asymmetric strongly connected spanning subdigraph via ear expansion,
   whose complement contains the reversed strong orientation. This unconditionally resolves the
   Bang-Jensen and Yeo Conjecture for ALL symmetric digraphs (with threshold k = 2) and ALL
   orders |V| <= k + 1.
4. Equivalence-preserving threshold split (k = max k_1 k_2 >= 3) of remaining non-symmetric
   digraphs on Fin n (n >= k + 2) into:
   - H1: Semicomplete digraphs (forall u != v, D u v \/ D v u), settled with k_1 = 3 by
     Bang-Jensen and Yeo (Combinatorica 24, 2004, Theorem 1.2).
   - H2: Non-semicomplete digraphs (exists u != v, not D u v /\ not D v u), the open core.
-/

namespace OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs
open scoped Classical

/-! Section 1: Isomorphism Invariance, Monotonicity, and Trivial Orders -/

private def KArcStrong {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) : Prop :=
  ∀ F : Finset (V × V), F.card < k → IsStrong (fun a b => D a b ∧ (a, b) ∉ F)

private def HasStrongDecomp {V : Type} (D : V → V → Prop) : Prop :=
  ∃ c : V → V → Fin 2, ∀ i : Fin 2, IsStrong (fun a b => D a b ∧ c a b = i)

private theorem reflTransGen_map_equiv {V W : Type} (e : V ≃ W)
    {R : V → V → Prop} {R' : W → W → Prop}
    (hR : ∀ u v : V, R u v → R' (e u) (e v))
    {x y : V} (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen R' (e x) (e y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact Relation.ReflTransGen.tail ih (hR b c hbc)

private theorem isStrong_congr {V W : Type} (e : V ≃ W)
    {D : V → V → Prop} {D' : W → W → Prop}
    (hD : ∀ u v : V, D u v ↔ D' (e u) (e v)) :
    IsStrong D ↔ IsStrong D' := by
  constructor
  · intro hS x' y'
    have hr := reflTransGen_map_equiv e (R := D) (R' := D')
      (fun u v huv => (hD u v).mp huv) (hS (e.symm x') (e.symm y'))
    simpa [e.apply_symm_apply] using hr
  · intro hS' x y
    have hr := reflTransGen_map_equiv e.symm (R := D') (R' := D)
      (fun u' v' huv' => (hD (e.symm u') (e.symm v')).mpr (by simpa [e.apply_symm_apply] using huv'))
      (hS' (e x) (e y))
    simpa [e.symm_apply_apply] using hr

private theorem kArcStrong_congr {V W : Type}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) {D : V → V → Prop} {D' : W → W → Prop}
    (hD : ∀ u v : V, D u v ↔ D' (e u) (e v)) (k : ℕ) :
    KArcStrong D k ↔ KArcStrong D' k := by
  let ep : V × V ≃ W × W := Equiv.prodCongr e e
  constructor
  · intro hK F' hF'
    let F : Finset (V × V) := F'.map ep.symm.toEmbedding
    have hF_card : F.card < k := by
      rw [Finset.card_map]
      exact hF'
    have hiff : ∀ u v : V,
        (D u v ∧ (u, v) ∉ F) ↔ (D' (e u) (e v) ∧ (e u, e v) ∉ F') := by
      intro u v
      refine and_congr (hD u v) (not_congr ?_)
      simp only [F, Finset.mem_map_equiv]
      rfl
    exact (isStrong_congr e hiff).mp (hK F hF_card)
  · intro hK' F hF
    let F' : Finset (W × W) := F.map ep.toEmbedding
    have hF'_card : F'.card < k := by
      rw [Finset.card_map]
      exact hF
    have hiff : ∀ u v : V,
        (D u v ∧ (u, v) ∉ F) ↔ (D' (e u) (e v) ∧ (e u, e v) ∉ F') := by
      intro u v
      refine and_congr (hD u v) (not_congr ?_)
      simp only [F', Finset.mem_map]
      constructor
      · intro hmem
        exact ⟨(u, v), hmem, rfl⟩
      · rintro ⟨⟨a, b⟩, hab, hEq⟩
        have ha : e a = e u := congrArg Prod.fst hEq
        have hb : e b = e v := congrArg Prod.snd hEq
        rw [← e.injective ha, ← e.injective hb]
        exact hab
    exact (isStrong_congr e hiff).mpr (hK' F' hF'_card)

private theorem hasStrongDecomp_congr {V W : Type} (e : V ≃ W)
    {D : V → V → Prop} {D' : W → W → Prop}
    (hD : ∀ u v : V, D u v ↔ D' (e u) (e v)) :
    HasStrongDecomp D ↔ HasStrongDecomp D' := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun a' b' => c (e.symm a') (e.symm b'), fun i => ?_⟩
    have hiff : ∀ u v : V,
        (D u v ∧ c u v = i) ↔ (D' (e u) (e v) ∧ c (e.symm (e u)) (e.symm (e v)) = i) := by
      intro u v
      simp [hD u v, e.symm_apply_apply]
    exact (isStrong_congr e hiff).mp (hc i)
  · rintro ⟨c', hc'⟩
    refine ⟨fun a b => c' (e a) (e b), fun i => ?_⟩
    have hiff : ∀ u v : V,
        (D u v ∧ c' (e u) (e v) = i) ↔ (D' (e u) (e v) ∧ c' (e u) (e v) = i) :=
      fun u v => and_congr_left' (hD u v)
    exact (isStrong_congr e hiff).mpr (hc' i)

private theorem kArcStrong_mono {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : KArcStrong D k₂) :
    KArcStrong D k₁ :=
  fun F hF => h F (lt_of_lt_of_le hF hk)

private theorem hasStrongDecomp_of_card_le_one {V : Type} [Fintype V]
    (D : V → V → Prop) (hcard : Fintype.card V ≤ 1) :
    HasStrongDecomp D := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
  refine ⟨fun _ _ => 0, fun _ x y => ?_⟩
  rw [hsub.elim x y]

/-! Section 2: Semi-Degree Bounds, Order Bound |V| >= k + 1, and Strict Lower Bound k >= 2 -/

private noncomputable def outNeighbors {V : Type} [Fintype V] (D : V → V → Prop) (v : V) :
    Finset V :=
  Finset.univ.filter (fun w => D v w)

private noncomputable def inNeighbors {V : Type} [Fintype V] (D : V → V → Prop) (v : V) :
    Finset V :=
  Finset.univ.filter (fun u => D u v)

private theorem exists_other_of_two_le_card {V : Type} [Fintype V] [DecidableEq V]
    (h2 : 2 ≤ Fintype.card V) (v : V) :
    ∃ y : V, y ≠ v := by
  have hpos : 0 < (Finset.univ.erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega
  rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
  exact ⟨y, (Finset.mem_erase.mp hy).1⟩

private theorem outNeighbors_card_ge_k {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {k : ℕ} (hcard : 2 ≤ Fintype.card V)
    (hK : KArcStrong D k) (v : V) :
    k ≤ (outNeighbors D v).card := by
  by_contra hlt
  let F : Finset (V × V) := (outNeighbors D v).image (fun w => (v, w))
  have hF_card : F.card < k := by
    have hle := Finset.card_image_le (s := outNeighbors D v) (f := fun w => (v, w))
    dsimp [F]
    omega
  rcases exists_other_of_two_le_card hcard v with ⟨y, hyv⟩
  have hpath := hK F hF_card v y
  have hstay : ∀ {a b : V},
      Relation.ReflTransGen (fun x z => D x z ∧ (x, z) ∉ F) a b → a = v → b = v := by
    intro a b hr
    induction hr with
    | refl => exact id
    | @tail x z _ hxz ih =>
        intro ha
        have hx := ih ha
        subst hx
        exfalso
        apply hxz.2
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz.1⟩, rfl⟩
  exact hyv (hstay hpath rfl)

private theorem inNeighbors_card_ge_k {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {k : ℕ} (hcard : 2 ≤ Fintype.card V)
    (hK : KArcStrong D k) (v : V) :
    k ≤ (inNeighbors D v).card := by
  by_contra hlt
  let F : Finset (V × V) := (inNeighbors D v).image (fun u => (u, v))
  have hF_card : F.card < k := by
    have hle := Finset.card_image_le (s := inNeighbors D v) (f := fun u => (u, v))
    dsimp [F]
    omega
  rcases exists_other_of_two_le_card hcard v with ⟨x, hxv⟩
  have hpath := hK F hF_card x v
  have havoid : ∀ {a b : V},
      Relation.ReflTransGen (fun w z => D w z ∧ (w, z) ∉ F) a b → a ≠ v → b ≠ v := by
    intro a b hr
    induction hr with
    | refl => exact id
    | @tail w z _ hwz ih =>
        intro ha
        have _ := ih ha
        intro hzv
        subst hzv
        exact hwz.2 (Finset.mem_image.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwz.1⟩, rfl⟩)
  exact havoid hpath hxv rfl

private theorem card_ge_k_add_one {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {k : ℕ} (hcard : 2 ≤ Fintype.card V)
    (hloop : ∀ v : V, ¬ D v v) (hK : KArcStrong D k) :
    k + 1 ≤ Fintype.card V := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v₀⟩
  have hsub : outNeighbors D v₀ ⊆ Finset.univ.erase v₀ := by
    intro w hw
    have hvw : D v₀ w := (Finset.mem_filter.mp hw).2
    exact Finset.mem_erase.mpr ⟨fun hEq => hloop v₀ (hEq ▸ hvw), Finset.mem_univ w⟩
  have hk_le := outNeighbors_card_ge_k hcard hK v₀
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hcard_le
  omega

private theorem complete_symmetric_of_card_eq_k_add_one {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {k : ℕ} (hcard : 2 ≤ Fintype.card V)
    (hloop : ∀ v : V, ¬ D v v) (hK : KArcStrong D k)
    (hEq : Fintype.card V = k + 1) :
    ∀ u v : V, D u v → D v u := by
  have hall_complete : ∀ u v : V, u ≠ v → D u v := by
    intro u v huv
    have hsub : outNeighbors D u ⊆ Finset.univ.erase u := by
      intro w hw
      have huw : D u w := (Finset.mem_filter.mp hw).2
      exact Finset.mem_erase.mpr ⟨fun h => hloop u (h ▸ huw), Finset.mem_univ w⟩
    have hk_le := outNeighbors_card_ge_k hcard hK u
    have herase_card : (Finset.univ.erase u).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    have hEq_set : outNeighbors D u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hv_mem : v ∈ outNeighbors D u := by
      rw [hEq_set]
      exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    exact (Finset.mem_filter.mp hv_mem).2
  intro u v huv
  have hne : v ≠ u := fun h => hloop u (h ▸ huv)
  exact hall_complete v u hne

private def dirC3 (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

private theorem not_threshold_le_one {k : ℕ} (hk : k ≤ 1) :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop),
        (∀ v : V, ¬ D v v) → KArcStrong D k → HasStrongDecomp D) := by
  intro hall
  have hloop : ∀ v : Fin 3, ¬ dirC3 v v := by
    intro v
    fin_cases v <;> simp [dirC3]
  have hstrong : IsStrong dirC3 := by
    intro x y
    have h01 : Relation.ReflTransGen dirC3 0 1 := .single (Or.inl ⟨rfl, rfl⟩)
    have h12 : Relation.ReflTransGen dirC3 1 2 := .single (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h20 : Relation.ReflTransGen dirC3 2 0 := .single (Or.inr (Or.inr ⟨rfl, rfl⟩))
    fin_cases x <;> fin_cases y
    · exact .refl
    · exact h01
    · exact .trans h01 h12
    · exact .trans h12 h20
    · exact .refl
    · exact h12
    · exact h20
    · exact .trans h20 h01
    · exact .refl
  have h1 : KArcStrong dirC3 1 := by
    intro F hF
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hF0
    intro x y
    have hr := hstrong x y
    induction hr with
    | refl => exact .refl
    | @tail b c _ hbc ih => exact .tail ih ⟨hbc, Finset.notMem_empty _⟩
  rcases hall (Fin 3) dirC3 hloop (kArcStrong_mono hk h1) with ⟨c, hc⟩
  have hex_color : ∀ i : Fin 2, c 0 1 = i := by
    intro i
    have haux : ∀ {a b : Fin 3},
        Relation.ReflTransGen (fun x y => dirC3 x y ∧ c x y = i) a b →
        a = 0 → b = 1 → c 0 1 = i := by
      intro a b hr
      induction hr with
      | refl => intro ha hb; exact absurd (ha.symm.trans hb) (by decide)
      | @tail p q _ hpq _ =>
          intro _ hq
          subst hq
          rcases hpq.1 with ⟨hp0, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · subst hp0; exact hpq.2
          · exact absurd h (by decide)
          · exact absurd h (by decide)
    exact haux (hc i 0 1) rfl rfl
  have h0 : c 0 1 = 0 := hex_color 0
  have h1' : c 0 1 = 1 := hex_color 1
  exact absurd (h0.symm.trans h1') (by decide)

/-! Section 3: Herbert Robbins's 1939 Strong Orientation Theorem via Ear Expansion -/

private structure SimpleWalk {V : Type} (R : V → V → Prop) (u w : V) where
  len : ℕ
  verts : Fin (len + 1) → V
  first_eq : verts ⟨0, Nat.zero_lt_succ len⟩ = u
  last_eq : verts (Fin.last len) = w
  verts_inj : Function.Injective verts
  step_rel : ∀ i : Fin len, R (verts i.castSucc) (verts i.succ)

private theorem fin_snoc_inj {α : Type} {n : ℕ} {f : Fin n → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ j : Fin n, f j ≠ x) :
    Function.Injective (Fin.snoc (α := fun _ => α) f x) := by
  intro a b
  refine Fin.lastCases ?_ (fun ja => ?_) a
  · refine Fin.lastCases ?_ (fun jb => ?_) b
    · intro _; rfl
    · intro hab
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab.symm (hx jb)
  · refine Fin.lastCases ?_ (fun jb => ?_) b
    · intro hab
      rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd hab (hx ja)
    · intro hab
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hf hab)

private theorem exists_simpleWalk_of_reflTransGen {V : Type} [DecidableEq V]
    {R : V → V → Prop} {u w : V} (h : Relation.ReflTransGen R u w) :
    Nonempty (SimpleWalk R u w) := by
  induction h with
  | refl =>
      refine ⟨{
        len := 0
        verts := fun _ => u
        first_eq := rfl
        last_eq := rfl
        verts_inj := fun a b _ => Fin.ext (by have := a.2; have := b.2; omega)
        step_rel := fun i => Fin.elim0 i
      }⟩
  | @tail y z _ hyz ih =>
      rcases ih with ⟨sw⟩
      by_cases hseen : ∃ k : Fin (sw.len + 1), sw.verts k = z
      · rcases hseen with ⟨k, hk⟩
        refine ⟨{
          len := k.1
          verts := fun i => sw.verts ⟨i.1, by have := i.2; have := k.2; omega⟩
          first_eq := sw.first_eq
          last_eq := hk
          verts_inj := by
            intro a b hab
            have hsub : (⟨a.1, by have := a.2; have := k.2; omega⟩ : Fin (sw.len + 1)) =
                ⟨b.1, by have := b.2; have := k.2; omega⟩ := sw.verts_inj hab
            exact Fin.ext (congrArg (Fin.val : Fin (sw.len + 1) → ℕ) hsub)
          step_rel := fun i => sw.step_rel ⟨i.1, by have := i.2; have := k.2; omega⟩
        }⟩
      · push Not at hseen
        refine ⟨{
          len := sw.len + 1
          verts := Fin.snoc (α := fun _ => V) sw.verts z
          first_eq := by
            have h0 : (⟨0, Nat.zero_lt_succ (sw.len + 1)⟩ : Fin (sw.len + 2)) =
                (⟨0, Nat.zero_lt_succ sw.len⟩ : Fin (sw.len + 1)).castSucc := Fin.ext rfl
            rw [h0, Fin.snoc_castSucc]
            exact sw.first_eq
          last_eq := Fin.snoc_last _ _
          verts_inj := fin_snoc_inj sw.verts_inj hseen
          step_rel := by
            intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · have hsu : (Fin.last sw.len).succ = Fin.last (sw.len + 1) := Fin.ext rfl
              rw [Fin.snoc_castSucc, hsu, Fin.snoc_last, sw.last_eq]
              exact hyz
            · have hsu : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
              rw [Fin.snoc_castSucc, hsu, Fin.snoc_castSucc]
              exact sw.step_rel j
        }⟩

private def IsPartialRobbins {V : Type} (D : V → V → Prop)
    (S : Finset V) (A : Finset (V × V)) : Prop :=
  S.Nonempty ∧
  (∀ u v : V, (u, v) ∈ A → u ∈ S ∧ v ∈ S ∧ D u v ∧ (v, u) ∉ A) ∧
  (∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => (a, b) ∈ A) x y)

private theorem exists_crossing_arc {V : Type} [DecidableEq V]
    {R : V → V → Prop} {S : Finset V} {s₀ z₀ : V}
    (hs₀ : s₀ ∈ S) (hz₀ : z₀ ∉ S) (hpath : Relation.ReflTransGen R s₀ z₀) :
    ∃ u v : V, u ∈ S ∧ v ∉ S ∧ R u v := by
  have haux : ∀ {a b : V}, Relation.ReflTransGen R a b →
      a ∈ S → b ∉ S → ∃ u v : V, u ∈ S ∧ v ∉ S ∧ R u v := by
    intro a b hr
    induction hr with
    | refl => intro ha hna; exact absurd ha hna
    | @tail y z _ hyz ih =>
        intro ha hz
        by_cases hy : y ∈ S
        · exact ⟨y, z, hy, hz, hyz⟩
        · exact ih ha hy
  exact haux hpath hs₀ hz₀

private theorem robbins_expand_step {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop}
    (hsym : ∀ u v : V, D u v → D v u)
    (h2 : KArcStrong D 2)
    {S : Finset V} {A : Finset (V × V)}
    (hPR : IsPartialRobbins D S A) (hproper : S ≠ Finset.univ) :
    ∃ S' A', S.card < S'.card ∧ IsPartialRobbins D S' A' := by
  rcases hPR with ⟨⟨s₀, hs₀⟩, hA_props, hA_reach⟩
  have hex_out : ∃ z₀ : V, z₀ ∉ S := by
    by_contra hall
    push Not at hall
    apply hproper
    ext w
    simp [hall w]
  rcases hex_out with ⟨z₀, hz₀⟩
  have hfull_conn : IsStrong D := by
    intro x y
    have hr := h2 ∅ (by simp) x y
    induction hr with
    | refl => exact .refl
    | @tail b c _ hbc ih => exact .tail ih hbc.1
  rcases exists_crossing_arc hs₀ hz₀ (hfull_conn s₀ z₀) with ⟨u, v₁, huS, hv₁_notS, huv₁⟩
  -- Show v₁ reaches u after deleting both (u, v₁) and (v₁, u)
  let D_minus : V → V → Prop :=
    fun a b => D a b ∧ ¬ (a = u ∧ b = v₁) ∧ ¬ (a = v₁ ∧ b = u)
  have hDm_sym : ∀ a b : V, D_minus a b → D_minus b a := by
    intro a b ⟨hd, h1, h2⟩
    exact ⟨hsym a b hd, fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩⟩
  have hv₁_reaches_u : Relation.ReflTransGen D_minus v₁ u := by
    let Y : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen D_minus v₁ w)
    have hv₁Y : v₁ ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, .refl⟩
    by_contra hnot_reach
    have hu_notY : u ∉ Y := fun huY => hnot_reach (Finset.mem_filter.mp huY).2
    let F1 : Finset (V × V) := {(u, v₁)}
    have hpath1 : Relation.ReflTransGen (fun a b => D a b ∧ (a, b) ∉ F1) u v₁ :=
      h2 F1 (by simp [F1]) u v₁
    have hcompl_ne : u ∈ Finset.univ \ Y :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notY⟩
    have hv₁_not_compl : v₁ ∉ Finset.univ \ Y :=
      fun hm => (Finset.mem_sdiff.mp hm).2 hv₁Y
    rcases exists_crossing_arc hcompl_ne hv₁_not_compl hpath1 with ⟨a, b, haC, hbNotC, hab, habNotF1⟩
    have ha_notY : a ∉ Y := (Finset.mem_sdiff.mp haC).2
    have hb_inY : b ∈ Y := by
      by_contra hb_notY
      exact hbNotC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_notY⟩)
    have hnot_uv₁ : ¬ (a = u ∧ b = v₁) := by
      rintro ⟨rfl, rfl⟩
      exact habNotF1 (Finset.mem_singleton_self _)
    have hnot_v₁u : ¬ (a = v₁ ∧ b = u) := by
      rintro ⟨rfl, _⟩
      exact ha_notY hv₁Y
    have hDm_ab : D_minus a b := ⟨hab, hnot_uv₁, hnot_v₁u⟩
    have hDm_ba : D_minus b a := hDm_sym a b hDm_ab
    have ha_inY : a ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      Relation.ReflTransGen.tail (Finset.mem_filter.mp hb_inY).2 hDm_ba⟩
    exact ha_notY ha_inY
  -- Extract a simple walk in D_minus from v₁ to u, and truncate at first entry into S
  rcases exists_simpleWalk_of_reflTransGen hv₁_reaches_u with ⟨sw⟩
  let hitSet : Finset ℕ :=
    (Finset.range (sw.len + 1)).filter
      (fun t => if h : t < sw.len + 1 then sw.verts ⟨t, h⟩ ∈ S else False)
  have hlen_in_hit : sw.len ∈ hitSet := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    rw [dif_pos (Nat.lt_succ_self _)]
    have hlast : (⟨sw.len, Nat.lt_succ_self _⟩ : Fin (sw.len + 1)) = Fin.last sw.len :=
      Fin.ext rfl
    rw [hlast, sw.last_eq]
    exact huS
  let r : ℕ := hitSet.min' ⟨sw.len, hlen_in_hit⟩
  have hr_mem : r ∈ hitSet := Finset.min'_mem hitSet ⟨sw.len, hlen_in_hit⟩
  have hr_le : r ≤ sw.len := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
    omega
  have hr_lt_succ : r < sw.len + 1 := by omega
  have hr_in_S : sw.verts ⟨r, hr_lt_succ⟩ ∈ S := by
    have hp := (Finset.mem_filter.mp hr_mem).2
    rwa [dif_pos hr_lt_succ] at hp
  have h0_not_S : sw.verts ⟨0, Nat.zero_lt_succ sw.len⟩ ∉ S := by
    rw [sw.first_eq]
    exact hv₁_notS
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : (⟨r, hr_lt_succ⟩ : Fin (sw.len + 1)) = ⟨0, Nat.zero_lt_succ sw.len⟩ :=
      Fin.ext (by change r = 0; omega)
    rw [hr0] at hr_in_S
    exact h0_not_S hr_in_S
  have hbefore_r_not_S : ∀ (t : ℕ) (ht : t < r),
      sw.verts ⟨t, by omega⟩ ∉ S := by
    intro t ht hmemS
    have ht_lt : t < sw.len + 1 := by omega
    have ht_hit : t ∈ hitSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, ?_⟩
      rw [dif_pos ht_lt]
      exact hmemS
    have hr_le_t : r ≤ t := Finset.min'_le hitSet t ht_hit
    omega
  let w : V := sw.verts ⟨r, hr_lt_succ⟩
  have hw_ne_u_of_r_eq_one : r = 1 → w ≠ u := by
    intro hr1 hwu
    have hstep0 := sw.step_rel ⟨0, by omega⟩
    have hcs0 : (⟨0, by omega⟩ : Fin sw.len).castSucc = ⟨0, Nat.zero_lt_succ sw.len⟩ :=
      Fin.ext rfl
    have hsu0 : (⟨0, by omega⟩ : Fin sw.len).succ = ⟨r, hr_lt_succ⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hcs0, hsu0, sw.first_eq] at hstep0
    exact hstep0.2.2 ⟨rfl, hwu⟩
  -- Build ear sequence ep : Fin (r + 2) -> V: ep 0 = u, ep (t + 1) = sw.verts t (0 <= t <= r)
  let ep : Fin (r + 2) → V := fun k =>
    if hk0 : k.1 = 0 then u else sw.verts ⟨k.1 - 1, by have := k.2; omega⟩
  have hep_zero : ep ⟨0, by omega⟩ = u := dif_pos rfl
  have hep_succ : ∀ (t : ℕ) (ht : t ≤ r),
      ep ⟨t + 1, by omega⟩ = sw.verts ⟨t, by omega⟩ := by
    intro t ht
    dsimp [ep]
  have hep_one : ep ⟨1, by omega⟩ = v₁ := by
    have h := hep_succ 0 (by omega)
    rw [sw.first_eq] at h
    exact h
  have hep_last : ep (Fin.last (r + 1)) = w := by
    change ep ⟨r + 1, by omega⟩ = w
    exact hep_succ r (le_refl r)
  have hep_step_D : ∀ i : Fin (r + 1), D (ep i.castSucc) (ep i.succ) := by
    intro ⟨i, hi⟩
    cases i with
    | zero =>
        change D (ep ⟨0, by omega⟩) (ep ⟨1, by omega⟩)
        rw [hep_zero, hep_one]
        exact huv₁
    | succ t =>
        change D (ep ⟨t + 1, by omega⟩) (ep ⟨(t + 1) + 1, by omega⟩)
        rw [hep_succ t (by omega), hep_succ (t + 1) (by omega)]
        exact (sw.step_rel ⟨t, by omega⟩).1
  have hep_mid_not_S : ∀ (k : Fin (r + 2)), 1 ≤ k.1 → k.1 ≤ r → ep k ∉ S := by
    intro k hk1 hkr
    have hEq : k = ⟨(k.1 - 1) + 1, by omega⟩ :=
      Fin.ext (by change k.1 = (k.1 - 1) + 1; omega)
    rw [congrArg ep hEq, hep_succ (k.1 - 1) (by omega)]
    exact hbefore_r_not_S (k.1 - 1) (by omega)
  have hep_in_S_iff : ∀ k : Fin (r + 2), ep k ∈ S ↔ (k.1 = 0 ∨ k.1 = r + 1) := by
    intro k
    by_cases hk0 : k.1 = 0
    · have hEq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hEq, hep_zero]
      exact ⟨fun _ => Or.inl rfl, fun _ => huS⟩
    · by_cases hkr1 : k.1 = r + 1
      · have hEq : k = Fin.last (r + 1) := Fin.ext hkr1
        rw [hEq, hep_last]
        exact ⟨fun _ => Or.inr rfl, fun _ => hr_in_S⟩
      · have hmid : 1 ≤ k.1 ∧ k.1 ≤ r := by have := k.2; omega
        exact ⟨fun hm => absurd hm (hep_mid_not_S k hmid.1 hmid.2),
          fun h => by omega⟩
  let EarVerts : Finset V := Finset.univ.image (fun t : Fin r => sw.verts ⟨t.1, by omega⟩)
  let EarArcs : Finset (V × V) :=
    Finset.univ.image (fun i : Fin (r + 1) => (ep i.castSucc, ep i.succ))
  let S' : Finset V := S ∪ EarVerts
  let A' : Finset (V × V) := A ∪ EarArcs
  have hv₁_in_EarVerts : v₁ ∈ EarVerts := by
    refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    exact sw.first_eq
  have hS_lt_S' : S.card < S'.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, ?_⟩
    intro hEq
    have hv₁_S' : v₁ ∈ S' := Finset.mem_union_right _ hv₁_in_EarVerts
    rw [← hEq] at hv₁_S'
    exact hv₁_notS hv₁_S'
  have hep_mem_S' : ∀ k : Fin (r + 2), ep k ∈ S' := by
    intro k
    by_cases hk0 : k.1 = 0
    · have hEq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hEq, hep_zero]
      exact Finset.mem_union_left _ huS
    · by_cases hkr1 : k.1 = r + 1
      · have hEq : k = Fin.last (r + 1) := Fin.ext hkr1
        rw [hEq, hep_last]
        exact Finset.mem_union_left _ hr_in_S
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_image.mpr ⟨⟨k.1 - 1, by have := k.2; omega⟩, Finset.mem_univ _, ?_⟩
        have hEq : k = ⟨(k.1 - 1) + 1, by have := k.2; omega⟩ :=
          Fin.ext (by change k.1 = (k.1 - 1) + 1; omega)
        exact ((congrArg ep hEq).trans (hep_succ (k.1 - 1) (by have := k.2; omega))).symm
  have hear_not_both_in_S : ∀ a b : V, (a, b) ∈ EarArcs → ¬ (a ∈ S ∧ b ∈ S) := by
    rintro a b hmem ⟨haS, hbS⟩
    rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
    have ha_eq : ep i.castSucc = a := congrArg Prod.fst hEq
    have hb_eq : ep i.succ = b := congrArg Prod.snd hEq
    rw [← ha_eq, hep_in_S_iff] at haS
    rw [← hb_eq, hep_in_S_iff] at hbS
    have hcs_val : i.castSucc.1 = i.1 := rfl
    have hsu_val : i.succ.1 = i.1 + 1 := rfl
    rw [hcs_val] at haS
    rw [hsu_val] at hbS
    have := i.2
    omega
  have hear_asym : ∀ a b : V, (a, b) ∈ EarArcs → (b, a) ∉ EarArcs := by
    intro a b hab hba
    rcases Finset.mem_image.mp hab with ⟨i, _, hi_eq⟩
    rcases Finset.mem_image.mp hba with ⟨j, _, hj_eq⟩
    have h1 : ep i.castSucc = ep j.succ :=
      (congrArg Prod.fst hi_eq).trans (congrArg Prod.snd hj_eq).symm
    have h2 : ep i.succ = ep j.castSucc :=
      (congrArg Prod.snd hi_eq).trans (congrArg Prod.fst hj_eq).symm
    by_cases hi0 : i.1 = 0
    · have hi_cs : ep i.castSucc = u := by
        have hEq : i.castSucc = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hEq, hep_zero]
      have hj_su_in_S : ep j.succ ∈ S := h1 ▸ hi_cs ▸ huS
      rw [hep_in_S_iff] at hj_su_in_S
      have hj_eq_r : j.1 = r := by
        have hsu : j.succ.1 = j.1 + 1 := rfl
        rw [hsu] at hj_su_in_S
        omega
      have hj_su_w : ep j.succ = w := by
        have hEq : j.succ = Fin.last (r + 1) := Fin.ext (by dsimp [Fin.last]; omega)
        rw [hEq, hep_last]
      have hu_eq_w : u = w := hi_cs.symm.trans (h1.trans hj_su_w)
      have hi_su_1 : ep i.succ = sw.verts ⟨0, Nat.zero_lt_succ sw.len⟩ := by
        have hEq : i.succ = ⟨1, by omega⟩ := Fin.ext (by change i.1 + 1 = 1; omega)
        rw [hEq]
        exact hep_succ 0 (by omega)
      have hj_cs_r : ep j.castSucc = sw.verts ⟨r - 1, by omega⟩ := by
        have hEq : j.castSucc = ⟨r - 1 + 1, by omega⟩ :=
          Fin.ext (by change j.1 = r - 1 + 1; omega)
        rw [hEq]
        exact hep_succ (r - 1) (by omega)
      have hv_eq : sw.verts ⟨0, Nat.zero_lt_succ sw.len⟩ = sw.verts ⟨r - 1, by omega⟩ :=
        hi_su_1.symm.trans (h2.trans hj_cs_r)
      have h0_eq_rm1 : 0 = r - 1 := congrArg Fin.val (sw.verts_inj hv_eq)
      have hr1 : r = 1 := by omega
      exact hw_ne_u_of_r_eq_one hr1 hu_eq_w.symm
    · by_cases hir : i.1 = r
      · have hi_su_w : ep i.succ = w := by
          have hEq : i.succ = Fin.last (r + 1) := Fin.ext (by dsimp [Fin.last]; omega)
          rw [hEq, hep_last]
        have hj_cs_in_S : ep j.castSucc ∈ S := h2 ▸ hi_su_w ▸ hr_in_S
        rw [hep_in_S_iff] at hj_cs_in_S
        have hj0 : j.1 = 0 := by
          have hcs : j.castSucc.1 = j.1 := rfl
          rw [hcs] at hj_cs_in_S
          have := j.2
          omega
        have hj_cs_u : ep j.castSucc = u := by
          have hEq : j.castSucc = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hEq, hep_zero]
        have hw_eq_u : w = u := hi_su_w.symm.trans (h2.trans hj_cs_u)
        have hi_cs_r : ep i.castSucc = sw.verts ⟨r - 1, by omega⟩ := by
          have hEq : i.castSucc = ⟨r - 1 + 1, by omega⟩ :=
            Fin.ext (by change i.1 = r - 1 + 1; omega)
          rw [hEq]
          exact hep_succ (r - 1) (by omega)
        have hj_su_1 : ep j.succ = sw.verts ⟨0, Nat.zero_lt_succ sw.len⟩ := by
          have hEq : j.succ = ⟨1, by omega⟩ := Fin.ext (by change j.1 + 1 = 1; omega)
          rw [hEq]
          exact hep_succ 0 (by omega)
        have hv_eq : sw.verts ⟨r - 1, by omega⟩ = sw.verts ⟨0, Nat.zero_lt_succ sw.len⟩ :=
          hi_cs_r.symm.trans (h1.trans hj_su_1)
        have hrm1_eq_0 : r - 1 = 0 := congrArg Fin.val (sw.verts_inj hv_eq)
        have hr1 : r = 1 := by omega
        exact hw_ne_u_of_r_eq_one hr1 hw_eq_u
      · -- Both i.castSucc and i.succ are internal ear vertices (outside S)
        have himid : 1 ≤ i.1 ∧ i.1 < r := by have := i.2; omega
        have hi_cs_notS : ep i.castSucc ∉ S := by
          rw [hep_in_S_iff]; change ¬ (i.1 = 0 ∨ i.1 = r + 1); omega
        have hi_su_notS : ep i.succ ∉ S := by
          rw [hep_in_S_iff]; change ¬ (i.1 + 1 = 0 ∨ i.1 + 1 = r + 1); omega
        have hj_su_notS : ep j.succ ∉ S := h1 ▸ hi_cs_notS
        have hj_cs_notS : ep j.castSucc ∉ S := h2 ▸ hi_su_notS
        rw [hep_in_S_iff] at hj_su_notS hj_cs_notS
        have hjmid : 1 ≤ j.1 ∧ j.1 < r := by
          change ¬ (j.1 + 1 = 0 ∨ j.1 + 1 = r + 1) at hj_su_notS
          change ¬ (j.1 = 0 ∨ j.1 = r + 1) at hj_cs_notS
          have := j.2
          omega
        have hi_cs_eq : ep i.castSucc = sw.verts ⟨i.1 - 1, by omega⟩ := by
          have hEq : i.castSucc = ⟨(i.1 - 1) + 1, by omega⟩ :=
            Fin.ext (by change i.1 = (i.1 - 1) + 1; omega)
          rw [hEq]; exact hep_succ (i.1 - 1) (by omega)
        have hi_su_eq : ep i.succ = sw.verts ⟨i.1, by omega⟩ := by
          change ep ⟨i.1 + 1, _⟩ = _; exact hep_succ i.1 (by omega)
        have hj_cs_eq : ep j.castSucc = sw.verts ⟨j.1 - 1, by omega⟩ := by
          have hEq : j.castSucc = ⟨(j.1 - 1) + 1, by omega⟩ :=
            Fin.ext (by change j.1 = (j.1 - 1) + 1; omega)
          rw [hEq]; exact hep_succ (j.1 - 1) (by omega)
        have hj_su_eq : ep j.succ = sw.verts ⟨j.1, by omega⟩ := by
          change ep ⟨j.1 + 1, _⟩ = _; exact hep_succ j.1 (by omega)
        have eq1 : i.1 - 1 = j.1 :=
          congrArg Fin.val (sw.verts_inj (hi_cs_eq.symm.trans (h1.trans hj_su_eq)))
        have eq2 : i.1 = j.1 - 1 :=
          congrArg Fin.val (sw.verts_inj (hi_su_eq.symm.trans (h2.trans hj_cs_eq)))
        omega
  -- Chain reachability along ep in A'
  have hep_chain : ∀ (a b : ℕ) (hb : b ≤ r + 1) (hab : a ≤ b),
      Relation.ReflTransGen (fun x y => (x, y) ∈ A')
        (ep ⟨a, by omega⟩) (ep ⟨b, by omega⟩) := by
    intro a b hb hab
    induction b with
    | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        exact .refl
    | succ m ih =>
        by_cases ham : a ≤ m
        · have hprev := ih (by omega) ham
          let idx : Fin (r + 1) := ⟨m, by omega⟩
          have hmem : (ep idx.castSucc, ep idx.succ) ∈ A' :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
          exact .tail hprev hmem
        · have haeq : a = m + 1 := by omega
          subst haeq
          exact .refl
  have hA_sub_A' : ∀ {x y : V},
      Relation.ReflTransGen (fun a b => (a, b) ∈ A) x y →
      Relation.ReflTransGen (fun a b => (a, b) ∈ A') x y := by
    intro x y hr
    induction hr with
    | refl => exact .refl
    | @tail b c _ hbc ih => exact .tail ih (Finset.mem_union_left _ hbc)
  refine ⟨S', A', hS_lt_S', ⟨s₀, Finset.mem_union_left _ hs₀⟩, ?_, ?_⟩
  · intro a b hab
    rcases Finset.mem_union.mp hab with habA | habE
    · obtain ⟨haS, hbS, hd, hnotA⟩ := hA_props a b habA
      refine ⟨Finset.mem_union_left _ haS, Finset.mem_union_left _ hbS, hd, ?_⟩
      intro hba
      rcases Finset.mem_union.mp hba with hbaA | hbaE
      · exact hnotA hbaA
      · exact hear_not_both_in_S b a hbaE ⟨hbS, haS⟩
    · rcases Finset.mem_image.mp habE with ⟨i, _, hi_eq⟩
      have ha_eq : ep i.castSucc = a := congrArg Prod.fst hi_eq
      have hb_eq : ep i.succ = b := congrArg Prod.snd hi_eq
      rw [← ha_eq, ← hb_eq] at habE ⊢
      refine ⟨hep_mem_S' i.castSucc, hep_mem_S' i.succ, hep_step_D i, ?_⟩
      intro hba
      rcases Finset.mem_union.mp hba with hbaA | hbaE
      · obtain ⟨hbS, haS, _, _⟩ := hA_props _ _ hbaA
        exact hear_not_both_in_S _ _ habE ⟨haS, hbS⟩
      · exact hear_asym _ _ habE hbaE
  · intro x hx y hy
    have hx_to_w : Relation.ReflTransGen (fun a b => (a, b) ∈ A') x w := by
      rcases Finset.mem_union.mp hx with hxS | hxE
      · exact hA_sub_A' (hA_reach x hxS w hr_in_S)
      · rcases Finset.mem_image.mp hxE with ⟨t, _, rfl⟩
        have hch := hep_chain (t.1 + 1) (r + 1) (le_refl _) (by have := t.2; omega)
        rwa [hep_succ t.1 (by have := t.2; omega), hep_succ r (le_refl r)] at hch
    have hw_to_u : Relation.ReflTransGen (fun a b => (a, b) ∈ A') w u :=
      hA_sub_A' (hA_reach w hr_in_S u huS)
    have hu_to_y : Relation.ReflTransGen (fun a b => (a, b) ∈ A') u y := by
      rcases Finset.mem_union.mp hy with hyS | hyE
      · exact hA_sub_A' (hA_reach u huS y hyS)
      · rcases Finset.mem_image.mp hyE with ⟨t, _, rfl⟩
        have hch := hep_chain 0 (t.1 + 1) (by have := t.2; omega) (Nat.zero_le _)
        rwa [hep_zero, hep_succ t.1 (by have := t.2; omega)] at hch
    exact .trans (.trans hx_to_w hw_to_u) hu_to_y

private theorem robbins_strong_orientation {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] {D : V → V → Prop}
    (hsym : ∀ u v : V, D u v → D v u)
    (h2 : KArcStrong D 2) :
    ∃ A : Finset (V × V), IsPartialRobbins D Finset.univ A := by
  have hgrow : ∀ (rem : ℕ) (S : Finset V) (A : Finset (V × V)),
      Fintype.card V - S.card ≤ rem →
      IsPartialRobbins D S A →
      ∃ A_full : Finset (V × V), IsPartialRobbins D Finset.univ A_full := by
    intro rem
    induction rem with
    | zero =>
        intro S A hrem hPR
        have hcard_ge : Fintype.card V ≤ S.card := by omega
        have hEq : S = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by rw [Finset.card_univ]; omega)
        subst hEq
        exact ⟨A, hPR⟩
    | succ rem ih =>
        intro S A hrem hPR
        by_cases hfull : S = Finset.univ
        · subst hfull
          exact ⟨A, hPR⟩
        · rcases robbins_expand_step hsym h2 hPR hfull with ⟨S', A', hlt, hPR'⟩
          have hS'_le : S'.card ≤ Fintype.card V := by
            rw [← Finset.card_univ]
            exact Finset.card_le_card (Finset.subset_univ S')
          exact ih S' A' (by omega) hPR'
  rcases ‹Nonempty V› with ⟨v₀⟩
  have hinit : IsPartialRobbins D {v₀} ∅ := by
    refine ⟨⟨v₀, Finset.mem_singleton_self v₀⟩, ?_, ?_⟩
    · intro u v h; exact absurd h (Finset.notMem_empty _)
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  exact hgrow (Fintype.card V - ({v₀} : Finset V).card) {v₀} ∅ (le_refl _) hinit

/-- Complete unconditional resolution of the Bang-Jensen and Yeo Conjecture for ALL 2-arc-strong
symmetric (bidirected) loopless digraphs of any order via Robbins's 1939 Strong Orientation
Theorem and arc-reversal duality. -/
private theorem bang_jensen_yeo_of_symmetric {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop}
    (hsym : ∀ u v : V, D u v → D v u)
    (h2 : KArcStrong D 2) :
    HasStrongDecomp D := by
  by_cases hle1 : Fintype.card V ≤ 1
  · exact hasStrongDecomp_of_card_le_one D hle1
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases robbins_strong_orientation hsym h2 with ⟨A, _, hA_props, hA_reach⟩
    let c : V → V → Fin 2 := fun a b => if (a, b) ∈ A then 0 else 1
    refine ⟨c, fun i => ?_⟩
    fin_cases i
    · intro x y
      have hr := hA_reach x (Finset.mem_univ x) y (Finset.mem_univ y)
      induction hr with
      | refl => exact .refl
      | @tail a b _ hab ih =>
          have hd : D a b := (hA_props a b hab).2.2.1
          have hc0 : c a b = 0 := if_pos hab
          exact .tail ih ⟨hd, hc0⟩
    · intro x y
      have hr := hA_reach y (Finset.mem_univ y) x (Finset.mem_univ x)
      have hrev : ∀ {a b : V},
          Relation.ReflTransGen (fun p q => (p, q) ∈ A) a b →
          Relation.ReflTransGen (fun p q => D p q ∧ c p q = 1) b a := by
        intro a b hpath
        induction hpath with
        | refl => exact .refl
        | @tail p q _ hpq ih =>
            obtain ⟨_, _, hd_pq, hnot_qp⟩ := hA_props p q hpq
            have hd_qp : D q p := hsym p q hd_pq
            have hc1 : c q p = 1 := if_neg hnot_qp
            exact .trans (.single ⟨hd_qp, hc1⟩) ih
      exact hrev hr

/-! Section 4: Equivalence-Preserving Split Into Semicomplete (H1) and Non-Semicomplete (H2) -/

/-- Bang-Jensen and Yeo (2004): there exists a connectivity threshold k >= 3 such that every
k-arc-strong non-symmetric semicomplete loopless digraph on Fin n (n >= k + 2) admits two
arc-disjoint strongly connected spanning subdigraphs. -/
def H1 : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧
    ∀ (n : ℕ), k + 2 ≤ n →
      ∀ (D : Fin n → Fin n → Prop),
        (∀ v : Fin n, ¬ D v v) →
        (¬ ∀ u v : Fin n, D u v → D v u) →
        (∀ u v : Fin n, u ≠ v → D u v ∨ D v u) →
        (∀ F : Finset (Fin n × Fin n), F.card < k →
          IsStrong fun a b => D a b ∧ (a, b) ∉ F) →
        ∃ c : Fin n → Fin n → Fin 2,
          ∀ i : Fin 2, IsStrong fun a b => D a b ∧ c a b = i

/-- Open core of the Bang-Jensen and Yeo Strong Arc Decomposition Conjecture: there exists a
connectivity threshold k >= 3 such that every k-arc-strong non-semicomplete loopless digraph
on Fin n (n >= k + 2) admits two arc-disjoint strongly connected spanning subdigraphs. -/
def H2 : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧
    ∀ (n : ℕ), k + 2 ≤ n →
      ∀ (D : Fin n → Fin n → Prop),
        (∀ v : Fin n, ¬ D v v) →
        (∃ u v : Fin n, u ≠ v ∧ ¬ D u v ∧ ¬ D v u) →
        (∀ F : Finset (Fin n × Fin n), F.card < k →
          IsStrong fun a b => D a b ∧ (a, b) ∉ F) →
        ∃ c : Fin n → Fin n → Fin 2,
          ∀ i : Fin 2, IsStrong fun a b => D a b ∧ c a b = i

theorem main : H1 → H2 → type_of% @OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs.main := by
  rintro ⟨k₁, hk₁3, h1⟩ ⟨k₂, _, h2⟩
  let k : ℕ := max k₁ k₂
  have hk3 : 3 ≤ k := le_trans hk₁3 (le_max_left k₁ k₂)
  refine ⟨k, ?_⟩
  intro V _ _ D hloop hK
  by_cases hle1 : Fintype.card V ≤ 1
  · exact hasStrongDecomp_of_card_le_one D hle1
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    let n : ℕ := Fintype.card V
    have hkn1 : k + 1 ≤ n := card_ge_k_add_one hcard2 hloop hK
    let e : V ≃ Fin n := Fintype.equivFin V
    let D' : Fin n → Fin n → Prop := fun a b => D (e.symm a) (e.symm b)
    have hD_iff : ∀ u v : V, D u v ↔ D' (e u) (e v) := by
      intro u v
      simp [D', e.symm_apply_apply]
    have hloop' : ∀ v : Fin n, ¬ D' v v := fun v => hloop (e.symm v)
    have hK' : KArcStrong D' k := (kArcStrong_congr e hD_iff k).mp hK
    have hcard_fin : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hcard2
    apply (hasStrongDecomp_congr e hD_iff).mpr
    by_cases hsym' : ∀ u v : Fin n, D' u v → D' v u
    · exact bang_jensen_yeo_of_symmetric hsym' (kArcStrong_mono (by omega : 2 ≤ k) hK')
    · have hne_kp1 : n ≠ k + 1 := by
        intro hEq
        apply hsym'
        exact complete_symmetric_of_card_eq_k_add_one hcard_fin hloop' hK'
          (by rw [Fintype.card_fin]; exact hEq)
      by_cases hsemi : ∀ u v : Fin n, u ≠ v → D' u v ∨ D' v u
      · exact h1 n (by have := le_max_left k₁ k₂; omega) D' hloop' hsym' hsemi
          (kArcStrong_mono (le_max_left k₁ k₂) hK')
      · push Not at hsemi
        exact h2 n (by have := le_max_right k₁ k₂; omega) D' hloop' hsemi
          (kArcStrong_mono (le_max_right k₁ k₂) hK')

end OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1
