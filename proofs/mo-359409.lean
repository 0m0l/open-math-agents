import OMAStatements.S_mo_359409
import Mathlib

namespace W359409
open OMA.S_mo_359409

def v : Fin 7 → Fin 5 → ℝ :=
  ![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![-1, 1, 1, 1, 1], ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

lemma all7 : ∀ k : Fin 7, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by decide

lemma all5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide

lemma tri_cases : ∀ p : Fin 7, p.val ≤ 2 → p = 0 ∨ p = 1 ∨ p = 2 := by decide

lemma tet_cases : ∀ q : Fin 7, 3 ≤ q.val → q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by decide

lemma pick3 : ∀ a b : Fin 7, ∃ p q : Fin 7, p.val ≤ 2 ∧ 4 ≤ q.val ∧ p ≠ a ∧ p ≠ b ∧
    q ≠ a ∧ q ≠ b := by decide

lemma three_ne : ∀ p q : Fin 7, p.val ≤ 2 → 4 ≤ q.val → (3 : Fin 7) ≠ p ∧ (3 : Fin 7) ≠ q := by
  decide

def lin (a : Fin 5 → ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma lin_apply (a x : Fin 5 → ℝ) :
    lin a x = a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4 := rfl

lemma face_of_w (w : Fin 7 → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hc : 2 * w 0 + w 1 + w 2 = w 3 + w 4 + w 5 + w 6) :
    {k | w k = 0} ∈ vertexFaces v := by
  have key : ∀ k, lin ![w 0 - w 1, w 0 - w 3, w 0 - w 4, w 0 - w 5, w 0 - w 6] (v k) =
      w 0 - w k := by
    intro k
    rcases all7 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lin_apply, v] <;>
      linarith
  refine ⟨lin ![w 0 - w 1, w 0 - w 3, w 0 - w 4, w 0 - w 5, w 0 - w 6], w 0,
    fun i => by rw [key]; linarith [hw i], ?_⟩
  ext k
  simp only [Set.mem_setOf_eq]
  rw [key]
  constructor <;> intro h <;> linarith

lemma face_gen (S : Set (Fin 7)) (p q : Fin 7) (hp : p.val ≤ 2) (hq : 3 ≤ q.val)
    (hpS : p ∉ S) (hqS : q ∉ S) : S ∈ vertexFaces v := by
  classical
  obtain ⟨ind, hind⟩ : ∃ ind : Fin 7 → ℝ, ∀ k, ind k = if k ∈ S then (0 : ℝ) else 1 :=
    ⟨_, fun _ => rfl⟩
  have hind0 : ∀ k, 0 ≤ ind k := fun k => by rw [hind]; split_ifs <;> norm_num
  have hp1 : ind p = 1 := by rw [hind, if_neg hpS]
  have hq1 : ind q = 1 := by rw [hind, if_neg hqS]
  obtain ⟨t1, ht1⟩ : ∃ t1 : ℝ, t1 = ind 0 + ind 1 + ind 2 := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t2 : ℝ, t2 = ind 3 + ind 4 + ind 5 + ind 6 := ⟨_, rfl⟩
  have h1 : 1 ≤ t1 := by
    have a0 := hind0 0
    have a1 := hind0 1
    have a2 := hind0 2
    rcases tri_cases p hp with rfl | rfl | rfl <;> linarith
  have h2 : 1 ≤ t2 := by
    have a3 := hind0 3
    have a4 := hind0 4
    have a5 := hind0 5
    have a6 := hind0 6
    rcases tet_cases q hq with rfl | rfl | rfl | rfl <;> linarith
  obtain ⟨cf, hcf⟩ : ∃ cf : Fin 7 → ℝ, cf = ![t2 / 2, t2, t2, t1, t1, t1, t1] := ⟨_, rfl⟩
  have c0 : cf 0 = t2 / 2 := by rw [hcf]; rfl
  have c1 : cf 1 = t2 := by rw [hcf]; rfl
  have c2 : cf 2 = t2 := by rw [hcf]; rfl
  have c3 : cf 3 = t1 := by rw [hcf]; rfl
  have c4 : cf 4 = t1 := by rw [hcf]; rfl
  have c5 : cf 5 = t1 := by rw [hcf]; rfl
  have c6 : cf 6 = t1 := by rw [hcf]; rfl
  have hcfpos : ∀ k, 0 < cf k := by
    intro k
    rcases all7 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c0]; linarith
    · rw [c1]; linarith
    · rw [c2]; linarith
    · rw [c3]; linarith
    · rw [c4]; linarith
    · rw [c5]; linarith
    · rw [c6]; linarith
  have key := face_of_w (fun k => ind k * cf k)
    (fun k => mul_nonneg (hind0 k) (hcfpos k).le) (by
      show 2 * (ind 0 * cf 0) + ind 1 * cf 1 + ind 2 * cf 2 =
        ind 3 * cf 3 + ind 4 * cf 4 + ind 5 * cf 5 + ind 6 * cf 6
      rw [c0, c1, c2, c3, c4, c5, c6, ht1, ht2]
      ring)
  have hS : S = {k | ind k * cf k = 0} := by
    ext k
    simp only [Set.mem_setOf_eq]
    rw [hind k]
    by_cases h : k ∈ S
    · simp [h]
    · simp [h, (hcfpos k).ne']
  rw [hS]
  exact key

lemma single_face (i : Fin 7) : ({i} : Set (Fin 7)) ∈ vertexFaces v := by
  obtain ⟨p, q, hp, hq, hpa, _, hqa, _⟩ := pick3 i i
  exact face_gen {i} p q hp (by omega) (fun h => hpa (Set.mem_singleton_iff.mp h))
    (fun h => hqa (Set.mem_singleton_iff.mp h))

lemma pair_face (a b : Fin 7) : ({a, b} : Set (Fin 7)) ∈ vertexFaces v := by
  obtain ⟨p, q, hp, hq, hpa, hpb, hqa, hqb⟩ := pick3 a b
  refine face_gen {a, b} p q hp (by omega) (fun h => ?_) (fun h => ?_)
  · rcases Set.mem_insert_iff.mp h with h | h
    · exact hpa h
    · exact hpb (Set.mem_singleton_iff.mp h)
  · rcases Set.mem_insert_iff.mp h with h | h
    · exact hqa h
    · exact hqb (Set.mem_singleton_iff.mp h)

lemma bot_face : (∅ : Set (Fin 7)) ∈ vertexFaces v :=
  ⟨0, 1, fun i => by simp, by ext k; simp⟩

lemma top_face : (Set.univ : Set (Fin 7)) ∈ vertexFaces v :=
  ⟨0, 0, fun i => by simp, by ext k; simp⟩

lemma v_zero : v 0 = 0 := by
  ext j
  rcases all5 j with rfl | rfl | rfl | rfl | rfl <;> simp [v]

lemma nonface (s : Set (Fin 7)) (hs : s ∈ vertexFaces v) (m0 : (0 : Fin 7) ∈ s)
    (m1 : (1 : Fin 7) ∈ s) (m2 : (2 : Fin 7) ∈ s) : s = Set.univ := by
  obtain ⟨L, c, hle, rfl⟩ := hs
  simp only [Set.mem_setOf_eq] at m0 m1 m2
  have hc : c = 0 := by rw [← m0, v_zero, map_zero]
  have hrel : v 3 + v 4 + v 5 + v 6 = v 1 + v 2 := by
    ext j
    simp only [Pi.add_apply]
    rcases all5 j with rfl | rfl | rfl | rfl | rfl <;> simp [v] <;> norm_num
  have hL := congrArg L hrel
  simp only [map_add] at hL
  have l3 := hle 3
  have l4 := hle 4
  have l5 := hle 5
  have l6 := hle 6
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  rcases all7 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m0
  · exact m1
  · exact m2
  all_goals linarith

lemma v_inj : Function.Injective v := by
  intro i j h
  have h' := congrArg (fun x : Fin 5 → ℝ => x 0 + 2 * x 1 + 3 * x 2 + 4 * x 3 + 5 * x 4) h
  rcases all7 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases all7 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso; simp [v] at h' <;> norm_num at h')

lemma v_span : affineSpan ℝ (Set.range v) = ⊤ := by
  refine SetLike.ext fun x => ⟨fun _ => AffineSubspace.mem_top ℝ (Fin 5 → ℝ) x, fun _ => ?_⟩
  have hmem : ∀ k, v k ∈ affineSpan ℝ (Set.range v) :=
    fun k => subset_affineSpan ℝ _ ⟨k, rfl⟩
  have h0 : (0 : Fin 5 → ℝ) ∈ affineSpan ℝ (Set.range v) := by
    have := hmem 0
    rwa [v_zero] at this
  have hsm : ∀ (c : ℝ) (y : Fin 5 → ℝ), y ∈ affineSpan ℝ (Set.range v) →
      c • y ∈ affineSpan ℝ (Set.range v) := by
    intro c y hy
    have := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (Set.range v)) c hy h0 h0
    simpa using this
  have hadd : ∀ y z : Fin 5 → ℝ, y ∈ affineSpan ℝ (Set.range v) →
      z ∈ affineSpan ℝ (Set.range v) → y + z ∈ affineSpan ℝ (Set.range v) := by
    intro y z hy hz
    have := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (Set.range v)) 1 hy h0 hz
    simpa using this
  have hx : x = x 0 • v 1 + (x 1 • v 3 + (x 2 • v 4 + (x 3 • v 5 + x 4 • v 6))) := by
    ext j
    rcases all5 j with rfl | rfl | rfl | rfl | rfl <;> simp [v]
  rw [hx]
  exact hadd _ _ (hsm _ _ (hmem 1)) (hadd _ _ (hsm _ _ (hmem 3))
    (hadd _ _ (hsm _ _ (hmem 4)) (hadd _ _ (hsm _ _ (hmem 5)) (hsm _ _ (hmem 6)))))

lemma small (e : ↥(vertexFaces v) ≃o ↥(vertexFaces v)) (c : Fin 7) :
    ∃ a, (e.symm ⟨{c}, single_face c⟩).val ⊆ {a} := by
  by_cases hne : (e.symm ⟨{c}, single_face c⟩).val.Nonempty
  · obtain ⟨a, ha⟩ := hne
    have key : ∀ k, k ∈ (e.symm ⟨{c}, single_face c⟩).val →
        e ⟨{k}, single_face k⟩ = ⟨{c}, single_face c⟩ := by
      intro k hk
      have h1 : (⟨{k}, single_face k⟩ : ↥(vertexFaces v)) ≤ e.symm ⟨{c}, single_face c⟩ := by
        show ({k} : Set (Fin 7)) ⊆ (e.symm ⟨{c}, single_face c⟩).val
        exact Set.singleton_subset_iff.mpr hk
      have h2 := e.monotone h1
      rw [e.apply_symm_apply] at h2
      have h2' : (e ⟨{k}, single_face k⟩).val ⊆ ({c} : Set (Fin 7)) := h2
      have h3 : (e ⟨{k}, single_face k⟩).val.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have h4 : e ⟨{k}, single_face k⟩ ≤ e ⟨∅, bot_face⟩ := by
          show (e ⟨{k}, single_face k⟩).val ⊆ (e ⟨∅, bot_face⟩).val
          rw [hemp]
          exact Set.empty_subset _
        have h5 : (⟨{k}, single_face k⟩ : ↥(vertexFaces v)) ≤ ⟨∅, bot_face⟩ :=
          e.le_iff_le.mp h4
        have h5' : ({k} : Set (Fin 7)) ⊆ ∅ := h5
        exact h5' (Set.mem_singleton k)
      obtain ⟨m, hm⟩ := h3
      have hmc : m = c := h2' hm
      apply Subtype.ext
      apply Set.Subset.antisymm h2'
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx, ← hmc]
      exact hm
    refine ⟨a, fun b hb => ?_⟩
    have h6 := e.injective ((key a ha).trans (key b hb).symm)
    have h7 : ({a} : Set (Fin 7)) = {b} := congrArg Subtype.val h6
    exact Set.mem_singleton_iff.mpr (Set.singleton_eq_singleton_iff.mp h7).symm
  · exact ⟨0, by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.empty_subset _⟩

lemma final (e : ↥(vertexFaces v) ≃o ↥(vertexFaces v))
    (he : (e ⟨{3}, single_face 3⟩).val = ({0} : Set (Fin 7))) : False := by
  obtain ⟨a, ha⟩ := small e 1
  obtain ⟨b, hb⟩ := small e 2
  obtain ⟨p, q, hp, hq, hpa, hpb, hqa, hqb⟩ := pick3 a b
  have htf : {k : Fin 7 | k ≠ p ∧ k ≠ q} ∈ vertexFaces v :=
    face_gen _ p q hp (by omega) (fun h => h.1 rfl) (fun h => h.2 rfl)
  obtain ⟨t, htv⟩ : ∃ t : ↥(vertexFaces v), t.val = {k : Fin 7 | k ≠ p ∧ k ≠ q} :=
    ⟨⟨_, htf⟩, rfl⟩
  have h3 : (⟨{3}, single_face 3⟩ : ↥(vertexFaces v)) ≤ t := by
    show ({3} : Set (Fin 7)) ⊆ t.val
    rw [htv]
    intro k hk
    rw [Set.mem_singleton_iff] at hk
    rw [hk]
    exact three_ne p q hp hq
  have h1 : e.symm ⟨{1}, single_face 1⟩ ≤ t := by
    show (e.symm ⟨{1}, single_face 1⟩).val ⊆ t.val
    rw [htv]
    intro k hk
    have hka : k = a := ha hk
    rw [hka]
    exact ⟨fun h => hpa h.symm, fun h => hqa h.symm⟩
  have h2 : e.symm ⟨{2}, single_face 2⟩ ≤ t := by
    show (e.symm ⟨{2}, single_face 2⟩).val ⊆ t.val
    rw [htv]
    intro k hk
    have hkb : k = b := hb hk
    rw [hkb]
    exact ⟨fun h => hpb h.symm, fun h => hqb h.symm⟩
  have g3 := e.monotone h3
  have g1 := e.monotone h1
  have g2 := e.monotone h2
  rw [e.apply_symm_apply] at g1 g2
  have g3' : (e ⟨{3}, single_face 3⟩).val ⊆ (e t).val := g3
  have g1' : ({1} : Set (Fin 7)) ⊆ (e t).val := g1
  have g2' : ({2} : Set (Fin 7)) ⊆ (e t).val := g2
  have m0 : (0 : Fin 7) ∈ (e t).val := g3' (by rw [he]; exact Set.mem_singleton 0)
  have m1 : (1 : Fin 7) ∈ (e t).val := g1' (Set.mem_singleton 1)
  have m2 : (2 : Fin 7) ∈ (e t).val := g2' (Set.mem_singleton 2)
  have huniv : (e t).val = Set.univ := nonface (e t).val (e t).property m0 m1 m2
  have g4 : e ⟨Set.univ, top_face⟩ ≤ e t := by
    show (e ⟨Set.univ, top_face⟩).val ⊆ (e t).val
    rw [huniv]
    exact Set.subset_univ _
  have g5 : (⟨Set.univ, top_face⟩ : ↥(vertexFaces v)) ≤ t := e.le_iff_le.mp g4
  have g5' : (Set.univ : Set (Fin 7)) ⊆ t.val := g5
  have hpt := g5' (Set.mem_univ p)
  rw [htv] at hpt
  exact hpt.1 rfl

end W359409

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359409.main) := by
  intro h
  have hgraph : ∀ i j : Fin 7, ∃ e : Equiv.Perm (Fin 7), e i = j ∧
      ∀ a b : Fin 7, a ≠ b →
        (({a, b} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces W359409.v ↔
         ({e a, e b} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces W359409.v) :=
    fun i j => ⟨Equiv.swap i j, Equiv.swap_apply_left i j,
      fun a b _ => ⟨fun _ => W359409.pair_face _ _, fun _ => W359409.pair_face _ _⟩⟩
  obtain ⟨e, he⟩ := h 5 7 W359409.v W359409.v_inj W359409.v_span W359409.single_face hgraph 3 0
  exact W359409.final e he
