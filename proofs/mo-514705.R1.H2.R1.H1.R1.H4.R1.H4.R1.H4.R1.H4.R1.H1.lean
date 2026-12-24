import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Three distinct three-element members inside at most five points force an abundant coordinate
(Poonen FC(3, 5) = 3, leaf mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1).

Let U = A union B union C, so U has size 4 or 5. Pulling A, B, C back to Fin 4 or Fin 5 and
applying a precomputed coordinate permutation table maps (A, B, C) in O(1) per case to one
canonical 4-point configuration or one of three canonical 5-point configurations. For each
canonical configuration we exhibit explicit positive integer Poonen weights supported on U
such that every nonempty outside-trace fiber has nonnegative weighted excess, certified by
Farkas linear combinations of union-closure inequalities.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

open Finset

private def decode (c i : ℕ) : Finset (Fin c) :=
  univ.filter (fun a : Fin c => i.testBit a.val)

private lemma decode_union (c i j : ℕ) :
    decode c (i ||| j) = decode c i ∪ decode c j := by
  ext a
  simp [decode]

private lemma indexed_sum {α : Type} [Fintype α] [DecidableEq α] (D : Finset α) (I : List ℕ)
    (d : ℕ → α) (s : α → ℤ) (all : (I.map d).toFinset = univ) (nd : (I.map d).Nodup) :
    ∑ u ∈ D, s u = (I.map (fun i => s (d i) * (if d i ∈ D then (1 : ℤ) else 0))).sum := by
  have h : (univ.filter (· ∈ D) : Finset α) = D := by ext; simp
  calc
    _ = ∑ u : α, if u ∈ D then s u else 0 := by rw [← sum_filter, h]
    _ = ((I.map d).map (fun u => if u ∈ D then s u else 0)).sum := by
      rw [← List.sum_toFinset _ nd, all]
    _ = _ := by simp [List.map_map, Function.comp_def, mul_ite]

private lemma indicator_join {α : Type} [DecidableEq α] (D : Finset (Finset α))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (d : ℕ → Finset α) (du : ∀ i j, d (i ||| j) = d i ∪ d j) (i j : ℕ) :
    (if d i ∈ D then (1 : ℤ) else 0) + (if d j ∈ D then 1 else 0) -
      (if d (i ||| j) ∈ D then 1 else 0) ≤ 1 := by
  rw [du]
  by_cases a : d i ∈ D <;> by_cases b : d j ∈ D
  · simp [a, b, closed _ a _ b]
  all_goals split_ifs <;> omega

private lemma indicator_force {α : Type} [DecidableEq α] (D : Finset (Finset α))
    (d : ℕ → Finset α) (du : ∀ i j, d (i ||| j) = d i ∪ d j) {t : ℕ}
    (h : ∀ U ∈ D, U ∪ d t ∈ D) (i : ℕ) :
    (if d i ∈ D then (1 : ℤ) else 0) ≤ (if d (i ||| t) ∈ D then 1 else 0) := by
  rw [du]
  by_cases hi : d i ∈ D
  · simp [hi, h _ hi]
  · simp [hi]; split_ifs <;> omega

private lemma embedded_witness {m c : ℕ} (F : Finset (Finset (Fin m)))
    (e : Fin c ↪ Fin m) (w : Fin c → ℕ)
    (hwp : 0 < ∑ i : Fin c, w i)
    (hw : (0 : ℤ) ≤ ∑ X ∈ F,
      (2 * (∑ i : Fin c, if e i ∈ X then (w i : ℤ) else 0) - ∑ i : Fin c, (w i : ℤ))) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  by_contra! hfail
  have hsum : ∑ i : Fin c, w i * (2 * (F.filter (e i ∈ ·)).card + 1) ≤
      ∑ i : Fin c, w i * F.card :=
    sum_le_sum (fun i _ => Nat.mul_le_mul_left (w i) (hfail (e i)))
  simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul] at hsum
  have hinc : (∑ X ∈ F, ∑ i : Fin c, if e i ∈ X then w i else 0) =
      ∑ i : Fin c, w i * (F.filter (e i ∈ ·)).card := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    simp [Nat.mul_comm]
  have htwice : (∑ i : Fin c, w i * (2 * (F.filter (e i ∈ ·)).card)) =
      2 * (∑ X ∈ F, ∑ i : Fin c, if e i ∈ X then w i else 0) := by
    rw [hinc, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [htwice] at hsum
  have hexpand :
      (∑ X ∈ F, (2 * (∑ i : Fin c, if e i ∈ X then (w i : ℤ) else 0) - ∑ i : Fin c, (w i : ℤ))) =
      2 * (∑ X ∈ F, ∑ i : Fin c, if e i ∈ X then (w i : ℤ) else 0) -
        (F.card : ℤ) * (∑ i : Fin c, (w i : ℤ)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [hexpand] at hw
  have hcast :
      (2 * (∑ X ∈ F, ∑ i : Fin c, if e i ∈ X then w i else 0) + ∑ i : Fin c, w i : ℤ) ≤
      ((∑ i : Fin c, w i) * F.card : ℤ) := by
    exact_mod_cast hsum
  push_cast at hcast
  rw [mul_comm (∑ i : Fin c, (w i : ℤ)) (F.card : ℤ)] at hcast
  have hwpos : (0 : ℤ) < ∑ i : Fin c, (w i : ℤ) := by exact_mod_cast hwp
  linarith

private lemma reduce_to_fibers {m c : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (e : Fin c ↪ Fin m) (w : Fin c → ℕ) (hwp : 0 < ∑ i : Fin c, w i)
    (T₁ T₂ T₃ : Finset (Fin c))
    (hT₁ : T₁.map e ∈ F) (hT₂ : T₂.map e ∈ F) (hT₃ : T₃.map e ∈ F)
    (hcov : T₁ ∪ T₂ ∪ T₃ = univ)
    (hfiber : ∀ D : Finset (Finset (Fin c)),
      (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) →
      (∀ U ∈ D, U ∪ T₁ ∈ D) →
      (∀ U ∈ D, U ∪ T₂ ∈ D) →
      (∀ U ∈ D, U ∪ T₃ ∈ D) →
      univ ∈ D →
      (0 : ℤ) ≤ ∑ U ∈ D, (2 * (∑ i ∈ U, (w i : ℤ)) - ∑ i : Fin c, (w i : ℤ))) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  apply embedded_witness F e w hwp
  let B : Finset (Fin m) := (univ : Finset (Fin c)).map e
  let f (X : Finset (Fin m)) : ℤ :=
    2 * (∑ i : Fin c, if e i ∈ X then (w i : ℤ) else 0) - ∑ i : Fin c, (w i : ℤ)
  change (0 : ℤ) ≤ ∑ X ∈ F, f X
  have hmaps : ∀ X ∈ F, X \ B ∈ F.image (· \ B) := fun X hX => mem_image_of_mem _ hX
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_nonneg
  intro K hK
  obtain ⟨X₀, hX₀F, hX₀K⟩ := mem_image.mp hK
  have hdisj : Disjoint K B := by
    rw [← hX₀K]
    exact disjoint_sdiff_self_left
  let lift (U : Finset (Fin c)) : Finset (Fin m) := K ∪ U.map e
  let D : Finset (Finset (Fin c)) := univ.filter (fun U => lift U ∈ F)
  have hmemD (U : Finset (Fin c)) : U ∈ D ↔ lift U ∈ F := by simp [D]
  have hsubB (U : Finset (Fin c)) : U.map e ⊆ B := map_subset_map.mpr (subset_univ U)
  have hmem_lift (U : Finset (Fin c)) (i : Fin c) : e i ∈ lift U ↔ i ∈ U := by
    have heiB : e i ∈ B := mem_map_of_mem e (mem_univ i)
    have heiK : e i ∉ K := disjoint_right.mp hdisj heiB
    simp [lift, heiK]
  have hlift_sdiff (U : Finset (Fin c)) : lift U \ B = K := by
    ext x
    simp only [lift, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hxK | hxU, hxB⟩
      · exact hxK
      · exact (hxB (hsubB U hxU)).elim
    · intro hxK
      exact ⟨Or.inl hxK, disjoint_left.mp hdisj hxK⟩
  have hinj : Function.Injective lift := by
    intro U V heq
    ext i
    rw [← hmem_lift U i, ← hmem_lift V i, heq]
  have himg : D.image lift = F.filter (fun X => X \ B = K) := by
    ext Y
    simp only [mem_image, hmemD, mem_filter]
    constructor
    · rintro ⟨U, hUF, rfl⟩
      exact ⟨hUF, hlift_sdiff U⟩
    · rintro ⟨hYF, hYK⟩
      let U : Finset (Fin c) := univ.filter (fun i : Fin c => e i ∈ Y)
      have hUY : lift U = Y := by
        ext x
        simp only [lift, mem_union]
        by_cases hxB : x ∈ B
        · obtain ⟨i, _, rfl⟩ := mem_map.mp hxB
          have heiK : e i ∉ K := disjoint_right.mp hdisj hxB
          simp [U, heiK]
        · have hxK : x ∈ K ↔ x ∈ Y := by rw [← hYK]; simp [hxB]
          have hxU : x ∉ U.map e := fun h => hxB (hsubB U h)
          simp [hxK, hxU]
      exact ⟨U, hUY.symm ▸ hYF, hUY⟩
  rw [← himg, sum_image (fun U _ V _ h => hinj h)]
  have hfeq : ∀ U ∈ D, f (lift U) = 2 * (∑ i ∈ U, (w i : ℤ)) - ∑ i : Fin c, (w i : ℤ) := by
    intro U _
    dsimp [f]
    congr 2
    rw [← sum_filter]
    congr 1
    ext i
    simp [hmem_lift U i]
  rw [sum_congr rfl hfeq]
  have hDuc : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D := by
    intro U hU V hV
    rw [hmemD] at hU hV ⊢
    have hu := huc (lift U) hU (lift V) hV
    have heq : lift U ∪ lift V = lift (U ∪ V) := by
      dsimp [lift]
      rw [map_union]
      ext x
      simp only [mem_union]
      tauto
    rwa [← heq]
  have hDforce : ∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D := by
    intro H hHF U hU
    rw [hmemD] at hU ⊢
    have hu := huc (lift U) hU (H.map e) hHF
    have heq : lift U ∪ H.map e = lift (U ∪ H) := by
      dsimp [lift]
      rw [map_union]
      ext x
      simp only [mem_union]
      tauto
    rwa [← heq]
  have hX₀mem : X₀ ∈ D.image lift := by
    rw [himg]
    exact mem_filter.mpr ⟨hX₀F, hX₀K⟩
  obtain ⟨U₀, hU₀D, _⟩ := mem_image.mp hX₀mem
  have h1 := hDforce T₁ hT₁ U₀ hU₀D
  have h2 := hDforce T₂ hT₂ _ h1
  have h3 := hDforce T₃ hT₃ _ h2
  have hunivD : univ ∈ D := by
    have heq : U₀ ∪ T₁ ∪ T₂ ∪ T₃ = univ := by
      have hassoc : U₀ ∪ T₁ ∪ T₂ ∪ T₃ = U₀ ∪ (T₁ ∪ T₂ ∪ T₃) := by
        ext i; simp only [mem_union]; tauto
      rw [hassoc, hcov]
      ext i; simp
    rwa [← heq]
  exact hfiber D hDuc (hDforce T₁ hT₁) (hDforce T₂ hT₂) (hDforce T₃ hT₃) hunivD

private lemma coordinates {V : Type} [DecidableEq V] (B : Finset V) {b : ℕ} (size : B.card = b) :
    ∃ e : Fin b ↪ V, univ.map e = B := by
  classical
  let h : Fin b ≃ B := Fintype.equivOfCardEq (by simpa using size.symm)
  let e := h.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  refine ⟨e, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := mem_map.mp hv
    exact (h i).2
  · intro hv
    exact mem_map.mpr ⟨h.symm ⟨v, hv⟩, mem_univ _, congrArg Subtype.val (h.apply_symm_apply _)⟩

private lemma pullback_triples {m c : ℕ} (A B C : Finset (Fin m))
    (hA3 : A.card = 3) (hB3 : B.card = 3) (hC3 : C.card = 3)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hUc : (A ∪ B ∪ C).card = c) :
    ∃ (e₀ : Fin c ↪ Fin m) (A' B' C' : Finset (Fin c)),
      A'.map e₀ = A ∧ B'.map e₀ = B ∧ C'.map e₀ = C ∧
      A'.card = 3 ∧ B'.card = 3 ∧ C'.card = 3 ∧
      A' ≠ B' ∧ A' ≠ C' ∧ B' ≠ C' ∧ A' ∪ B' ∪ C' = univ := by
  obtain ⟨e₀, he₀⟩ := coordinates (A ∪ B ∪ C) hUc
  let pull (X : Finset (Fin m)) : Finset (Fin c) := univ.filter (fun i : Fin c => e₀ i ∈ X)
  have hpull_map : ∀ X : Finset (Fin m), X ⊆ A ∪ B ∪ C → (pull X).map e₀ = X := by
    intro X hXU
    ext y
    simp only [pull, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hiX, rfl⟩
      exact hiX
    · intro hyX
      have hyU : y ∈ (univ : Finset (Fin c)).map e₀ := he₀.symm ▸ hXU hyX
      obtain ⟨i, _, rfl⟩ := mem_map.mp hyU
      exact ⟨i, hyX, rfl⟩
  have hAU : A ⊆ A ∪ B ∪ C := subset_union_left.trans subset_union_left
  have hBU : B ⊆ A ∪ B ∪ C := subset_union_right.trans subset_union_left
  have hCU : C ⊆ A ∪ B ∪ C := subset_union_right
  let A' := pull A
  let B' := pull B
  let C' := pull C
  have hA'm : A'.map e₀ = A := hpull_map A hAU
  have hB'm : B'.map e₀ = B := hpull_map B hBU
  have hC'm : C'.map e₀ = C := hpull_map C hCU
  refine ⟨e₀, A', B', C', hA'm, hB'm, hC'm,
    by rw [← card_map e₀, hA'm, hA3],
    by rw [← card_map e₀, hB'm, hB3],
    by rw [← card_map e₀, hC'm, hC3],
    fun h => hAB (by rw [← hA'm, ← hB'm, h]),
    fun h => hAC (by rw [← hA'm, ← hC'm, h]),
    fun h => hBC (by rw [← hB'm, ← hC'm, h]), ?_⟩
  apply Finset.map_injective e₀
  rw [map_union, map_union, hA'm, hB'm, hC'm, he₀]

private def triples4 : List ℕ := [7, 11, 13, 14]
private def triples5 : List ℕ := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28]

private def perms4Used : List (List (Fin 4)) := [[(0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4)], [(1 : Fin 4), (0 : Fin 4), (2 : Fin 4), (3 : Fin 4)], [(2 : Fin 4), (0 : Fin 4), (1 : Fin 4), (3 : Fin 4)], [(3 : Fin 4), (0 : Fin 4), (1 : Fin 4), (2 : Fin 4)]]

private def perms5Used : List (List (Fin 5)) :=
  [[(0 : Fin 5), (1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5)],
  [(1 : Fin 5), (0 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5)],
  [(0 : Fin 5), (1 : Fin 5), (3 : Fin 5), (2 : Fin 5), (4 : Fin 5)],
  [(1 : Fin 5), (0 : Fin 5), (3 : Fin 5), (2 : Fin 5), (4 : Fin 5)],
  [(0 : Fin 5), (1 : Fin 5), (2 : Fin 5), (4 : Fin 5), (3 : Fin 5)],
  [(0 : Fin 5), (2 : Fin 5), (1 : Fin 5), (3 : Fin 5), (4 : Fin 5)],
  [(2 : Fin 5), (0 : Fin 5), (1 : Fin 5), (3 : Fin 5), (4 : Fin 5)],
  [(0 : Fin 5), (2 : Fin 5), (3 : Fin 5), (1 : Fin 5), (4 : Fin 5)],
  [(2 : Fin 5), (0 : Fin 5), (3 : Fin 5), (1 : Fin 5), (4 : Fin 5)],
  [(1 : Fin 5), (0 : Fin 5), (2 : Fin 5), (4 : Fin 5), (3 : Fin 5)],
  [(2 : Fin 5), (0 : Fin 5), (1 : Fin 5), (4 : Fin 5), (3 : Fin 5)],
  [(1 : Fin 5), (2 : Fin 5), (0 : Fin 5), (3 : Fin 5), (4 : Fin 5)],
  [(1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (0 : Fin 5), (4 : Fin 5)],
  [(2 : Fin 5), (1 : Fin 5), (3 : Fin 5), (0 : Fin 5), (4 : Fin 5)],
  [(0 : Fin 5), (1 : Fin 5), (4 : Fin 5), (2 : Fin 5), (3 : Fin 5)],
  [(1 : Fin 5), (0 : Fin 5), (4 : Fin 5), (2 : Fin 5), (3 : Fin 5)],
  [(0 : Fin 5), (2 : Fin 5), (4 : Fin 5), (1 : Fin 5), (3 : Fin 5)],
  [(2 : Fin 5), (0 : Fin 5), (4 : Fin 5), (1 : Fin 5), (3 : Fin 5)],
  [(1 : Fin 5), (2 : Fin 5), (0 : Fin 5), (4 : Fin 5), (3 : Fin 5)],
  [(1 : Fin 5), (2 : Fin 5), (4 : Fin 5), (0 : Fin 5), (3 : Fin 5)],
  [(2 : Fin 5), (1 : Fin 5), (4 : Fin 5), (0 : Fin 5), (3 : Fin 5)],
  [(3 : Fin 5), (4 : Fin 5), (0 : Fin 5), (1 : Fin 5), (2 : Fin 5)],
  [(3 : Fin 5), (4 : Fin 5), (0 : Fin 5), (2 : Fin 5), (1 : Fin 5)],
  [(3 : Fin 5), (4 : Fin 5), (1 : Fin 5), (2 : Fin 5), (0 : Fin 5)],
  [(0 : Fin 5), (1 : Fin 5), (3 : Fin 5), (4 : Fin 5), (2 : Fin 5)],
  [(0 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5), (1 : Fin 5)],
  [(0 : Fin 5), (3 : Fin 5), (1 : Fin 5), (2 : Fin 5), (4 : Fin 5)],
  [(3 : Fin 5), (0 : Fin 5), (1 : Fin 5), (2 : Fin 5), (4 : Fin 5)],
  [(3 : Fin 5), (0 : Fin 5), (2 : Fin 5), (1 : Fin 5), (4 : Fin 5)],
  [(1 : Fin 5), (0 : Fin 5), (3 : Fin 5), (4 : Fin 5), (2 : Fin 5)],
  [(1 : Fin 5), (3 : Fin 5), (0 : Fin 5), (2 : Fin 5), (4 : Fin 5)],
  [(1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5), (0 : Fin 5)],
  [(3 : Fin 5), (0 : Fin 5), (1 : Fin 5), (4 : Fin 5), (2 : Fin 5)],
  [(3 : Fin 5), (1 : Fin 5), (2 : Fin 5), (0 : Fin 5), (4 : Fin 5)],
  [(0 : Fin 5), (1 : Fin 5), (4 : Fin 5), (3 : Fin 5), (2 : Fin 5)],
  [(1 : Fin 5), (0 : Fin 5), (4 : Fin 5), (3 : Fin 5), (2 : Fin 5)],
  [(2 : Fin 5), (4 : Fin 5), (0 : Fin 5), (1 : Fin 5), (3 : Fin 5)],
  [(0 : Fin 5), (3 : Fin 5), (4 : Fin 5), (1 : Fin 5), (2 : Fin 5)],
  [(1 : Fin 5), (3 : Fin 5), (0 : Fin 5), (4 : Fin 5), (2 : Fin 5)],
  [(2 : Fin 5), (4 : Fin 5), (0 : Fin 5), (3 : Fin 5), (1 : Fin 5)],
  [(1 : Fin 5), (3 : Fin 5), (4 : Fin 5), (0 : Fin 5), (2 : Fin 5)],
  [(2 : Fin 5), (4 : Fin 5), (1 : Fin 5), (3 : Fin 5), (0 : Fin 5)],
  [(2 : Fin 5), (3 : Fin 5), (0 : Fin 5), (1 : Fin 5), (4 : Fin 5)],
  [(2 : Fin 5), (1 : Fin 5), (3 : Fin 5), (4 : Fin 5), (0 : Fin 5)],
  [(3 : Fin 5), (0 : Fin 5), (2 : Fin 5), (4 : Fin 5), (1 : Fin 5)],
  [(3 : Fin 5), (1 : Fin 5), (2 : Fin 5), (4 : Fin 5), (0 : Fin 5)],
  [(0 : Fin 5), (2 : Fin 5), (4 : Fin 5), (3 : Fin 5), (1 : Fin 5)],
  [(1 : Fin 5), (4 : Fin 5), (0 : Fin 5), (2 : Fin 5), (3 : Fin 5)],
  [(0 : Fin 5), (3 : Fin 5), (4 : Fin 5), (2 : Fin 5), (1 : Fin 5)],
  [(1 : Fin 5), (4 : Fin 5), (0 : Fin 5), (3 : Fin 5), (2 : Fin 5)],
  [(2 : Fin 5), (3 : Fin 5), (0 : Fin 5), (4 : Fin 5), (1 : Fin 5)],
  [(1 : Fin 5), (4 : Fin 5), (2 : Fin 5), (3 : Fin 5), (0 : Fin 5)],
  [(2 : Fin 5), (3 : Fin 5), (4 : Fin 5), (0 : Fin 5), (1 : Fin 5)],
  [(3 : Fin 5), (2 : Fin 5), (4 : Fin 5), (0 : Fin 5), (1 : Fin 5)],
  [(0 : Fin 5), (4 : Fin 5), (1 : Fin 5), (2 : Fin 5), (3 : Fin 5)],
  [(1 : Fin 5), (2 : Fin 5), (4 : Fin 5), (3 : Fin 5), (0 : Fin 5)],
  [(0 : Fin 5), (4 : Fin 5), (1 : Fin 5), (3 : Fin 5), (2 : Fin 5)],
  [(1 : Fin 5), (3 : Fin 5), (4 : Fin 5), (2 : Fin 5), (0 : Fin 5)],
  [(2 : Fin 5), (3 : Fin 5), (1 : Fin 5), (4 : Fin 5), (0 : Fin 5)],
  [(2 : Fin 5), (1 : Fin 5), (4 : Fin 5), (3 : Fin 5), (0 : Fin 5)],
  [(0 : Fin 5), (4 : Fin 5), (2 : Fin 5), (3 : Fin 5), (1 : Fin 5)],
  [(2 : Fin 5), (3 : Fin 5), (4 : Fin 5), (1 : Fin 5), (0 : Fin 5)],
  [(3 : Fin 5), (1 : Fin 5), (4 : Fin 5), (2 : Fin 5), (0 : Fin 5)],
  [(3 : Fin 5), (2 : Fin 5), (4 : Fin 5), (1 : Fin 5), (0 : Fin 5)],
  [(4 : Fin 5), (0 : Fin 5), (1 : Fin 5), (2 : Fin 5), (3 : Fin 5)],
  [(4 : Fin 5), (0 : Fin 5), (2 : Fin 5), (1 : Fin 5), (3 : Fin 5)],
  [(4 : Fin 5), (0 : Fin 5), (1 : Fin 5), (3 : Fin 5), (2 : Fin 5)],
  [(4 : Fin 5), (1 : Fin 5), (2 : Fin 5), (0 : Fin 5), (3 : Fin 5)],
  [(4 : Fin 5), (0 : Fin 5), (3 : Fin 5), (1 : Fin 5), (2 : Fin 5)],
  [(4 : Fin 5), (1 : Fin 5), (3 : Fin 5), (0 : Fin 5), (2 : Fin 5)],
  [(4 : Fin 5), (0 : Fin 5), (2 : Fin 5), (3 : Fin 5), (1 : Fin 5)],
  [(4 : Fin 5), (1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (0 : Fin 5)],
  [(4 : Fin 5), (0 : Fin 5), (3 : Fin 5), (2 : Fin 5), (1 : Fin 5)],
  [(4 : Fin 5), (2 : Fin 5), (3 : Fin 5), (0 : Fin 5), (1 : Fin 5)],
  [(4 : Fin 5), (1 : Fin 5), (3 : Fin 5), (2 : Fin 5), (0 : Fin 5)],
  [(4 : Fin 5), (2 : Fin 5), (3 : Fin 5), (1 : Fin 5), (0 : Fin 5)]]

private def wit4Table : List (List (List ℕ)) := [[[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 2], [0, 1, 2, 0]], [[0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 3], [1, 0, 3, 0]], [[0, 0, 0, 2], [0, 0, 0, 3], [0, 0, 0, 0], [2, 3, 0, 0]], [[0, 1, 2, 0], [1, 0, 3, 0], [2, 3, 0, 0], [0, 0, 0, 0]]]

private def wit5Table : List (List (List ℕ)) := [
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 2, 3, 0], [0, 0, 0, 0, 4, 5, 6, 7, 5, 8], [0, 0, 0, 0, 9, 10, 11, 11, 12, 13], [0, 0, 4, 9, 0, 0, 0, 14, 15, 4], [0, 0, 5, 10, 0, 0, 0, 16, 10, 17], [0, 1, 6, 11, 0, 0, 0, 18, 19, 20], [0, 2, 7, 11, 14, 16, 18, 0, 21, 22], [0, 3, 5, 12, 15, 10, 19, 21, 0, 23], [0, 0, 8, 13, 4, 17, 20, 22, 23, 0]],
  [[0, 0, 0, 0, 0, 0, 1, 2, 3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 24, 25, 26, 26, 27, 28], [0, 0, 0, 0, 29, 30, 31, 32, 30, 33], [0, 0, 24, 29, 0, 34, 35, 0, 0, 24], [0, 0, 25, 30, 34, 0, 36, 37, 38, 39], [1, 0, 26, 31, 35, 36, 0, 32, 40, 41], [2, 0, 26, 32, 0, 37, 32, 0, 0, 22], [3, 0, 27, 30, 0, 38, 40, 0, 0, 23], [0, 0, 28, 33, 24, 39, 41, 22, 23, 0]],
  [[0, 0, 0, 0, 4, 5, 6, 7, 5, 8], [0, 0, 0, 0, 24, 25, 26, 26, 27, 28], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 42, 42, 43, 44, 45, 42], [4, 24, 0, 42, 0, 46, 47, 48, 49, 50], [5, 25, 0, 42, 46, 0, 36, 0, 25, 0], [6, 26, 0, 43, 47, 36, 0, 44, 51, 52], [7, 26, 0, 44, 48, 0, 44, 0, 21, 0], [5, 27, 0, 45, 49, 25, 51, 21, 0, 53], [8, 28, 0, 42, 50, 0, 52, 0, 53, 0]],
  [[0, 0, 0, 0, 9, 10, 11, 11, 12, 13], [0, 0, 0, 0, 29, 30, 31, 32, 30, 33], [0, 0, 0, 0, 42, 42, 43, 44, 45, 42], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [9, 29, 42, 0, 0, 54, 55, 56, 57, 58], [10, 30, 42, 0, 54, 0, 59, 60, 45, 61], [11, 31, 43, 0, 55, 59, 0, 31, 0, 0], [11, 32, 44, 0, 56, 60, 31, 0, 62, 63], [12, 30, 45, 0, 57, 45, 0, 62, 0, 0], [13, 33, 42, 0, 58, 61, 0, 63, 0, 0]],
  [[0, 0, 4, 9, 0, 0, 0, 14, 15, 4], [0, 0, 24, 29, 0, 34, 35, 0, 0, 24], [4, 24, 0, 42, 0, 46, 47, 48, 49, 50], [9, 29, 42, 0, 0, 54, 55, 56, 57, 58], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 34, 46, 54, 0, 0, 0, 54, 64, 65], [0, 35, 47, 55, 0, 0, 0, 66, 47, 67], [14, 0, 48, 56, 0, 54, 66, 0, 0, 68], [15, 0, 49, 57, 0, 64, 47, 0, 0, 69], [4, 24, 50, 58, 0, 65, 67, 68, 69, 0]],
  [[0, 0, 5, 10, 0, 0, 0, 16, 10, 17], [0, 0, 25, 30, 34, 0, 36, 37, 38, 39], [5, 25, 0, 42, 46, 0, 36, 0, 25, 0], [10, 30, 42, 0, 54, 0, 59, 60, 45, 61], [0, 34, 46, 54, 0, 0, 0, 54, 64, 65], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 36, 36, 59, 0, 0, 0, 70, 71, 36], [16, 37, 0, 60, 54, 0, 70, 0, 72, 0], [10, 38, 25, 45, 64, 0, 71, 72, 0, 73], [17, 39, 0, 61, 65, 0, 36, 0, 73, 0]],
  [[0, 1, 6, 11, 0, 0, 0, 18, 19, 20], [1, 0, 26, 31, 35, 36, 0, 32, 40, 41], [6, 26, 0, 43, 47, 36, 0, 44, 51, 52], [11, 31, 43, 0, 55, 59, 0, 31, 0, 0], [0, 35, 47, 55, 0, 0, 0, 66, 47, 67], [0, 36, 36, 59, 0, 0, 0, 70, 71, 36], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [18, 32, 44, 31, 66, 70, 0, 0, 74, 75], [19, 40, 51, 0, 47, 71, 0, 74, 0, 0], [20, 41, 52, 0, 67, 36, 0, 75, 0, 0]],
  [[0, 2, 7, 11, 14, 16, 18, 0, 21, 22], [2, 0, 26, 32, 0, 37, 32, 0, 0, 22], [7, 26, 0, 44, 48, 0, 44, 0, 21, 0], [11, 32, 44, 0, 56, 60, 31, 0, 62, 63], [14, 0, 48, 56, 0, 54, 66, 0, 0, 68], [16, 37, 0, 60, 54, 0, 70, 0, 72, 0], [18, 32, 44, 31, 66, 70, 0, 0, 74, 75], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [21, 0, 21, 62, 0, 72, 74, 0, 0, 21], [22, 22, 0, 63, 68, 0, 75, 0, 21, 0]],
  [[0, 3, 5, 12, 15, 10, 19, 21, 0, 23], [3, 0, 27, 30, 0, 38, 40, 0, 0, 23], [5, 27, 0, 45, 49, 25, 51, 21, 0, 53], [12, 30, 45, 0, 57, 45, 0, 62, 0, 0], [15, 0, 49, 57, 0, 64, 47, 0, 0, 69], [10, 38, 25, 45, 64, 0, 71, 72, 0, 73], [19, 40, 51, 0, 47, 71, 0, 74, 0, 0], [21, 0, 21, 62, 0, 72, 74, 0, 0, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [23, 23, 53, 0, 69, 73, 0, 21, 0, 0]],
  [[0, 0, 8, 13, 4, 17, 20, 22, 23, 0], [0, 0, 28, 33, 24, 39, 41, 22, 23, 0], [8, 28, 0, 42, 50, 0, 52, 0, 53, 0], [13, 33, 42, 0, 58, 61, 0, 63, 0, 0], [4, 24, 50, 58, 0, 65, 67, 68, 69, 0], [17, 39, 0, 61, 65, 0, 36, 0, 73, 0], [20, 41, 52, 0, 67, 36, 0, 75, 0, 0], [22, 22, 0, 63, 68, 0, 75, 0, 21, 0], [23, 23, 53, 0, 69, 73, 0, 21, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
]

private def perm4At (pid : ℕ) (i : Fin 4) : Fin 4 :=
  (perms4Used.getD pid []).getD i.val i

private def perm5At (pid : ℕ) (i : Fin 5) : Fin 5 :=
  (perms5Used.getD pid []).getD i.val i

private def applyPermMask4 (pid mask : ℕ) : ℕ :=
  (if mask.testBit 0 then 1 <<< (perm4At pid 0).val else 0) |||
  (if mask.testBit 1 then 1 <<< (perm4At pid 1).val else 0) |||
  (if mask.testBit 2 then 1 <<< (perm4At pid 2).val else 0) |||
  (if mask.testBit 3 then 1 <<< (perm4At pid 3).val else 0)

private def applyPermMask5 (pid mask : ℕ) : ℕ :=
  (if mask.testBit 0 then 1 <<< (perm5At pid 0).val else 0) |||
  (if mask.testBit 1 then 1 <<< (perm5At pid 1).val else 0) |||
  (if mask.testBit 2 then 1 <<< (perm5At pid 2).val else 0) |||
  (if mask.testBit 3 then 1 <<< (perm5At pid 3).val else 0) |||
  (if mask.testBit 4 then 1 <<< (perm5At pid 4).val else 0)

private lemma perm4_used_inj :
    ∀ pid ∈ List.range 4, ∀ i j : Fin 4, perm4At pid i = perm4At pid j → i = j := by
  decide +kernel

private lemma perm5_used_inj :
    ∀ pid ∈ List.range 76, ∀ i j : Fin 5, perm5At pid i = perm5At pid j → i = j := by
  decide +kernel

private lemma perm4_image_decode :
    ∀ pid ∈ List.range 4, ∀ t ∈ ([7, 11, 13] : List ℕ),
      (decode 4 t).image (perm4At pid) = decode 4 (applyPermMask4 pid t) := by
  decide +kernel

private lemma perm5_image_decode :
    ∀ pid ∈ List.range 76, ∀ t ∈ ([7, 11, 19, 21, 28] : List ℕ),
      (decode 5 t).image (perm5At pid) = decode 5 (applyPermMask5 pid t) := by
  decide +kernel

private lemma exists_idx4 (X : Finset (Fin 4)) (hX3 : X.card = 3) :
    ∃ idx ∈ List.range 4, decode 4 (triples4.getD idx 0) = X := by
  have hall : ((List.range 16).map (decode 4)).toFinset = univ := by decide +kernel
  have hmem : X ∈ ((List.range 16).map (decode 4)).toFinset := by rw [hall]; exact mem_univ X
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  have h3 : ∀ k ∈ List.range 16, (decode 4 k).card = 3 →
      ∃ idx ∈ List.range 4, triples4.getD idx 0 = k := by decide +kernel
  obtain ⟨idx, hidx, heq⟩ := h3 m hm hX3
  exact ⟨idx, hidx, by rw [heq]⟩

private lemma exists_idx5 (X : Finset (Fin 5)) (hX3 : X.card = 3) :
    ∃ idx ∈ List.range 10, decode 5 (triples5.getD idx 0) = X := by
  have hall : ((List.range 32).map (decode 5)).toFinset = univ := by decide +kernel
  have hmem : X ∈ ((List.range 32).map (decode 5)).toFinset := by rw [hall]; exact mem_univ X
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  have h3 : ∀ k ∈ List.range 32, (decode 5 k).card = 3 →
      ∃ idx ∈ List.range 10, triples5.getD idx 0 = k := by decide +kernel
  obtain ⟨idx, hidx, heq⟩ := h3 m hm hX3
  exact ⟨idx, hidx, by rw [heq]⟩

private def check4Item (ia ib ic : ℕ) : Bool :=
  if ia != ib && ia != ic && ib != ic then
    let pid := ((wit4Table.getD ia []).getD ib []).getD ic 0
    let s : List ℕ := [triples4.getD ia 0, triples4.getD ib 0, triples4.getD ic 0]
    decide (pid ∈ List.range 4) &&
    decide (applyPermMask4 pid 7 ∈ s) &&
    decide (applyPermMask4 pid 11 ∈ s) &&
    decide (applyPermMask4 pid 13 ∈ s)
  else
    true

private lemma check4_all :
    (List.range 4).all (fun ia =>
      (List.range 4).all (fun ib =>
        (List.range 4).all (fun ic => check4Item ia ib ic))) = true := by
  decide +kernel

private lemma classify4_nat (ia : ℕ) (hia : ia ∈ List.range 4)
    (ib : ℕ) (hib : ib ∈ List.range 4) (ic : ℕ) (hic : ic ∈ List.range 4)
    (hab : ia ≠ ib) (hac : ia ≠ ic) (hbc : ib ≠ ic) :
    let pid := ((wit4Table.getD ia []).getD ib []).getD ic 0
    let s := [triples4.getD ia 0, triples4.getD ib 0, triples4.getD ic 0]
    pid ∈ List.range 4 ∧
    applyPermMask4 pid 7 ∈ s ∧
    applyPermMask4 pid 11 ∈ s ∧
    applyPermMask4 pid 13 ∈ s := by
  have h1 := List.all_eq_true.mp check4_all ia hia
  have h2 := List.all_eq_true.mp h1 ib hib
  have h3 := List.all_eq_true.mp h2 ic hic
  dsimp [check4Item] at h3
  have hcond : (ia != ib && ia != ic && ib != ic) = true := by simp [hab, hac, hbc]
  rw [if_pos hcond] at h3
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h3

private def check5Item (ia ib ic : ℕ) : Bool :=
  let ma := triples5.getD ia 0
  let mb := triples5.getD ib 0
  let mc := triples5.getD ic 0
  if ia != ib && ia != ic && ib != ic && ((ma ||| mb ||| mc) == 31) then
    let pid := ((wit5Table.getD ia []).getD ib []).getD ic 0
    let s : List ℕ := [ma, mb, mc]
    decide (pid ∈ List.range 76) &&
    decide (applyPermMask5 pid 7 ∈ s) &&
    decide (applyPermMask5 pid 11 ∈ s) &&
    decide (applyPermMask5 pid 19 ∈ s ∨ applyPermMask5 pid 21 ∈ s ∨ applyPermMask5 pid 28 ∈ s)
  else
    true

private lemma check5_all :
    (List.range 10).all (fun ia =>
      (List.range 10).all (fun ib =>
        (List.range 10).all (fun ic => check5Item ia ib ic))) = true := by
  decide +kernel

private lemma classify5_nat (ia : ℕ) (hia : ia ∈ List.range 10)
    (ib : ℕ) (hib : ib ∈ List.range 10) (ic : ℕ) (hic : ic ∈ List.range 10)
    (hab : ia ≠ ib) (hac : ia ≠ ic) (hbc : ib ≠ ic)
    (hor : ((triples5.getD ia 0) ||| (triples5.getD ib 0) ||| (triples5.getD ic 0)) = 31) :
    let pid := ((wit5Table.getD ia []).getD ib []).getD ic 0
    let s := [triples5.getD ia 0, triples5.getD ib 0, triples5.getD ic 0]
    pid ∈ List.range 76 ∧
    applyPermMask5 pid 7 ∈ s ∧
    applyPermMask5 pid 11 ∈ s ∧
    (applyPermMask5 pid 19 ∈ s ∨ applyPermMask5 pid 21 ∈ s ∨ applyPermMask5 pid 28 ∈ s) := by
  have h1 := List.all_eq_true.mp check5_all ia hia
  have h2 := List.all_eq_true.mp h1 ib hib
  have h3 := List.all_eq_true.mp h2 ic hic
  dsimp [check5Item] at h3
  have hcond : (ia != ib && ia != ic && ib != ic &&
      ((triples5.getD ia 0 ||| triples5.getD ib 0 ||| triples5.getD ic 0) == 31)) = true := by
    rw [hor]
    simp [hab, hac, hbc]
  rw [if_pos hcond] at h3
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h3

private lemma lift_nat_mem {m c : ℕ} {F : Finset (Finset (Fin m))}
    {A B C : Finset (Fin m)} (hAF : A ∈ F) (hBF : B ∈ F) (hCF : C ∈ F)
    {e₀ : Fin c ↪ Fin m} {ma mb mc : ℕ}
    (hA : (decode c ma).map e₀ = A) (hB : (decode c mb).map e₀ = B) (hC : (decode c mc).map e₀ = C)
    (σ : Fin c ↪ Fin c) {t mt : ℕ}
    (him : (decode c t).image σ = decode c mt)
    (hmt : mt ∈ ([ma, mb, mc] : List ℕ)) :
    (decode c t).map (σ.trans e₀) ∈ F := by
  have hmap : (decode c t).map (σ.trans e₀) = ((decode c t).image σ).map e₀ := by
    ext x
    simp only [mem_map, mem_image, Function.Embedding.trans_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨σ i, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [hmap, him]
  simp at hmt
  rcases hmt with rfl | rfl | rfl
  · rw [hA]; exact hAF
  · rw [hB]; exact hBF
  · rw [hC]; exact hCF

private lemma cert_orb0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (f1 : ∀ i, v i ≤ v (i ||| 7))
    (f2 : ∀ i, v i ≤ v (i ||| 11))
    (f3 : ∀ i, v i ≤ v (i ||| 13))
    (htop : v 15 = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have htop_le : -v 15 ≤ -1 := neg_le_neg htop.ge
  by_contra! hfail
  have h1 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (f1 0)
  have h2 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (f1 2)
  have h3 : v 0 - v 11 ≤ 0 := sub_nonpos.mpr (f2 0)
  have h4 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (f2 4)
  have h5 : v 8 - v 11 ≤ 0 := sub_nonpos.mpr (f2 8)
  have h6 : v 0 - v 13 ≤ 0 := sub_nonpos.mpr (f3 0)
  have h7 : v 1 + v 2 - v 3 ≤ 1 := join 1 2
  have h8 : v 1 + v 4 - v 5 ≤ 1 := join 1 4
  have h9 : v 1 + v 8 - v 9 ≤ 1 := join 1 8
  have h10 : v 2 + v 12 - v 14 ≤ 1 := join 2 12
  have h11 : v 4 + v 10 - v 14 ≤ 1 := join 4 10
  have h12 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
  have bad : (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 6 * htop_le + 2 * h1 + 3 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 5 * h6 + h7 + h8 + h9 + h10 + h11 + h12
  omega

private def w_orb0 (a : Fin 4) : ℕ := if a.val = 0 then 3 else if a.val = 1 then 2 else if a.val = 2 then 2 else 2
private def sc_orb0 (i : ℕ) : ℤ := (if i.testBit 0 then (3 : ℤ) else -(3 : ℤ)) + (if i.testBit 1 then (2 : ℤ) else -(2 : ℤ)) + (if i.testBit 2 then (2 : ℤ) else -(2 : ℤ)) + (if i.testBit 3 then (2 : ℤ) else -(2 : ℤ))

private lemma fiber_orb0 (D : Finset (Finset (Fin 4)))
    (closed : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D)
    (h1 : ∀ U ∈ D, U ∪ decode 4 7 ∈ D)
    (h2 : ∀ U ∈ D, U ∪ decode 4 11 ∈ D)
    (h3 : ∀ U ∈ D, U ∪ decode 4 13 ∈ D)
    (huniv : univ ∈ D) :
    (0 : ℤ) ≤ ∑ U ∈ D, (2 * (∑ a ∈ U, (w_orb0 a : ℤ)) - ∑ a : Fin 4, (w_orb0 a : ℤ)) := by
  let d := decode 4
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 4
  have bit (i : ℕ) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have f1 := indicator_force D d du h1
  have f2 := indicator_force D d du h2
  have f3 := indicator_force D d du h3
  have htop_eq : d 15 = univ := by decide +kernel
  have htop : v 15 = 1 := if_pos (htop_eq.symm ▸ huniv)
  have hall : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have hnd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D (List.range 16) d _ hall hnd]
  have hsc : ∀ i ∈ List.range 16,
      (2 * (∑ a ∈ d i, (w_orb0 a : ℤ)) - ∑ a : Fin 4, (w_orb0 a : ℤ)) = sc_orb0 i := by
    decide +kernel
  have hmap :
      (List.range 16).map (fun i =>
        (2 * (∑ a ∈ d i, (w_orb0 a : ℤ)) - ∑ a : Fin 4, (w_orb0 a : ℤ)) *
          (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 16).map (fun i => sc_orb0 i * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hsc i hi]
  rw [hmap]
  have hcert := cert_orb0 v bit join f1 f2 f3 htop
  change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((5 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((5 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((9 : ℤ) * v 15 + 0))))))))))))))))
  linarith only [hcert]

private lemma cert_orb1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (f1 : ∀ i, v i ≤ v (i ||| 7))
    (f2 : ∀ i, v i ≤ v (i ||| 11))
    (f3 : ∀ i, v i ≤ v (i ||| 19))
    (htop : v 31 = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (0 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (12 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have htop_le : -v 31 ≤ -1 := neg_le_neg htop.ge
  by_contra! hfail
  rcases bit 0 with h0 | h0
  · have hz0 : v 0 ≤ 0 := h0.le
    have h4 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (f1 2)
    have h5 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (f1 12)
    have h6 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (f1 16)
    have h7 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (f1 20)
    have h8 : v 1 - v 11 ≤ 0 := sub_nonpos.mpr (f2 1)
    have h9 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (f2 4)
    have h10 : v 5 - v 15 ≤ 0 := sub_nonpos.mpr (f2 5)
    have h11 : v 6 - v 23 ≤ 0 := sub_nonpos.mpr (f3 6)
    have h12 : v 8 - v 27 ≤ 0 := sub_nonpos.mpr (f3 8)
    have h13 : v 16 - v 19 ≤ 0 := sub_nonpos.mpr (f3 16)
    have h14 : v 1 + v 20 - v 21 ≤ 1 := join 1 20
    have h15 : v 2 + v 12 - v 14 ≤ 1 := join 2 12
    have h16 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
    have h17 : v 4 + v 18 - v 22 ≤ 1 := join 4 18
    have h18 : v 10 + v 24 - v 26 ≤ 1 := join 10 24
    have h19 : v 17 + v 24 - v 25 ≤ 1 := join 17 24
    have bad : (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (0 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (12 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
    have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination bad + 6 * (low 29) + 6 * (low 30) + 12 * htop_le + 12 * hz0 + 4 * h4 + 2 * h5 + 4 * h6 + 2 * h7 + 4 * h8 + 4 * h9 + 2 * h10 + 2 * h11 + 8 * h12 + 4 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 2 * h17 + 2 * h18 + 2 * h19
    omega
  · have ho0 : -v 0 ≤ -1 := neg_le_neg h0.ge
    have h2 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (f1 0)
    have h3 : v 11 - v 15 ≤ 0 := sub_nonpos.mpr (f1 11)
    have h4 : v 0 - v 11 ≤ 0 := sub_nonpos.mpr (f2 0)
    have h5 : v 19 - v 27 ≤ 0 := sub_nonpos.mpr (f2 19)
    have h6 : v 0 - v 19 ≤ 0 := sub_nonpos.mpr (f3 0)
    have h7 : v 7 - v 23 ≤ 0 := sub_nonpos.mpr (f3 7)
    have h8 : v 1 + v 16 - v 17 ≤ 1 := join 1 16
    have h9 : v 1 + v 24 - v 25 ≤ 1 := join 1 24
    have h10 : v 2 + v 4 - v 6 ≤ 1 := join 2 4
    have h11 : v 2 + v 20 - v 22 ≤ 1 := join 2 20
    have h12 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
    have h13 : v 4 + v 25 - v 29 ≤ 1 := join 4 25
    have h14 : v 5 + v 16 - v 21 ≤ 1 := join 5 16
    have h15 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
    have h16 : v 8 + v 18 - v 26 ≤ 1 := join 8 18
    have h17 : v 10 + v 20 - v 30 ≤ 1 := join 10 20
    have h18 : v 12 + v 17 - v 29 ≤ 1 := join 12 17
    have h19 : v 14 + v 16 - v 30 ≤ 1 := join 14 16
    have bad : (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (0 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (12 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
    have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination bad + 24 * ho0 + 12 * htop_le + 12 * h2 + 8 * h3 + 12 * h4 + 8 * h5 + 12 * h6 + 8 * h7 + 2 * h8 + 4 * h9 + 4 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 6 * h15 + 2 * h16 + 2 * h17 + 4 * h18 + 4 * h19
    omega

private def w_orb1 (a : Fin 5) : ℕ := if a.val = 0 then 3 else if a.val = 1 then 3 else if a.val = 2 then 2 else if a.val = 3 then 2 else 2
private def sc_orb1 (i : ℕ) : ℤ := (if i.testBit 0 then (3 : ℤ) else -(3 : ℤ)) + (if i.testBit 1 then (3 : ℤ) else -(3 : ℤ)) + (if i.testBit 2 then (2 : ℤ) else -(2 : ℤ)) + (if i.testBit 3 then (2 : ℤ) else -(2 : ℤ)) + (if i.testBit 4 then (2 : ℤ) else -(2 : ℤ))

private lemma fiber_orb1 (D : Finset (Finset (Fin 5)))
    (closed : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D)
    (h1 : ∀ U ∈ D, U ∪ decode 5 7 ∈ D)
    (h2 : ∀ U ∈ D, U ∪ decode 5 11 ∈ D)
    (h3 : ∀ U ∈ D, U ∪ decode 5 19 ∈ D)
    (huniv : univ ∈ D) :
    (0 : ℤ) ≤ ∑ U ∈ D, (2 * (∑ a ∈ U, (w_orb1 a : ℤ)) - ∑ a : Fin 5, (w_orb1 a : ℤ)) := by
  let d := decode 5
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i : ℕ) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have f1 := indicator_force D d du h1
  have f2 := indicator_force D d du h2
  have f3 := indicator_force D d du h3
  have htop_eq : d 31 = univ := by decide +kernel
  have htop : v 31 = 1 := if_pos (htop_eq.symm ▸ huniv)
  have hall : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have hnd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D (List.range 32) d _ hall hnd]
  have hsc : ∀ i ∈ List.range 32,
      (2 * (∑ a ∈ d i, (w_orb1 a : ℤ)) - ∑ a : Fin 5, (w_orb1 a : ℤ)) = sc_orb1 i := by
    decide +kernel
  have hmap :
      (List.range 32).map (fun i =>
        (2 * (∑ a ∈ d i, (w_orb1 a : ℤ)) - ∑ a : Fin 5, (w_orb1 a : ℤ)) *
          (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => sc_orb1 i * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hsc i hi]
  rw [hmap]
  have hcert := cert_orb1 v bit join f1 f2 f3 htop
  change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
  linarith only [hcert]

private lemma cert_orb2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (f1 : ∀ i, v i ≤ v (i ||| 7))
    (f2 : ∀ i, v i ≤ v (i ||| 11))
    (f3 : ∀ i, v i ≤ v (i ||| 21))
    (htop : v 31 = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (0 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (4 : ℤ) * v 13 + (2 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (4 : ℤ) * v 21 + (2 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (2 : ℤ) * v 25 + (0 : ℤ) * v 26 + (8 : ℤ) * v 27 + (0 : ℤ) * v 28 + (8 : ℤ) * v 29 + (6 : ℤ) * v 30 + (14 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have htop_le : -v 31 ≤ -1 := neg_le_neg htop.ge
  by_contra! hfail
  rcases bit 0 with h0 | h0
  · have hz0 : v 0 ≤ 0 := h0.le
    have h4 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (f1 0)
    have h5 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (f1 4)
    have h6 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (f1 8)
    have h7 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (f1 10)
    have h8 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (f1 16)
    have h9 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (f1 20)
    have h10 : v 0 - v 11 ≤ 0 := sub_nonpos.mpr (f2 0)
    have h11 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (f2 4)
    have h12 : v 6 - v 15 ≤ 0 := sub_nonpos.mpr (f2 6)
    have h13 : v 16 - v 27 ≤ 0 := sub_nonpos.mpr (f2 16)
    have h14 : v 24 - v 27 ≤ 0 := sub_nonpos.mpr (f2 24)
    have h15 : v 0 - v 21 ≤ 0 := sub_nonpos.mpr (f3 0)
    have h16 : v 1 - v 21 ≤ 0 := sub_nonpos.mpr (f3 1)
    have h17 : v 2 - v 23 ≤ 0 := sub_nonpos.mpr (f3 2)
    have h18 : v 8 - v 29 ≤ 0 := sub_nonpos.mpr (f3 8)
    have h19 : v 1 + v 18 - v 19 ≤ 1 := join 1 18
    have h20 : v 1 + v 24 - v 25 ≤ 1 := join 1 24
    have h21 : v 2 + v 12 - v 14 ≤ 1 := join 2 12
    have h22 : v 2 + v 17 - v 19 ≤ 1 := join 2 17
    have h23 : v 2 + v 20 - v 22 ≤ 1 := join 2 20
    have h24 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
    have h25 : v 12 + v 18 - v 30 ≤ 1 := join 12 18
    have bad : (-14 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (0 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (4 : ℤ) * v 13 + (2 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (4 : ℤ) * v 21 + (2 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (2 : ℤ) * v 25 + (0 : ℤ) * v 26 + (8 : ℤ) * v 27 + (0 : ℤ) * v 28 + (8 : ℤ) * v 29 + (6 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
    have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination bad + 2 * (low 13) + 4 * (low 30) + 14 * htop_le + 6 * hz0 + 2 * h4 + 4 * h5 + 2 * h6 + 4 * h7 + 6 * h8 + 2 * h9 + 4 * h10 + 2 * h11 + 2 * h12 + 4 * h13 + 4 * h14 + 2 * h15 + 2 * h16 + 2 * h17 + 8 * h18 + 2 * h19 + 2 * h20 + 2 * h21 + 2 * h22 + 2 * h23 + 2 * h24 + 2 * h25
    omega
  · have ho0 : -v 0 ≤ -1 := neg_le_neg h0.ge
    have h2 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (f1 0)
    have h3 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (f1 8)
    have h4 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (f1 16)
    have h5 : v 21 - v 23 ≤ 0 := sub_nonpos.mpr (f1 21)
    have h6 : v 0 - v 11 ≤ 0 := sub_nonpos.mpr (f2 0)
    have h7 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (f2 4)
    have h8 : v 7 - v 15 ≤ 0 := sub_nonpos.mpr (f2 7)
    have h9 : v 16 - v 27 ≤ 0 := sub_nonpos.mpr (f2 16)
    have h10 : v 0 - v 21 ≤ 0 := sub_nonpos.mpr (f3 0)
    have h11 : v 2 - v 23 ≤ 0 := sub_nonpos.mpr (f3 2)
    have h12 : v 8 - v 29 ≤ 0 := sub_nonpos.mpr (f3 8)
    have h13 : v 24 - v 29 ≤ 0 := sub_nonpos.mpr (f3 24)
    have h14 : v 1 + v 12 - v 13 ≤ 1 := join 1 12
    have h15 : v 1 + v 18 - v 19 ≤ 1 := join 1 18
    have h16 : v 1 + v 24 - v 25 ≤ 1 := join 1 24
    have h17 : v 2 + v 12 - v 14 ≤ 1 := join 2 12
    have h18 : v 2 + v 17 - v 19 ≤ 1 := join 2 17
    have h19 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
    have h20 : v 4 + v 18 - v 22 ≤ 1 := join 4 18
    have h21 : v 6 + v 24 - v 30 ≤ 1 := join 6 24
    have h22 : v 10 + v 20 - v 30 ≤ 1 := join 10 20
    have bad : (-14 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (0 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (4 : ℤ) * v 13 + (2 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (4 : ℤ) * v 21 + (2 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (2 : ℤ) * v 25 + (0 : ℤ) * v 26 + (8 : ℤ) * v 27 + (0 : ℤ) * v 28 + (8 : ℤ) * v 29 + (6 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
    have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination bad + 6 * ho0 + 14 * htop_le + 8 * h2 + 4 * h3 + 2 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 2 * h8 + 8 * h9 + 8 * h10 + 4 * h11 + 6 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 2 * h17 + 2 * h18 + 2 * h19 + 2 * h20 + 2 * h21 + 4 * h22
    omega

private def w_orb2 (a : Fin 5) : ℕ := if a.val = 0 then 4 else if a.val = 1 then 3 else if a.val = 2 then 3 else if a.val = 3 then 2 else 2
private def sc_orb2 (i : ℕ) : ℤ := (if i.testBit 0 then (4 : ℤ) else -(4 : ℤ)) + (if i.testBit 1 then (3 : ℤ) else -(3 : ℤ)) + (if i.testBit 2 then (3 : ℤ) else -(3 : ℤ)) + (if i.testBit 3 then (2 : ℤ) else -(2 : ℤ)) + (if i.testBit 4 then (2 : ℤ) else -(2 : ℤ))

private lemma fiber_orb2 (D : Finset (Finset (Fin 5)))
    (closed : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D)
    (h1 : ∀ U ∈ D, U ∪ decode 5 7 ∈ D)
    (h2 : ∀ U ∈ D, U ∪ decode 5 11 ∈ D)
    (h3 : ∀ U ∈ D, U ∪ decode 5 21 ∈ D)
    (huniv : univ ∈ D) :
    (0 : ℤ) ≤ ∑ U ∈ D, (2 * (∑ a ∈ U, (w_orb2 a : ℤ)) - ∑ a : Fin 5, (w_orb2 a : ℤ)) := by
  let d := decode 5
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i : ℕ) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have f1 := indicator_force D d du h1
  have f2 := indicator_force D d du h2
  have f3 := indicator_force D d du h3
  have htop_eq : d 31 = univ := by decide +kernel
  have htop : v 31 = 1 := if_pos (htop_eq.symm ▸ huniv)
  have hall : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have hnd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D (List.range 32) d _ hall hnd]
  have hsc : ∀ i ∈ List.range 32,
      (2 * (∑ a ∈ d i, (w_orb2 a : ℤ)) - ∑ a : Fin 5, (w_orb2 a : ℤ)) = sc_orb2 i := by
    decide +kernel
  have hmap :
      (List.range 32).map (fun i =>
        (2 * (∑ a ∈ d i, (w_orb2 a : ℤ)) - ∑ a : Fin 5, (w_orb2 a : ℤ)) *
          (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => sc_orb2 i * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hsc i hi]
  rw [hmap]
  have hcert := cert_orb2 v bit join f1 f2 f3 htop
  change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
  linarith only [hcert]

private lemma cert_orb3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (f1 : ∀ i, v i ≤ v (i ||| 7))
    (f2 : ∀ i, v i ≤ v (i ||| 11))
    (f3 : ∀ i, v i ≤ v (i ||| 28))
    (htop : v 31 = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (5 : ℤ) * v 30 + (9 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have htop_le : -v 31 ≤ -1 := neg_le_neg htop.ge
  by_contra! hfail
  rcases bit 0 with h0 | h0
  · have hz0 : v 0 ≤ 0 := h0.le
    have h3 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (f1 0)
    have h4 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (f1 8)
    have h5 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (f1 16)
    have h6 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (f1 18)
    have h7 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (f1 20)
    have h8 : v 0 - v 11 ≤ 0 := sub_nonpos.mpr (f2 0)
    have h9 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (f2 4)
    have h10 : v 16 - v 27 ≤ 0 := sub_nonpos.mpr (f2 16)
    have h11 : v 24 - v 27 ≤ 0 := sub_nonpos.mpr (f2 24)
    have h12 : v 0 - v 28 ≤ 0 := sub_nonpos.mpr (f3 0)
    have h13 : v 1 - v 29 ≤ 0 := sub_nonpos.mpr (f3 1)
    have h14 : v 2 - v 30 ≤ 0 := sub_nonpos.mpr (f3 2)
    have h15 : v 10 - v 30 ≤ 0 := sub_nonpos.mpr (f3 10)
    have h16 : v 17 - v 29 ≤ 0 := sub_nonpos.mpr (f3 17)
    have h17 : v 18 - v 30 ≤ 0 := sub_nonpos.mpr (f3 18)
    have h18 : v 1 + v 12 - v 13 ≤ 1 := join 1 12
    have h19 : v 1 + v 24 - v 25 ≤ 1 := join 1 24
    have h20 : v 2 + v 20 - v 22 ≤ 1 := join 2 20
    have h21 : v 2 + v 24 - v 26 ≤ 1 := join 2 24
    have h22 : v 3 + v 18 - v 19 ≤ 1 := join 3 18
    have h23 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
    have h24 : v 5 + v 8 - v 13 ≤ 1 := join 5 8
    have h25 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
    have h26 : v 17 + v 20 - v 21 ≤ 1 := join 17 20
    have bad : (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (5 : ℤ) * v 30 + (9 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
    have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination bad + 2 * (low 14) + 9 * htop_le + 2 * hz0 + 3 * h3 + 3 * h4 + 3 * h5 + h6 + h7 + 3 * h8 + 4 * h9 + 4 * h10 + h11 + h12 + 3 * h13 + 3 * h14 + h15 + 2 * h16 + h17 + h18 + h19 + h20 + h21 + h22 + h23 + h24 + h25 + h26
    omega
  · have ho0 : -v 0 ≤ -1 := neg_le_neg h0.ge
    have h2 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (f1 0)
    have h3 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (f1 8)
    have h4 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (f1 16)
    have h5 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (f1 20)
    have h6 : v 0 - v 11 ≤ 0 := sub_nonpos.mpr (f2 0)
    have h7 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (f2 4)
    have h8 : v 7 - v 15 ≤ 0 := sub_nonpos.mpr (f2 7)
    have h9 : v 16 - v 27 ≤ 0 := sub_nonpos.mpr (f2 16)
    have h10 : v 24 - v 27 ≤ 0 := sub_nonpos.mpr (f2 24)
    have h11 : v 0 - v 28 ≤ 0 := sub_nonpos.mpr (f3 0)
    have h12 : v 1 - v 29 ≤ 0 := sub_nonpos.mpr (f3 1)
    have h13 : v 2 - v 30 ≤ 0 := sub_nonpos.mpr (f3 2)
    have h14 : v 17 - v 29 ≤ 0 := sub_nonpos.mpr (f3 17)
    have h15 : v 18 - v 30 ≤ 0 := sub_nonpos.mpr (f3 18)
    have h16 : v 1 + v 12 - v 13 ≤ 1 := join 1 12
    have h17 : v 2 + v 4 - v 6 ≤ 1 := join 2 4
    have h18 : v 3 + v 16 - v 19 ≤ 1 := join 3 16
    have h19 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
    have h20 : v 4 + v 10 - v 14 ≤ 1 := join 4 10
    have h21 : v 4 + v 18 - v 22 ≤ 1 := join 4 18
    have h22 : v 5 + v 8 - v 13 ≤ 1 := join 5 8
    have h23 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
    have h24 : v 8 + v 17 - v 25 ≤ 1 := join 8 17
    have h25 : v 17 + v 20 - v 21 ≤ 1 := join 17 20
    have h26 : v 18 + v 24 - v 26 ≤ 1 := join 18 24
    have bad : (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (5 : ℤ) * v 30 + (9 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
    have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination bad + 3 * ho0 + 9 * htop_le + 8 * h2 + h3 + 3 * h4 + 2 * h5 + 3 * h6 + h7 + 5 * h8 + 3 * h9 + 2 * h10 + h11 + 4 * h12 + 4 * h13 + h14 + h15 + h16 + h17 + h18 + h19 + h20 + h21 + h22 + 2 * h23 + h24 + h25 + h26
    omega

private def w_orb3 (a : Fin 5) : ℕ := if a.val = 0 then 2 else if a.val = 1 then 2 else if a.val = 2 then 2 else if a.val = 3 then 2 else 1
private def sc_orb3 (i : ℕ) : ℤ := (if i.testBit 0 then (2 : ℤ) else -(2 : ℤ)) + (if i.testBit 1 then (2 : ℤ) else -(2 : ℤ)) + (if i.testBit 2 then (2 : ℤ) else -(2 : ℤ)) + (if i.testBit 3 then (2 : ℤ) else -(2 : ℤ)) + (if i.testBit 4 then (1 : ℤ) else -(1 : ℤ))

private lemma fiber_orb3 (D : Finset (Finset (Fin 5)))
    (closed : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D)
    (h1 : ∀ U ∈ D, U ∪ decode 5 7 ∈ D)
    (h2 : ∀ U ∈ D, U ∪ decode 5 11 ∈ D)
    (h3 : ∀ U ∈ D, U ∪ decode 5 28 ∈ D)
    (huniv : univ ∈ D) :
    (0 : ℤ) ≤ ∑ U ∈ D, (2 * (∑ a ∈ U, (w_orb3 a : ℤ)) - ∑ a : Fin 5, (w_orb3 a : ℤ)) := by
  let d := decode 5
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i : ℕ) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have f1 := indicator_force D d du h1
  have f2 := indicator_force D d du h2
  have f3 := indicator_force D d du h3
  have htop_eq : d 31 = univ := by decide +kernel
  have htop : v 31 = 1 := if_pos (htop_eq.symm ▸ huniv)
  have hall : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have hnd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D (List.range 32) d _ hall hnd]
  have hsc : ∀ i ∈ List.range 32,
      (2 * (∑ a ∈ d i, (w_orb3 a : ℤ)) - ∑ a : Fin 5, (w_orb3 a : ℤ)) = sc_orb3 i := by
    decide +kernel
  have hmap :
      (List.range 32).map (fun i =>
        (2 * (∑ a ∈ d i, (w_orb3 a : ℤ)) - ∑ a : Fin 5, (w_orb3 a : ℤ)) *
          (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => sc_orb3 i * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hsc i hi]
  rw [hmap]
  have hcert := cert_orb3 v bit join f1 f2 f3 htop
  change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((7 : ℤ) * v 15 + ((-7 : ℤ) * v 16 + ((-3 : ℤ) * v 17 + ((-3 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-3 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((5 : ℤ) * v 23 + ((-3 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((5 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((5 : ℤ) * v 29 + ((5 : ℤ) * v 30 + ((9 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
  linarith only [hcert]

lemma prove : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro m F A B C huc hAF hBF hCF hA3 hB3 hC3 hAB hAC hBC hUle5
  have hAB4 : 4 ≤ (A ∪ B).card := by
    by_contra hlt
    have h1 : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by rw [hA3]; omega)
    have h2 : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by rw [hB3]; omega)
    exact hAB (h1.trans h2.symm)
  have hUge4 : 4 ≤ (A ∪ B ∪ C).card := hAB4.trans (card_le_card subset_union_left)
  rcases (show (A ∪ B ∪ C).card = 4 ∨ (A ∪ B ∪ C).card = 5 by omega) with hU4 | hU5
  · obtain ⟨e₀, A', B', C', hA'm, hB'm, hC'm, hA'3, hB'3, hC'3, hA'B', hA'C', hB'C', _⟩ :=
      pullback_triples A B C hA3 hB3 hC3 hAB hAC hBC hU4
    obtain ⟨ia, hia, hda⟩ := exists_idx4 A' hA'3
    obtain ⟨ib, hib, hdb⟩ := exists_idx4 B' hB'3
    obtain ⟨ic, hic, hdc⟩ := exists_idx4 C' hC'3
    have hab_ne : ia ≠ ib := fun h => hA'B' (by rw [← hda, ← hdb, h])
    have hac_ne : ia ≠ ic := fun h => hA'C' (by rw [← hda, ← hdc, h])
    have hbc_ne : ib ≠ ic := fun h => hB'C' (by rw [← hdb, ← hdc, h])
    obtain ⟨hpid, hm7, hm11, hm13⟩ := classify4_nat ia hia ib hib ic hic hab_ne hac_ne hbc_ne
    let pid := ((wit4Table.getD ia []).getD ib []).getD ic 0
    let σ : Fin 4 ↪ Fin 4 := ⟨perm4At pid, perm4_used_inj pid hpid⟩
    let e : Fin 4 ↪ Fin m := σ.trans e₀
    have hda' : (decode 4 (triples4.getD ia 0)).map e₀ = A := by rw [hda, hA'm]
    have hdb' : (decode 4 (triples4.getD ib 0)).map e₀ = B := by rw [hdb, hB'm]
    have hdc' : (decode 4 (triples4.getD ic 0)).map e₀ = C := by rw [hdc, hC'm]
    exact reduce_to_fibers F huc e w_orb0 (by decide +kernel)
      (decode 4 7) (decode 4 11) (decode 4 13)
      (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm4_image_decode pid hpid 7 (by decide +kernel)) hm7)
      (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm4_image_decode pid hpid 11 (by decide +kernel)) hm11)
      (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm4_image_decode pid hpid 13 (by decide +kernel)) hm13)
      (by decide +kernel)
      fiber_orb0
  · obtain ⟨e₀, A', B', C', hA'm, hB'm, hC'm, hA'3, hB'3, hC'3, hA'B', hA'C', hB'C', hcov'⟩ :=
      pullback_triples A B C hA3 hB3 hC3 hAB hAC hBC hU5
    obtain ⟨ia, hia, hda⟩ := exists_idx5 A' hA'3
    obtain ⟨ib, hib, hdb⟩ := exists_idx5 B' hB'3
    obtain ⟨ic, hic, hdc⟩ := exists_idx5 C' hC'3
    have hab_ne : ia ≠ ib := fun h => hA'B' (by rw [← hda, ← hdb, h])
    have hac_ne : ia ≠ ic := fun h => hA'C' (by rw [← hda, ← hdc, h])
    have hbc_ne : ib ≠ ic := fun h => hB'C' (by rw [← hdb, ← hdc, h])
    have hor31 : ((triples5.getD ia 0) ||| (triples5.getD ib 0) ||| (triples5.getD ic 0)) = 31 := by
      have hdu : decode 5 ((triples5.getD ia 0) ||| (triples5.getD ib 0) ||| (triples5.getD ic 0)) = univ := by
        rw [decode_union, decode_union, hda, hdb, hdc, hcov']
      have hlt : ∀ a ∈ List.range 10, ∀ b ∈ List.range 10, ∀ c ∈ List.range 10,
          ((triples5.getD a 0) ||| (triples5.getD b 0) ||| (triples5.getD c 0)) ∈ List.range 32 := by
        decide +kernel
      have htop_only : ∀ k ∈ List.range 32, decode 5 k = univ → k = 31 := by decide +kernel
      exact htop_only _ (hlt ia hia ib hib ic hic) hdu
    obtain ⟨hpid, hm7, hm11, hm3rd⟩ :=
      classify5_nat ia hia ib hib ic hic hab_ne hac_ne hbc_ne hor31
    let pid := ((wit5Table.getD ia []).getD ib []).getD ic 0
    let σ : Fin 5 ↪ Fin 5 := ⟨perm5At pid, perm5_used_inj pid hpid⟩
    let e : Fin 5 ↪ Fin m := σ.trans e₀
    have hda' : (decode 5 (triples5.getD ia 0)).map e₀ = A := by rw [hda, hA'm]
    have hdb' : (decode 5 (triples5.getD ib 0)).map e₀ = B := by rw [hdb, hB'm]
    have hdc' : (decode 5 (triples5.getD ic 0)).map e₀ = C := by rw [hdc, hC'm]
    rcases hm3rd with hm19 | hm21 | hm28
    · exact reduce_to_fibers F huc e w_orb1 (by decide +kernel)
        (decode 5 7) (decode 5 11) (decode 5 19)
        (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm5_image_decode pid hpid 7 (by decide +kernel)) hm7)
        (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm5_image_decode pid hpid 11 (by decide +kernel)) hm11)
        (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm5_image_decode pid hpid 19 (by decide +kernel)) hm19)
        (by decide +kernel)
        fiber_orb1
    · exact reduce_to_fibers F huc e w_orb2 (by decide +kernel)
        (decode 5 7) (decode 5 11) (decode 5 21)
        (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm5_image_decode pid hpid 7 (by decide +kernel)) hm7)
        (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm5_image_decode pid hpid 11 (by decide +kernel)) hm11)
        (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm5_image_decode pid hpid 21 (by decide +kernel)) hm21)
        (by decide +kernel)
        fiber_orb2
    · exact reduce_to_fibers F huc e w_orb3 (by decide +kernel)
        (decode 5 7) (decode 5 11) (decode 5 28)
        (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm5_image_decode pid hpid 7 (by decide +kernel)) hm7)
        (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm5_image_decode pid hpid 11 (by decide +kernel)) hm11)
        (lift_nat_mem hAF hBF hCF hda' hdb' hdc' σ (perm5_image_decode pid hpid 28 (by decide +kernel)) hm28)
        (by decide +kernel)
        fiber_orb3

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1.prove
