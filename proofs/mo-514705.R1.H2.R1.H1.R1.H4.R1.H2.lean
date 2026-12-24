import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
High-minimum-rank and ten/eleven-element four/five-uniform elimination
(mo-514705.R1.H2.R1.H1.R1.H4.R1.H2).

* When every nonempty member has size at least m / 2, uniform unit weights balance the empty set
  against the ground set and yield nonnegative weighted excess.
* When m = 10 and every nonempty member has size at least 4 (or m = 11 and every nonempty member
  has size at least 5), assigning weight 2 to a minimum-size member S and weight 1 to univ \ S
  yields nonnegative excess on every interior outside fiber and exact cancellation between the
  empty and full outside fibers.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H2

open Finset

private lemma incidence {m : ℕ} (F : Finset (Finset (Fin m))) (w : Fin m → ℕ) :
    (∑ A ∈ F, ∑ i ∈ A, w i) = ∑ i : Fin m, w i * (F.filter (i ∈ ·)).card := by
  calc
    _ = ∑ A ∈ F, ∑ i : Fin m, if i ∈ A then w i else 0 := by simp
    _ = ∑ i : Fin m, ∑ A ∈ F, if i ∈ A then w i else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [Nat.mul_comm]

private lemma witness {m : ℕ} (F : Finset (Finset (Fin m))) (w : Fin m → ℕ)
    (hwp : 0 < ∑ i : Fin m, w i)
    (hw : F.card * (∑ i : Fin m, w i) ≤ 2 * (∑ A ∈ F, ∑ i ∈ A, w i)) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  by_contra! hfail
  have hsum : ∑ i : Fin m, w i * (2 * (F.filter (i ∈ ·)).card + 1) ≤
      ∑ i : Fin m, w i * F.card :=
    sum_le_sum (fun i _ => Nat.mul_le_mul_left (w i) (hfail i))
  simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul] at hsum
  rw [incidence] at hw
  have htwice : (∑ i : Fin m, w i * (2 * (F.filter (i ∈ ·)).card)) =
      2 * (∑ i : Fin m, w i * (F.filter (i ∈ ·)).card) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [htwice, mul_comm (∑ i : Fin m, w i) F.card] at hsum
  omega

private lemma half_ground {m : ℕ} (F : Finset (Finset (Fin m)))
    (hm0 : 0 < m) (hempty : ∅ ∈ F) (huniv : (univ : Finset (Fin m)) ∈ F)
    (hhalf : ∀ A ∈ F, A.Nonempty → m ≤ 2 * A.card) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  have huniv_ne : (univ : Finset (Fin m)) ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨⟨0, hm0⟩, mem_univ _⟩
  let M := (F.erase ∅).erase univ
  have hnu : (univ : Finset (Fin m)) ∉ M := notMem_erase _ _
  have hne : (∅ : Finset (Fin m)) ∉ M := fun h => notMem_erase ∅ F (mem_of_mem_erase h)
  have hsplit : F = insert ∅ (insert univ M) := by
    dsimp [M]
    rw [insert_erase (mem_erase.mpr ⟨huniv_ne, huniv⟩), insert_erase hempty]
  have hMsum : M.card * m ≤ ∑ A ∈ M, 2 * A.card := by
    have h := sum_le_sum (s := M) (f := fun _ => m) (g := fun A => 2 * A.card) (fun A hA =>
      hhalf A (mem_of_mem_erase (mem_of_mem_erase hA))
        (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_of_mem_erase hA)).1))
    simpa using h
  rw [← mul_sum] at hMsum
  apply witness F (fun _ => 1) (by simp [hm0])
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_univ, Fintype.card_fin]
  have hn0 : (∅ : Finset (Fin m)) ∉ insert univ M := by simp [huniv_ne.symm, hne]
  rw [hsplit, card_insert_of_notMem hn0, card_insert_of_notMem hnu,
    sum_insert hn0, sum_insert hnu]
  simp only [card_empty, card_univ, Fintype.card_fin]
  have hring : (M.card + 1 + 1) * m = M.card * m + 2 * m := by ring
  omega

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

private lemma decode_union (b i j : ℕ) :
    (univ.filter (fun a : Fin b => (i ||| j).testBit a.val)) =
    (univ.filter (fun a : Fin b => i.testBit a.val)) ∪
    (univ.filter (fun a : Fin b => j.testBit a.val)) := by
  ext
  simp

private lemma weight_sum {V : Type} [DecidableEq V] (X B : Finset V) (a d : ℕ) :
    (∑ i ∈ X, if i ∈ B then a else d) = a * (X ∩ B).card + d * (X \ B).card := by
  have yes : X.filter (· ∈ B) = X ∩ B := by ext; simp
  have no : X.filter (· ∉ B) = X \ B := by ext; simp
  rw [sum_ite, yes, no]
  simp [mul_comm]

private lemma reassemble {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (B : Finset V) (f : Finset V → ℤ) (offset : ℤ)
    (bound : ∀ K ∈ (univ \ B).powerset,
       (if K = univ \ B then offset else 0) - (if K = ∅ then offset else 0) ≤
       ∑ X ∈ F.filter (fun X => X \ B = K), f X) : 0 ≤ ∑ X ∈ F, f X := by
  have h := sum_le_sum bound
  have maps (x : Finset V) (_ : x ∈ F) : x \ B ∈ (univ \ B).powerset := by
    apply mem_powerset.mpr
    exact sdiff_subset_sdiff (subset_univ _) Subset.rfl
  rw [sum_fiberwise_of_maps_to maps, sum_sub_distrib] at h
  simpa using h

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

private lemma slice_data {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (K : Finset (Fin m)) (closed : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (empty : ∅ ∈ F) (fullSet : univ ∈ F)
    (minSize : ∀ X ∈ F, X.Nonempty → c ≤ X.card)
    (hK : K ⊆ univ \ (univ.map e)) :
    let B := univ.map e
    let X (U : Finset (Fin c)) := K ∪ U.map e
    let D := univ.filter fun U => X U ∈ F
    (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) ∧ (K = ∅ → ∅ ∈ D) ∧ (K = univ \ B → univ ∈ D) ∧
    (∀ U ∈ D, K.card + U.card = 0 ∨ c ≤ K.card + U.card) ∧
    (∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) ∧
    (∀ s : ℕ → ℤ, (∑ Y ∈ F.filter (fun Y => Y \ B = K), s (Y ∩ B).card) = ∑ U ∈ D, s U.card) := by
  classical
  let B := (univ : Finset (Fin c)).map e
  let X (U : Finset (Fin c)) := K ∪ U.map e
  let D := (univ : Finset (Finset (Fin c))).filter fun U => X U ∈ F
  have mem (U) : U ∈ D ↔ X U ∈ F := by simp [D]
  have inner (U : Finset (Fin c)) : U.map e ⊆ B := map_subset_map.mpr (subset_univ _)
  have dis : Disjoint K B := by
    apply disjoint_left.mpr
    intro i hi hb
    exact (mem_sdiff.mp (hK hi)).2 hb
  have ins (U) : X U ∩ B = U.map e := by
    ext i
    simp only [X, mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, hb⟩
      · exact (disjoint_left.mp dis h hb).elim
      · exact h
    · exact fun h => ⟨Or.inr h, inner U h⟩
  have out (U) : X U \ B = K := by
    ext i
    simp only [X, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, hb⟩
      · exact h
      · exact (hb (inner U h)).elim
    · exact fun h => ⟨Or.inl h, disjoint_left.mp dis h⟩
  have cardX (U) : (X U).card = K.card + U.card := by
    change (K ∪ U.map e).card = _
    rw [card_union_of_disjoint (dis.mono_right (inner U)), card_map]
  have inject : Function.Injective X := by
    intro U V eq
    exact Finset.map_injective e <| (ins U).symm.trans ((congrArg (· ∩ B) eq).trans (ins V))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hu V hv
    apply (mem _).mpr
    have := closed (X U) ((mem U).mp hu) (X V) ((mem V).mp hv)
    simpa [X, map_union, union_assoc, union_left_comm, union_comm] using this
  · intro z
    apply (mem _).mpr
    simpa [X, z] using empty
  · intro z
    apply (mem _).mpr
    have eq : X univ = univ := by ext i; simp [X, z]
    rwa [eq]
  · intro U hu
    by_cases h : (X U).Nonempty
    · exact Or.inr ((cardX U) ▸ minSize _ ((mem _).mp hu) h)
    · have z : X U = ∅ := not_nonempty_iff_eq_empty.mp h
      exact Or.inl (by simpa [z] using (cardX U).symm)
  · intro H hH U hu
    apply (mem _).mpr
    have := closed _ ((mem _).mp hu) _ hH
    simpa [X, map_union, union_assoc] using this
  · intro score
    have eq : D.image X = F.filter (fun Y => Y \ B = K) := by
      ext Y
      constructor
      · rintro hy
        obtain ⟨U, hu, rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨(mem _).mp hu, out U⟩
      · intro hy
        obtain ⟨hf, base⟩ := mem_filter.mp hy
        let U := univ.filter (fun i : Fin c => e i ∈ Y)
        have val : X U = Y := by
          ext a
          simp only [X, mem_union]
          by_cases h : a ∈ B
          · obtain ⟨i, _, rfl⟩ := mem_map.mp h
            have nk : e i ∉ K := fun hm =>
              disjoint_left.mp dis hm (inner univ (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
            simp [U, nk]
          · have : a ∈ K ↔ a ∈ Y := by rw [← base]; simp [h]
            have hn : a ∉ U.map e := fun hu => h (inner U hu)
            simp [hn, this]
        exact mem_image.mpr ⟨U, (mem _).mpr (val ▸ hf), val⟩
    rw [← eq, sum_image (fun _ _ _ _ eq => inject eq)]
    apply sum_congr rfl
    intro U _
    rw [ins, card_map]

private lemma m10_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,15] : List ℕ), v i = 1) :
    (-12 : ℤ) ≤ (-14 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (2 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 7 ≤ 0 := (_small 7 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow13 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow14 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (2 : ℤ) * v 15 ≤ (-13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 2 * hrow0 + 10 * hrow1 + 10 * hrow2 + 6 * hrow3 + 10 * hrow4 + 6 * hrow5 + 6 * hrow6 + 2 * hrow7 + 10 * hrow8 + 6 * hrow9 + 6 * hrow10 + 2 * hrow11 + 6 * hrow12 + 2 * hrow13 + 2 * hrow14 + 14 * (high 0)
  omega

private lemma m10_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (4 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (4 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + 4 * hrow0 + 12 * hrow1 + 8 * hrow2 + 8 * hrow3 + 4 * hrow4 + 8 * hrow5 + 4 * hrow6 + 4 * hrow7 + 8 * hrow8 + 4 * hrow9 + 4 * hrow10 + 4 * hrow11
  omega

private lemma m10_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 3 + v 10 - v 11 ≤ 1 := _join 3 10
  have hrow1 : v 5 + v 6 - v 7 ≤ 1 := _join 5 6
  have hrow2 : v 9 + v 12 - v 13 ≤ 1 := _join 9 12
  have hrow3 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow4 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow5 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow6 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow7 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 2 * hrow0 + 2 * hrow1 + 2 * hrow2 + 6 * hrow3 + 10 * hrow4 + 6 * hrow5 + 6 * hrow6 + 6 * hrow7 + 6 * hrow8 + 2 * (low 14)
  omega

private lemma m10_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow1 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow2 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 2 * hrow0 + 2 * hrow1 + 10 * hrow2 + 2 * (low 5) + 2 * (low 6) + 6 * (low 7) + 2 * (low 9) + 2 * (low 10) + 6 * (low 11) + 6 * (low 13) + 6 * (low 14) + 6 * (high 0)
  omega

private lemma m10_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 12 * hrow0 + 4 * (low 3) + 4 * (low 5) + 4 * (low 6) + 8 * (low 7) + 4 * (low 9) + 4 * (low 10) + 8 * (low 11) + 4 * (low 12) + 8 * (low 13) + 8 * (low 14) + 4 * (high 0)
  omega

private lemma m10_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (12 : ℤ) ≤ (-2 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (10 : ℤ) * v 7 + (2 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (10 : ℤ) * v 11 + (6 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (14 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-2 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (10 : ℤ) * v 7 + (2 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (10 : ℤ) * v 11 + (6 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (14 : ℤ) * v 15 ≤ (11 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 2 * (low 1) + 2 * (low 2) + 6 * (low 3) + 2 * (low 4) + 6 * (low 5) + 6 * (low 6) + 10 * (low 7) + 2 * (low 8) + 6 * (low 9) + 6 * (low 10) + 10 * (low 11) + 6 * (low 12) + 10 * (low 13) + 10 * (low 14) + 2 * (high 0)
  omega

private lemma m10_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (4 : ℤ) * v 11 + (0 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (8 : ℤ) * v 15 := by
  have h0 : v 0 = 0 := small 0 (by decide +kernel)
  have h15 : v 15 = 1 := fixed 15 (by decide +kernel)
  have j12 : v 1 + v 2 - v 3 ≤ 1 := join 1 2
  have j34 : v 3 + v 4 - v 7 ≤ 1 := join 3 4
  have j38 : v 3 + v 8 - v 11 ≤ 1 := join 3 8
  have j14 : v 1 + v 4 - v 5 ≤ 1 := join 1 4
  have j58 : v 5 + v 8 - v 13 ≤ 1 := join 5 8
  have j24 : v 2 + v 4 - v 6 ≤ 1 := join 2 4
  have j68 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
  have b3 := bit 3; have b5 := bit 5; have b6 := bit 6
  have b7 := bit 7; have b11 := bit 11; have b13 := bit 13; have b14 := bit 14
  rcases bit 1 with _ | _ <;> rcases bit 2 with _ | _ <;>
    rcases bit 4 with _ | _ <;> rcases bit 8 with _ | _ <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma fiber10 (k : ℕ) (hk : k ≤ 6) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize : ∀ U ∈ D, k + U.card = 0 ∨ 4 ≤ k + U.card) :
    (if k = 0 then -12 else if k = 6 then 12 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (k : ℤ) - 14) := by
  let d (i : ℕ) : Finset (Fin 4) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 4
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
    simp [v, hD]
  have exclude (i : ℕ) (bad : 0 < k + (d i).card ∧ k + (d i).card < 4) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize _ h
      omega
    simp [v, hn]
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 16).map (fun i => (4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 14) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 0 < 0 + (d i).card ∧ 0 + (d i).card < 4 := by decide +kernel
    have cert := m10_layer_0 v bit join (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-12 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((-2 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((2 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (1 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), 0 < 1 + (d i).card ∧ 1 + (d i).card < 4 := by decide +kernel
    have cert := m10_layer_1 v bit join (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((4 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (2 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 0 < 2 + (d i).card ∧ 2 + (d i).card < 4 := by decide +kernel
    have cert := m10_layer_2 v bit join (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((6 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 0 < 3 + (d i).card ∧ 3 + (d i).card < 4 := by decide +kernel
    have cert := m10_layer_3 v bit join (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((8 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m10_layer_4 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((10 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m10_layer_5 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-4 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((0 : ℤ) * v 8 + ((4 : ℤ) * v 9 + ((4 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((4 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((12 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m10_layer_6 v bit join (fun i hi => stable i (hfx i hi))
    change (12 : ℤ) ≤ ((-2 : ℤ) * v 0 + ((2 : ℤ) * v 1 + ((2 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((2 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((2 : ℤ) * v 8 + ((6 : ℤ) * v 9 + ((6 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((6 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((14 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma m11_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,31] : List ℕ), v i = 1) :
    (-12 : ℤ) ≤ (-16 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-4 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-4 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-4 : ℤ) * v 13 + (-4 : ℤ) * v 14 + (0 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-4 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-4 : ℤ) * v 21 + (-4 : ℤ) * v 22 + (0 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-4 : ℤ) * v 25 + (-4 : ℤ) * v 26 + (0 : ℤ) * v 27 + (-4 : ℤ) * v 28 + (0 : ℤ) * v 29 + (0 : ℤ) * v 30 + (4 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 7 ≤ 0 := (_small 7 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow13 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow14 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  have hrow15 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow16 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow17 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow18 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow19 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow20 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow21 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow22 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow23 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow24 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow25 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-4 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-4 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-4 : ℤ) * v 13 + (-4 : ℤ) * v 14 + (0 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-4 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-4 : ℤ) * v 21 + (-4 : ℤ) * v 22 + (0 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-4 : ℤ) * v 25 + (-4 : ℤ) * v 26 + (0 : ℤ) * v 27 + (-4 : ℤ) * v 28 + (0 : ℤ) * v 29 + (0 : ℤ) * v 30 + (4 : ℤ) * v 31 ≤ (-13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 4 * hrow0 + 12 * hrow1 + 12 * hrow2 + 8 * hrow3 + 12 * hrow4 + 8 * hrow5 + 8 * hrow6 + 4 * hrow7 + 12 * hrow8 + 8 * hrow9 + 8 * hrow10 + 4 * hrow11 + 8 * hrow12 + 4 * hrow13 + 4 * hrow14 + 12 * hrow15 + 8 * hrow16 + 8 * hrow17 + 4 * hrow18 + 8 * hrow19 + 4 * hrow20 + 4 * hrow21 + 8 * hrow22 + 4 * hrow23 + 4 * hrow24 + 4 * hrow25 + 16 * (high 0)
  omega

private lemma m11_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (2 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (2 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (2 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (2 : ℤ) * v 29 + (2 : ℤ) * v 30 + (6 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 7 ≤ 0 := (_small 7 (by decide +kernel)).le
  have hrow9 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow10 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow11 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow12 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow13 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow14 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow15 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  have hrow16 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow17 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow18 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow19 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow20 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow21 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow22 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow23 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow24 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow25 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow26 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (2 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (2 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (2 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (2 : ℤ) * v 29 + (2 : ℤ) * v 30 + (6 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 6 * hrow0 + 14 * hrow1 + 10 * hrow2 + 10 * hrow3 + 6 * hrow4 + 10 * hrow5 + 6 * hrow6 + 6 * hrow7 + 2 * hrow8 + 10 * hrow9 + 6 * hrow10 + 6 * hrow11 + 2 * hrow12 + 6 * hrow13 + 2 * hrow14 + 2 * hrow15 + 10 * hrow16 + 6 * hrow17 + 6 * hrow18 + 2 * hrow19 + 6 * hrow20 + 2 * hrow21 + 2 * hrow22 + 6 * hrow23 + 2 * hrow24 + 2 * hrow25 + 2 * hrow26 + 2 * (low 15) + 2 * (low 23) + 2 * (low 27) + 2 * (low 29) + 2 * (low 30)
  omega

private lemma m11_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (4 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (4 : ℤ) * v 27 + (0 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (8 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow13 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow14 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow15 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow16 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (4 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (4 : ℤ) * v 27 + (0 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (8 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 8 * hrow0 + 12 * hrow1 + 8 * hrow2 + 8 * hrow3 + 4 * hrow4 + 8 * hrow5 + 4 * hrow6 + 4 * hrow7 + 8 * hrow8 + 4 * hrow9 + 4 * hrow10 + 4 * hrow11 + 8 * hrow12 + 4 * hrow13 + 4 * hrow14 + 4 * hrow15 + 4 * hrow16 + 4 * (low 15) + 4 * (low 23) + 4 * (low 27) + 4 * (low 29) + 4 * (low 30)
  omega

private lemma m11_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (6 : ℤ) * v 27 + (2 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (10 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 3 + v 17 - v 19 ≤ 1 := _join 3 17
  have hrow1 : v 5 + v 18 - v 23 ≤ 1 := _join 5 18
  have hrow2 : v 6 + v 20 - v 22 ≤ 1 := _join 6 20
  have hrow3 : v 9 + v 10 - v 11 ≤ 1 := _join 9 10
  have hrow4 : v 12 + v 24 - v 28 ≤ 1 := _join 12 24
  have hrow5 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow6 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow7 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow8 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow9 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow10 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow11 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (6 : ℤ) * v 27 + (2 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (10 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 2 * hrow0 + 2 * hrow1 + 2 * hrow2 + 2 * hrow3 + 2 * hrow4 + 10 * hrow5 + 10 * hrow6 + 6 * hrow7 + 6 * hrow8 + 6 * hrow9 + 6 * hrow10 + 6 * hrow11 + 2 * (low 7) + 2 * (low 13) + 2 * (low 14) + 6 * (low 15) + 2 * (low 21) + 4 * (low 23) + 2 * (low 25) + 2 * (low 26) + 6 * (low 27) + 6 * (low 29) + 6 * (low 30)
  omega

private lemma m11_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-2 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (6 : ℤ) * v 19 + (2 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (10 : ℤ) * v 23 + (2 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (10 : ℤ) * v 27 + (6 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (14 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 16 - v 17 ≤ 1 := _join 1 16
  have hrow1 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow2 : v 2 + v 8 - v 10 ≤ 1 := _join 2 8
  have hrow3 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow4 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-2 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (6 : ℤ) * v 19 + (2 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (10 : ℤ) * v 23 + (2 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (10 : ℤ) * v 27 + (6 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-4 : ℤ) := by
    linear_combination bad + 2 * hrow0 + hrow1 + hrow2 + hrow3 + 14 * hrow4 + 2 * (low 3) + 2 * (low 5) + (low 6) + 6 * (low 7) + 2 * (low 9) + (low 10) + 6 * (low 11) + (low 12) + 6 * (low 13) + 6 * (low 14) + 10 * (low 15) + 2 * (low 18) + 6 * (low 19) + 2 * (low 20) + 6 * (low 21) + 6 * (low 22) + 10 * (low 23) + 2 * (low 24) + 6 * (low 25) + 6 * (low 26) + 10 * (low 27) + 6 * (low 28) + 10 * (low 29) + 10 * (low 30) + 6 * (high 0)
  omega

private lemma m11_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (12 : ℤ) ≤ (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 + (0 : ℤ) * v 16 + (4 : ℤ) * v 17 + (4 : ℤ) * v 18 + (8 : ℤ) * v 19 + (4 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (12 : ℤ) * v 23 + (4 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (12 : ℤ) * v 27 + (8 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (16 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 + (0 : ℤ) * v 16 + (4 : ℤ) * v 17 + (4 : ℤ) * v 18 + (8 : ℤ) * v 19 + (4 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (12 : ℤ) * v 23 + (4 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (12 : ℤ) * v 27 + (8 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (16 : ℤ) * v 31 ≤ (11 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 16 * hrow0 + 4 * (low 3) + 4 * (low 5) + 4 * (low 6) + 8 * (low 7) + 4 * (low 9) + 4 * (low 10) + 8 * (low 11) + 4 * (low 12) + 8 * (low 13) + 8 * (low 14) + 12 * (low 15) + 4 * (low 17) + 4 * (low 18) + 8 * (low 19) + 4 * (low 20) + 8 * (low 21) + 8 * (low 22) + 12 * (low 23) + 4 * (low 24) + 8 * (low 25) + 8 * (low 26) + 12 * (low 27) + 8 * (low 28) + 12 * (low 29) + 12 * (low 30) + 4 * (high 0)
  omega

private lemma m11_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (4 : ℤ) * v 11 + (0 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (4 : ℤ) * v 19 + (0 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (8 : ℤ) * v 23 + (0 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (8 : ℤ) * v 27 + (4 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (12 : ℤ) * v 31 := by
  have low (i : ℕ) : 0 ≤ v i := by rcases bit i with h | h <;> omega
  have h0 : v 0 = 0 := small 0 (by decide +kernel)
  have h31 : v 31 = 1 := fixed 31 (by decide +kernel)
  have t7 : v 1 + v 2 + v 4 - 2 ≤ v 7 := by
    have j1 : v 1 + v 2 - v 3 ≤ 1 := join 1 2
    have j2 : v 3 + v 4 - v 7 ≤ 1 := join 3 4
    omega
  have t11 : v 1 + v 2 + v 8 - 2 ≤ v 11 := by
    have j1 : v 1 + v 2 - v 3 ≤ 1 := join 1 2
    have j2 : v 3 + v 8 - v 11 ≤ 1 := join 3 8
    omega
  have t19 : v 1 + v 2 + v 16 - 2 ≤ v 19 := by
    have j1 : v 1 + v 2 - v 3 ≤ 1 := join 1 2
    have j2 : v 3 + v 16 - v 19 ≤ 1 := join 3 16
    omega
  have t13 : v 1 + v 4 + v 8 - 2 ≤ v 13 := by
    have j1 : v 1 + v 4 - v 5 ≤ 1 := join 1 4
    have j2 : v 5 + v 8 - v 13 ≤ 1 := join 5 8
    omega
  have t21 : v 1 + v 4 + v 16 - 2 ≤ v 21 := by
    have j1 : v 1 + v 4 - v 5 ≤ 1 := join 1 4
    have j2 : v 5 + v 16 - v 21 ≤ 1 := join 5 16
    omega
  have t25 : v 1 + v 8 + v 16 - 2 ≤ v 25 := by
    have j1 : v 1 + v 8 - v 9 ≤ 1 := join 1 8
    have j2 : v 9 + v 16 - v 25 ≤ 1 := join 9 16
    omega
  have t14 : v 2 + v 4 + v 8 - 2 ≤ v 14 := by
    have j1 : v 2 + v 4 - v 6 ≤ 1 := join 2 4
    have j2 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
    omega
  have t22 : v 2 + v 4 + v 16 - 2 ≤ v 22 := by
    have j1 : v 2 + v 4 - v 6 ≤ 1 := join 2 4
    have j2 : v 6 + v 16 - v 22 ≤ 1 := join 6 16
    omega
  have t26 : v 2 + v 8 + v 16 - 2 ≤ v 26 := by
    have j1 : v 2 + v 8 - v 10 ≤ 1 := join 2 8
    have j2 : v 10 + v 16 - v 26 ≤ 1 := join 10 16
    omega
  have t28 : v 4 + v 8 + v 16 - 2 ≤ v 28 := by
    have j1 : v 4 + v 8 - v 12 ≤ 1 := join 4 8
    have j2 : v 12 + v 16 - v 28 ≤ 1 := join 12 16
    omega
  have l7 := low 7; have l11 := low 11; have l13 := low 13; have l14 := low 14; have l15 := low 15
  have l19 := low 19; have l21 := low 21; have l22 := low 22; have l23 := low 23; have l25 := low 25
  have l26 := low 26; have l27 := low 27; have l28 := low 28; have l29 := low 29; have l30 := low 30
  rcases bit 1 with _ | _ <;> rcases bit 2 with _ | _ <;> rcases bit 4 with _ | _ <;>
    rcases bit 8 with _ | _ <;> rcases bit 16 with _ | _ <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private lemma fiber11 (k : ℕ) (hk : k ≤ 6) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize : ∀ U ∈ D, k + U.card = 0 ∨ 5 ≤ k + U.card) :
    (if k = 0 then -12 else if k = 6 then 12 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (k : ℤ) - 16) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
    simp [v, hD]
  have exclude (i : ℕ) (bad : 0 < k + (d i).card ∧ k + (d i).card < 5) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize _ h
      omega
    simp [v, hn]
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 32).map (fun i => (4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 16) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), 0 < 0 + (d i).card ∧ 0 + (d i).card < 5 := by decide +kernel
    have cert := m11_layer_0 v bit join (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-12 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-8 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-8 : ℤ) * v 5 + ((-8 : ℤ) * v 6 + ((-4 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-8 : ℤ) * v 9 + ((-8 : ℤ) * v 10 + ((-4 : ℤ) * v 11 + ((-8 : ℤ) * v 12 + ((-4 : ℤ) * v 13 + ((-4 : ℤ) * v 14 + ((0 : ℤ) * v 15 + ((-12 : ℤ) * v 16 + ((-8 : ℤ) * v 17 + ((-8 : ℤ) * v 18 + ((-4 : ℤ) * v 19 + ((-8 : ℤ) * v 20 + ((-4 : ℤ) * v 21 + ((-4 : ℤ) * v 22 + ((0 : ℤ) * v 23 + ((-8 : ℤ) * v 24 + ((-4 : ℤ) * v 25 + ((-4 : ℤ) * v 26 + ((0 : ℤ) * v 27 + ((-4 : ℤ) * v 28 + ((0 : ℤ) * v 29 + ((0 : ℤ) * v 30 + ((4 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (1 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 0 < 1 + (d i).card ∧ 1 + (d i).card < 5 := by decide +kernel
    have cert := m11_layer_1 v bit join (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((-2 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((2 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-6 : ℤ) * v 17 + ((-6 : ℤ) * v 18 + ((-2 : ℤ) * v 19 + ((-6 : ℤ) * v 20 + ((-2 : ℤ) * v 21 + ((-2 : ℤ) * v 22 + ((2 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((-2 : ℤ) * v 25 + ((-2 : ℤ) * v 26 + ((2 : ℤ) * v 27 + ((-2 : ℤ) * v 28 + ((2 : ℤ) * v 29 + ((2 : ℤ) * v 30 + ((6 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 0 < 2 + (d i).card ∧ 2 + (d i).card < 5 := by decide +kernel
    have cert := m11_layer_2 v bit join (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((4 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((-4 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((4 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((8 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 0 < 3 + (d i).card ∧ 3 + (d i).card < 5 := by decide +kernel
    have cert := m11_layer_3 v bit join (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((6 : ℤ) * v 15 + ((-6 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((6 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((6 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((10 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 0 < 4 + (d i).card ∧ 4 + (d i).card < 5 := by decide +kernel
    have cert := m11_layer_4 v bit join (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((0 : ℤ) * v 17 + ((0 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((0 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((4 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((0 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((4 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((4 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m11_layer_5 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-2 : ℤ) * v 16 + ((2 : ℤ) * v 17 + ((2 : ℤ) * v 18 + ((6 : ℤ) * v 19 + ((2 : ℤ) * v 20 + ((6 : ℤ) * v 21 + ((6 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((2 : ℤ) * v 24 + ((6 : ℤ) * v 25 + ((6 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((6 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((10 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m11_layer_6 v bit join (fun i hi => stable i (hfx i hi))
    change (12 : ℤ) ≤ ((-4 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((0 : ℤ) * v 8 + ((4 : ℤ) * v 9 + ((4 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((4 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((12 : ℤ) * v 15 + ((0 : ℤ) * v 16 + ((4 : ℤ) * v 17 + ((4 : ℤ) * v 18 + ((8 : ℤ) * v 19 + ((4 : ℤ) * v 20 + ((8 : ℤ) * v 21 + ((8 : ℤ) * v 22 + ((12 : ℤ) * v 23 + ((4 : ℤ) * v 24 + ((8 : ℤ) * v 25 + ((8 : ℤ) * v 26 + ((12 : ℤ) * v 27 + ((8 : ℤ) * v 28 + ((12 : ℤ) * v 29 + ((12 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma nonempty_full {c : ℕ} (D : Finset (Finset (Fin c))) (nonempty : D.Nonempty)
    (stable : ∀ U ∈ D, U ∪ univ ∈ D) : univ ∈ D := by
  obtain ⟨U, hu⟩ := nonempty
  simpa only [union_eq_right.mpr (subset_univ U)] using stable U hu

private lemma ten_four (F : Finset (Finset (Fin 10)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card) :
    ∃ i : Fin 10, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  by_cases h4ex : ∃ S ∈ F, S.card = 4
  · obtain ⟨S, hSF, hS4⟩ := h4ex
    obtain ⟨e, eqS⟩ := coordinates S hS4
    let B := (univ : Finset (Fin 4)).map e
    have hB : B = S := eqS
    let w (i : Fin 10) : ℕ := if i ∈ B then 2 else 1
    have hw_sum (X : Finset (Fin 10)) : (∑ i ∈ X, w i) = 2 * (X ∩ B).card + 1 * (X \ B).card :=
      weight_sum X B 2 1
    have hBcard : B.card = 4 := by simp [B]
    have hUcard : (univ \ B).card = 6 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard]
    have hWtot : (∑ i : Fin 10, w i) = 14 := by
      have hu := hw_sum univ
      simp only [univ_inter] at hu
      rw [hu, hBcard, hUcard]
    apply witness F w (by rw [hWtot]; decide +kernel)
    rw [hWtot]
    suffices hnonneg : (0 : ℤ) ≤ ∑ X ∈ F, (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 14) by
      have hrewrite : ∀ X : Finset (Fin 10),
          (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 14) =
            2 * ((∑ i ∈ X, w i : ℕ) : ℤ) - 14 := by
        intro X
        rw [hw_sum X]
        push_cast
        ring
      simp_rw [hrewrite, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hnonneg
      have hnat : F.card * 14 ≤ 2 * ∑ X ∈ F, ∑ i ∈ X, w i := by
        have hcast : ((F.card : ℤ) * 14) ≤ 2 * (∑ X ∈ F, ((∑ i ∈ X, w i : ℕ) : ℤ)) := by linarith
        exact_mod_cast hcast
      exact hnat
    apply reassemble F B _ 12
    intro K hK
    have sub := mem_powerset.mp hK
    obtain ⟨uc, zero, top, small, fix, sums⟩ := slice_data F e K huc hempty huniv hmin4 sub
    let D := (univ : Finset (Finset (Fin 4))).filter fun U => K ∪ U.map e ∈ F
    have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
        (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 14)) =
        ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (K.card : ℤ) - 14) := by
      calc
        _ = ∑ X ∈ F.filter (fun X => X \ B = K),
            (4 * ((X ∩ B).card : ℤ) + 2 * (K.card : ℤ) - 14) := by
          apply sum_congr rfl
          intro X hx
          rw [(mem_filter.mp hx).2]
        _ = _ := sums (fun j => 4 * (j : ℤ) + 2 * (K.card : ℤ) - 14)
    rw [eq]
    by_cases hne : D.Nonempty
    · have htopD : univ ∈ D := nonempty_full D hne (fix univ (eqS ▸ hSF))
      have hk : K.card ≤ 6 := (card_le_card sub).trans_eq hUcard
      have lo : K = ∅ ↔ K.card = 0 := card_eq_zero.symm
      have hi : K = univ \ B ↔ K.card = 6 :=
        ⟨fun h => h ▸ hUcard, fun h => eq_of_subset_of_card_le sub (by omega)⟩
      have res := fiber10 K.card hk D uc htopD (fun h => zero (lo.mpr h)) small
      have offset : (if K = univ \ B then (12 : ℤ) else 0) - (if K = ∅ then 12 else 0) =
          (if K.card = 0 then -12 else if K.card = 6 then 12 else 0) := by
        simp only [hi, lo]
        split_ifs <;> omega
      rw [offset]
      exact res
    · have neU : K ≠ univ \ B := fun same => hne ⟨univ, top same⟩
      have z := not_nonempty_iff_eq_empty.mp hne
      rw [z, sum_empty, if_neg neU]
      split_ifs <;> omega
  · refine half_ground F (by decide +kernel) hempty huniv ?_
    intro A hAF hAne
    have h4 := hmin4 A hAF hAne
    have hne4 : A.card ≠ 4 := fun hc => h4ex ⟨A, hAF, hc⟩
    omega

private lemma eleven_five (F : Finset (Finset (Fin 11)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin5 : ∀ A ∈ F, A.Nonempty → 5 ≤ A.card) :
    ∃ i : Fin 11, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  by_cases h5ex : ∃ S ∈ F, S.card = 5
  · obtain ⟨S, hSF, hS5⟩ := h5ex
    obtain ⟨e, eqS⟩ := coordinates S hS5
    let B := (univ : Finset (Fin 5)).map e
    let w (i : Fin 11) : ℕ := if i ∈ B then 2 else 1
    have hw_sum (X : Finset (Fin 11)) : (∑ i ∈ X, w i) = 2 * (X ∩ B).card + 1 * (X \ B).card :=
      weight_sum X B 2 1
    have hBcard : B.card = 5 := by simp [B]
    have hUcard : (univ \ B).card = 6 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard]
    have hWtot : (∑ i : Fin 11, w i) = 16 := by
      have hu := hw_sum univ
      simp only [univ_inter] at hu
      rw [hu, hBcard, hUcard]
    apply witness F w (by rw [hWtot]; decide +kernel)
    rw [hWtot]
    suffices hnonneg : (0 : ℤ) ≤ ∑ X ∈ F, (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 16) by
      have hrewrite : ∀ X : Finset (Fin 11),
          (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 16) =
            2 * ((∑ i ∈ X, w i : ℕ) : ℤ) - 16 := by
        intro X
        rw [hw_sum X]
        push_cast
        ring
      simp_rw [hrewrite, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hnonneg
      have hnat : F.card * 16 ≤ 2 * ∑ X ∈ F, ∑ i ∈ X, w i := by
        have hcast : ((F.card : ℤ) * 16) ≤ 2 * (∑ X ∈ F, ((∑ i ∈ X, w i : ℕ) : ℤ)) := by linarith
        exact_mod_cast hcast
      exact hnat
    apply reassemble F B _ 12
    intro K hK
    have sub := mem_powerset.mp hK
    obtain ⟨uc, zero, top, small, fix, sums⟩ := slice_data F e K huc hempty huniv hmin5 sub
    let D := (univ : Finset (Finset (Fin 5))).filter fun U => K ∪ U.map e ∈ F
    have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
        (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 16)) =
        ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (K.card : ℤ) - 16) := by
      calc
        _ = ∑ X ∈ F.filter (fun X => X \ B = K),
            (4 * ((X ∩ B).card : ℤ) + 2 * (K.card : ℤ) - 16) := by
          apply sum_congr rfl
          intro X hx
          rw [(mem_filter.mp hx).2]
        _ = _ := sums (fun j => 4 * (j : ℤ) + 2 * (K.card : ℤ) - 16)
    rw [eq]
    by_cases hne : D.Nonempty
    · have htopD : univ ∈ D := nonempty_full D hne (fix univ (eqS ▸ hSF))
      have hk : K.card ≤ 6 := (card_le_card sub).trans_eq hUcard
      have lo : K = ∅ ↔ K.card = 0 := card_eq_zero.symm
      have hi : K = univ \ B ↔ K.card = 6 :=
        ⟨fun h => h ▸ hUcard, fun h => eq_of_subset_of_card_le sub (by omega)⟩
      have res := fiber11 K.card hk D uc htopD (fun h => zero (lo.mpr h)) small
      have offset : (if K = univ \ B then (12 : ℤ) else 0) - (if K = ∅ then 12 else 0) =
          (if K.card = 0 then -12 else if K.card = 6 then 12 else 0) := by
        simp only [hi, lo]
        split_ifs <;> omega
      rw [offset]
      exact res
    · have neU : K ≠ univ \ B := fun same => hne ⟨univ, top same⟩
      have z := not_nonempty_iff_eq_empty.mp hne
      rw [z, sum_empty, if_neg neU]
      split_ifs <;> omega
  · refine half_ground F (by decide +kernel) hempty huniv ?_
    intro A hAF hAne
    have h5 := hmin5 A hAF hAne
    have hne5 : A.card ≠ 5 := fun hc => h5ex ⟨A, hAF, hc⟩
    omega

lemma prove_h2 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro m
  by_cases hm10 : m = 10
  · subst hm10
    intro F _ hempty huniv huc hcases
    rcases hcases with hhalf | ⟨_, hmin4⟩ | ⟨h10_11, _⟩
    · exact half_ground F (by decide +kernel) hempty huniv hhalf
    · exact ten_four F hempty huniv huc hmin4
    · omega
  by_cases hm11 : m = 11
  · subst hm11
    intro F _ hempty huniv huc hcases
    rcases hcases with hhalf | ⟨h11_10, _⟩ | ⟨_, hmin5⟩
    · exact half_ground F (by decide +kernel) hempty huniv hhalf
    · omega
    · exact eleven_five F hempty huniv huc hmin5
  intro F hm_ge10 hempty huniv huc hcases
  rcases hcases with hhalf | ⟨heq10, _⟩ | ⟨heq11, _⟩
  · exact half_ground F (by omega) hempty huniv hhalf
  · exact (hm10 heq10).elim
  · exact (hm11 heq11).elim

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1.H2 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H2.prove_h2
