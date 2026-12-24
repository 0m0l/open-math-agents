import OMAReductions.R_mo_491521_R4_H1_R1
import Mathlib
open Finset renaming mem_filter → 𝒜,univ → 𝒞,mem_univ → 𝒢,card_union_of_disjoint → 𝒦,disjoint_filter → 𝒪,card_bij → 𝒬,mem_Ico → 𝒯,mem_insert → 𝒰,sum_insert → 𝒱,mem_range → 𝒲,card_filter_add_card_filter_not → 𝒵,range → 𝒶,mem_union → 𝒷,sum_le_sum_of_subset_of_nonneg → 𝒸,sum_congr → 𝒹,notMem_empty → 𝒽,mem_singleton → 𝒿,mem_product → 𝓁,sum_range_succ → 𝓂,card_empty → 𝓃,card_insert_of_notMem → 𝓉,card_eq_zero → 𝓊,card_biUnion → 𝓋,subset_univ → 𝓌,mem_sigma → 𝓍,Ico → 𝓎,sum_add_distrib → 𝓏,card_map → 𝓐,card_singleton → 𝓑,mem_map → 𝓓,filter_insert → 𝓔,mem_biUnion → 𝓗,sum_le_sum → 𝓙,card_sdiff_add_card_inter → 𝓚,card_pair → 𝓛,card_image_of_injective → 𝓜,mem_Icc → 𝓢,sum_sub_distrib → 𝓥,single_le_sum → 𝓪,disjoint_left → 𝓫,card_le_card → 𝓮,sum_boole → 𝓱,mem_sdiff → 𝓲,mem_image → 𝓳,mem_erase → 𝓴,sum_singleton → 𝓺,sum_range_succ' → 𝓻,sum_range_reflect → 𝓼,sum_le_univ_sum_of_nonneg → 𝓽,sum_eq_zero → 𝓾,sum_empty → 𝓿,sum_bij → 𝔀,range_orderEmbOfFin → 𝔁,range_one → 𝔂,orderEmbOfFin_mem → 𝔃,max'_mem → 𝔄,le_max' → 𝔅,inter_comm → 𝔇,filter_false_of_mem → 𝔈,ext_iff → 𝔉,eq_of_subset_of_card_le → 𝔊,card_sigma → 𝔍,Icc → 𝔎
open Fintype renaming mem_piFinset → 𝒩,piFinset → 𝓈,sum_bijective → 𝓹
open Function renaming bijective_iff_has_inverse → 𝓖,Injective → 𝓨,Bijective → 𝓩
open List renaming sum_cons → 𝓣,ofFn → 𝓦,sum_nil → 𝓧,sum_ofFn → 𝔏,ofFn_zero → 𝔐,ofFn_succ → 𝔑
open Nat renaming choose → 𝒥,zero_lt_succ → 𝒳,mod_eq_of_lt → 𝒴,zero_le → 𝒻,mod_lt → 𝒾,mod_add_mod → 𝓀,add_mod_right → 𝓅,choose_succ_succ → 𝓆,choose_eq_zero_of_lt → 𝓇,sub_self → 𝓒,succ_eq_add_one → 𝓘,mod_self → 𝓠,sub_zero → 𝓬,le_of_lt → 𝓭,choose_zero_right → 𝓯,add_le_add_left → 𝓰,add_sub_cancel → 𝓵,zero_ne_one → 𝓶,one_ne_zero → 𝓷,zero_mod → 𝓸


/-!
Proof of `mo-491521.R4.H1.R1.H1`: volume dominance for two adjacent marked positions
below the midpoint radius (`2 * d + 1 < n`).

Outline:
1. Reduce `volume n k d y ≤ volume n k d 1` (with `y i = y (i+1) = 0` and `y t = 1` elsewhere)
   via complementation and collapsing the adjacent zeros `(i, i+1)` to a single zero at `i'`
   in length `m = n - 1`: it suffices to prove `N m k w i' ≤ N m k (m + 1 - w) i'` for all
   `1 ≤ w` with `2 * w ≤ m + 1`, where `N m k w i` counts words `x : Fin m → Fin 2` with
   `x i = 0`, `zeros x = w`, and `jumps x ≤ k`.
2. For even `k = 2 * r`, `jumps x ≤ 2 * r ↔ cjumps x ≤ 2 * r` (cyclic jump count is always even),
   so cyclic rotation gives `N m (2 * r) w i = N m (2 * r) w 0`.
3. At `i = 0`, exact run counts by induction on `m` give:
   - `N m (2 * r + 1) w 0 = ∑ t ∈ range (r + 1), C(w - 1, t) * C(m - w, t)` (symmetric in `w ↔ m + 1 - w`),
   - `N m (2 * r) w 0 ≤ N m (2 * r) (m + 1 - w) 0` for `2 * w ≤ m + 1`.
4. For odd `k = 2 * r + 1` and `2 * w ≤ m`, we prove `E m r w i ≤ E' m r w i` (fewer words with
   `x i = 0` than `x i = 1` among `{x | zeros x = w, jumps x = 2 * r + 1}`) by grouping words
   into pairs of opposite starting bits `(0^{a_u} 1^{b_u})` vs `(1^{b_u} 0^{a_u})` with fixed
   block sums `c_u = a_u + b_u`, and applying symmetry & unimodality of the discrete box count
   `boxCount`. Reversal gives `2 * E m r w 0 = E m r w i + E' m r w i`, yielding
   `N m (2*r+1) w i ≤ N m (2*r+1) w 0 = N m (2*r+1) (m+1-w) 0 ≤ N m (2*r+1) (m+1-w) i`.
-/

open OMA.S_mo_491521

private def zeros {m : ℕ} (x : Fin m → Fin 2) : ℕ :=
  (𝒞.filter           (fun t : Fin m => x t = 0)).card

private lemma hammingDist_one_eq_zeros {m : ℕ} (x : Fin m → Fin 2) :
    hammingDist x (fun _ => 1) = zeros x := by
  classical
  have h01 : ∀ a : Fin 2, a ≠ 1 ↔ a = 0 := by decide
  simp only [hammingDist, zeros, h01]

private lemma jumps_eq_card_lt {m : ℕ} (x : Fin m → Fin 2) :
    jumps x = (𝒞.filter           (fun t : Fin m =>
      ∃ h : t.val + 1 < m, x t ≠ x ⟨t.val + 1, h⟩)).card := by
  classical
  unfold jumps
  congr 1
  ext t
  simp only [𝒜                , 𝒢              , true_and]
  constructor
  · rintro ⟨j, hj, hne⟩
    refine ⟨by omega, ?_⟩
    have : j = ⟨t.val + 1, by omega⟩ := Fin.ext hj
    rwa [← this]
  · rintro ⟨h, hne⟩
    exact ⟨⟨t.val + 1, h⟩, rfl, hne⟩

private lemma complement_zeros {m : ℕ} (x : Fin m → Fin 2) :
    zeros (fun t => 1 - x t) + zeros x = m := by
  classical
  have hsub : ∀ a : Fin 2, 1 - a = 0 ↔ ¬ (a = 0) := by decide
  simp only [zeros, hsub]
  rw [add_comm, 𝒵                                     ]
  simp

private lemma complement_jumps {m : ℕ} (x : Fin m → Fin 2) :
    jumps (fun t => 1 - x t) = jumps x := by
  classical
  have hne : ∀ a b : Fin 2, 1 - a ≠ 1 - b ↔ a ≠ b := by decide
  unfold jumps
  simp only [hne]

private lemma complement_invol {m : ℕ} (x : Fin m → Fin 2) :
    (fun t => 1 - (1 - x t)) = x := by
  funext t
  exact (show ∀ a : Fin 2, 1 - (1 - a) = a by decide) (x t)

private def N (m k w : ℕ) (i : Fin m) : ℕ :=
  (𝒞.filter           (fun x : Fin m → Fin 2 => x i = 0 ∧ zeros x = w ∧ jumps x ≤ k)).card

/-! ### Section 1: Discrete box count symmetry and unimodality -/

private def boxCount : List ℕ → ℕ → ℕ
  | [], s => if s = 0 then 1 else 0
  | d :: ds, s => ∑ j ∈ 𝒶            (d + 1), if j ≤ s then boxCount ds (s - j) else 0

private lemma boxCount_zero_of_gt : ∀ (L : List ℕ) (s : ℕ), L.sum < s → boxCount L s = 0
  | [], s, hs => by simp only [𝓧           ] at hs; simp [boxCount, Nat.ne_of_gt hs]
  | d :: ds, s, hs => by
    simp only [𝓣            ] at hs
    simp only [boxCount]
    apply 𝓾                 
    intro j hj
    rw [𝒲               ] at hj
    split_ifs with hjs
    · exact boxCount_zero_of_gt ds (s - j) (by omega)
    · rfl

private lemma boxCount_symm : ∀ (L : List ℕ) (s : ℕ), s ≤ L.sum →
    boxCount L (L.sum - s) = boxCount L s
  | [], s, hs => by
    simp only [𝓧           ] at hs
    have : s = 0 := by omega
    subst this; rfl
  | d :: ds, s, hs => by
    simp only [𝓣            ] at hs ⊢
    simp only [boxCount]
    rw [← 𝓼                        (fun j => if j ≤ d + ds.sum - s then boxCount ds (d + ds.sum - s - j) else 0) (d + 1)]
    apply 𝒹                rfl
    intro j hj
    rw [𝒲               ] at hj
    have hdj : d + 1 - 1 - j = d - j := by omega
    rw [hdj]
    by_cases h1 : d - j ≤ d + ds.sum - s
    · by_cases h2 : j ≤ s
      · rw [if_pos h1, if_pos h2]
        by_cases h3 : s - j ≤ ds.sum
        · have heq : d + ds.sum - s - (d - j) = ds.sum - (s - j) := by omega
          rw [heq]
          exact boxCount_symm ds (s - j) h3
        · have hgt1 : ds.sum < s - j := by omega
          have hgt2 : ds.sum < d + ds.sum - s - (d - j) := by omega
          rw [boxCount_zero_of_gt ds _ hgt1, boxCount_zero_of_gt ds _ hgt2]
      · rw [if_pos h1, if_neg h2]
        exact boxCount_zero_of_gt ds _ (by omega)
    · by_cases h2 : j ≤ s
      · rw [if_neg h1, if_pos h2]
        exact (boxCount_zero_of_gt ds _ (by omega)).symm
      · rw [if_neg h1, if_neg h2]

private lemma boxCount_mono_and_le : ∀ (L : List ℕ),
    (∀ s, 2 * s + 1 ≤ L.sum → boxCount L s ≤ boxCount L (s + 1)) ∧
    (∀ a b, a ≤ b → a + b ≤ L.sum → boxCount L a ≤ boxCount L b)
  | [] => by
    constructor
    · intro s hs; simp at hs
    · intro a b hab hsum
      simp only [𝓧           ] at hsum
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; exact le_rfl
  | d :: ds => by
    obtain ⟨ih_step, ih_le⟩ := boxCount_mono_and_le ds
    have hstep : ∀ s, 2 * s + 1 ≤ (d :: ds).sum →
        boxCount (d :: ds) s ≤ boxCount (d :: ds) (s + 1) := by
      intro s hs
      simp only [𝓣            ] at hs
      simp only [boxCount]
      have hL : (∑ j ∈ 𝒶            (d + 1), if j ≤ s then boxCount ds (s - j) else 0) =
          (∑ j ∈ 𝒶            d, if j ≤ s then boxCount ds (s - j) else 0) +
          (if d ≤ s then boxCount ds (s - d) else 0) :=
        𝓂                     _ d
      have hR : (∑ j ∈ 𝒶            (d + 1), if j ≤ s + 1 then boxCount ds (s + 1 - j) else 0) =
          boxCount ds (s + 1) +
          (∑ j ∈ 𝒶            d, if j ≤ s then boxCount ds (s - j) else 0) := by
        rw [𝓻                     ]
        simp only [𝒻          , ↓reduceIte, 𝓬           , add_comm]
        congr 1
        apply 𝒹                rfl
        intro j _
        have : j + 1 ≤ s + 1 ↔ j ≤ s := by omega
        simp only [this, Nat.succ_sub_succ_eq_sub]
      rw [hL, hR]
      suffices hcmp : (if d ≤ s then boxCount ds (s - d) else 0) ≤ boxCount ds (s + 1) by omega
      split_ifs with hds
      · exact ih_le (s - d) (s + 1) (by omega) (by omega)
      · exact 𝒻           _
    refine ⟨hstep, ?_⟩
    have hmono : ∀ a b, a ≤ b → 2 * b ≤ (d :: ds).sum →
        boxCount (d :: ds) a ≤ boxCount (d :: ds) b := by
      intro a b hab hb
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; exact le_rfl
      | succ b ihb =>
        by_cases hEq : a = b + 1
        · subst hEq; exact le_rfl
        · exact (ihb (by omega) (by omega)).trans (hstep b (by omega))
    intro a b hab hsum
    by_cases hb : 2 * b ≤ (d :: ds).sum
    · exact hmono a b hab hb
    · rw [← boxCount_symm (d :: ds) b (by omega)]
      exact hmono a ((d :: ds).sum - b) (by omega) (by omega)

private lemma boxCount_le_of_sum_le (L : List ℕ) {a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ L.sum) :
    boxCount L a ≤ boxCount L b :=
  (boxCount_mono_and_le L).2 a b hab hsum

private lemma card_box_eq_boxCount : ∀ (r : ℕ) (d : Fin r → ℕ) (s : ℕ),
    ((𝓈                (fun u : Fin r => 𝒶            (d u + 1))).filter
      (fun v : Fin r → ℕ => ∑ u, v u = s)).card =
      boxCount (𝓦         d) s
  | 0, d, s => by
    simp only [𝔐             , boxCount]
    have huniv : 𝓈                (fun u : Fin 0 => 𝒶            (d u + 1)) = {Fin.elim0} := by
      ext v
      simp only [𝒩                   , 𝒿                   ]
      exact ⟨fun _ => funext (fun u => u.elim0), fun _ u => u.elim0⟩
    rw [huniv]
    split_ifs with hs
    · subst hs; simp
    · simp [Ne.symm hs]
  | r + 1, d, s => by
    rw [𝔑             , boxCount]
    let d' : Fin r → ℕ := fun u => d u.succ
    let S := (𝓈                (fun u : Fin (r + 1) => 𝒶            (d u + 1))).filter
      (fun v : Fin (r + 1) → ℕ => ∑ u, v u = s)
    have hpart : S = (𝒶            (d 0 + 1)).biUnion (fun j => S.filter (fun v => v 0 = j)) := by
      ext v
      simp only [𝓗                 , 𝒜                , 𝒲               , S, 𝒩                   ]
      constructor
      · intro hv
        exact ⟨v 0, by simpa using hv.1 0, hv, rfl⟩
      · rintro ⟨j, _, hv, _⟩; exact hv
    change S.card = _
    rw [hpart, 𝓋                  ]
    · apply 𝒹                rfl
      intro j hj
      rw [𝒲               ] at hj
      by_cases hjs : j ≤ s
      · rw [if_pos hjs, ← card_box_eq_boxCount r d' (s - j)]
        refine 𝒬               (fun v _ => fun u : Fin r => v u.succ) ?_ ?_ ?_
        · intro v hv
          simp only [𝒜                , S, 𝒩                   , 𝒲               ] at hv ⊢
          refine ⟨fun u => hv.1.1 u.succ, ?_⟩
          have hsum := hv.1.2
          rw [Fin.sum_univ_succ, hv.2] at hsum
          omega
        · intro v₁ hv₁ v₂ hv₂ hEq
          simp only [𝒜                ] at hv₁ hv₂
          funext u
          refine Fin.cases ?_ (fun u' => congrFun hEq u') u
          exact hv₁.2.trans hv₂.2.symm
        · intro v' hv'
          simp only [𝒜                , 𝒩                   , 𝒲               ] at hv'
          refine ⟨Fin.cons j v', ?_, by funext u; simp⟩
          simp only [𝒜                , S, 𝒩                   , 𝒲               ]
          refine ⟨⟨?_, ?_⟩, rfl⟩
          · intro u
            refine Fin.cases hj (fun u' => hv'.1 u') u
          · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
      · rw [if_neg hjs]
        simp only [𝓊                  ]
        ext v
        simp only [𝒜                , S, 𝒽                  , iff_false]
        rintro ⟨⟨_, hsum⟩, hv0⟩
        rw [Fin.sum_univ_succ, hv0] at hsum
        omega
    · intro j₁ _ j₂ _ hne
      show Disjoint _ _
      rw [𝒪                     ]
      intro v _ h1 h2; exact hne (h1.symm.trans h2)

/-! ### Section 2: Cyclic jump count and even-k invariance -/

private def cjumps {m : ℕ} (hm : 0 < m) (x : Fin m → Fin 2) : ℕ :=
  (𝒞.filter           (fun t : Fin m =>
    x t ≠ x ⟨(t.val + 1) % m, 𝒾          _ hm⟩)).card

private lemma cjumps_eq_jumps_add {m : ℕ} (hm : 0 < m) (x : Fin m → Fin 2) :
    cjumps hm x = jumps x + if x ⟨m - 1, by omega⟩ ≠ x ⟨0, hm⟩ then 1 else 0 := by
  classical
  rw [cjumps, jumps_eq_card_lt]
  let last : Fin m := ⟨m - 1, by omega⟩
  have hpart : ∀ t : Fin m,
      (x t ≠ x ⟨(t.val + 1) % m, 𝒾          _ hm⟩) ↔
      (∃ h : t.val + 1 < m, x t ≠ x ⟨t.val + 1, h⟩) ∨
      (t = last ∧ x last ≠ x ⟨0, hm⟩) := by
    intro t
    by_cases ht : t.val + 1 < m
    · have hmod : (t.val + 1) % m = t.val + 1 := 𝒴                ht
      have hne : t ≠ last := by intro h; have := congrArg Fin.val h; simp only [last] at this; omega
      simp only [hne, false_and, or_false]
      constructor
      · intro h; refine ⟨ht, ?_⟩; convert h using 2; exact Fin.ext hmod.symm
      · rintro ⟨_, h⟩; convert h using 2; exact Fin.ext hmod
    · have hEq : t = last := Fin.ext (by simp only [last]; omega)
      have hmod : (t.val + 1) % m = 0 := by
        have : t.val + 1 = m := by omega
        rw [this, 𝓠           ]
      have hidx : (⟨(t.val + 1) % m, 𝒾          _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hmod
      rw [hidx, hEq]
      simp only [true_and]
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨h, _⟩ | h)
        · simp only [last] at h; omega
        · exact h
  have hdisj : Disjoint
      (𝒞.filter           (fun t : Fin m => ∃ h : t.val + 1 < m, x t ≠ x ⟨t.val + 1, h⟩))
      (𝒞.filter           (fun t : Fin m => t = last ∧ x last ≠ x ⟨0, hm⟩)) := by
    rw [𝒪                     ]
    intro t _ ⟨h, _⟩ ⟨ht, _⟩
    have := congrArg Fin.val ht
    simp only [last] at this
    omega
  have hunion :
      𝒞.filter           (fun t : Fin m => x t ≠ x ⟨(t.val + 1) % m, 𝒾          _ hm⟩) =
      𝒞.filter           (fun t : Fin m => ∃ h : t.val + 1 < m, x t ≠ x ⟨t.val + 1, h⟩) ∪
      𝒞.filter           (fun t : Fin m => t = last ∧ x last ≠ x ⟨0, hm⟩) := by
    ext t; simp only [𝒷               , 𝒜                , 𝒢              , true_and, hpart]
  rw [hunion, 𝒦                             hdisj]
  congr 1
  split_ifs with hne
  · change x last ≠ x ⟨0, hm⟩ at hne
    have : 𝒞.filter           (fun t : Fin m => t = last ∧ x last ≠ x ⟨0, hm⟩) = {last} := by
      ext t; simp [hne]
    rw [this, 𝓑                    ]
  · change ¬ (x last ≠ x ⟨0, hm⟩) at hne
    have : 𝒞.filter           (fun t : Fin m => t = last ∧ x last ≠ x ⟨0, hm⟩) = ∅ := by
      ext t; simp [hne]
    rw [this, 𝓃                ]

private lemma even_cjumps {m : ℕ} (hm : 0 < m) (x : Fin m → Fin 2) :
    Even (cjumps hm x) := by
  classical
  let nxt (t : Fin m) : Fin m := ⟨(t.val + 1) % m, 𝒾          _ hm⟩
  let f (t : Fin m) : ℤ := if x t = 0 then 0 else 1
  have hbij : 𝓩                  nxt := by
    refine 𝓖.mpr                                  ⟨fun t => ⟨(t.val + m - 1) % m, 𝒾          _ hm⟩, ?_, ?_⟩
    · intro t; apply Fin.ext; dsimp [nxt]
      by_cases h : t.val + 1 < m
      · rw [𝒴                h]
        have : t.val + 1 + m - 1 = t.val + m := by omega
        rw [this, 𝓅                , 𝒴                t.isLt]
      · have ht : t.val + 1 = m := by omega
        rw [ht, 𝓠           , zero_add, 𝒴                (by omega)]
        omega
    · intro t; apply Fin.ext; dsimp [nxt]
      by_cases h : t.val = 0
      · rw [h, zero_add, 𝒴                (show m - 1 < m by omega)]
        have : m - 1 + 1 = m := by omega
        rw [this, 𝓠           ]
      · have : (t.val + m - 1) % m = t.val - 1 := by
          have h1 : t.val + m - 1 = (t.val - 1) + m := by omega
          rw [h1, 𝓅                , 𝒴                (by omega)]
        rw [this]
        have h2 : t.val - 1 + 1 = t.val := by omega
        rw [h2, 𝒴                t.isLt]
  have hsum0 : ∑ t : Fin m, (f (nxt t) - f t) = 0 := by
    rw [𝓥                     ]
    have hEq : ∑ t : Fin m, f (nxt t) = ∑ t : Fin m, f t :=
      𝓹                     nxt hbij _ _ (fun _ => rfl)
    omega
  let S01 := 𝒞.filter           (fun t : Fin m => x t = 0 ∧ x (nxt t) = 1)
  let S10 := 𝒞.filter           (fun t : Fin m => x t = 1 ∧ x (nxt t) = 0)
  have hterm : ∀ t : Fin m, f (nxt t) - f t =
      (if x t = 0 ∧ x (nxt t) = 1 then (1 : ℤ) else 0) -
      (if x t = 1 ∧ x (nxt t) = 0 then (1 : ℤ) else 0) := by
    intro t
    have hfin2 : ∀ a b : Fin 2,
        (if b = 0 then (0 : ℤ) else 1) - (if a = 0 then 0 else 1) =
        (if a = 0 ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = 0 then 1 else 0) := by decide
    exact hfin2 (x t) (x (nxt t))
  have hcards : S01.card = S10.card := by
    have h1 : ∑ t : Fin m, (f (nxt t) - f t) = (S01.card : ℤ) - (S10.card : ℤ) := by
      simp_rw [hterm]
      rw [𝓥                     , 𝓱               , 𝓱               ]
    omega
  have hunion : 𝒞.filter           (fun t : Fin m => x t ≠ x (nxt t)) = S01 ∪ S10 := by
    ext t
    simp only [𝒷               , 𝒜                , 𝒢              , true_and, S01, S10]
    exact (show ∀ a b : Fin 2, a ≠ b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) by decide) (x t) (x (nxt t))
  have hdisj : Disjoint S01 S10 := by
    rw [𝒪                     ]
    intro t _ h1 h2
    exact absurd (h1.1.symm.trans h2.1) (by decide)
  rw [cjumps]
  change (𝒞.filter           (fun t : Fin m => x t ≠ x (nxt t))).card |> Even
  rw [hunion, 𝒦                             hdisj, hcards]
  exact ⟨S10.card, rfl⟩

private lemma jumps_le_even_iff {m : ℕ} (hm : 0 < m) (x : Fin m → Fin 2) (r : ℕ) :
    jumps x ≤ 2 * r ↔ cjumps hm x ≤ 2 * r := by
  have hev := even_cjumps hm x
  have hrel := cjumps_eq_jumps_add hm x
  rcases hev with ⟨q, hq⟩
  split_ifs at hrel <;> omega

private lemma N_even_eq_zero {m : ℕ} (hm : 0 < m) (r w : ℕ) (i : Fin m) :
    N m (2 * r) w i = N m (2 * r) w ⟨0, hm⟩ := by
  classical
  let rot (x : Fin m → Fin 2) : Fin m → Fin 2 :=
    fun t => x ⟨(t.val + i.val) % m, 𝒾          _ hm⟩
  let rotInv (x : Fin m → Fin 2) : Fin m → Fin 2 :=
    fun t => x ⟨(t.val + (m - i.val)) % m, 𝒾          _ hm⟩
  have hrot_inv : ∀ x, rotInv (rot x) = x := by
    intro x; funext t; dsimp [rot, rotInv]
    congr 1; apply Fin.ext; dsimp
    rw [𝓀              ]
    have : t.val + (m - i.val) + i.val = t.val + m := by omega
    rw [this, 𝓅                , 𝒴                t.isLt]
  have hinv_rot : ∀ x, rot (rotInv x) = x := by
    intro x; funext t; dsimp [rot, rotInv]
    congr 1; apply Fin.ext; dsimp
    rw [𝓀              ]
    have : t.val + i.val + (m - i.val) = t.val + m := by omega
    rw [this, 𝓅                , 𝒴                t.isLt]
  have hshift_bij : 𝓩                  (fun t : Fin m => (⟨(t.val + i.val) % m, 𝒾          _ hm⟩ : Fin m)) := by
    refine 𝓖.mpr                                  ⟨fun t => ⟨(t.val + (m - i.val)) % m, 𝒾          _ hm⟩, ?_, ?_⟩
    · intro t; apply Fin.ext; dsimp; rw [𝓀              ]
      have : t.val + i.val + (m - i.val) = t.val + m := by omega
      rw [this, 𝓅                , 𝒴                t.isLt]
    · intro t; apply Fin.ext; dsimp; rw [𝓀              ]
      have : t.val + (m - i.val) + i.val = t.val + m := by omega
      rw [this, 𝓅                , 𝒴                t.isLt]
  have hrot_zeros : ∀ x, zeros (rot x) = zeros x := by
    intro x
    unfold zeros
    refine 𝒬               (fun t _ => ⟨(t.val + i.val) % m, 𝒾          _ hm⟩) ?_ ?_ ?_
    · intro t ht; simp only [𝒜                , 𝒢              , true_and] at ht ⊢; exact ht
    · intro a _ b _ h; exact hshift_bij.1 h
    · intro b hb
      obtain ⟨a, ha⟩ := hshift_bij.2 b
      refine ⟨a, ?_, ha⟩
      simp only [𝒜                , 𝒢              , true_and] at hb ⊢
      dsimp [rot]
      have ha' : (⟨(a.val + i.val) % m, 𝒾          _ hm⟩ : Fin m) = b := ha
      rw [ha']; exact hb
  have hrot_cjumps : ∀ x, cjumps hm (rot x) = cjumps hm x := by
    intro x
    unfold cjumps
    refine 𝒬               (fun t _ => ⟨(t.val + i.val) % m, 𝒾          _ hm⟩) ?_ ?_ ?_
    · intro t ht
      simp only [𝒜                , 𝒢              , true_and] at ht ⊢
      have hidx : ((t.val + 1) % m + i.val) % m = ((t.val + i.val) % m + 1) % m := by
        rw [𝓀              , 𝓀              ]; congr 1; omega
      convert ht using 2
      exact Fin.ext hidx.symm
    · intro a _ b _ h; exact hshift_bij.1 h
    · intro b hb
      obtain ⟨a, ha⟩ := hshift_bij.2 b
      refine ⟨a, ?_, ha⟩
      simp only [𝒜                , 𝒢              , true_and] at hb ⊢
      dsimp [rot]
      have hidx : ((a.val + 1) % m + i.val) % m = ((a.val + i.val) % m + 1) % m := by
        rw [𝓀              , 𝓀              ]; congr 1; omega
      have hb' : (⟨(a.val + i.val) % m, 𝒾          _ hm⟩ : Fin m) = b := ha
      rw [hb']
      have hbval : (a.val + i.val) % m = b.val := congrArg Fin.val hb'
      have hidx2 : (⟨((a.val + 1) % m + i.val) % m, 𝒾          _ hm⟩ : Fin m) =
          ⟨(b.val + 1) % m, 𝒾          _ hm⟩ := Fin.ext (by dsimp; rw [hidx, hbval])
      rw [hidx2]; exact hb
  unfold N
  refine 𝒬               (fun x _ => rot x) ?_ ?_ ?_
  · intro x hx
    simp only [𝒜                , 𝒢              , true_and] at hx ⊢
    refine ⟨?_, by rw [hrot_zeros, hx.2.1], ?_⟩
    · dsimp [rot]; simp only [zero_add, 𝒴                i.isLt]; exact hx.1
    · rw [jumps_le_even_iff hm, hrot_cjumps, ← jumps_le_even_iff hm]; exact hx.2.2
  · intro x _ y _ hxy
    have := congrArg rotInv hxy
    rwa [hrot_inv, hrot_inv] at this
  · intro y hy
    refine ⟨rotInv y, ?_, hinv_rot y⟩
    simp only [𝒜                , 𝒢              , true_and] at hy ⊢
    have hi : rotInv y i = y ⟨0, hm⟩ := by
      dsimp [rotInv]
      have hmod0 : (i.val + (m - i.val)) % m = 0 := by
        have h1 : i.val + (m - i.val) = m := by omega
        rw [h1, 𝓠           ]
      congr 1; exact Fin.ext hmod0
    refine ⟨by rw [hi]; exact hy.1, ?_, ?_⟩
    · rw [← hrot_zeros (rotInv y), hinv_rot]; exact hy.2.1
    · rw [jumps_le_even_iff hm, ← hrot_cjumps (rotInv y), hinv_rot, ← jumps_le_even_iff hm]
      exact hy.2.2

/-! ### Section 3: Exact counts at endpoint `i = 0` by induction on `m` -/

private def countEnd (m j w : ℕ) (lastBit : Fin 2) : ℕ :=
  if hm : 0 < m then
    (𝒞.filter           (fun x : Fin m → Fin 2 =>
      x ⟨0, hm⟩ = 0 ∧ x ⟨m - 1, by omega⟩ = lastBit ∧ zeros x = w ∧ jumps x = j)).card
  else 0

private lemma countEnd_step (m j w : ℕ) (hm : 0 < m) :
    countEnd (m + 1) j w 0 =
      (if 1 ≤ w then countEnd m j (w - 1) 0 + (if 1 ≤ j then countEnd m (j - 1) (w - 1) 1 else 0) else 0) ∧
    countEnd (m + 1) j w 1 =
      countEnd m j w 1 + (if 1 ≤ j then countEnd m (j - 1) w 0 else 0) := by
  classical
  have hsnoc_zeros : ∀ (x : Fin m → Fin 2) (b : Fin 2),
      zeros (Fin.snoc x b) = zeros x + (if b = 0 then 1 else 0) := by
    intro x b
    have huniv : (𝒞           : Finset (Fin (m + 1))) =
        insert (Fin.last m) (𝒞.map           Fin.castSuccEmb) := by
      ext t
      refine Fin.lastCases ?_ (fun u => ?_) t
      · simp
      · simp
    simp only [zeros, huniv]
    rw [𝓔                   ]
    have hlast : Fin.snoc (α := fun _ => Fin 2) x b (Fin.last m) = b := by simp
    rw [hlast]
    have hmap : (𝒞.map           Fin.castSuccEmb).filter (fun t => Fin.snoc (α := fun _ => Fin 2) x b t = 0) =
        (𝒞.filter           (fun t : Fin m => x t = 0)).map Fin.castSuccEmb := by
      ext t
      simp only [𝒜                , 𝓓             , 𝒢              , true_and, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨⟨u, rfl⟩, hu⟩
        refine ⟨u, ?_, rfl⟩
        simpa only [Fin.snoc_castSucc] using hu
      · rintro ⟨u, hu, rfl⟩
        refine ⟨⟨u, rfl⟩, ?_⟩
        simpa only [Fin.snoc_castSucc] using hu
    have hnotmem : Fin.last m ∉ (𝒞.map           Fin.castSuccEmb).filter (fun t => Fin.snoc (α := fun _ => Fin 2) x b t = 0) := by
      simp [Fin.castSucc_ne_last]
    split_ifs with hb
    · rw [𝓉                            hnotmem, hmap, 𝓐              ]
    · rw [hmap, 𝓐              , add_zero]
  have hsnoc_jumps : ∀ (x : Fin m → Fin 2) (b : Fin 2),
      jumps (Fin.snoc x b) = jumps x + (if x ⟨m - 1, by omega⟩ ≠ b then 1 else 0) := by
    intro x b
    rw [jumps_eq_card_lt, jumps_eq_card_lt]
    let last_m : Fin (m + 1) := ⟨m - 1, by omega⟩
    let S_old := (𝒞.filter           (fun t : Fin m =>
      ∃ h : t.val + 1 < m, x t ≠ x ⟨t.val + 1, h⟩)).map Fin.castSuccEmb
    let S_new := 𝒞.filter           (fun t : Fin (m + 1) => t = last_m ∧ x ⟨m - 1, by omega⟩ ≠ b)
    have hunion : 𝒞.filter           (fun t : Fin (m + 1) =>
        ∃ h : t.val + 1 < m + 1, Fin.snoc (α := fun _ => Fin 2) x b t ≠
          Fin.snoc (α := fun _ => Fin 2) x b ⟨t.val + 1, h⟩) = S_old ∪ S_new := by
      ext t
      simp only [𝒷               , 𝒜                , 𝓓             , 𝒢              , true_and,
        S_old, S_new, Fin.castSuccEmb_apply]
      by_cases ht : t.val + 1 < m
      · have hne : t ≠ last_m := by intro h; have := congrArg Fin.val h; simp [last_m] at this; omega
        simp only [hne, false_and, or_false]
        let t' : Fin m := ⟨t.val, by omega⟩
        have htcast : t'.castSucc = t := Fin.ext rfl
        have ht1cast : (⟨t.val + 1, ht⟩ : Fin m).castSucc = ⟨t.val + 1, by omega⟩ := Fin.ext rfl
        constructor
        · rintro ⟨h1, hne'⟩
          refine ⟨t', ⟨ht, ?_⟩, htcast⟩
          have hs1 : Fin.snoc (α := fun _ => Fin 2) x b t = x t' := by
            rw [← htcast, Fin.snoc_castSucc]
          have hs2 : Fin.snoc (α := fun _ => Fin 2) x b ⟨t.val + 1, h1⟩ = x ⟨t'.val + 1, ht⟩ := by
            rw [← ht1cast, Fin.snoc_castSucc]
          rwa [hs1, hs2] at hne'
        · rintro ⟨u, ⟨hu, hne'⟩, rfl⟩
          refine ⟨by omega, ?_⟩
          have hu1 : (⟨u.val + 1, hu⟩ : Fin m).castSucc = ⟨u.castSucc.val + 1, by omega⟩ := Fin.ext rfl
          have hs2 : Fin.snoc (α := fun _ => Fin 2) x b ⟨u.castSucc.val + 1, by omega⟩ = x ⟨u.val + 1, hu⟩ := by
            rw [← hu1, Fin.snoc_castSucc]
          rw [Fin.snoc_castSucc, hs2]
          exact hne'
      · by_cases ht2 : t.val = m - 1
        · have htEq : t = last_m := Fin.ext ht2
          have hnot_old : ¬ ∃ a : Fin m, (∃ h : a.val + 1 < m, x a ≠ x ⟨a.val + 1, h⟩) ∧ a.castSucc = last_m := by
            rintro ⟨a, ⟨ha, _⟩, hEq⟩
            have := congrArg Fin.val hEq
            simp [last_m] at this
            omega
          rw [htEq]
          simp only [hnot_old, false_or, true_and]
          have htcast : (⟨m - 1, by omega⟩ : Fin m).castSucc = last_m := Fin.ext rfl
          have htlast : (⟨last_m.val + 1, by simp [last_m]; omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [last_m]; omega)
          have hs1 : Fin.snoc (α := fun _ => Fin 2) x b last_m = x ⟨m - 1, by omega⟩ := by
            rw [← htcast, Fin.snoc_castSucc]
          have hs2 : ∀ h, Fin.snoc (α := fun _ => Fin 2) x b ⟨last_m.val + 1, h⟩ = b := by
            intro h
            have : (⟨last_m.val + 1, h⟩ : Fin (m + 1)) = Fin.last m := htlast
            rw [this]; simp
          constructor
          · rintro ⟨h1, hne'⟩
            rwa [hs1, hs2 h1] at hne'
          · intro hne'
            refine ⟨by simp [last_m]; omega, ?_⟩
            rw [hs1, hs2 _]
            exact hne'
        · have htm : t.val = m := by omega
          have hnot_old : ¬ ∃ a : Fin m, (∃ h : a.val + 1 < m, x a ≠ x ⟨a.val + 1, h⟩) ∧ a.castSucc = t := by
            rintro ⟨a, ⟨ha, _⟩, rfl⟩; simp at htm; omega
          have hne : t ≠ last_m := by intro h; have := congrArg Fin.val h; simp [last_m] at this; omega
          simp [hnot_old, hne, htm]
    have hdisj : Disjoint S_old S_new := by
      rw [𝓫                   ]
      intro t ht1 ht2
      simp only [S_old, S_new, 𝓓             , 𝒜                , 𝒢              , true_and,
        Fin.castSuccEmb_apply] at ht1 ht2
      rcases ht1 with ⟨u, ⟨hu, _⟩, rfl⟩
      have := congrArg Fin.val ht2.1
      simp [last_m] at this
      omega
    rw [hunion, 𝒦                             hdisj, 𝓐              ]
    congr 1
    simp only [S_new]
    split_ifs with hne
    · have : 𝒞.filter           (fun t : Fin (m + 1) => t = last_m ∧ x ⟨m - 1, by omega⟩ ≠ b) = {last_m} := by
        ext t; simp [hne]
      rw [this, 𝓑                    ]
    · have : 𝒞.filter           (fun t : Fin (m + 1) => t = last_m ∧ x ⟨m - 1, by omega⟩ ≠ b) = ∅ := by
        ext t; simp [hne]
      rw [this, 𝓃                ]
  -- Now prove both parts via Fin.snoc / Fin.init bijection
  have hpart_bit : ∀ (b : Fin 2),
      countEnd (m + 1) j w b =
        (𝒞.filter           (fun x : Fin m → Fin 2 =>
          x ⟨0, hm⟩ = 0 ∧
          zeros x + (if b = 0 then 1 else 0) = w ∧
          jumps x + (if x ⟨m - 1, by omega⟩ ≠ b then 1 else 0) = j)).card := by
    intro b
    simp only [countEnd, 𝒳               , ↓reduceDIte]
    refine 𝒬               (fun y _ => Fin.init y) ?_ ?_ ?_
    · intro y hy
      simp only [𝒜                , 𝒢              , true_and] at hy ⊢
      have hylast : y (Fin.last m) = b := by convert hy.2.1 using 2; exact Fin.ext rfl
      have hysnoc : Fin.snoc (Fin.init y) b = y := by
        rw [← hylast]; exact Fin.snoc_init_self y
      refine ⟨?_, ?_, ?_⟩
      · have : (⟨0, hm⟩ : Fin m).castSucc = ⟨0, 𝒳                m⟩ := Fin.ext rfl
        simpa only [Fin.init, this] using hy.1
      · rw [← hsnoc_zeros (Fin.init y) b, hysnoc]; exact hy.2.2.1
      · rw [← hsnoc_jumps (Fin.init y) b, hysnoc]; exact hy.2.2.2
    · intro y₁ hy₁ y₂ hy₂ hEq
      simp only [𝒜                , 𝒢              , true_and] at hy₁ hy₂
      have h1 : y₁ (Fin.last m) = b := by convert hy₁.2.1 using 2; exact Fin.ext rfl
      have h2 : y₂ (Fin.last m) = b := by convert hy₂.2.1 using 2; exact Fin.ext rfl
      rw [← Fin.snoc_init_self y₁, ← Fin.snoc_init_self y₂, hEq, h1, h2]
    · intro x hx
      simp only [𝒜                , 𝒢              , true_and] at hx
      refine ⟨Fin.snoc x b, ?_, by funext u; simp [Fin.init]⟩
      simp only [𝒜                , 𝒢              , true_and]
      refine ⟨?_, ?_, by rw [hsnoc_zeros]; exact hx.2.1, by rw [hsnoc_jumps]; exact hx.2.2⟩
      · have : (⟨0, hm⟩ : Fin m).castSucc = ⟨0, 𝒳                m⟩ := Fin.ext rfl
        rw [← this, Fin.snoc_castSucc]; exact hx.1
      · have : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
        rw [this]; simp
  have hsplit_last : ∀ (b : Fin 2) (w' : ℕ),
      (𝒞.filter           (fun x : Fin m → Fin 2 =>
        x ⟨0, hm⟩ = 0 ∧ zeros x = w' ∧
        jumps x + (if x ⟨m - 1, by omega⟩ ≠ b then 1 else 0) = j)).card =
      countEnd m j w' b +
        (if 1 ≤ j then countEnd m (j - 1) w' (1 - b) else 0) := by
    intro b w'
    have hfin2 : ∀ a : Fin 2, a = b ∨ a = 1 - b := (show ∀ b a : Fin 2, a = b ∨ a = 1 - b by decide) b
    have hne_sub : (1 - b) ≠ b := (show ∀ b : Fin 2, 1 - b ≠ b by decide) b
    let P0 := 𝒞.filter           (fun x : Fin m → Fin 2 =>
      x ⟨0, hm⟩ = 0 ∧ x ⟨m - 1, by omega⟩ = b ∧ zeros x = w' ∧ jumps x = j)
    let P1 := 𝒞.filter           (fun x : Fin m → Fin 2 =>
      x ⟨0, hm⟩ = 0 ∧ x ⟨m - 1, by omega⟩ = 1 - b ∧ zeros x = w' ∧ jumps x + 1 = j)
    have hunion : 𝒞.filter           (fun x : Fin m → Fin 2 =>
        x ⟨0, hm⟩ = 0 ∧ zeros x = w' ∧
        jumps x + (if x ⟨m - 1, by omega⟩ ≠ b then 1 else 0) = j) = P0 ∪ P1 := by
      ext x
      simp only [𝒷               , 𝒜                , 𝒢              , true_and, P0, P1]
      rcases hfin2 (x ⟨m - 1, by omega⟩) with h | h
      · simp [h, hne_sub.symm]
      · simp [h, hne_sub]
    have hdisj : Disjoint P0 P1 := by
      rw [𝒪                     ]
      intro x _ h1 h2
      exact hne_sub.symm (h1.2.1.symm.trans h2.2.1)
    rw [hunion, 𝒦                             hdisj]
    simp only [countEnd, hm, ↓reduceDIte]
    congr 1
    split_ifs with hj
    · congr 1; ext x; simp only [P1, 𝒜                , 𝒢              , true_and]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, h3, by omega⟩
    · simp only [𝓊                  ]
      ext x; simp only [P1, 𝒜                , 𝒢              , true_and, 𝒽                  , iff_false]
      rintro ⟨_, _, _, h4⟩; omega
  constructor
  · rw [hpart_bit 0]
    simp only [↓reduceIte]
    by_cases hw : 1 ≤ w
    · rw [if_pos hw]
      have : 𝒞.filter           (fun x : Fin m → Fin 2 =>
          x ⟨0, hm⟩ = 0 ∧ zeros x + 1 = w ∧
          jumps x + (if x ⟨m - 1, by omega⟩ ≠ 0 then 1 else 0) = j) =
        𝒞.filter           (fun x : Fin m → Fin 2 =>
          x ⟨0, hm⟩ = 0 ∧ zeros x = w - 1 ∧
          jumps x + (if x ⟨m - 1, by omega⟩ ≠ 0 then 1 else 0) = j) := by
        ext x; simp only [𝒜                , 𝒢              , true_and]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
      rw [this, hsplit_last 0 (w - 1)]
      have : (1 : Fin 2) - 0 = 1 := rfl
      rw [this]
    · rw [if_neg hw]
      simp only [𝓊                  ]
      ext x; simp only [𝒜                , 𝒢              , true_and, 𝒽                  , iff_false]
      rintro ⟨_, h2, _⟩; omega
  · rw [hpart_bit 1]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, add_zero]
    rw [hsplit_last 1 w]
    have : (1 : Fin 2) - 1 = 0 := rfl
    rw [this]

private lemma countEnd_closed : ∀ (m : ℕ), 0 < m → ∀ (j w : ℕ),
    countEnd m j w 0 =
      (if j % 2 = 1 then 0
       else if j = 0 then (if w = m then 1 else 0)
       else if 1 ≤ w ∧ w < m then 𝒥          (w - 1) (j / 2) * 𝒥          (m - w - 1) (j / 2 - 1)
       else 0) ∧
    countEnd m j w 1 =
      (if j % 2 = 0 then 0
       else if 1 ≤ w ∧ w < m then 𝒥          (w - 1) (j / 2) * 𝒥          (m - w - 1) (j / 2)
       else 0) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      intro j w
      constructor
      · simp only [countEnd, 𝒳               , ↓reduceDIte]
        have honly : ∀ x : Fin 1 → Fin 2, x ⟨0, 𝒳                0⟩ = 0 →
            zeros x = 1 ∧ jumps x = 0 := by
          intro x hx
          constructor
          · simp only [zeros]
            have : 𝒞.filter           (fun t : Fin 1 => x t = 0) = 𝒞           := by
              ext t; fin_cases t; simpa using hx
            rw [this]; simp
          · rw [jumps_eq_card_lt]
            have : 𝒞.filter           (fun t : Fin 1 => ∃ h : t.val + 1 < 1, x t ≠ x ⟨t.val + 1, h⟩) = ∅ := by
              ext t; simp only [𝒜                , 𝒢              , true_and, 𝒽                  , iff_false]
              rintro ⟨h, _⟩; omega
            rw [this, 𝓃                ]
        by_cases hjw : j = 0 ∧ w = 1
        · rcases hjw with ⟨rfl, rfl⟩
          have : 𝒞.filter           (fun x : Fin 1 → Fin 2 =>
              x ⟨0, 𝒳                0⟩ = 0 ∧ x ⟨0, 𝒳                0⟩ = 0 ∧
              zeros x = 1 ∧ jumps x = 0) = {fun _ => 0} := by
            ext x
            simp only [𝒜                , 𝒢              , true_and, 𝒿                   ]
            constructor
            · intro h; funext t; fin_cases t; exact h.1
            · rintro rfl; exact ⟨rfl, rfl, honly _ rfl⟩
          rw [this, 𝓑                    ]; rfl
        · have : 𝒞.filter           (fun x : Fin 1 → Fin 2 =>
              x ⟨0, 𝒳                0⟩ = 0 ∧ x ⟨0, 𝒳                0⟩ = 0 ∧
              zeros x = w ∧ jumps x = j) = ∅ := by
            ext x; simp only [𝒜                , 𝒢              , true_and, 𝒽                  , iff_false]
            intro h; have := honly x h.1; omega
          rw [this, 𝓃                ]
          split_ifs <;> omega
      · simp only [countEnd, 𝒳               , ↓reduceDIte]
        have : 𝒞.filter           (fun x : Fin 1 → Fin 2 =>
            x ⟨0, 𝒳                0⟩ = 0 ∧ x ⟨0, 𝒳                0⟩ = 1 ∧
            zeros x = w ∧ jumps x = j) = ∅ := by
          ext x; simp only [𝒜                , 𝒢              , true_and, 𝒽                  , iff_false]
          intro h; exact absurd (h.1.symm.trans h.2.1) (by decide)
        rw [this, 𝓃                ]
        split_ifs <;> omega
    · have hmpos : 0 < m := by omega
      intro j w
      obtain ⟨hstep0, hstep1⟩ := countEnd_step m j w hmpos
      have ih_all := ih hmpos
      constructor
      · rw [hstep0]
        by_cases hw0 : w = 0
        · subst hw0; simp
        have hw1 : 1 ≤ w := by omega
        rw [if_pos hw1]
        rw [(ih_all j (w - 1)).1]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte, 𝓸           , 𝓶              ]
          have : w - 1 = m ↔ w = m + 1 := by omega
          simp [this]
        have hj1 : 1 ≤ j := by omega
        rw [if_pos hj1, (ih_all (j - 1) (w - 1)).2]
        by_cases hjodd : j % 2 = 1
        · have hj1ev : (j - 1) % 2 = 0 := by omega
          simp [hjodd, hj1ev]
        · have hjev : j % 2 = 0 := by omega
          have hj1odd : (j - 1) % 2 = 1 := by omega
          simp only [hjodd, ↓reduceIte, hj0, hj1odd, 𝓷              ]
          by_cases hwm : w < m + 1
          · by_cases hw2 : w = 1
            · subst hw2
              simp [hwm, 𝓇                        (by omega : 0 < j / 2)]
            · have hw_ge2 : 1 ≤ w - 1 := by omega
              have hwm' : w - 1 < m := by omega
              rw [if_pos ⟨hw_ge2, hwm'⟩, if_pos ⟨hw_ge2, hwm'⟩, if_pos ⟨hw1, hwm⟩]
              have hdiv : (j - 1) / 2 = j / 2 - 1 := by omega
              have hsub1 : m - (w - 1) - 1 = m + 1 - w - 1 := by omega
              have hsub2 : w - 1 - 1 = w - 2 := by omega
              rw [hdiv, hsub1, hsub2, ← add_mul]
              have hch : 𝒥          (w - 2) (j / 2) + 𝒥          (w - 2) (j / 2 - 1) =
                  𝒥          (w - 1) (j / 2) := by
                have h1 : w - 1 = (w - 2) + 1 := by omega
                have h2 : j / 2 = (j / 2 - 1) + 1 := by omega
                have hpas := (𝓆                    (w - 2) (j / 2 - 1)).symm
                simp only [𝓘                  ] at hpas
                rw [← h1, ← h2] at hpas
                linarith
              rw [hch]
          · have hnot1 : ¬ (1 ≤ w - 1 ∧ w - 1 < m) := by omega
            have hnot2 : ¬ (1 ≤ w ∧ w < m + 1) := by omega
            rw [if_neg hnot1, if_neg hnot1, if_neg hnot2]
      · rw [hstep1, (ih_all j w).2]
        by_cases hj0 : j = 0
        · subst hj0; simp
        have hj1 : 1 ≤ j := by omega
        rw [if_pos hj1, (ih_all (j - 1) w).1]
        by_cases hjev : j % 2 = 0
        · have hj1odd : (j - 1) % 2 = 1 := by omega
          simp [hjev, hj1odd]
        · have hjodd : j % 2 = 1 := by omega
          have hj1ev : (j - 1) % 2 = 0 := by omega
          simp only [hjev, ↓reduceIte, show (j - 1) % 2 ≠ 1 by omega]
          by_cases hjb : j = 1
          · subst hjb
            simp only [𝓒           , ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide,
              𝓯                    , mul_one]
            by_cases hw_range : 1 ≤ w ∧ w < m + 1
            · rw [if_pos hw_range]
              by_cases hwm : w = m
              · subst hwm; simp
              · have hwm' : w < m := by omega
                rw [if_pos ⟨hw_range.1, hwm'⟩, if_neg hwm, add_zero]
            · rw [if_neg hw_range]
              have hnot : ¬ (1 ≤ w ∧ w < m) := by omega
              have hne : w ≠ m := by omega
              simp [hnot, hne]
          · have hj1ne : j - 1 ≠ 0 := by omega
            rw [if_neg hj1ne]
            have hdiv : (j - 1) / 2 = j / 2 := by omega
            rw [hdiv]
            by_cases hw_range : 1 ≤ w ∧ w < m + 1
            · rw [if_pos hw_range]
              by_cases hwm : w = m
              · subst hwm
                rw [if_neg (by omega), if_neg (by omega), add_zero]
                have : w + 1 - w - 1 = 0 := by omega
                rw [this, 𝓇                        (by omega : 0 < j / 2), mul_zero]
              · have hwm' : w < m := by omega
                rw [if_pos ⟨hw_range.1, hwm'⟩, if_pos ⟨hw_range.1, hwm'⟩, ← mul_add]
                have hch : 𝒥          (m - w - 1) (j / 2) + 𝒥          (m - w - 1) (j / 2 - 1) =
                    𝒥          (m + 1 - w - 1) (j / 2) := by
                  have h1 : m + 1 - w - 1 = (m - w - 1) + 1 := by omega
                  have h2 : j / 2 = (j / 2 - 1) + 1 := by omega
                  have hpas := (𝓆                    (m - w - 1) (j / 2 - 1)).symm
                  simp only [𝓘                  ] at hpas
                  rw [← h1, ← h2] at hpas
                  linarith
                rw [hch]
            · rw [if_neg hw_range]
              have hnot : ¬ (1 ≤ w ∧ w < m) := by omega
              simp [hnot]

private lemma N_zero_eq_sum_countEnd {m : ℕ} (hm : 0 < m) (k w : ℕ) :
    N m k w ⟨0, hm⟩ = ∑ j ∈ 𝒶            (k + 1), (countEnd m j w 0 + countEnd m j w 1) := by
  classical
  unfold N
  have hpart : 𝒞.filter           (fun x : Fin m → Fin 2 =>
      x ⟨0, hm⟩ = 0 ∧ zeros x = w ∧ jumps x ≤ k) =
      (𝒶            (k + 1)).biUnion (fun j =>
        𝒞.filter           (fun x : Fin m → Fin 2 =>
          x ⟨0, hm⟩ = 0 ∧ zeros x = w ∧ jumps x = j)) := by
    ext x
    simp only [𝒜                , 𝓗                 , 𝒲               , 𝒢              , true_and]
    constructor
    · intro h; exact ⟨jumps x, by omega, h.1, h.2.1, rfl⟩
    · rintro ⟨j, hj, h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  rw [hpart, 𝓋                  ]
  · apply 𝒹                rfl
    intro j _
    simp only [countEnd, hm, ↓reduceDIte]
    have hdisj : Disjoint
        (𝒞.filter           (fun x : Fin m → Fin 2 =>
          x ⟨0, hm⟩ = 0 ∧ x ⟨m - 1, by omega⟩ = 0 ∧ zeros x = w ∧ jumps x = j))
        (𝒞.filter           (fun x : Fin m → Fin 2 =>
          x ⟨0, hm⟩ = 0 ∧ x ⟨m - 1, by omega⟩ = 1 ∧ zeros x = w ∧ jumps x = j)) := by
      rw [𝒪                     ]
      intro x _ h1 h2; exact absurd (h1.2.1.symm.trans h2.2.1) (by decide)
    have hU := (𝒦                             hdisj).symm
    have hEqU : 𝒞.filter           (fun x : Fin m → Fin 2 => x ⟨0, hm⟩ = 0 ∧ zeros x = w ∧ jumps x = j) =
        𝒞.filter           (fun x : Fin m → Fin 2 =>
          x ⟨0, hm⟩ = 0 ∧ x ⟨m - 1, by omega⟩ = 0 ∧ zeros x = w ∧ jumps x = j) ∪
        𝒞.filter           (fun x : Fin m → Fin 2 =>
          x ⟨0, hm⟩ = 0 ∧ x ⟨m - 1, by omega⟩ = 1 ∧ zeros x = w ∧ jumps x = j) := by
      ext x
      simp only [𝒷               , 𝒜                , 𝒢              , true_and]
      have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rcases hfin2 (x ⟨m - 1, by omega⟩) with h | h <;> simp [h]
    rw [hEqU, 𝒦                             hdisj]
  · intro j₁ _ j₂ _ hne
    show Disjoint _ _
    rw [𝒪                     ]
    intro x _ h1 h2; exact hne (h1.2.2.symm.trans h2.2.2)

private lemma N_zero_odd_formula {m : ℕ} (hm : 0 < m) (r w : ℕ) (hw1 : 1 ≤ w) (hwm : w ≤ m) :
    N m (2 * r + 1) w ⟨0, hm⟩ =
      ∑ t ∈ 𝒶            (r + 1), 𝒥          (w - 1) t * 𝒥          (m - w) t := by
  rw [N_zero_eq_sum_countEnd hm]
  have hpair : ∀ n (f : ℕ → ℕ),
      ∑ j ∈ 𝒶            (2 * n), f j = ∑ t ∈ 𝒶            n, (f (2 * t) + f (2 * t + 1)) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [this, 𝓂                    , 𝓂                    , ih, 𝓂                    ]
      omega
  have hlen : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
  rw [hlen, hpair (r + 1)]
  apply 𝒹                rfl
  intro t _
  have h0 := (countEnd_closed m hm (2 * t) w).1
  have h1 := (countEnd_closed m hm (2 * t) w).2
  have h2 := (countEnd_closed m hm (2 * t + 1) w).1
  have h3 := (countEnd_closed m hm (2 * t + 1) w).2
  rw [h0, h1, h2, h3]
  have hev : (2 * t) % 2 = 0 := by omega
  have hodd : (2 * t + 1) % 2 = 1 := by omega
  simp only [hev, hodd, 𝓶              , 𝓷              , ↓reduceIte, add_zero, zero_add]
  have hdiv1 : (2 * t) / 2 = t := by omega
  have hdiv2 : (2 * t + 1) / 2 = t := by omega
  rw [hdiv1, hdiv2]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [mul_zero, ↓reduceIte, 𝓯                    , mul_one]
    by_cases hEq : w = m
    · subst hEq; simp
    · have : w < m := by omega
      simp [hEq, hw1, this]
  · have htne : 2 * t ≠ 0 := by omega
    rw [if_neg htne]
    by_cases hEq : w = m
    · subst hEq
      simp only [Nat.lt_irrefl, and_false, ↓reduceIte, add_zero, 𝓒           ]
      rw [𝓇                        (by omega : 0 < t), mul_zero]
    · have hlt : w < m := by omega
      rw [if_pos ⟨hw1, hlt⟩, if_pos ⟨hw1, hlt⟩, ← mul_add]
      have hch : 𝒥          (m - w - 1) (t - 1) + 𝒥          (m - w - 1) t =
          𝒥          (m - w) t := by
        have h1' : m - w = (m - w - 1) + 1 := by omega
        have h2' : t = (t - 1) + 1 := by omega
        have hpas := (𝓆                    (m - w - 1) (t - 1)).symm
        simp only [𝓘                  ] at hpas
        rw [← h1', ← h2'] at hpas
        exact hpas
      rw [hch]

private lemma N_zero_odd_symm {m : ℕ} (hm : 0 < m) (r w : ℕ) (hw1 : 1 ≤ w) (hwm : w ≤ m) :
    N m (2 * r + 1) w ⟨0, hm⟩ = N m (2 * r + 1) (m + 1 - w) ⟨0, hm⟩ := by
  rw [N_zero_odd_formula hm r w hw1 hwm,
      N_zero_odd_formula hm r (m + 1 - w) (by omega) (by omega)]
  apply 𝒹                rfl
  intro t _
  have h1 : m + 1 - w - 1 = m - w := by omega
  have h2 : m - (m + 1 - w) = w - 1 := by omega
  rw [h1, h2, mul_comm]

private lemma choose_mul_succ_eq : ∀ (n k : ℕ),
    (k + 1) * 𝒥          (n + 1) (k + 1) = (n + 1) * 𝒥          n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [𝓇                       ]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have ih1 := choose_mul_succ_eq n (k + 1)
    have ih2 := choose_mul_succ_eq n k
    have hpas : 𝒥          (n + 1) (k + 1) = 𝒥          n k + 𝒥          n (k + 1) :=
      𝓆                    n k
    rw [𝓆                    (n + 1) (k + 1)]
    calc (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1))
        = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
            (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
      _ = (n + 1) * n.choose k + (n.choose k + n.choose (k + 1)) +
            (n + 1) * n.choose (k + 1) := by rw [ih2, ih1, hpas]
      _ = (n + 1 + 1) * (n.choose k + n.choose (k + 1)) := by ring
      _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by rw [← hpas]

private lemma N_zero_even_le {m : ℕ} (hm : 0 < m) (r w : ℕ) (hw1 : 1 ≤ w) (hw2 : 2 * w ≤ m + 1) :
    N m (2 * r) w ⟨0, hm⟩ ≤ N m (2 * r) (m + 1 - w) ⟨0, hm⟩ := by
  by_cases hEq : 2 * w = m + 1
  · have : m + 1 - w = w := by omega
    rw [this]
  have hwm : 2 * w ≤ m := by omega
  cases r with
  | zero =>
    rw [N_zero_eq_sum_countEnd hm, N_zero_eq_sum_countEnd hm]
    simp only [mul_zero, zero_add, 𝔂               , 𝓺                   ]
    rw [(countEnd_closed m hm 0 w).1, (countEnd_closed m hm 0 w).2,
        (countEnd_closed m hm 0 (m + 1 - w)).1, (countEnd_closed m hm 0 (m + 1 - w)).2]
    have hne : w ≠ m := by omega
    simp [hne]
  | succ r =>
    have hstep : ∀ w', N m (2 * (r + 1)) w' ⟨0, hm⟩ =
        N m (2 * r + 1) w' ⟨0, hm⟩ + countEnd m (2 * (r + 1)) w' 0 := by
      intro w'
      rw [N_zero_eq_sum_countEnd hm (2 * (r + 1)), N_zero_eq_sum_countEnd hm (2 * r + 1)]
      have h1 : 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 := by omega
      rw [h1, 𝓂                    ]
      have h2 : countEnd m (2 * (r + 1)) w' 1 = 0 := by
        rw [(countEnd_closed m hm (2 * (r + 1)) w').2]
        simp [show (2 * (r + 1)) % 2 = 0 by omega]
      have h3 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [h3, h2, add_zero]
    rw [hstep w, hstep (m + 1 - w), N_zero_odd_symm hm r w hw1 (by omega)]
    apply 𝓰                  
    rw [(countEnd_closed m hm (2 * (r + 1)) w).1, (countEnd_closed m hm (2 * (r + 1)) (m + 1 - w)).1]
    have hev : (2 * (r + 1)) % 2 ≠ 1 := by omega
    have hne0 : 2 * (r + 1) ≠ 0 := by omega
    have hdiv : 2 * (r + 1) / 2 = r + 1 := by omega
    simp only [hev, ↓reduceIte, hne0, hdiv, 𝓵                 ]
    rw [if_pos ⟨hw1, by omega⟩]
    by_cases hw_eq1 : w = 1
    · subst hw_eq1
      simp only [𝓒           , Nat.choose_zero_succ, zero_mul, 𝒻          ]
    · rw [if_pos ⟨by omega, by omega⟩]
      have hsub1 : m + 1 - w - 1 = m - w := by omega
      have hsub2 : m - (m + 1 - w) - 1 = w - 2 := by omega
      rw [hsub1, hsub2]
      have hmul : (r + 1) * (𝒥          (w - 1) (r + 1) * 𝒥          (m - w - 1) r) ≤
          (r + 1) * (𝒥          (m - w) (r + 1) * 𝒥          (w - 2) r) := by
        have hL : (r + 1) * 𝒥          (w - 1) (r + 1) = (w - 1) * 𝒥          (w - 2) r := by
          have : w - 1 = (w - 2) + 1 := by omega
          rw [this, choose_mul_succ_eq]
        have hR : (r + 1) * 𝒥          (m - w) (r + 1) = (m - w) * 𝒥          (m - w - 1) r := by
          have hmw : m - w = (m - w - 1) + 1 := by omega
          conv_lhs => rw [hmw]
          rw [choose_mul_succ_eq, ← hmw]
        calc (r + 1) * (𝒥          (w - 1) (r + 1) * 𝒥          (m - w - 1) r)
            = ((r + 1) * 𝒥          (w - 1) (r + 1)) * 𝒥          (m - w - 1) r := by ring
          _ = (w - 1) * (𝒥          (w - 2) r * 𝒥          (m - w - 1) r) := by rw [hL]; ring
          _ ≤ (m - w) * (𝒥          (w - 2) r * 𝒥          (m - w - 1) r) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = ((m - w) * 𝒥          (m - w - 1) r) * 𝒥          (w - 2) r := by ring
          _ = ((r + 1) * 𝒥          (m - w) (r + 1)) * 𝒥          (w - 2) r := by rw [hR]
          _ = (r + 1) * (𝒥          (m - w) (r + 1) * 𝒥          (w - 2) r) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos r)

/-! ### Section 4: Odd-jump half-dominance via run-block pairing and `boxCount` -/

private def prefSum {k : ℕ} (c : Fin k → ℕ) (t : Fin k) : ℕ :=
  ∑ u ∈ 𝒞.filter           (fun u : Fin k => u < t), c u

private lemma prefSum_succ {k : ℕ} (c : Fin k → ℕ) {t s : Fin k} (hs : s.val = t.val + 1) :
    prefSum c s = prefSum c t + c t := by
  classical
  unfold prefSum
  have hEq : 𝒞.filter           (fun u : Fin k => u < s) =
      insert t (𝒞.filter           (fun u : Fin k => u < t)) := by
    ext u
    simp only [𝒜                , 𝒰                , 𝒢              , true_and, Fin.lt_def, Fin.ext_iff]
    omega
  rw [hEq, 𝒱                ]
  · rw [add_comm]
  · simp

private lemma exists_unique_block {k m : ℕ} (c : Fin k → ℕ) (hsum : ∑ u, c u = m)
    (i : Fin m) :
    ∃! t : Fin k, prefSum c t ≤ i.val ∧ i.val < prefSum c t + c t := by
  classical
  have hprefix_all : ∀ n (hn : n ≤ k),
      (∑ u ∈ 𝒞.filter           (fun u : Fin k => u.val < n), c u) ≤ m := by
    intro n _
    calc ∑ u ∈ 𝒞.filter           (fun u : Fin k => u.val < n), c u
        ≤ ∑ u : Fin k, c u := 𝓽                                (fun _ => 𝒻           _)
      _ = m := hsum
  have hEx : ∃ t : Fin k, prefSum c t ≤ i.val ∧ i.val < prefSum c t + c t := by
    -- Let `S = {n ≤ k | sum_{u < n} c u ≤ i.val}`; take maximum `n`
    let S := (𝒶            (k + 1)).filter (fun n =>
      ∑ u ∈ 𝒞.filter           (fun u : Fin k => u.val < n), c u ≤ i.val)
    have h0 : 0 ∈ S := by simp [S]
    have hne : S.Nonempty := ⟨0, h0⟩
    let n := S.max' hne
    have hnS : n ∈ S := 𝔄               S hne
    have hnle : n ≤ k := by have := (𝒜.mp                 hnS).1; rw [𝒲               ] at this; omega
    have hnsum : ∑ u ∈ 𝒞.filter           (fun u : Fin k => u.val < n), c u ≤ i.val :=
      (𝒜.mp                 hnS).2
    have hnlt : n < k := by
      by_contra h
      have hnEq : n = k := by omega
      rw [hnEq] at hnsum
      have hall : 𝒞.filter           (fun u : Fin k => u.val < k) = 𝒞           := by
        ext u; simp
      rw [hall, hsum] at hnsum
      omega
    let t : Fin k := ⟨n, hnlt⟩
    have hn1_not : n + 1 ∉ S := by
      intro hmem
      have := 𝔅              S (n + 1) hmem
      omega
    have hsum_succ : ∑ u ∈ 𝒞.filter           (fun u : Fin k => u.val < n + 1), c u =
        prefSum c t + c t := by
      have h1 : 𝒞.filter           (fun u : Fin k => u.val < n + 1) =
          insert t (𝒞.filter           (fun u : Fin k => u < t)) := by
        ext u; simp only [𝒜                , 𝒰                , 𝒢              , true_and,
          Fin.lt_def, Fin.ext_iff, t]; omega
      rw [h1, 𝒱                 (by simp), add_comm]; rfl
    have hgt : i.val < prefSum c t + c t := by
      by_contra hle
      apply hn1_not
      simp only [S, 𝒜                , 𝒲               ]
      exact ⟨by omega, by rw [hsum_succ]; omega⟩
    have hle' : prefSum c t ≤ i.val := by
      simpa only [prefSum, Fin.lt_def, t] using hnsum
    exact ⟨t, hle', hgt⟩
  rcases hEx with ⟨t, ht1, ht2⟩
  refine ⟨t, ⟨ht1, ht2⟩, ?_⟩
  intro s ⟨hs1, hs2⟩
  by_contra hne
  have hlt_imp : ∀ a b : Fin k, a < b → prefSum c a + c a ≤ prefSum c b := by
    intro a b hab
    have hsub : insert a (𝒞.filter           (fun u : Fin k => u < a)) ⊆
        𝒞.filter           (fun u : Fin k => u < b) := by
      intro u hu
      simp only [𝒰                , 𝒜                , 𝒢              , true_and] at hu ⊢
      rcases hu with rfl | hu
      · exact hab
      · exact hu.trans hab
    have := 𝒸                                     (f := c) hsub (fun _ _ _ => 𝒻           _)
    rw [𝒱                 (by simp), add_comm] at this
    exact this
  rcases lt_or_gt_of_ne hne with hst | hts
  · have := hlt_imp s t hst; omega
  · have := hlt_imp t s hts; omega

private noncomputable def blockOf {k m : ℕ} (c : Fin k → ℕ) (hsum : ∑ u, c u = m) (i : Fin m) : Fin k :=
  (exists_unique_block c hsum i).choose

private lemma blockOf_spec {k m : ℕ} (c : Fin k → ℕ) (hsum : ∑ u, c u = m) (i : Fin m) :
    prefSum c (blockOf c hsum i) ≤ i.val ∧ i.val < prefSum c (blockOf c hsum i) + c (blockOf c hsum i) :=
  (exists_unique_block c hsum i).choose_spec.1

private lemma blockOf_unique {k m : ℕ} (c : Fin k → ℕ) (hsum : ∑ u, c u = m) (i : Fin m) (t : Fin k)
    (h1 : prefSum c t ≤ i.val) (h2 : i.val < prefSum c t + c t) :
    blockOf c hsum i = t :=
  ((exists_unique_block c hsum i).choose_spec.2 t ⟨h1, h2⟩).symm

private noncomputable def decodeWord {r m : ℕ} (b₀ : Fin 2)
    (c a : Fin (r + 1) → ℕ) (hsum : ∑ u, c u = m) : Fin m → Fin 2 :=
  fun i =>
    let t := blockOf c hsum i
    let p := i.val - prefSum c t
    if b₀ = 0 then
      if p < a t then 0 else 1
    else
      if p < c t - a t then 1 else 0

private lemma decodeWord_zeros {r m : ℕ} (b₀ : Fin 2)
    (c a : Fin (r + 1) → ℕ) (hsum : ∑ u, c u = m) (ha : ∀ u, a u ≤ c u) :
    zeros (decodeWord b₀ c a hsum) = ∑ u, a u := by
  classical
  unfold zeros
  have hpart : 𝒞.filter           (fun i : Fin m => decodeWord b₀ c a hsum i = 0) =
      𝒞.biUnion           (fun t : Fin (r + 1) =>
        𝒞.filter           (fun i : Fin m =>
          blockOf c hsum i = t ∧ decodeWord b₀ c a hsum i = 0)) := by
    ext i; simp
  rw [hpart, 𝓋                  ]
  · apply 𝒹                rfl
    intro t _
    have hct_le : prefSum c t + c t ≤ m := by
      have hsub : insert t (𝒞.filter           (fun u : Fin (r + 1) => u < t)) ⊆ 𝒞           :=
        𝓌                  _
      have := 𝒸                                     (f := c) hsub (fun _ _ _ => 𝒻           _)
      rw [𝒱                 (by simp), add_comm, hsum] at this
      exact this
    have hcard : ∀ (lo hi : ℕ), lo ≤ hi → hi ≤ c t →
        (𝒞.filter           (fun i : Fin m =>
          blockOf c hsum i = t ∧ lo ≤ i.val - prefSum c t ∧ i.val - prefSum c t < hi)).card = hi - lo := by
      intro lo hi hlo hhi
      rw [← Nat.card_Ico lo hi]
      refine 𝒬               (fun (i : Fin m) _ => i.val - prefSum c t) ?_ ?_ ?_
      · intro i hi'
        simp only [𝒜                , 𝒢              , true_and] at hi'
        simp only [𝒯             ]; exact hi'.2
      · intro i₁ hi₁ i₂ hi₂ hEq
        simp only [𝒜                , 𝒢              , true_and] at hi₁ hi₂
        have h1 := (blockOf_spec c hsum i₁).1
        have h2 := (blockOf_spec c hsum i₂).1
        rw [hi₁.1] at h1; rw [hi₂.1] at h2
        exact Fin.ext (by omega)
      · intro p hp
        simp only [𝒯             ] at hp
        let idx : Fin m := ⟨prefSum c t + p, by omega⟩
        have hblk : blockOf c hsum idx = t := blockOf_unique c hsum idx t (by dsimp [idx]; omega) (by dsimp [idx]; omega)
        refine ⟨idx, ?_, by dsimp [idx]; omega⟩
        simp only [𝒜                , 𝒢              , true_and, hblk, idx]
        exact ⟨by omega, by omega⟩
    by_cases hb : b₀ = 0
    · have hEq : 𝒞.filter           (fun i : Fin m =>
          blockOf c hsum i = t ∧ decodeWord b₀ c a hsum i = 0) =
        𝒞.filter           (fun i : Fin m =>
          blockOf c hsum i = t ∧ 0 ≤ i.val - prefSum c t ∧ i.val - prefSum c t < a t) := by
        ext i; simp only [𝒜                , 𝒢              , true_and, decodeWord, hb, ↓reduceIte,
          𝒻          , true_and]
        constructor
        · rintro ⟨rfl, h⟩
          refine ⟨rfl, ?_⟩
          by_contra hge; rw [if_neg hge] at h; exact absurd h (by decide)
        · rintro ⟨rfl, h⟩; exact ⟨rfl, by rw [if_pos h]⟩
      rw [hEq, hcard 0 (a t) (𝒻           _) (ha t), 𝓬           ]
    · have hEq : 𝒞.filter           (fun i : Fin m =>
          blockOf c hsum i = t ∧ decodeWord b₀ c a hsum i = 0) =
        𝒞.filter           (fun i : Fin m =>
          blockOf c hsum i = t ∧ c t - a t ≤ i.val - prefSum c t ∧ i.val - prefSum c t < c t) := by
        ext i; simp only [𝒜                , 𝒢              , true_and, decodeWord, hb, ↓reduceIte]
        constructor
        · rintro ⟨rfl, h⟩
          have hspec := blockOf_spec c hsum i
          refine ⟨rfl, ?_, by omega⟩
          by_contra hlt; rw [if_pos (by omega)] at h; exact absurd h (by decide)
        · rintro ⟨rfl, h1, _⟩; exact ⟨rfl, by rw [if_neg (by omega)]⟩
      rw [hEq, hcard (c t - a t) (c t) (Nat.sub_le _ _) le_rfl]
      have := ha t; omega
  · intro t₁ _ t₂ _ hne
    show Disjoint _ _
    rw [𝒪                     ]
    intro i _ h1 h2; exact hne (h1.1.symm.trans h2.1)

private lemma decodeWord_jumps {r m : ℕ} (b₀ : Fin 2)
    (c a : Fin (r + 1) → ℕ) (hsum : ∑ u, c u = m)
    (ha1 : ∀ u, 1 ≤ a u) (ha2 : ∀ u, a u < c u) :
    jumps (decodeWord b₀ c a hsum) = 2 * r + 1 := by
  classical
  rw [jumps_eq_card_lt]
  -- Exact jump indices: for each u : Fin (r+1), internal jump at prefSum c u + (split u) - 1;
  -- and for each u : Fin r, boundary jump at prefSum c u.castSucc + c u.castSucc - 1.
  let split (u : Fin (r + 1)) : ℕ := if b₀ = 0 then a u else c u - a u
  have hsplit_pos : ∀ u, 1 ≤ split u ∧ split u < c u := by
    intro u; dsimp [split]; split_ifs <;> have := ha1 u <;> have := ha2 u <;> omega
  have hct_le : ∀ u : Fin (r + 1), prefSum c u + c u ≤ m := by
    intro u
    have hsub : insert u (𝒞.filter           (fun v : Fin (r + 1) => v < u)) ⊆ 𝒞           :=
      𝓌                  _
    have := 𝒸                                     (f := c) hsub (fun _ _ _ => 𝒻           _)
    rw [𝒱                 (by simp), add_comm, hsum] at this
    exact this
  let jin (u : Fin (r + 1)) : Fin m := ⟨prefSum c u + split u - 1, by
    have := hsplit_pos u; have := hct_le u; omega⟩
  let jbd (u : Fin r) : Fin m := ⟨prefSum c u.castSucc + c u.castSucc - 1, by
    have := ha2 u.castSucc; have := hct_le u.castSucc; omega⟩
  have hjin_inj : 𝓨                  jin := by
    intro u₁ u₂ hEq
    have hval := congrArg Fin.val hEq
    dsimp [jin] at hval
    have hb1 : blockOf c hsum (jin u₁) = u₁ :=
      blockOf_unique c hsum (jin u₁) u₁ (by dsimp [jin]; have := hsplit_pos u₁; omega)
        (by dsimp [jin]; have := hsplit_pos u₁; omega)
    have hb2 : blockOf c hsum (jin u₂) = u₂ :=
      blockOf_unique c hsum (jin u₂) u₂ (by dsimp [jin]; have := hsplit_pos u₂; omega)
        (by dsimp [jin]; have := hsplit_pos u₂; omega)
    rw [← hb1, ← hb2, hEq]
  have hjbd_inj : 𝓨                  jbd := by
    intro u₁ u₂ hEq
    have hb1 : blockOf c hsum (jbd u₁) = u₁.castSucc :=
      blockOf_unique c hsum (jbd u₁) u₁.castSucc (by dsimp [jbd]; have := ha1 u₁.castSucc; have := ha2 u₁.castSucc; omega)
        (by dsimp [jbd]; have := ha1 u₁.castSucc; have := ha2 u₁.castSucc; omega)
    have hb2 : blockOf c hsum (jbd u₂) = u₂.castSucc :=
      blockOf_unique c hsum (jbd u₂) u₂.castSucc (by dsimp [jbd]; have := ha1 u₂.castSucc; have := ha2 u₂.castSucc; omega)
        (by dsimp [jbd]; have := ha1 u₂.castSucc; have := ha2 u₂.castSucc; omega)
    have : u₁.castSucc = u₂.castSucc := by rw [← hb1, ← hb2, hEq]
    exact Fin.castSucc_injective r this
  have hdisj : Disjoint (𝒞.image           jin) (𝒞.image           jbd) := by
    rw [𝓫                   ]
    intro x hx1 hx2
    rw [𝓳               ] at hx1 hx2
    rcases hx1 with ⟨u₁, _, rfl⟩
    rcases hx2 with ⟨u₂, _, hEq⟩
    have hb1 : blockOf c hsum (jin u₁) = u₁ :=
      blockOf_unique c hsum _ u₁ (by dsimp [jin]; have := hsplit_pos u₁; omega)
        (by dsimp [jin]; have := hsplit_pos u₁; omega)
    have hb2 : blockOf c hsum (jbd u₂) = u₂.castSucc :=
      blockOf_unique c hsum _ u₂.castSucc (by dsimp [jbd]; have := ha1 u₂.castSucc; have := ha2 u₂.castSucc; omega)
        (by dsimp [jbd]; have := ha1 u₂.castSucc; have := ha2 u₂.castSucc; omega)
    have hu : u₁ = u₂.castSucc := by rw [← hb1, ← hb2, ← hEq]
    subst hu
    have hval := congrArg Fin.val hEq
    dsimp [jin, jbd] at hval
    have := hsplit_pos u₂.castSucc
    omega
  have hset : 𝒞.filter           (fun t : Fin m =>
      ∃ h : t.val + 1 < m, decodeWord b₀ c a hsum t ≠ decodeWord b₀ c a hsum ⟨t.val + 1, h⟩) =
      𝒞.image           jin ∪ 𝒞.image           jbd := by
    ext t
    simp only [𝒜                , 𝒷               , 𝓳               , 𝒢              , true_and]
    set u := blockOf c hsum t
    have hu := blockOf_spec c hsum t
    change prefSum c u ≤ t.val ∧ t.val < prefSum c u + c u at hu
    have hp_lt : t.val - prefSum c u < c u := by omega
    have hdec_at : ∀ (x : Fin m),
        decodeWord b₀ c a hsum x =
          if x.val - prefSum c (blockOf c hsum x) < split (blockOf c hsum x) then b₀ else 1 - b₀ := by
      intro x
      dsimp [decodeWord, split]
      have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases h01 b₀ with rfl | rfl <;> simp
    constructor
    · rintro ⟨ht1, hne⟩
      let t1 : Fin m := ⟨t.val + 1, ht1⟩
      by_cases hsame : t.val + 1 < prefSum c u + c u
      · have hblk1 : blockOf c hsum t1 = u :=
          blockOf_unique c hsum t1 u (by dsimp [t1]; omega) (by dsimp [t1]; omega)
        rw [hdec_at t, hdec_at t1, hblk1] at hne
        change (if t.val - prefSum c u < split u then b₀ else 1 - b₀) ≠
               (if t1.val - prefSum c u < split u then b₀ else 1 - b₀) at hne
        have hp_eq : t.val - prefSum c u + 1 = split u := by
          have h1 : t1.val - prefSum c u = (t.val - prefSum c u) + 1 := by dsimp [t1]; omega
          rw [h1] at hne
          by_contra hneq
          have : (t.val - prefSum c u < split u) ↔ (t.val - prefSum c u + 1 < split u) := by omega
          by_cases hlt : t.val - prefSum c u < split u
          · rw [if_pos hlt, if_pos (this.mp hlt)] at hne; exact hne rfl
          · rw [if_neg hlt, if_neg (mt this.mpr hlt)] at hne; exact hne rfl
        left; refine ⟨u, Fin.ext ?_⟩; dsimp [jin]; omega
      · right
        have ht_end : t.val + 1 = prefSum c u + c u := by omega
        have hu_lt : u.val < r := by
          by_contra hge
          have hu_last : u.val = r := by omega
          have hpref_all : prefSum c u + c u = m := by
            have hall : insert u (𝒞.filter           (fun v : Fin (r + 1) => v < u)) = 𝒞           := by
              ext v; simp only [𝒰                , 𝒜                , 𝒢              , true_and,
                Fin.lt_def, Fin.ext_iff, iff_true]; have := v.isLt; omega
            rw [← hsum, ← hall, 𝒱                 (by simp), add_comm]; rfl
          omega
        refine ⟨⟨u.val, hu_lt⟩, Fin.ext ?_⟩
        change prefSum c u + c u - 1 = t.val
        omega
    · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
      · have hsp := hsplit_pos v
        have hle := hct_le v
        refine ⟨by dsimp [jin]; omega, ?_⟩
        let t1 : Fin m := ⟨(jin v).val + 1, by dsimp [jin]; omega⟩
        have hb0 : blockOf c hsum (jin v) = v :=
          blockOf_unique c hsum _ v (by dsimp [jin]; omega) (by dsimp [jin]; omega)
        have hb1 : blockOf c hsum t1 = v :=
          blockOf_unique c hsum t1 v (by dsimp [t1, jin]; omega) (by dsimp [t1, jin]; omega)
        rw [hdec_at (jin v), hdec_at t1, hb0, hb1]
        have h1 : (jin v).val - prefSum c v < split v := by dsimp [jin]; omega
        have h2 : ¬ (t1.val - prefSum c v < split v) := by dsimp [t1, jin]; omega
        rw [if_pos h1, if_neg h2]
        exact (show ∀ b : Fin 2, b ≠ 1 - b by decide) b₀
      · have hsucc_lt : prefSum c v.castSucc + c v.castSucc < m := by
          have hv1 : (⟨v.val + 1, by omega⟩ : Fin (r + 1)) ∉
              insert v.castSucc (𝒞.filter           (fun w : Fin (r + 1) => w < v.castSucc)) := by
            simp only [𝒰                , 𝒜                , 𝒢              , true_and,
              Fin.lt_def, Fin.ext_iff, Fin.val_castSucc]
            omega
          have hsub : insert (⟨v.val + 1, by omega⟩ : Fin (r + 1))
              (insert v.castSucc (𝒞.filter           (fun w : Fin (r + 1) => w < v.castSucc))) ⊆ 𝒞           :=
            𝓌                  _
          have := 𝒸                                     (f := c) hsub (fun _ _ _ => 𝒻           _)
          rw [𝒱                 hv1, 𝒱                 (by simp), hsum] at this
          have hpos := ha2 ⟨v.val + 1, by omega⟩
          change c ⟨v.val + 1, by omega⟩ + (c v.castSucc + prefSum c v.castSucc) ≤ m at this
          omega
        refine ⟨by dsimp [jbd]; have := ha2 v.castSucc; omega, ?_⟩
        let t1 : Fin m := ⟨(jbd v).val + 1, by dsimp [jbd]; have := ha2 v.castSucc; omega⟩
        let vsucc : Fin (r + 1) := ⟨v.val + 1, by omega⟩
        have hps : prefSum c vsucc = prefSum c v.castSucc + c v.castSucc :=
          prefSum_succ c (show vsucc.val = v.castSucc.val + 1 from rfl)
        have hb0 : blockOf c hsum (jbd v) = v.castSucc :=
          blockOf_unique c hsum _ v.castSucc (by dsimp [jbd]; have := ha2 v.castSucc; omega)
            (by dsimp [jbd]; have := ha2 v.castSucc; omega)
        have hb1 : blockOf c hsum t1 = vsucc :=
          blockOf_unique c hsum t1 vsucc (by dsimp [t1, jbd]; rw [hps]; have := ha2 v.castSucc; omega)
            (by dsimp [t1, jbd]; rw [hps]; have := ha2 v.castSucc; have := ha2 vsucc; omega)
        rw [hdec_at (jbd v), hdec_at t1, hb0, hb1]
        have h1 : ¬ ((jbd v).val - prefSum c v.castSucc < split v.castSucc) := by
          dsimp [jbd]; have := hsplit_pos v.castSucc; omega
        have h2 : t1.val - prefSum c vsucc < split vsucc := by
          dsimp [t1, jbd]; rw [hps]; have := hsplit_pos vsucc; have := ha2 v.castSucc; omega
        rw [if_neg h1, if_pos h2]
        exact (show ∀ b : Fin 2, 1 - b ≠ b by decide) b₀
  rw [hset, 𝒦                             hdisj,
      𝓜                              _ hjin_inj, 𝓜                              _ hjbd_inj]
  simp; omega

private lemma decodeWord_injective {r m : ℕ}
    {b₁ b₂ : Fin 2} {c₁ c₂ a₁ a₂ : Fin (r + 1) → ℕ}
    {hs₁ : ∑ u, c₁ u = m} {hs₂ : ∑ u, c₂ u = m}
    (ha₁1 : ∀ u, 1 ≤ a₁ u) (ha₁2 : ∀ u, a₁ u < c₁ u)
    (ha₂1 : ∀ u, 1 ≤ a₂ u) (ha₂2 : ∀ u, a₂ u < c₂ u)
    (hEq : decodeWord b₁ c₁ a₁ hs₁ = decodeWord b₂ c₂ a₂ hs₂) :
    b₁ = b₂ ∧ c₁ = c₂ ∧ a₁ = a₂ := by
  have hm : 0 < m := by
    have h0 := ha₁2 0
    have hle : c₁ 0 ≤ ∑ u, c₁ u := 𝓪                    (fun _ _ => 𝒻           _) (𝒢               0)
    omega
  have hdec_at : ∀ (b : Fin 2) (c a : Fin (r + 1) → ℕ) (hs : ∑ u, c u = m) (x : Fin m),
      decodeWord b c a hs x =
        if x.val - prefSum c (blockOf c hs x) <
          (if b = 0 then a (blockOf c hs x) else c (blockOf c hs x) - a (blockOf c hs x))
        then b else 1 - b := by
    intro b c a hs x
    dsimp [decodeWord]
    have h01 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
    rcases h01 b with rfl | rfl <;> simp
  have hblk0 : ∀ (c : Fin (r + 1) → ℕ) (hs : ∑ u, c u = m) (h0 : 0 < c 0),
      blockOf c hs ⟨0, hm⟩ = 0 := by
    intro c hs h0
    apply blockOf_unique
    · simp [prefSum]
    · simp [prefSum]; omega
  have hb : b₁ = b₂ := by
    have h0 := congrFun hEq ⟨0, hm⟩
    rw [hdec_at, hdec_at, hblk0 c₁ hs₁ (by have := ha₁1 0; have := ha₁2 0; omega),
        hblk0 c₂ hs₂ (by have := ha₂1 0; have := ha₂2 0; omega)] at h0
    simp only [prefSum, 𝔈                          (fun u _ => Fin.not_lt_zero u),
      𝓿               , 𝓬           ] at h0
    have h1 : 0 < (if b₁ = 0 then a₁ 0 else c₁ 0 - a₁ 0) := by
      split_ifs <;> have := ha₁1 0 <;> have := ha₁2 0 <;> omega
    have h2 : 0 < (if b₂ = 0 then a₂ 0 else c₂ 0 - a₂ 0) := by
      split_ifs <;> have := ha₂1 0 <;> have := ha₂2 0 <;> omega
    simpa [h1, h2] using h0
  subst hb
  have hne_sub : b₁ ≠ 1 - b₁ := (show ∀ b : Fin 2, b ≠ 1 - b by decide) b₁
  have hct_le : ∀ (c : Fin (r + 1) → ℕ) (hs : ∑ u, c u = m) (u : Fin (r + 1)),
      prefSum c u + c u ≤ m := by
    intro c hs u
    have hsub : insert u (𝒞.filter           (fun v : Fin (r + 1) => v < u)) ⊆ 𝒞           :=
      𝓌                  _
    have := 𝒸                                     (f := c) hsub (fun _ _ _ => 𝒻           _)
    rw [𝒱                 (by simp), add_comm, hs] at this
    exact this
  have hstep : ∀ (u : Fin (r + 1)), prefSum c₁ u = prefSum c₂ u → c₁ u = c₂ u ∧ a₁ u = a₂ u := by
    intro u hp
    let s₁ := if b₁ = 0 then a₁ u else c₁ u - a₁ u
    let s₂ := if b₁ = 0 then a₂ u else c₂ u - a₂ u
    have hs1_bd : 1 ≤ s₁ ∧ s₁ < c₁ u := by
      dsimp [s₁]; split_ifs <;> have := ha₁1 u <;> have := ha₁2 u <;> omega
    have hs2_bd : 1 ≤ s₂ ∧ s₂ < c₂ u := by
      dsimp [s₂]; split_ifs <;> have := ha₂1 u <;> have := ha₂2 u <;> omega
    have hsEq : s₁ = s₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle := hct_le c₁ hs₁ u
        let i : Fin m := ⟨prefSum c₁ u + s₁, by omega⟩
        have hb1 : blockOf c₁ hs₁ i = u :=
          blockOf_unique c₁ hs₁ i u (by dsimp [i]; omega) (by dsimp [i]; omega)
        have hb2 : blockOf c₂ hs₂ i = u :=
          blockOf_unique c₂ hs₂ i u (by dsimp [i]; omega) (by dsimp [i]; omega)
        have hval := congrFun hEq i
        rw [hdec_at, hdec_at, hb1, hb2] at hval
        have h1 : ¬ (i.val - prefSum c₁ u < s₁) := by dsimp [i]; omega
        have h2 : i.val - prefSum c₂ u < s₂ := by dsimp [i]; omega
        change (if i.val - prefSum c₁ u < s₁ then b₁ else 1 - b₁) =
               (if i.val - prefSum c₂ u < s₂ then b₁ else 1 - b₁) at hval
        rw [if_neg h1, if_pos h2] at hval
        exact hne_sub hval.symm
      · have hle := hct_le c₂ hs₂ u
        let i : Fin m := ⟨prefSum c₂ u + s₂, by omega⟩
        have hb1 : blockOf c₁ hs₁ i = u :=
          blockOf_unique c₁ hs₁ i u (by dsimp [i]; omega) (by dsimp [i]; omega)
        have hb2 : blockOf c₂ hs₂ i = u :=
          blockOf_unique c₂ hs₂ i u (by dsimp [i]; omega) (by dsimp [i]; omega)
        have hval := congrFun hEq i
        rw [hdec_at, hdec_at, hb1, hb2] at hval
        have h1 : i.val - prefSum c₁ u < s₁ := by dsimp [i]; omega
        have h2 : ¬ (i.val - prefSum c₂ u < s₂) := by dsimp [i]; omega
        change (if i.val - prefSum c₁ u < s₁ then b₁ else 1 - b₁) =
               (if i.val - prefSum c₂ u < s₂ then b₁ else 1 - b₁) at hval
        rw [if_pos h1, if_neg h2] at hval
        exact hne_sub hval
    have hcEq : c₁ u = c₂ u := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle2 := hct_le c₂ hs₂ u
        have hi_lt : prefSum c₁ u + c₁ u < m := by omega
        let i : Fin m := ⟨prefSum c₁ u + c₁ u, hi_lt⟩
        have hu_lt : u.val + 1 < r + 1 := by
          by_contra hge
          have hall : insert u (𝒞.filter           (fun v : Fin (r + 1) => v < u)) = 𝒞           := by
            ext v
            simp only [𝒰                , 𝒜                , 𝒢              , true_and,
              Fin.ext_iff, Fin.lt_def, iff_true]
            have := v.isLt; have := u.isLt; omega
          have hsum_eq : prefSum c₁ u + c₁ u = m := by
            rw [← hs₁, ← hall, 𝒱                 (by simp), add_comm]; rfl
          omega
        let u1 : Fin (r + 1) := ⟨u.val + 1, hu_lt⟩
        have hps1 : prefSum c₁ u1 = prefSum c₁ u + c₁ u := prefSum_succ c₁ rfl
        have hb1 : blockOf c₁ hs₁ i = u1 :=
          blockOf_unique c₁ hs₁ i u1 (by dsimp [i]; rw [hps1])
            (by dsimp [i]; rw [hps1]; have := ha₁2 u1; omega)
        have hb2 : blockOf c₂ hs₂ i = u :=
          blockOf_unique c₂ hs₂ i u (by dsimp [i]; omega) (by dsimp [i]; omega)
        have hval := congrFun hEq i
        rw [hdec_at, hdec_at, hb1, hb2] at hval
        have h1 : i.val - prefSum c₁ u1 < (if b₁ = 0 then a₁ u1 else c₁ u1 - a₁ u1) := by
          dsimp [i]; rw [hps1, 𝓒           ]; split_ifs <;> have := ha₁1 u1 <;> have := ha₁2 u1 <;> omega
        have h2 : ¬ (i.val - prefSum c₂ u < s₂) := by dsimp [i]; omega
        rw [if_pos h1] at hval
        change b₁ = (if i.val - prefSum c₂ u < s₂ then b₁ else 1 - b₁) at hval
        rw [if_neg h2] at hval
        exact hne_sub hval
      · have hle1 := hct_le c₁ hs₁ u
        have hi_lt : prefSum c₂ u + c₂ u < m := by omega
        let i : Fin m := ⟨prefSum c₂ u + c₂ u, hi_lt⟩
        have hu_lt : u.val + 1 < r + 1 := by
          by_contra hge
          have hall : insert u (𝒞.filter           (fun v : Fin (r + 1) => v < u)) = 𝒞           := by
            ext v
            simp only [𝒰                , 𝒜                , 𝒢              , true_and,
              Fin.ext_iff, Fin.lt_def, iff_true]
            have := v.isLt; have := u.isLt; omega
          have hsum_eq : prefSum c₂ u + c₂ u = m := by
            rw [← hs₂, ← hall, 𝒱                 (by simp), add_comm]; rfl
          omega
        let u1 : Fin (r + 1) := ⟨u.val + 1, hu_lt⟩
        have hps2 : prefSum c₂ u1 = prefSum c₂ u + c₂ u := prefSum_succ c₂ rfl
        have hb2 : blockOf c₂ hs₂ i = u1 :=
          blockOf_unique c₂ hs₂ i u1 (by dsimp [i]; rw [hps2])
            (by dsimp [i]; rw [hps2]; have := ha₂2 u1; omega)
        have hb1 : blockOf c₁ hs₁ i = u :=
          blockOf_unique c₁ hs₁ i u (by dsimp [i]; omega) (by dsimp [i]; omega)
        have hval := congrFun hEq i
        rw [hdec_at, hdec_at, hb1, hb2] at hval
        have h2 : i.val - prefSum c₂ u1 < (if b₁ = 0 then a₂ u1 else c₂ u1 - a₂ u1) := by
          dsimp [i]; rw [hps2, 𝓒           ]; split_ifs <;> have := ha₂1 u1 <;> have := ha₂2 u1 <;> omega
        have h1 : ¬ (i.val - prefSum c₁ u < s₁) := by dsimp [i]; omega
        rw [if_pos h2] at hval
        change (if i.val - prefSum c₁ u < s₁ then b₁ else 1 - b₁) = b₁ at hval
        rw [if_neg h1] at hval
        exact hne_sub hval.symm
    refine ⟨hcEq, ?_⟩
    dsimp [s₁, s₂] at hsEq
    split_ifs at hsEq
    · exact hsEq
    · have := ha₁2 u; have := ha₂2 u; omega
  have hind : ∀ n (hn : n < r + 1),
      prefSum c₁ ⟨n, hn⟩ = prefSum c₂ ⟨n, hn⟩ ∧ c₁ ⟨n, hn⟩ = c₂ ⟨n, hn⟩ ∧ a₁ ⟨n, hn⟩ = a₂ ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hp : prefSum c₁ ⟨0, hn⟩ = prefSum c₂ ⟨0, hn⟩ := by simp [prefSum]
      exact ⟨hp, hstep ⟨0, hn⟩ hp⟩
    | succ n ih =>
      intro hn
      obtain ⟨hp_prev, hc_prev, _⟩ := ih (by omega)
      have hp : prefSum c₁ ⟨n + 1, hn⟩ = prefSum c₂ ⟨n + 1, hn⟩ := by
        rw [prefSum_succ c₁ (t := ⟨n, by omega⟩) rfl,
            prefSum_succ c₂ (t := ⟨n, by omega⟩) rfl, hp_prev, hc_prev]
      exact ⟨hp, hstep ⟨n + 1, hn⟩ hp⟩
  refine ⟨rfl, funext (fun u => (hind u.val u.isLt).2.1), funext (fun u => (hind u.val u.isLt).2.2)⟩

private lemma decodeWord_surjective {r m w : ℕ} (hm : 0 < m) (x : Fin m → Fin 2)
    (hw : zeros x = w) (hj : jumps x = 2 * r + 1) :
    ∃ (b₀ : Fin 2) (c a : Fin (r + 1) → ℕ) (hsum : ∑ u, c u = m),
      (∀ u, 1 ≤ a u ∧ a u < c u) ∧ (∑ u, a u = w) ∧ decodeWord b₀ c a hsum = x := by
  classical
  let Jset := 𝒞.filter           (fun t : Fin m => ∃ h : t.val + 1 < m, x t ≠ x ⟨t.val + 1, h⟩)
  have hJcard : Jset.card = 2 * r + 1 := by rwa [← jumps_eq_card_lt]
  let e : Fin (2 * r + 1) ↪o Fin m := Jset.orderEmbOfFin hJcard
  have he_mem : ∀ k : Fin (2 * r + 1), e k ∈ Jset := fun k => 𝔃                        Jset hJcard k
  have he_lt : ∀ k : Fin (2 * r + 1), (e k).val + 1 < m := fun k =>
    (𝒜.mp                 (he_mem k)).2.choose
  have he_ne : ∀ k : Fin (2 * r + 1), x (e k) ≠ x ⟨(e k).val + 1, he_lt k⟩ := fun k =>
    (𝒜.mp                 (he_mem k)).2.choose_spec
  let B (k : ℕ) : ℕ :=
    if h0 : k = 0 then 0
    else if hk : k - 1 < 2 * r + 1 then (e ⟨k - 1, hk⟩).val + 1
    else m
  have hB0 : B 0 = 0 := by simp [B]
  have hBend : B (2 * r + 2) = m := by simp [B]
  have hBmono : ∀ k, k < 2 * r + 2 → B k < B (k + 1) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [B]
    · by_cases hk1 : k < 2 * r + 1
      · simp only [B, hk0, ↓reduceDIte, show k - 1 < 2 * r + 1 by omega,
          show k + 1 ≠ 0 by omega, 𝓵                 , hk1]
        have hlt : e ⟨k - 1, by omega⟩ < e ⟨k, hk1⟩ := e.strictMono (by simp [Fin.lt_def]; omega)
        exact Nat.add_lt_add_right hlt 1
      · have hkEq : k = 2 * r + 1 := by omega
        subst hkEq
        have hB1 : B (2 * r + 1) = (e ⟨2 * r, by omega⟩).val + 1 := by simp [B]
        have hB2 : B (2 * r + 1 + 1) = m := by simp [B]
        rw [hB1, hB2]
        exact he_lt ⟨2 * r, by omega⟩
  have hB_le : ∀ j k, j ≤ k → k ≤ 2 * r + 2 → B j ≤ B k := by
    intro j k hjk hk
    induction k with
    | zero =>
      have hj0 : j = 0 := by omega
      rw [hj0]
    | succ k ih =>
      by_cases hEq : j = k + 1
      · rw [hEq]
      · exact (ih (by omega) (by omega)).trans (𝓭            (hBmono k (by omega)))
  have hconst : ∀ (k : ℕ) (hk : k < 2 * r + 2) (t : Fin m),
      B k ≤ t.val → t.val < B (k + 1) →
      x t = if k % 2 = 0 then x ⟨0, hm⟩ else 1 - x ⟨0, hm⟩ := by
    have hstep_same : ∀ (k : ℕ) (hk : k < 2 * r + 2) (t : Fin m),
        B k ≤ t.val → (ht2 : t.val + 1 < B (k + 1)) →
        x t = x ⟨t.val + 1, by have := hB_le (k + 1) (2 * r + 2) (by omega) le_rfl; rw [hBend] at this; omega⟩ := by
      intro k hk t ht1 ht2
      by_contra hne
      have htJ : t ∈ Jset := by
        simp only [Jset, 𝒜                , 𝒢              , true_and]
        exact ⟨by have := hB_le (k + 1) (2 * r + 2) (by omega) le_rfl; rw [hBend] at this; omega, hne⟩
      have hrng : t ∈ Set.range e := by rw [𝔁                         ]; exact htJ
      rcases hrng with ⟨q, hq⟩
      have hqv : (e q).val = t.val := congrArg Fin.val hq
      have hqlt := q.isLt
      by_cases hqk : q.val < k
      · have hqle : q.val ≤ k - 1 := by omega
        have hk0 : k ≠ 0 := by omega
        have hle : (e q).val ≤ (e ⟨k - 1, by omega⟩).val :=
          e.monotone (show q ≤ ⟨k - 1, by omega⟩ from hqle)
        have hBk : B k = (e ⟨k - 1, by omega⟩).val + 1 := by
          simp [B, hk0, show k ≤ 2 * r + 1 by omega]
        omega
      · have hk1 : k < 2 * r + 1 := by omega
        have hle : (e ⟨k, hk1⟩).val ≤ (e q).val :=
          e.monotone (show ⟨k, hk1⟩ ≤ q by exact Nat.le_of_not_lt hqk)
        have hBk1 : B (k + 1) = (e ⟨k, hk1⟩).val + 1 := by
          simp [B, show k ≤ 2 * r by omega]
        omega
    intro k
    induction k with
    | zero =>
      intro hk t ht1 ht2
      simp only [𝓸           , ↓reduceIte]
      have : ∀ d (hd : d < B 1), x ⟨d, by have := hB_le 1 (2 * r + 2) (by omega) le_rfl; rw [hBend] at this; omega⟩ = x ⟨0, hm⟩ := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ihd =>
          intro hd
          have hprev := ihd (by omega)
          have hsame := hstep_same 0 hk ⟨d, by have := hB_le 1 (2 * r + 2) (by omega) le_rfl; rw [hBend] at this; omega⟩
            (by rw [hB0]; omega) (by exact hd)
          exact hsame.symm.trans hprev
      simpa using this t.val ht2
    | succ k ih =>
      intro hk t ht1 ht2
      have hprev_end_lt : B (k + 1) - 1 < m := by
        have := hB_le (k + 1) (2 * r + 2) (by omega) le_rfl; rw [hBend] at this
        have := hBmono k (by omega); omega
      have hstart_lt : B (k + 1) < m := by
        have := hB_le (k + 2) (2 * r + 2) (by omega) le_rfl; rw [hBend] at this
        have := hBmono (k + 1) hk; omega
      have hk_lt : k < 2 * r + 1 := by omega
      have hBk1 : B (k + 1) = (e ⟨k, hk_lt⟩).val + 1 := by simp [B, show k ≤ 2 * r by omega]
      have hprev_val : x (e ⟨k, hk_lt⟩) = if k % 2 = 0 then x ⟨0, hm⟩ else 1 - x ⟨0, hm⟩ := by
        apply ih (by omega)
        · have := hBmono k (by omega); omega
        · omega
      have hstart_val : x ⟨B (k + 1), hstart_lt⟩ = if (k + 1) % 2 = 0 then x ⟨0, hm⟩ else 1 - x ⟨0, hm⟩ := by
        have hne := he_ne ⟨k, hk_lt⟩
        have hidx : (⟨(e ⟨k, hk_lt⟩).val + 1, he_lt ⟨k, hk_lt⟩⟩ : Fin m) = ⟨B (k + 1), hstart_lt⟩ :=
          Fin.ext hBk1.symm
        rw [hidx, hprev_val] at hne
        have hfin2 : ∀ a b : Fin 2, a ≠ b → b = 1 - a := by decide
        have hinv : ∀ a : Fin 2, 1 - (1 - a) = a := by decide
        by_cases hev : k % 2 = 0
        · rw [if_pos hev] at hne
          rw [if_neg (by omega)]
          exact hfin2 _ _ hne
        · rw [if_neg hev] at hne
          rw [if_pos (by omega)]
          rw [hfin2 _ _ hne, hinv]
      have hstep : ∀ d (hd : B (k + 1) + d < B (k + 1 + 1)),
          x ⟨B (k + 1) + d, by have := hB_le (k + 1 + 1) (2 * r + 2) (by omega) le_rfl; rw [hBend] at this; omega⟩ =
          x ⟨B (k + 1), hstart_lt⟩ := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ihd =>
          intro hd
          have hsame := hstep_same (k + 1) hk
            ⟨B (k + 1) + d, by have := hB_le (k + 1 + 1) (2 * r + 2) (by omega) le_rfl; rw [hBend] at this; omega⟩
            (by dsimp; omega) (by dsimp; omega)
          exact hsame.symm.trans (ihd (by omega))
      have hteq : t = ⟨B (k + 1) + (t.val - B (k + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hteq, hstep (t.val - B (k + 1)) (by omega), hstart_val]
  let b₀ : Fin 2 := x ⟨0, hm⟩
  let c : Fin (r + 1) → ℕ := fun u => B (2 * u.val + 2) - B (2 * u.val)
  let a : Fin (r + 1) → ℕ := fun u =>
    if b₀ = 0 then B (2 * u.val + 1) - B (2 * u.val)
    else B (2 * u.val + 2) - B (2 * u.val + 1)
  have hpref : ∀ (u : Fin (r + 1)), prefSum c u = B (2 * u.val) := by
    intro u
    rcases u with ⟨k, hk⟩
    induction k with
    | zero => simp [prefSum, hB0]
    | succ k ih =>
      rw [prefSum_succ c (t := ⟨k, by omega⟩) rfl, ih (by omega)]
      dsimp [c]
      have h1 := hB_le (2 * k) (2 * k + 2) (by omega) (by omega)
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2]; omega
  have hsum : ∑ u, c u = m := by
    let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    have hall : insert last (𝒞.filter           (fun u : Fin (r + 1) => u < last)) = 𝒞           := by
      ext u; simp [Fin.ext_iff, Fin.lt_def, last]; omega
    rw [← hall, 𝒱                 (by simp), add_comm]
    change prefSum c last + c last = m
    rw [hpref last]
    dsimp [c, last]
    have h1 := hB_le (2 * r) (2 * r + 2) (by omega) le_rfl
    rw [hBend] at h1 ⊢
    omega
  have ha_bd : ∀ u, 1 ≤ a u ∧ a u < c u := by
    intro u
    have h1 := hBmono (2 * u.val) (by omega)
    have h2 : B (2 * u.val + 1) < B (2 * u.val + 2) := hBmono (2 * u.val + 1) (by omega)
    dsimp [a, c]
    split_ifs <;> omega
  have hdec : decodeWord b₀ c a hsum = x := by
    funext t
    let u := blockOf c hsum t
    have hu := blockOf_spec c hsum t
    rw [hpref u] at hu
    have hct : B (2 * u.val) + c u = B (2 * u.val + 2) := by
      dsimp [c]; have := hB_le (2 * u.val) (2 * u.val + 2) (by omega) (by omega); omega
    rw [hct] at hu
    dsimp [decodeWord]
    change (if b₀ = 0 then if t.val - prefSum c u < a u then 0 else 1
            else if t.val - prefSum c u < c u - a u then 1 else 0) = x t
    rw [hpref u]
    have hsplit : (if b₀ = 0 then a u else c u - a u) = B (2 * u.val + 1) - B (2 * u.val) := by
      dsimp [a, c]
      have h1 := hBmono (2 * u.val) (by omega)
      have h2 : B (2 * u.val + 1) < B (2 * u.val + 2) := hBmono (2 * u.val + 1) (by omega)
      split_ifs <;> omega
    by_cases hlt : t.val < B (2 * u.val + 1)
    · have hxt := hconst (2 * u.val) (by omega) t hu.1 hlt
      simp only [Nat.mul_mod_right, ↓reduceIte] at hxt
      rw [hxt]
      have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases hfin2 b₀ with hb | hb
      · rw [if_pos hb, if_pos (by dsimp [a]; rw [if_pos hb]; omega)]; exact hb.symm
      · rw [if_neg (by rw [hb]; decide), if_pos (by dsimp [a, c]; rw [if_neg (by rw [hb]; decide)]; have := hBmono (2 * u.val) (by omega); have := hBmono (2 * u.val + 1) (by omega); omega)]
        exact hb.symm
    · have hxt := hconst (2 * u.val + 1) (by omega) t (by omega) hu.2
      simp only [show (2 * u.val + 1) % 2 ≠ 0 by omega, ↓reduceIte] at hxt
      rw [hxt]
      have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases hfin2 b₀ with hb | hb
      · rw [if_pos hb, if_neg (by dsimp [a]; rw [if_pos hb]; omega)]
        change (1 : Fin 2) = 1 - b₀; rw [hb]; rfl
      · rw [if_neg (by rw [hb]; decide), if_neg (by dsimp [a, c]; rw [if_neg (by rw [hb]; decide)]; have := hBmono (2 * u.val) (by omega); have := hBmono (2 * u.val + 1) (by omega); omega)]
        change (0 : Fin 2) = 1 - b₀; rw [hb]; rfl
  refine ⟨b₀, c, a, hsum, ha_bd, ?_, hdec⟩
  have hz := decodeWord_zeros b₀ c a hsum (fun u => 𝓭            (ha_bd u).2)
  rw [hdec, hw] at hz
  exact hz.symm

private lemma odd_jumps_le_half_aux {m r w : ℕ} (hm : 0 < m) (i : Fin m) (hw : 2 * w ≤ m) :
    (𝒞.filter           (fun x : Fin m → Fin 2 => x i = 0 ∧ zeros x = w ∧ jumps x = 2 * r + 1)).card ≤
    (𝒞.filter           (fun x : Fin m → Fin 2 => x i = 1 ∧ zeros x = w ∧ jumps x = 2 * r + 1)).card := by
  classical
  let Cset := (𝓈                (fun _ : Fin (r + 1) => 𝔎          2 m)).filter
    (fun c : Fin (r + 1) → ℕ => ∑ u, c u = m)
  let Aset (c : Fin (r + 1) → ℕ) :=
    (𝓈                (fun u : Fin (r + 1) => 𝓎          1 (c u))).filter
      (fun a : Fin (r + 1) → ℕ => ∑ u, a u = w)
  -- Express both cardinalities as sums over c ∈ Cset of fiber counts over (b₀, a)
  have hcount : ∀ (bit : Fin 2),
      (𝒞.filter           (fun x : Fin m → Fin 2 =>
        x i = bit ∧ zeros x = w ∧ jumps x = 2 * r + 1)).card =
      ∑ c ∈ Cset, (if hc : ∑ u, c u = m then
        ((𝒞           : Finset (Fin 2)) ×ˢ Aset c).filter
          (fun p => decodeWord p.1 c p.2 hc i = bit) |>.card else 0) := by
    intro bit
    -- Build bijection from `Cset.biUnion (fun c => ...)` via Sigma
    let dom := Cset.sigma (fun c => (𝒞           : Finset (Fin 2)) ×ˢ Aset c)
    let dom_bit := dom.filter (fun q =>
      ∃ hc : ∑ u, q.1 u = m, decodeWord q.2.1 q.1 q.2.2 hc i = bit)
    have hcard_dom : dom_bit.card =
        ∑ c ∈ Cset, (if hc : ∑ u, c u = m then
          (((𝒞           : Finset (Fin 2)) ×ˢ Aset c).filter
            (fun p => decodeWord p.1 c p.2 hc i = bit)).card else 0) := by
      have h1 : dom_bit = Cset.sigma (fun c =>
          ((𝒞           : Finset (Fin 2)) ×ˢ Aset c).filter (fun p =>
            ∃ hc : ∑ u, c u = m, decodeWord p.1 c p.2 hc i = bit)) := by
        ext ⟨c, p⟩; simp [dom_bit, dom, and_assoc]
      rw [h1, 𝔍                ]
      apply 𝒹                rfl
      intro c hc
      have hsum : ∑ u, c u = m := (𝒜.mp                 hc).2
      rw [dif_pos hsum]
      congr 1; ext p; simp [hsum]
    rw [← hcard_dom]
    symm
    refine 𝒬               (fun q hq =>
      decodeWord q.2.1 q.1 q.2.2 (by
        have := (𝒜.mp                 hq).1
        rw [𝓍               ] at this
        exact (𝒜.mp                 this.1).2) ) ?_ ?_ ?_
    · intro q hq
      simp only [dom_bit, dom, 𝒜                , 𝓍               , 𝓁                 ,
        𝒢              , true_and, Cset, Aset, 𝒩                   , 𝓢             ,
        𝒯             ] at hq ⊢
      rcases hq with ⟨⟨⟨_, hcsum⟩, ⟨ha_bd, hasum⟩⟩, ⟨_, hbit⟩⟩
      refine ⟨hbit, ?_, ?_⟩
      · rw [decodeWord_zeros _ _ _ _ (fun u => 𝓭            (ha_bd u).2), hasum]
      · exact decodeWord_jumps _ _ _ _ (fun u => (ha_bd u).1) (fun u => (ha_bd u).2)
    · intro q₁ hq₁ q₂ hq₂ hEq
      simp only [dom_bit, dom, 𝒜                , 𝓍               , 𝓁                 ,
        𝒢              , true_and, Cset, Aset, 𝒩                   , 𝒯             ] at hq₁ hq₂
      obtain ⟨hb, hc, ha⟩ := decodeWord_injective
        (fun u => (hq₁.1.2.1 u).1) (fun u => (hq₁.1.2.1 u).2)
        (fun u => (hq₂.1.2.1 u).1) (fun u => (hq₂.1.2.1 u).2) hEq
      rcases q₁ with ⟨c₁, b₁, a₁⟩; rcases q₂ with ⟨c₂, b₂, a₂⟩
      dsimp at hb hc ha; subst hb; subst hc; subst ha; rfl
    · intro x hx
      simp only [𝒜                , 𝒢              , true_and] at hx
      obtain ⟨b₀, c, a, hsum, ha_bd, hasum, hdec⟩ := decodeWord_surjective hm x hx.2.1 hx.2.2
      have hcC : c ∈ Cset := by
        simp only [Cset, 𝒜                , 𝒩                   , 𝓢             ]
        refine ⟨fun u => ⟨by have := ha_bd u; omega, ?_⟩, hsum⟩
        calc c u ≤ ∑ v, c v := 𝓪                    (fun _ _ => 𝒻           _) (𝒢               u)
          _ = m := hsum
      have haA : a ∈ Aset c := by
        simp only [Aset, 𝒜                , 𝒩                   , 𝒯             ]
        exact ⟨ha_bd, hasum⟩
      refine ⟨⟨c, (b₀, a)⟩, ?_, hdec⟩
      simp only [dom_bit, dom, 𝒜                , 𝓍               , 𝓁                 ,
        𝒢              , true_and]
      exact ⟨⟨hcC, haA⟩, ⟨hsum, by rw [hdec]; exact hx.1⟩⟩
  rw [hcount 0, hcount 1]
  apply 𝓙                
  intro c hc
  have hsum : ∑ u, c u = m := (𝒜.mp                 hc).2
  have hc2 : ∀ u, 2 ≤ c u := fun u =>
    ((𝓢.mp              ((𝒩.mp                    (𝒜.mp                 hc).1) u))).1
  rw [dif_pos hsum, dif_pos hsum]
  set t := blockOf c hsum i
  set p := i.val - prefSum c t
  have hp_lt : p < c t := by
    have hsp := blockOf_spec c hsum i
    change prefSum c t ≤ i.val ∧ i.val < prefSum c t + c t at hsp
    omega
  -- Split `(Fin 2 × Aset c)` into `b₀ = 0` and `b₀ = 1`
  have hsplit : ∀ (bit : Fin 2),
      (((𝒞           : Finset (Fin 2)) ×ˢ Aset c).filter
        (fun q => decodeWord q.1 c q.2 hsum i = bit)).card =
      ((Aset c).filter (fun a => decodeWord 0 c a hsum i = bit)).card +
      ((Aset c).filter (fun a => decodeWord 1 c a hsum i = bit)).card := by
    intro bit
    let S0 := ((𝒞           : Finset (Fin 2)) ×ˢ Aset c).filter
      (fun q => q.1 = 0 ∧ decodeWord q.1 c q.2 hsum i = bit)
    let S1 := ((𝒞           : Finset (Fin 2)) ×ˢ Aset c).filter
      (fun q => q.1 = 1 ∧ decodeWord q.1 c q.2 hsum i = bit)
    have hunion : ((𝒞           : Finset (Fin 2)) ×ˢ Aset c).filter
        (fun q => decodeWord q.1 c q.2 hsum i = bit) = S0 ∪ S1 := by
      ext ⟨b, a⟩
      simp only [𝒷               , 𝒜                , 𝓁                 , 𝒢              ,
        true_and, S0, S1]
      have h01 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
      rcases h01 b with rfl | rfl <;> simp
    have hdisj : Disjoint S0 S1 := by
      rw [𝒪                     ]
      intro q _ h1 h2; exact absurd (h1.1.symm.trans h2.1) (by decide)
    rw [hunion, 𝒦                             hdisj]
    congr 1
    · refine 𝒬               (fun q _ => q.2) ?_ ?_ ?_
      · intro ⟨b, a⟩ hq; simp only [S0, 𝒜                , 𝓁                 , 𝒢              , true_and] at hq ⊢
        rcases hq with ⟨ha, rfl, hb⟩; exact ⟨ha, hb⟩
      · intro ⟨b₁, a₁⟩ h1 ⟨b₂, a₂⟩ h2 hEq
        simp only [S0, 𝒜                ] at h1 h2; dsimp at hEq; subst hEq; rw [h1.2.1, h2.2.1]
      · intro a ha; simp only [𝒜                ] at ha
        exact ⟨(0, a), by simp [S0, ha.1, ha.2], rfl⟩
    · refine 𝒬               (fun q _ => q.2) ?_ ?_ ?_
      · intro ⟨b, a⟩ hq; simp only [S1, 𝒜                , 𝓁                 , 𝒢              , true_and] at hq ⊢
        rcases hq with ⟨ha, rfl, hb⟩; exact ⟨ha, hb⟩
      · intro ⟨b₁, a₁⟩ h1 ⟨b₂, a₂⟩ h2 hEq
        simp only [S1, 𝒜                ] at h1 h2; dsimp at hEq; subst hEq; rw [h1.2.1, h2.2.1]
      · intro a ha; simp only [𝒜                ] at ha
        exact ⟨(1, a), by simp [S1, ha.1, ha.2], rfl⟩
  rw [hsplit 0, hsplit 1]
  -- Evaluate `decodeWord 0/1 c a hsum i` explicitly in terms of `p` and `a t`
  have hdec0_0 : ∀ a, decodeWord 0 c a hsum i = 0 ↔ p < a t := by
    intro a; dsimp [decodeWord, t, p]; split_ifs with h <;> simp [h]
  have hdec0_1 : ∀ a, decodeWord 0 c a hsum i = 1 ↔ a t ≤ p := by
    intro a; dsimp [decodeWord, t, p]
    split_ifs with h
    · simp; omega
    · simp; omega
  have hdec1_0 : ∀ a, decodeWord 1 c a hsum i = 0 ↔ c t - a t ≤ p := by
    intro a; dsimp [decodeWord, t, p]
    split_ifs with h
    · simp; omega
    · simp; omega
  have hdec1_1 : ∀ a, decodeWord 1 c a hsum i = 1 ↔ p < c t - a t := by
    intro a; dsimp [decodeWord, t, p]; split_ifs with h <;> simp [h]
  simp_rw [hdec0_0, hdec0_1, hdec1_0, hdec1_1]
  have hcancel :
      ((Aset c).filter (fun a => p < a t)).card + ((Aset c).filter (fun a => c t - a t ≤ p)).card ≤
      ((Aset c).filter (fun a => a t ≤ p)).card + ((Aset c).filter (fun a => p < c t - a t)).card ↔
      ((Aset c).filter (fun a => p < a t ∧ c t - a t ≤ p)).card ≤
      ((Aset c).filter (fun a => a t ≤ p ∧ p < c t - a t)).card := by
    have hA1 : ((Aset c).filter (fun a => p < a t)).card + ((Aset c).filter (fun a => a t ≤ p)).card = (Aset c).card := by
      have : (Aset c).filter (fun a => a t ≤ p) = (Aset c).filter (fun a => ¬ (p < a t)) := by
        ext a; simp only [𝒜                ]; constructor <;> rintro ⟨ha, h⟩ <;> exact ⟨ha, by omega⟩
      rw [this, 𝒵                                     ]
    have hA2 : ((Aset c).filter (fun a => c t - a t ≤ p)).card + ((Aset c).filter (fun a => p < c t - a t)).card = (Aset c).card := by
      have : (Aset c).filter (fun a => p < c t - a t) = (Aset c).filter (fun a => ¬ (c t - a t ≤ p)) := by
        ext a; simp only [𝒜                ]; constructor <;> rintro ⟨ha, h⟩ <;> exact ⟨ha, by omega⟩
      rw [this, 𝒵                                     ]
    have hP : ((Aset c).filter (fun a => p < a t)).card =
        ((Aset c).filter (fun a => p < a t ∧ c t - a t ≤ p)).card +
        ((Aset c).filter (fun a => p < a t ∧ p < c t - a t)).card := by
      have h1 : (Aset c).filter (fun a => p < a t ∧ p < c t - a t) =
          ((Aset c).filter (fun a => p < a t)).filter (fun a => ¬ (c t - a t ≤ p)) := by
        ext a; simp only [𝒜                ]
        constructor
        · rintro ⟨ha, h1, h2⟩; exact ⟨⟨ha, h1⟩, by omega⟩
        · rintro ⟨⟨ha, h1⟩, h2⟩; exact ⟨ha, h1, by omega⟩
      have h2 : (Aset c).filter (fun a => p < a t ∧ c t - a t ≤ p) =
          ((Aset c).filter (fun a => p < a t)).filter (fun a => c t - a t ≤ p) := by
        ext a; simp only [𝒜                ]; tauto
      rw [h1, h2, 𝒵                                     ]
    have hQ : ((Aset c).filter (fun a => p < c t - a t)).card =
        ((Aset c).filter (fun a => p < a t ∧ p < c t - a t)).card +
        ((Aset c).filter (fun a => a t ≤ p ∧ p < c t - a t)).card := by
      have h1 : (Aset c).filter (fun a => a t ≤ p ∧ p < c t - a t) =
          ((Aset c).filter (fun a => p < c t - a t)).filter (fun a => ¬ (p < a t)) := by
        ext a; simp only [𝒜                ]
        constructor
        · rintro ⟨ha, h1, h2⟩; exact ⟨⟨ha, h2⟩, by omega⟩
        · rintro ⟨⟨ha, h2⟩, h1⟩; exact ⟨ha, by omega, h2⟩
      have h2 : (Aset c).filter (fun a => p < a t ∧ p < c t - a t) =
          ((Aset c).filter (fun a => p < c t - a t)).filter (fun a => p < a t) := by
        ext a; simp only [𝒜                ]; tauto
      rw [h1, h2, 𝒵                                     ]
    omega
  rw [hcancel]
  -- Group both sides by `k = a t ∈ Ico 1 (c t)`, then pair `k` with `c t - k`!
  let d_other : Fin r → ℕ := fun u => c (t.succAbove u) - 2
  have hd_sum : (𝓦         d_other).sum = m - c t - 2 * r := by
    rw [𝔏            ]
    have hsum_other : ∑ u : Fin r, c (t.succAbove u) = m - c t := by
      have := Fin.sum_univ_succAbove c t
      omega
    have hsub : ∀ u : Fin r, c (t.succAbove u) = d_other u + 2 := fun u => by
      dsimp [d_other]; have := hc2 (t.succAbove u); omega
    have htot : ∑ u : Fin r, c (t.succAbove u) = (∑ u : Fin r, d_other u) + 2 * r := by
      calc ∑ u : Fin r, c (t.succAbove u)
          = ∑ u : Fin r, (d_other u + 2) := 𝒹                rfl (fun u _ => hsub u)
        _ = (∑ u : Fin r, d_other u) + ∑ _u : Fin r, 2 := 𝓏                     
        _ = (∑ u : Fin r, d_other u) + 2 * r := by simp [mul_comm]
    omega
  have hfiber : ∀ k ∈ 𝓎          1 (c t),
      ((Aset c).filter (fun a => a t = k)).card =
      if k + r ≤ w then boxCount (𝓦         d_other) (w - k - r) else 0 := by
    intro k hk
    rw [𝒯             ] at hk
    split_ifs with hkw
    · rw [← card_box_eq_boxCount r d_other (w - k - r)]
      refine 𝒬               (fun a _ => fun u : Fin r => a (t.succAbove u) - 1) ?_ ?_ ?_
      · intro a ha
        simp only [𝒜                , Aset, 𝒩                   , 𝒯             , 𝒲               ] at ha ⊢
        refine ⟨fun u => by have := ha.1.1 (t.succAbove u); dsimp [d_other]; omega, ?_⟩
        have h1 := Fin.sum_univ_succAbove a t
        rw [ha.1.2, ha.2] at h1
        have h2 : ∑ u : Fin r, a (t.succAbove u) = (∑ u : Fin r, (a (t.succAbove u) - 1)) + r := by
          calc ∑ u : Fin r, a (t.succAbove u)
              = ∑ u : Fin r, ((a (t.succAbove u) - 1) + 1) :=
                  𝒹                rfl (fun u _ => by have := ha.1.1 (t.succAbove u); omega)
            _ = (∑ u : Fin r, (a (t.succAbove u) - 1)) + ∑ _u : Fin r, 1 := 𝓏                     
            _ = (∑ u : Fin r, (a (t.succAbove u) - 1)) + r := by simp
        omega
      · intro a₁ ha₁ a₂ ha₂ hEq
        simp only [𝒜                , Aset, 𝒩                   , 𝒯             ] at ha₁ ha₂
        funext u
        by_cases hut : u = t
        · subst hut; exact ha₁.2.trans ha₂.2.symm
        · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hut
          have h1 : a₁ (t.succAbove u') - 1 = a₂ (t.succAbove u') - 1 := congrFun hEq u'
          have hb1 := (ha₁.1.1 (t.succAbove u')).1
          have hb2 := (ha₂.1.1 (t.succAbove u')).1
          omega
      · intro v hv
        simp only [𝒜                , 𝒩                   , 𝒲               ] at hv
        let a : Fin (r + 1) → ℕ := t.insertNth k (fun u => v u + 1)
        refine ⟨a, ?_, by funext u; simp [a]⟩
        simp only [𝒜                , Aset, 𝒩                   , 𝒯             ]
        refine ⟨⟨?_, ?_⟩, by simp [a]⟩
        · intro u
          by_cases hut : u = t
          · subst hut; simpa [a] using hk
          · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hut
            simp only [a, Fin.insertNth_apply_succAbove]
            have := hv.1 u'; dsimp [d_other] at this; have := hc2 (t.succAbove u'); omega
        · rw [Fin.sum_univ_succAbove a t]
          simp only [a, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          rw [𝓏                     ]
          simp [hv.2]; omega
    · simp only [𝓊                  ]
      ext a
      simp only [𝒜                , Aset, 𝒩                   , 𝒯             ,
        𝒽                  , iff_false]
      rintro ⟨⟨ha_bd, hasum⟩, hat⟩
      have h1 := Fin.sum_univ_succAbove a t
      rw [hasum, hat] at h1
      have h2 : r ≤ ∑ u : Fin r, a (t.succAbove u) := by
        calc r = ∑ _u : Fin r, 1 := by simp
          _ ≤ ∑ u : Fin r, a (t.succAbove u) :=
              𝓙                 (fun u _ => (ha_bd (t.succAbove u)).1)
      omega
  -- Rewrite both sides as sums over `k ∈ Ico 1 (c t)`
  have hsum_by_k : ∀ (P : ℕ → Prop) [DecidablePred P],
      ((Aset c).filter (fun a => P (a t))).card =
      ∑ k ∈ (𝓎          1 (c t)).filter P, ((Aset c).filter (fun a => a t = k)).card := by
    intro P _
    have hpart : (Aset c).filter (fun a => P (a t)) =
        ((𝓎          1 (c t)).filter P).biUnion (fun k => (Aset c).filter (fun a => a t = k)) := by
      ext a
      simp only [𝒜                , 𝓗                 , Aset, 𝒩                   , 𝒯             ]
      constructor
      · intro ha; exact ⟨a t, ⟨ha.1.1 t, ha.2⟩, ha.1, rfl⟩
      · rintro ⟨k, ⟨_, hPk⟩, ha, rfl⟩; exact ⟨ha, hPk⟩
    rw [hpart, 𝓋                  ]
    intro k₁ _ k₂ _ hne
    change Disjoint ((Aset c).filter (fun a => a t = k₁)) ((Aset c).filter (fun a => a t = k₂))
    rw [𝒪                     ]
    intro a _ h1 h2; exact hne (h1.symm.trans h2)
  rw [hsum_by_k (fun k => p < k ∧ c t - k ≤ p), hsum_by_k (fun k => k ≤ p ∧ p < c t - k)]
  have hrhs_reindex :
      ∑ k ∈ (𝓎          1 (c t)).filter (fun k => k ≤ p ∧ p < c t - k),
        ((Aset c).filter (fun a => a t = k)).card =
      ∑ k ∈ (𝓎          1 (c t)).filter (fun k => p < k ∧ c t - k ≤ p),
        ((Aset c).filter (fun a => a t = c t - k)).card := by
    symm
    refine 𝔀              (fun k _ => c t - k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      simp only [𝒜                , 𝒯             ] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ hEq
      simp only [𝒜                , 𝒯             ] at hk₁ hk₂
      omega
    · intro k' hk'
      simp only [𝒜                , 𝒯             ] at hk'
      refine ⟨c t - k', ?_, by omega⟩
      simp only [𝒜                , 𝒯             ]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [hrhs_reindex]
  apply 𝓙                
  intro k hk
  simp only [𝒜                , 𝒯             ] at hk
  rw [hfiber k (𝒯.mpr              hk.1),
      hfiber (c t - k) (𝒯.mpr              ⟨by omega, by omega⟩)]
  split_ifs with h1 h2
  · exact boxCount_le_of_sum_le (𝓦         d_other) (by omega) (by rw [hd_sum]; omega)
  · omega
  · exact 𝒻           _
  · exact le_rfl

/-! ### Section 5: Wiring `single_zero_le` and `OMA.solution` -/

private lemma single_zero_le (m k w : ℕ) (i : Fin m) (hw1 : 1 ≤ w) (hw2 : 2 * w ≤ m + 1) :
    N m k w i ≤ N m k (m + 1 - w) i := by
  have hm : 0 < m := Fin.pos i
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hk : k = 2 * r := by omega
    subst hk
    rw [N_even_eq_zero hm r w i, N_even_eq_zero hm r (m + 1 - w) i]
    exact N_zero_even_le hm r w hw1 hw2
  · subst hr
    by_cases hEq : 2 * w = m + 1
    · have : m + 1 - w = w := by omega
      rw [this]
    have hwm : 2 * w ≤ m := by omega
    -- Helper: for any `w'` with `2 * w' ≤ m`, `N m (2 * r + 1) w' i ≤ N m (2 * r + 1) w' ⟨0, hm⟩`
    have hle0 : ∀ w', 2 * w' ≤ m → N m (2 * r + 1) w' i ≤ N m (2 * r + 1) w' ⟨0, hm⟩ := by
      intro w' hw'
      have hsplitN : ∀ j : Fin m,
          N m (2 * r + 1) w' j = N m (2 * r) w' j +
          (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 0 ∧ zeros x = w' ∧ jumps x = 2 * r + 1)).card := by
        intro j
        unfold N
        have hdisj : Disjoint
            (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 0 ∧ zeros x = w' ∧ jumps x ≤ 2 * r))
            (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 0 ∧ zeros x = w' ∧ jumps x = 2 * r + 1)) := by
          rw [𝒪                     ]; intro x _ h1 h2; omega
        rw [← 𝒦                             hdisj]
        congr 1; ext x; simp only [𝒷               , 𝒜                , 𝒢              , true_and]; omega
      rw [hsplitN i, hsplitN ⟨0, hm⟩, N_even_eq_zero hm r w' i]
      apply 𝓰                  
      -- Reversal bijection proves `E m r w' 0 = E' m r w' 0`
      let rev (x : Fin m → Fin 2) : Fin m → Fin 2 := fun t => x ⟨m - 1 - t.val, by omega⟩
      have hrev_inv : ∀ x, rev (rev x) = x := by
        intro x; funext t; dsimp [rev]; congr 1; apply Fin.ext; dsimp; omega
      have hrev_zeros : ∀ x, zeros (rev x) = zeros x := by
        intro x; unfold zeros
        refine 𝒬               (fun t _ => ⟨m - 1 - t.val, by omega⟩) ?_ ?_ ?_
        · intro t ht; simp only [𝒜                , 𝒢              , true_and] at ht ⊢; exact ht
        · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro b hb
          refine ⟨⟨m - 1 - b.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [𝒜                , 𝒢              , true_and] at hb ⊢
          dsimp [rev]; convert hb using 2; exact Fin.ext (by dsimp; omega)
      have hrev_jumps : ∀ x, jumps (rev x) = jumps x := by
        intro x
        rw [jumps_eq_card_lt, jumps_eq_card_lt]
        refine 𝒬               (fun t ht =>
            ⟨m - 2 - t.val, by
              have := (𝒜.mp                 ht).2.choose; omega⟩) ?_ ?_ ?_
        · intro t ht
          simp only [𝒜                , 𝒢              , true_and] at ht ⊢
          rcases ht with ⟨ht1, hne⟩
          refine ⟨by omega, ?_⟩
          dsimp [rev] at hne
          intro hEq
          apply hne
          have h1 : (⟨m - 1 - t.val, by omega⟩ : Fin m) = ⟨m - 2 - t.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h2 : (⟨m - 1 - (t.val + 1), by omega⟩ : Fin m) = ⟨m - 2 - t.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, h2]; exact hEq.symm
        · intro a ha b hb h
          have ha1 := (𝒜.mp                 ha).2.choose
          have hb1 := (𝒜.mp                 hb).2.choose
          have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
        · intro b hb
          simp only [𝒜                , 𝒢              , true_and] at hb
          rcases hb with ⟨hb1, hne⟩
          let a : Fin m := ⟨m - 2 - b.val, by omega⟩
          refine ⟨a, ?_, Fin.ext (by dsimp [a]; omega)⟩
          simp only [𝒜                , 𝒢              , true_and]
          refine ⟨by dsimp [a]; omega, ?_⟩
          dsimp [rev, a]
          have h1 : (⟨m - 1 - (m - 2 - b.val), by omega⟩ : Fin m) = ⟨b.val + 1, hb1⟩ := Fin.ext (by dsimp; omega)
          have h2 : (⟨m - 1 - (m - 2 - b.val + 1), by omega⟩ : Fin m) = b := Fin.ext (by dsimp; omega)
          rw [h1, h2]; exact hne.symm
      have hodd_ends : ∀ x : Fin m → Fin 2, jumps x = 2 * r + 1 →
          x ⟨0, hm⟩ ≠ x ⟨m - 1, by omega⟩ := by
        intro x hxj
        have hev := even_cjumps hm x
        have hrel := cjumps_eq_jumps_add hm x
        rcases hev with ⟨q, hq⟩
        intro hEq
        rw [if_neg (not_not.mpr hEq.symm), add_zero] at hrel
        omega
      have hrev_eq :
          (𝒞.filter           (fun x : Fin m → Fin 2 => x ⟨0, hm⟩ = 0 ∧ zeros x = w' ∧ jumps x = 2 * r + 1)).card =
          (𝒞.filter           (fun x : Fin m → Fin 2 => x ⟨0, hm⟩ = 1 ∧ zeros x = w' ∧ jumps x = 2 * r + 1)).card := by
        refine 𝒬               (fun x _ => rev x) ?_ ?_ ?_
        · intro x hx
          simp only [𝒜                , 𝒢              , true_and] at hx ⊢
          have hne := hodd_ends x hx.2.2
          rw [hx.1] at hne
          have hlast : x ⟨m - 1, by omega⟩ = 1 := by
            have h01 : ∀ a : Fin 2, 0 ≠ a → a = 1 := by decide
            exact h01 _ hne
          refine ⟨by dsimp [rev]; convert hlast using 2,
                  by rw [hrev_zeros, hx.2.1], by rw [hrev_jumps, hx.2.2]⟩
        · intro x _ y _ hEq
          have := congrArg rev hEq; rwa [hrev_inv, hrev_inv] at this
        · intro y hy
          refine ⟨rev y, ?_, hrev_inv y⟩
          simp only [𝒜                , 𝒢              , true_and] at hy ⊢
          have hne := hodd_ends y hy.2.2
          rw [hy.1] at hne
          have hlast : y ⟨m - 1, by omega⟩ = 0 := by
            have h01 : ∀ a : Fin 2, 1 ≠ a → a = 0 := by decide
            exact h01 _ hne
          refine ⟨by dsimp [rev]; convert hlast using 2,
                  by rw [hrev_zeros, hy.2.1], by rw [hrev_jumps, hy.2.2]⟩
      have htot : ∀ j : Fin m,
          (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 0 ∧ zeros x = w' ∧ jumps x = 2 * r + 1)).card +
          (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 1 ∧ zeros x = w' ∧ jumps x = 2 * r + 1)).card =
          (𝒞.filter           (fun x : Fin m → Fin 2 => zeros x = w' ∧ jumps x = 2 * r + 1)).card := by
        intro j
        have hdisj : Disjoint
            (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 0 ∧ zeros x = w' ∧ jumps x = 2 * r + 1))
            (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 1 ∧ zeros x = w' ∧ jumps x = 2 * r + 1)) := by
          rw [𝒪                     ]; intro x _ h1 h2; exact absurd (h1.1.symm.trans h2.1) (by decide)
        rw [← 𝒦                             hdisj]
        congr 1; ext x
        simp only [𝒷               , 𝒜                , 𝒢              , true_and]
        have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        rcases h01 (x j) with h | h <;> simp [h]
      have hhalf := odd_jumps_le_half_aux (r := r) hm i hw'
      have ht1 := htot i
      have ht0 := htot ⟨0, hm⟩
      omega
    -- Complement relation: `N m k (m - w') j + N m k w' j = total(w')` independent of `j`
    have hcomp_sum : ∀ (w' : ℕ) (j : Fin m), w' ≤ m →
        N m (2 * r + 1) (m - w') j + N m (2 * r + 1) w' j =
        (𝒞.filter           (fun x : Fin m → Fin 2 => zeros x = w' ∧ jumps x ≤ 2 * r + 1)).card := by
      intro w' j hw'
      have hcomp : N m (2 * r + 1) (m - w') j =
          (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 1 ∧ zeros x = w' ∧ jumps x ≤ 2 * r + 1)).card := by
        unfold N
        refine 𝒬               (fun x _ => fun t => 1 - x t) ?_ ?_ ?_
        · intro x hx
          simp only [𝒜                , 𝒢              , true_and] at hx ⊢
          have hz := complement_zeros x
          exact ⟨by rw [hx.1]; rfl, by omega, by rw [complement_jumps]; exact hx.2.2⟩
        · intro x _ y _ hEq
          have := congrArg (fun z : Fin m → Fin 2 => fun t => 1 - z t) hEq
          simpa only [complement_invol] using this
        · intro y hy
          refine ⟨fun t => 1 - y t, ?_, complement_invol y⟩
          simp only [𝒜                , 𝒢              , true_and] at hy ⊢
          have hz := complement_zeros y
          exact ⟨by rw [hy.1]; rfl, by omega, by rw [complement_jumps]; exact hy.2.2⟩
      rw [hcomp]
      unfold N
      have hdisj : Disjoint
          (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 1 ∧ zeros x = w' ∧ jumps x ≤ 2 * r + 1))
          (𝒞.filter           (fun x : Fin m → Fin 2 => x j = 0 ∧ zeros x = w' ∧ jumps x ≤ 2 * r + 1)) := by
        rw [𝒪                     ]; intro x _ h1 h2; exact absurd (h1.1.symm.trans h2.1) (by decide)
      rw [← 𝒦                             hdisj]
      congr 1; ext x
      simp only [𝒷               , 𝒜                , 𝒢              , true_and]
      have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (x j) with h | h <;> simp [h]
    have h1 := hle0 w hwm
    have h2 : N m (2 * r + 1) (m + 1 - w) ⟨0, hm⟩ ≤ N m (2 * r + 1) (m + 1 - w) i := by
      have h3 := hle0 (w - 1) (by omega)
      have hc1 := hcomp_sum (w - 1) i (by omega)
      have hc0 := hcomp_sum (w - 1) ⟨0, hm⟩ (by omega)
      have hsub : m - (w - 1) = m + 1 - w := by omega
      rw [hsub] at hc1 hc0
      omega
    have hsym := N_zero_odd_symm hm r w hw1 (by omega)
    omega

theorem OMA.solution : OMA.R_mo_491521_R4_H1_R1.H1 := by
  classical
  intro n k d y hdn hy2 ⟨i, j, hij, hyi, hyj⟩
  have hne_ij : i ≠ j := by intro h; have := congrArg Fin.val h; omega
  have hy_zero : ∀ t : Fin n, y t = 0 ↔ t = i ∨ t = j := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ 𝒞.filter           (fun t : Fin n => y t = 0) := by
      intro t ht
      simp only [𝒰                , 𝒿                   , 𝒜                , 𝒢              ,
        true_and] at ht ⊢
      rcases ht with rfl | rfl <;> assumption
    have hcard : ({i, j} : Finset (Fin n)).card = (𝒞.filter           (fun t : Fin n => y t = 0)).card := by
      rw [𝓛                hne_ij, ← zeros, ← hammingDist_one_eq_zeros, hy2]
    have hEq := 𝔊                              hsub (le_of_eq hcard.symm)
    intro t
    have := 𝔉.mp              hEq t
    simpa only [𝒰                , 𝒿                   , 𝒜                , 𝒢              ,
      true_and] using this.symm
  -- Relate `hammingDist x y` and `zeros x` via `x i` and `x j`
  have hdist : ∀ x : Fin n → Fin 2,
      hammingDist x y + (if x i = 0 then 1 else 0) + (if x j = 0 then 1 else 0) =
      zeros x + (if x i = 1 then 1 else 0) + (if x j = 1 then 1 else 0) := by
    intro x
    let outside := (𝒞           : Finset (Fin n)).erase i |>.erase j
    have hi_not : i ∉ outside := by simp [outside]
    have hj_not : j ∉ outside := by simp [outside]
    have hpart_univ : 𝒞           = insert i (insert j outside) := by
      ext t; simp only [𝒢              , 𝒰                , 𝓴               , outside, true_iff]
      tauto
    have hsum_eq : ∀ (P : Fin n → Prop) [DecidablePred P],
        (𝒞.filter           P).card =
        (if P i then 1 else 0) + (if P j then 1 else 0) + (outside.filter P).card := by
      intro P _
      rw [hpart_univ, 𝓔                   , 𝓔                   ]
      have h2 : j ∉ outside.filter P := by simp [hj_not]
      have hi1 : i ∉ insert j (outside.filter P) := by simp [hi_not, hne_ij]
      have hi2 : i ∉ outside.filter P := by simp [hi_not]
      by_cases hPj : P j <;> by_cases hPi : P i <;>
        simp [hPj, hPi, 𝓉                           , h2, hi1, hi2] <;> omega
    have hout : outside.filter (fun t => x t ≠ y t) = outside.filter (fun t => x t = 0) := by
      ext t
      simp only [𝒜                , 𝓴               , outside]
      constructor
      · rintro ⟨⟨htj, hti, _⟩, hne⟩
        refine ⟨⟨htj, hti, 𝒢               _⟩, ?_⟩
        have hyt1 : y t = 1 := by
          have hnot0 : y t ≠ 0 := by intro h; rcases (hy_zero t).mp h with rfl | rfl <;> contradiction
          exact (show ∀ a : Fin 2, a ≠ 0 → a = 1 by decide) _ hnot0
        rw [hyt1] at hne
        exact (show ∀ a : Fin 2, a ≠ 1 → a = 0 by decide) _ hne
      · rintro ⟨⟨htj, hti, _⟩, hx0⟩
        refine ⟨⟨htj, hti, 𝒢               _⟩, ?_⟩
        have hyt1 : y t = 1 := by
          have hnot0 : y t ≠ 0 := by intro h; rcases (hy_zero t).mp h with rfl | rfl <;> contradiction
          exact (show ∀ a : Fin 2, a ≠ 0 → a = 1 by decide) _ hnot0
        rw [hx0, hyt1]; decide
    unfold hammingDist zeros
    rw [hsum_eq (fun t => x t ≠ y t), hsum_eq (fun t => x t = 0), hout, hyi, hyj]
    have h01 : ∀ a : Fin 2,
        (if a ≠ 0 then 1 else 0) + (if a = 0 then 1 else 0) =
        (if a = 0 then 1 else 0) + (if a = 1 then 1 else 0) := by decide
    have hi' := h01 (x i)
    have hj' := h01 (x j)
    omega
  -- Reduce `volume n k d y ≤ volume n k d 1` to `(Sy \ S1).card ≤ (S1 \ Sy).card`
  let Sy := 𝒞.filter           (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d)
  let S1 := 𝒞.filter           (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
  change Sy.card ≤ S1.card
  suffices hdiff : (Sy \ S1).card ≤ (S1 \ Sy).card by
    have h1 := 𝓚                                Sy S1
    have h2 := 𝓚                                S1 Sy
    rw [𝔇                ] at h2
    omega
  -- Characterize `Sy \ S1` and `S1 \ Sy`
  have hSyS1 : Sy \ S1 =
      𝒞.filter           (fun x : Fin n → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ (zeros x = d + 1 ∨ zeros x = d + 2)) := by
    ext x
    simp only [𝓲               , 𝒜                , 𝒢              , true_and, Sy, S1,
      hammingDist_one_eq_zeros]
    have hd := hdist x
    have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases h01 (x i) with hi0 | hi1 <;> rcases h01 (x j) with hj0 | hj1
    · simp only [hi0, hj0, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide] at hd
      simp only [hi0, hj0, true_and]; omega
    · simp only [hi0, hj1, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] at hd
      simp only [hi0, hj1, show (1 : Fin 2) ≠ 0 by decide, false_and, and_false, iff_false]; omega
    · simp only [hi1, hj0, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] at hd
      simp only [hi1, hj0, show (1 : Fin 2) ≠ 0 by decide, false_and, and_false, iff_false]; omega
    · simp only [hi1, hj1, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hd
      simp only [hi1, hj1, show (1 : Fin 2) ≠ 0 by decide, false_and, and_false, iff_false]; omega
  have hS1Sy : (S1 \ Sy).card =
      (𝒞.filter           (fun x : Fin n → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ (zeros x = n + 1 - d ∨ zeros x = n - d))).card := by
    have hchar : S1 \ Sy =
        𝒞.filter           (fun x : Fin n → Fin 2 =>
          jumps x ≤ k ∧ x i = 1 ∧ x j = 1 ∧ (zeros x + 1 = d ∨ zeros x = d)) := by
      ext x
      simp only [𝓲               , 𝒜                , 𝒢              , true_and, Sy, S1,
        hammingDist_one_eq_zeros]
      have hd := hdist x
      have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (x i) with hi0 | hi1 <;> rcases h01 (x j) with hj0 | hj1
      · simp only [hi0, hj0, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide] at hd
        simp only [hi0, hj0, show (0 : Fin 2) ≠ 1 by decide, false_and, and_false, iff_false]; omega
      · simp only [hi0, hj1, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] at hd
        simp only [hi0, hj1, show (0 : Fin 2) ≠ 1 by decide, false_and, and_false, iff_false]; omega
      · simp only [hi1, hj0, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] at hd
        simp only [hi1, hj0, show (0 : Fin 2) ≠ 1 by decide, false_and, and_false, iff_false]; omega
      · simp only [hi1, hj1, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hd
        simp only [hi1, hj1, true_and]; omega
    rw [hchar]
    refine 𝒬               (fun x _ => fun t => 1 - x t) ?_ ?_ ?_
    · intro x hx
      simp only [𝒜                , 𝒢              , true_and] at hx ⊢
      have hz := complement_zeros x
      refine ⟨by rw [complement_jumps]; exact hx.1, by rw [hx.2.1]; rfl, by rw [hx.2.2.1]; rfl, ?_⟩
      rcases hx.2.2.2 with h | h <;> [left; right] <;> omega
    · intro x _ z _ hEq
      have := congrArg (fun u : Fin n → Fin 2 => fun t => 1 - u t) hEq
      simpa only [complement_invol] using this
    · intro z hz
      refine ⟨fun t => 1 - z t, ?_, complement_invol z⟩
      simp only [𝒜                , 𝒢              , true_and] at hz ⊢
      have hz' := complement_zeros z
      have hge2 : 2 ≤ zeros z := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ 𝒞.filter           (fun t : Fin n => z t = 0) := by
          intro t ht; simp only [𝒰                , 𝒿                   , 𝒜                ,
            𝒢              , true_and] at ht ⊢
          rcases ht with rfl | rfl; exact hz.2.1; exact hz.2.2.1
        have := 𝓮                   hsub
        rw [𝓛                hne_ij] at this
        exact this
      have hle_n : zeros z ≤ n := by omega
      refine ⟨by rw [complement_jumps]; exact hz.1, by rw [hz.2.1]; rfl, by rw [hz.2.2.1]; rfl, ?_⟩
      rcases hz.2.2.2 with h | h
      · by_cases hd0 : d = 0
        · omega
        · left; omega
      · right; omega
  rw [hSyS1, hS1Sy]
  -- Collapse adjacent zeros `(i, j)` in length `n = m + 1` to single zero at `i'` in length `m`!
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let i' : Fin m := ⟨i.val, by omega⟩
  have hj_eq : j = i'.succ := Fin.ext (by simp [i', hij])
  have hi_eq : i = i'.castSucc := Fin.ext rfl
  have hcollapse : ∀ w : ℕ, 1 ≤ w →
      (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = w + 1)).card =
      N m k w i' := by
    intro w _
    unfold N
    let f (x : Fin (m + 1) → Fin 2) : Fin m → Fin 2 := fun t => x (i'.succ.succAbove t)
    have hf_zeros : ∀ x, x i = 0 → x j = 0 → zeros x = zeros (f x) + 1 := by
      intro x _ hxj
      unfold zeros
      have hmap : 𝒞.filter           (fun t : Fin (m + 1) => x t = 0) =
          insert j ((𝒞.filter           (fun t : Fin m => f x t = 0)).map (Fin.succAboveEmb i'.succ)) := by
        ext t
        simp only [𝒜                , 𝒰                , 𝓓             , 𝒢              , true_and,
          Fin.succAboveEmb_apply]
        by_cases htj : t = j
        · subst htj; simp [hxj]
        · have hne' : t ≠ i'.succ := by rwa [← hj_eq]
          obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne'
          simp [htj, f, Fin.succAbove_right_injective.eq_iff]
      have hnotmem : j ∉ (𝒞.filter           (fun t : Fin m => f x t = 0)).map (Fin.succAboveEmb i'.succ) := by
        simp [hj_eq, Fin.succAbove_ne]
      rw [hmap, 𝓉                            hnotmem, 𝓐              ]
    have hf_jumps : ∀ x, x i = 0 → x j = 0 → jumps x = jumps (f x) := by
      intro x hxi hxj
      rw [jumps_eq_card_lt, jumps_eq_card_lt]
      refine 𝒬               (fun t ht =>
          if hlt : t.val < i.val then ⟨t.val, by omega⟩
          else ⟨t.val - 1, by have := (𝒜.mp                 ht).2.choose; omega⟩) ?_ ?_ ?_
      · intro t ht
        simp only [𝒜                , 𝒢              , true_and] at ht ⊢
        rcases ht with ⟨ht1, hne⟩
        have hti : t ≠ i := by
          rintro rfl
          have : (⟨t.val + 1, ht1⟩ : Fin (m + 1)) = j := Fin.ext hij.symm
          rw [this, hxi, hxj] at hne; exact hne rfl
        split_ifs with hlt
        · refine ⟨by dsimp; omega, ?_⟩
          dsimp [f]
          have h1 : i'.succ.succAbove ⟨t.val, by omega⟩ = t := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [i']; omega))]; exact Fin.ext rfl
          have h2 : i'.succ.succAbove ⟨t.val + 1, by omega⟩ = ⟨t.val + 1, ht1⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [i']; omega))]; exact Fin.ext rfl
          rwa [h1, h2]
        · have ht_gt : i.val < t.val := by
            have := Fin.val_ne_of_ne hti; omega
          refine ⟨by dsimp; omega, ?_⟩
          dsimp [f]
          have h1 : i'.succ.succAbove ⟨t.val - 1, by omega⟩ =
              if t.val = i.val + 1 then i else t := by
            by_cases heq : t.val = i.val + 1
            · rw [if_pos heq, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [i']; omega))]
              exact Fin.ext (by dsimp; omega)
            · rw [if_neg heq, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [i']; omega))]
              exact Fin.ext (by dsimp; omega)
          have h2 : i'.succ.succAbove ⟨t.val - 1 + 1, by omega⟩ = ⟨t.val + 1, ht1⟩ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [i']; omega))]
            exact Fin.ext (by dsimp; omega)
          rw [h1, h2]
          split_ifs with heq
          · have ht_eq_j : t = j := Fin.ext (by omega)
            have hxt : x t = x j := congrArg x ht_eq_j
            rw [hxt, hxj] at hne; rwa [hxi]
          · exact hne
      · intro a ha b hb hEq
        simp only [𝒜                , 𝒢              , true_and] at ha hb
        have hai : a ≠ i := by
          rintro rfl; rcases ha with ⟨h1, hne⟩
          have : (⟨a.val + 1, h1⟩ : Fin (m + 1)) = j := Fin.ext hij.symm
          rw [this, hxi, hxj] at hne; exact hne rfl
        have hbi : b ≠ i := by
          rintro rfl; rcases hb with ⟨h1, hne⟩
          have : (⟨b.val + 1, h1⟩ : Fin (m + 1)) = j := Fin.ext hij.symm
          rw [this, hxi, hxj] at hne; exact hne rfl
        have := congrArg Fin.val hEq
        have ha' := Fin.val_ne_of_ne hai
        have hb' := Fin.val_ne_of_ne hbi
        split_ifs at this <;> exact Fin.ext (by dsimp at this; omega)
      · intro u hu
        simp only [𝒜                , 𝒢              , true_and] at hu
        rcases hu with ⟨hu1, hne⟩
        by_cases hlt : u.val < i.val
        · refine ⟨⟨u.val, by omega⟩, ?_, by simp [hlt]⟩
          simp only [𝒜                , 𝒢              , true_and]
          refine ⟨by omega, ?_⟩
          dsimp [f] at hne
          have h1 : i'.succ.succAbove u = ⟨u.val, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [i']; omega))]; exact Fin.ext rfl
          have h2 : i'.succ.succAbove ⟨u.val + 1, hu1⟩ = ⟨u.val + 1, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [i']; omega))]; exact Fin.ext rfl
          rwa [h1, h2] at hne
        · refine ⟨⟨u.val + 1, by omega⟩, ?_, by simp [show ¬ (u.val + 1 < i.val) by omega]⟩
          simp only [𝒜                , 𝒢              , true_and]
          refine ⟨by omega, ?_⟩
          dsimp [f] at hne
          have h2 : i'.succ.succAbove ⟨u.val + 1, hu1⟩ = ⟨u.val + 2, by omega⟩ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [i']; omega))]; exact Fin.ext rfl
          by_cases heq : u.val = i.val
          · have h1 : i'.succ.succAbove u = i := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [i']; omega))]; exact Fin.ext heq
            rw [h1, h2, hxi] at hne
            have hj1 : (⟨u.val + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
            have hj2 : (⟨u.val + 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨u.val + 2, by omega⟩ := Fin.ext rfl
            rw [congrArg x hj1, congrArg x hj2, hxj]; exact hne
          · have h1 : i'.succ.succAbove u = ⟨u.val + 1, by omega⟩ := by
              rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [i']; omega))]; exact Fin.ext rfl
            rwa [h1, h2] at hne
    refine 𝒬               (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      simp only [𝒜                , 𝒢              , true_and] at hx ⊢
      have hfi' : f x i' = x i := by
        dsimp [f]; rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [i']; omega))]; exact congrArg x hi_eq.symm
      have hz := hf_zeros x hx.2.1 hx.2.2.1
      have hj' := hf_jumps x hx.2.1 hx.2.2.1
      exact ⟨by rw [hfi', hx.2.1], by omega, by rw [← hj']; exact hx.1⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [𝒜                , 𝒢              , true_and] at hx₁ hx₂
      funext t
      by_cases htj : t = j
      · subst htj; exact hx₁.2.2.1.trans hx₂.2.2.1.symm
      · have hne' : t ≠ i'.succ := by rwa [← hj_eq]
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne'
        exact congrFun hEq u
    · intro z hz
      simp only [𝒜                , 𝒢              , true_and] at hz
      let x : Fin (m + 1) → Fin 2 := i'.succ.insertNth 0 z
      have hfx : f x = z := by funext u; simp [f, x]
      have hxj : x j = 0 := by rw [hj_eq]; simp [x]
      have hxi : x i = 0 := by
        have h1 : i = i'.succ.succAbove i' := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [i']; omega))]; exact hi_eq
        rw [h1]; dsimp [x]; rw [Fin.insertNth_apply_succAbove]; exact hz.1
      refine ⟨x, ?_, hfx⟩
      simp only [𝒜                , 𝒢              , true_and]
      have hzv := hf_zeros x hxi hxj
      have hjv := hf_jumps x hxi hxj
      rw [hfx] at hzv hjv
      exact ⟨by rw [hjv]; exact hz.2.2, hxi, hxj, by omega⟩
  -- Split the two weights `d + 1` and `d + 2` (disjoint!) and apply `single_zero_le` to each!
  have hsplit2 : ∀ (w₁ w₂ : ℕ), w₁ ≠ w₂ →
      (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ (zeros x = w₁ ∨ zeros x = w₂))).card =
      (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = w₁)).card +
      (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = w₂)).card := by
    intro w₁ w₂ hne
    have hdisj : Disjoint
        (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 => jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = w₁))
        (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 => jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = w₂)) := by
      rw [𝒪                     ]; intro x _ h1 h2; exact hne (h1.2.2.2.symm.trans h2.2.2.2)
    rw [← 𝒦                             hdisj]
    congr 1; ext x; simp only [𝒷               , 𝒜                , 𝒢              , true_and]; tauto
  rw [hsplit2 (d + 1) (d + 2) (by omega), hsplit2 (m + 1 + 1 - d) (m + 1 - d) (by omega)]
  have hpart2 :
      (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = d + 2)).card ≤
      (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = m + 1 - d)).card := by
    rw [show d + 2 = (d + 1) + 1 by omega, show m + 1 - d = (m + 1 - (d + 1)) + 1 by omega,
        hcollapse (d + 1) (by omega), hcollapse (m + 1 - (d + 1)) (by omega)]
    exact single_zero_le m k (d + 1) i' (by omega) (by omega)
  have hpart1 :
      (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = d + 1)).card ≤
      (𝒞.filter           (fun x : Fin (m + 1) → Fin 2 =>
        jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = m + 1 + 1 - d)).card := by
    by_cases hd0 : d = 0
    · subst hd0
      have hemp : 𝒞.filter           (fun x : Fin (m + 1) → Fin 2 =>
          jumps x ≤ k ∧ x i = 0 ∧ x j = 0 ∧ zeros x = 0 + 1) = ∅ := by
        ext x; simp only [𝒜                , 𝒢              , true_and, 𝒽                  , iff_false]
        rintro ⟨_, hxi, hxj, hz⟩
        have hsub : ({i, j} : Finset (Fin (m + 1))) ⊆ 𝒞.filter           (fun t => x t = 0) := by
          intro t ht; simp only [𝒰                , 𝒿                   , 𝒜                ,
            𝒢              , true_and] at ht ⊢
          rcases ht with rfl | rfl <;> assumption
        have := 𝓮                   hsub
        rw [𝓛                hne_ij] at this
        change 2 ≤ zeros x at this
        omega
      rw [hemp, 𝓃                ]; exact 𝒻           _
    · rw [show m + 1 + 1 - d = (m + 1 - d) + 1 by omega,
          hcollapse d (by omega), hcollapse (m + 1 - d) (by omega)]
      exact single_zero_le m k d i' (by omega) (by omega)
  omega
