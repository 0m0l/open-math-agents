import OMAStatements.S_oeis_a263135
import Mathlib
open Finset renaming mem_filter → 𝒜,mem_sdiff → 𝒞,card_pos → 𝒢,mem_singleton → 𝒥,Icc → 𝒩,mem_product → 𝒪,mem_image → 𝒬,mem_Icc → 𝒯,card_le_card → 𝒰,mem_erase → 𝒱,card_erase_of_mem → 𝒲,mem_coe → 𝒳,card_union_of_disjoint → 𝒴,card_le_card_of_injOn → 𝒵,min'_le → 𝒶,le_max' → 𝒷,mem_insert → 𝒹,mem_union → 𝒻,max'_mem → 𝒽,mem_image_of_mem → 𝒾,disjoint_filter → 𝓀,sum_congr → 𝓂,mem_union_left → 𝓇,card_image_of_injective → 𝓈,filter_insert → 𝓉,disjoint_left → 𝓊,min'_mem → 𝓌,card_bij → 𝓍,card_eq_one → 𝓐,mem_union_right → 𝓔,card_singleton → 𝓗,card_insert_le → 𝓘,card_eq_zero → 𝓜,card_sdiff_add_card_eq_card → 𝓢,sum_insert → 𝓥,sum_union → 𝓨,card_insert_of_notMem → 𝓩,filter_singleton → 𝓬,card_union_le → 𝓭,sum_bij → 𝓵,ssubset_iff_of_subset → 𝓶,mem_toList → 𝓷,mem_biUnion → 𝓸,max'_le → 𝓹,le_min' → 𝓺,card_lt_card → 𝓻,card_biUnion → 𝓼
open Int renaming not_even_iff_odd → 𝒦,card_Icc → 𝓙,floor_eq_iff → 𝓰,ceil_eq_iff → 𝓱,ofNat_sub → 𝓲
open List renaming mem_append → 𝒸,cons_ne_nil → 𝒿,pairwise_mergeSort → 𝓁,getLast_mem → 𝓃,nodup_append → 𝓅,Disjoint → 𝓋,getLast_append_of_ne_nil → 𝓎,pairwise_cons → 𝓑,head_append_of_ne_nil → 𝓒,getLast_cons → 𝓓,mem_append_right → 𝓚,mem_append_left → 𝓛,head_mem → 𝓣,append_assoc → 𝓧,nodup_cons → 𝓪,head_cons → 𝓫,toFinset_card_of_nodup → 𝓿,pairwise_append → 𝔀,nil_append → 𝔁,mergeSort_perm → 𝔂,mem_toFinset → 𝔃,mem_mergeSort → 𝔄,length_cons → 𝔅,cons_append → 𝔇,append_nil → 𝔈
open Nat renaming sqrt → 𝓆,pow_le_pow_left → 𝓏,succ_eq_add_one → 𝓮,lt_succ_sqrt → 𝓯,sqrt_le → 𝓳
open Real renaming sqrt_sq → 𝓖,sqrt → 𝓠,sqrt_lt_sqrt → 𝓦,sqrt_le_sqrt → 𝓽,sqrt_div → 𝓾


/-!
# Proof of OEIS A263135

We prove the conjecture `a (2 * n) - A047932 n = A216256 n` for all `n > 0`.

Outline:
1. Algebraic identity: for `n > 0` and `m = Nat.sqrt (3 * n - 1) + 1` (the ceiling of `sqrt (3 * n)`),
   we show `A047932 n + A216256 n = 3 * n - m`.
2. Upper bound (honeycomb edge-isoperimetric inequality): for every finite `S : Finset (ℤ × ℤ)`,
   `6 * S.card ≤ (3 * S.card - 2 * edges S) ^ 2`.
   Projecting `S` onto the three honeycomb zigzag families gives three finite sets `A, B, C ⊂ ℤ`
   with `A.card + B.card + C.card ≤ 3 * S.card - 2 * edges S` and `S.card ≤ M (1 - A) B C`,
   where `M X Y Z` counts triples `(x, y, z) ∈ X × Y × Z` with `x + y + z ∈ {0, 1}`.
   We prove `6 * M X Y Z ≤ (X.card + Y.card + Z.card) ^ 2` by peeling `min` and `max` from each
   of `X, Y, Z`, bounding each plane boundary `|B_0| ≤ X.card + Y.card + Z.card - 3` via cyclic
   total variation of coordinate ranks around the six boundary arcs.
   For `S.card = 2 * n`, this yields `edges S ≤ 3 * n - m`.
3. Lower bound: for every `m ≥ 2`, an explicit brick-wall box `B_m` has `|B_m| = 2 * (m ^ 2 / 3)`
   and `2 * edges B_m ≥ 3 * |B_m| - 2 * m`. A universal two-vertex peeling lemma removes pairs of
   vertices from any finite set of size at least 2 while losing at most 3 edges per pair,
   reducing `B_m` to a `2 * n`-vertex set with at least `3 * n - m` edges.
-/

namespace OMA.A263135Proof

open OMA.S_oeis_a263135

/-! ### Part 1: Closed-form identity -/

private lemma formula_sum (n m : ℕ) (hn : 0 < n)
    (hm1 : (m - 1) ^ 2 < 3 * n) (hm2 : 3 * n ≤ m ^ 2) :
    A047932 n + A216256 n = 3 * (n : ℤ) - (m : ℤ) := by
  have hm_pos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0; omega
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have h12_nonneg : (0 : ℝ) ≤ 12 * (n : ℝ) - 3 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsqrt_eq : 𝓠         (3 * (n : ℝ) - 3 / 4) = 𝓠         (12 * (n : ℝ) - 3) / 2 := by
    have h1 : 3 * (n : ℝ) - 3 / 4 = (12 * (n : ℝ) - 3) / 4 := by ring
    rw [h1, 𝓾             h12_nonneg, show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓖            (by norm_num)]
  have hlow_int : (2 * (m : ℤ) - 2) ^ 2 < 12 * (n : ℤ) - 3 := by
    have h1 : ((m : ℤ) - 1) ^ 2 < 3 * (n : ℤ) := by
      have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := 𝓲             hm_pos
      have h2 : ((m - 1) ^ 2 : ℤ) < (3 * n : ℤ) := by exact_mod_cast hm1
      rw [← this]; exact_mod_cast hm1
    nlinarith
  have hhigh_int : 12 * (n : ℤ) - 3 < (2 * (m : ℤ)) ^ 2 := by
    have h2 : 3 * (n : ℤ) ≤ (m : ℤ) ^ 2 := by exact_mod_cast hm2
    nlinarith
  have hlow_real : (2 * (m : ℝ) - 2) < 𝓠         (12 * (n : ℝ) - 3) := by
    rw [← 𝓖            (show (0 : ℝ) ≤ 2 * (m : ℝ) - 2 by linarith)]
    apply 𝓦                 (by nlinarith)
    exact_mod_cast hlow_int
  have hhigh_real : 𝓠         (12 * (n : ℝ) - 3) < 2 * (m : ℝ) := by
    rw [← 𝓖            (show (0 : ℝ) ≤ 2 * (m : ℝ) by linarith)]
    apply 𝓦                 h12_nonneg
    exact_mod_cast hhigh_int
  by_cases hmid : 12 * (n : ℤ) - 3 ≤ (2 * (m : ℤ) - 1) ^ 2
  · have hmid_real : 𝓠         (12 * (n : ℝ) - 3) ≤ 2 * (m : ℝ) - 1 := by
      rw [← 𝓖            (show (0 : ℝ) ≤ 2 * (m : ℝ) - 1 by linarith)]
      apply 𝓽                
      exact_mod_cast hmid
    have hA1 : A047932 n = 3 * (n : ℤ) - (2 * (m : ℤ) - 1) := by
      unfold A047932
      rw [𝓰               ]
      push_cast
      constructor <;> linarith
    have hA2 : A216256 n = (m : ℤ) - 1 := by
      unfold A216256
      rw [hsqrt_eq, 𝓱              ]
      push_cast
      constructor <;> linarith
    omega
  · push Not at hmid
    have hmid_real : 2 * (m : ℝ) - 1 < 𝓠         (12 * (n : ℝ) - 3) := by
      rw [← 𝓖            (show (0 : ℝ) ≤ 2 * (m : ℝ) - 1 by linarith)]
      apply 𝓦                 (by nlinarith)
      exact_mod_cast hmid
    have hA1 : A047932 n = 3 * (n : ℤ) - 2 * (m : ℤ) := by
      unfold A047932
      rw [𝓰               ]
      push_cast
      constructor <;> linarith
    have hA2 : A216256 n = (m : ℤ) := by
      unfold A216256
      rw [hsqrt_eq, 𝓱              ]
      push_cast
      constructor <;> linarith
    omega

/-! ### Part 2a: Cyclic total variation of unimodal lists -/

private def pathVar {α : Type*} (f : α → ℤ) : List α → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: t => |f b - f a| + pathVar f (b :: t)

private def cyclicVar {α : Type*} (f : α → ℤ) : List α → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: t =>
      pathVar f (a :: b :: t) + |f a - f ((a :: b :: t).getLast (𝒿                _ _))|

private lemma pathVar_mono {α : Type*} (f : α → ℤ) :
    ∀ (l : List α) (hl : l ≠ []), l.Pairwise (fun x y => f x ≤ f y) →
      pathVar f l = f (l.getLast hl) - f (l.head hl)
  | [], hl, _ => absurd rfl hl
  | [a], _, _ => by simp [pathVar]
  | a :: b :: t, _, hpw => by
      have hab : f a ≤ f b := (𝓑.mp                  hpw).1 b (by simp)
      have hpw' : (b :: t).Pairwise (fun x y => f x ≤ f y) := (𝓑.mp                  hpw).2
      have ih := pathVar_mono f (b :: t) (𝒿                b t) hpw'
      simp only [pathVar, 𝓫             , 𝓓                 (𝒿                b t)] at ih ⊢
      rw [ih, abs_of_nonneg (by linarith)]
      ring

private lemma pathVar_anti {α : Type*} (f : α → ℤ) :
    ∀ (l : List α) (hl : l ≠ []), l.Pairwise (fun x y => f y ≤ f x) →
      pathVar f l = f (l.head hl) - f (l.getLast hl)
  | [], hl, _ => absurd rfl hl
  | [a], _, _ => by simp [pathVar]
  | a :: b :: t, _, hpw => by
      have hab : f b ≤ f a := (𝓑.mp                  hpw).1 b (by simp)
      have hpw' : (b :: t).Pairwise (fun x y => f y ≤ f x) := (𝓑.mp                  hpw).2
      have ih := pathVar_anti f (b :: t) (𝒿                b t) hpw'
      simp only [pathVar, 𝓫             , 𝓓                 (𝒿                b t)] at ih ⊢
      rw [ih, abs_of_nonpos (by linarith)]
      ring

private lemma pathVar_append {α : Type*} (f : α → ℤ) :
    ∀ (l1 l2 : List α) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
      pathVar f (l1 ++ l2) =
        pathVar f l1 + |f (l2.head h2) - f (l1.getLast h1)| + pathVar f l2
  | [], _, h1, _ => absurd rfl h1
  | [a], b :: t, _, _ => by simp [pathVar]
  | a :: c :: t1, l2, _, h2 => by
      have ih := pathVar_append f (c :: t1) l2 (𝒿                c t1) h2
      have hne : (c :: t1) ++ l2 ≠ [] := by simp
      simp only [𝔇               , pathVar, 𝓓                 (𝒿                c t1)] at ih ⊢
      linarith

private lemma cyclicVar_eq_pathVar_add {α : Type*} (f : α → ℤ) :
    ∀ (l : List α) (hl : l ≠ []),
      cyclicVar f l = pathVar f l + |f (l.head hl) - f (l.getLast hl)|
  | [], hl => absurd rfl hl
  | [a], _ => by simp [cyclicVar, pathVar]
  | a :: b :: t, _ => by simp [cyclicVar]

private lemma cyclicVar_append_comm {α : Type*} (f : α → ℤ) (l1 l2 : List α) :
    cyclicVar f (l1 ++ l2) = cyclicVar f (l2 ++ l1) := by
  by_cases h1 : l1 = []
  · subst h1; simp
  by_cases h2 : l2 = []
  · subst h2; simp
  have h12 : l1 ++ l2 ≠ [] := by simp [h1]
  have h21 : l2 ++ l1 ≠ [] := by simp [h2]
  rw [cyclicVar_eq_pathVar_add f (l1 ++ l2) h12, cyclicVar_eq_pathVar_add f (l2 ++ l1) h21]
  rw [pathVar_append f l1 l2 h1 h2, pathVar_append f l2 l1 h2 h1]
  rw [𝓒                          h1, 𝓎                             _ h2]
  rw [𝓒                          h2, 𝓎                             _ h1]
  rw [abs_sub_comm (f (l1.head h1)) (f (l2.getLast h2))]
  rw [abs_sub_comm (f (l2.head h2)) (f (l1.getLast h1))]
  ring

private lemma cyclicVar_unimodal_le {α : Type*} (f : α → ℤ) (M : ℤ) (hM : 0 ≤ M)
    (l1 l2 : List α)
    (h1 : l1.Pairwise (fun x y => f x ≤ f y))
    (h2 : l2.Pairwise (fun x y => f y ≤ f x))
    (hb : ∀ x ∈ l1 ++ l2, 0 ≤ f x ∧ f x ≤ M) :
    cyclicVar f (l1 ++ l2) ≤ 2 * M := by
  by_cases hl1 : l1 = []
  · subst hl1
    simp only [𝔁              ] at hb ⊢
    by_cases hl2 : l2 = []
    · subst hl2; simp [cyclicVar]; linarith
    · rw [cyclicVar_eq_pathVar_add f l2 hl2, pathVar_anti f l2 hl2 h2]
      have hhead := hb (l2.head hl2) (𝓣             hl2)
      have hlast := hb (l2.getLast hl2) (𝓃                hl2)
      cases le_total (f (l2.head hl2)) (f (l2.getLast hl2)) with
      | inl h => rw [abs_of_nonpos (by linarith)]; linarith
      | inr h => rw [abs_of_nonneg (by linarith)]; linarith
  by_cases hl2 : l2 = []
  · subst hl2
    simp only [𝔈              ] at hb ⊢
    rw [cyclicVar_eq_pathVar_add f l1 hl1, pathVar_mono f l1 hl1 h1]
    have hhead := hb (l1.head hl1) (𝓣             hl1)
    have hlast := hb (l1.getLast hl1) (𝓃                hl1)
    cases le_total (f (l1.head hl1)) (f (l1.getLast hl1)) with
    | inl h => rw [abs_of_nonpos (by linarith)]; linarith
    | inr h => rw [abs_of_nonneg (by linarith)]; linarith
  have h12 : l1 ++ l2 ≠ [] := by simp [hl1]
  rw [cyclicVar_eq_pathVar_add f (l1 ++ l2) h12, pathVar_append f l1 l2 hl1 hl2]
  rw [pathVar_mono f l1 hl1 h1, pathVar_anti f l2 hl2 h2]
  rw [𝓒                          hl1, 𝓎                             _ hl2]
  have hu := hb (l1.head hl1) (𝓛                    l2 (𝓣             hl1))
  have hv := hb (l1.getLast hl1) (𝓛                    l2 (𝓃                hl1))
  have hw := hb (l2.head hl2) (𝓚                     l1 (𝓣             hl2))
  have ht := hb (l2.getLast hl2) (𝓚                     l1 (𝓃                hl2))
  cases le_total (f (l2.head hl2)) (f (l1.getLast hl1)) with
  | inl hvw =>
    rw [abs_of_nonpos (by linarith)]
    cases le_total (f (l1.head hl1)) (f (l2.getLast hl2)) with
    | inl hut => rw [abs_of_nonpos (by linarith)]; linarith
    | inr hut => rw [abs_of_nonneg (by linarith)]; linarith
  | inr hvw =>
    rw [abs_of_nonneg (by linarith)]
    cases le_total (f (l1.head hl1)) (f (l2.getLast hl2)) with
    | inl hut => rw [abs_of_nonpos (by linarith)]; linarith
    | inr hut => rw [abs_of_nonneg (by linarith)]; linarith

private lemma pathVar_sum3_ge {α : Type*} (f1 f2 f3 : α → ℤ) :
    ∀ (l : List α), l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → 2 ≤ |f1 y - f1 x| + |f2 y - f2 x| + |f3 y - f3 x|) →
      2 * ((l.length : ℤ) - 1) ≤ pathVar f1 l + pathVar f2 l + pathVar f3 l
  | [], _, _ => by simp [pathVar]
  | [_], _, _ => by simp [pathVar]
  | a :: b :: t, hnd, hstep => by
      have hab : a ≠ b := by
        intro h; subst h
        exact (𝓪.mp               hnd).1 (by simp)
      have hnd' : (b :: t).Nodup := (𝓪.mp               hnd).2
      have hstep' : ∀ x ∈ b :: t, ∀ y ∈ b :: t, x ≠ y →
          2 ≤ |f1 y - f1 x| + |f2 y - f2 x| + |f3 y - f3 x| :=
        fun x hx y hy hxy => hstep x (by simp [hx]) y (by simp [hy]) hxy
      have ih := pathVar_sum3_ge f1 f2 f3 (b :: t) hnd' hstep'
      have h1 := hstep a (by simp) b (by simp) hab
      simp only [pathVar, 𝔅               ] at ih ⊢
      push_cast at ih ⊢
      linarith

private lemma cyclicVar_sum3_ge {α : Type*} (f1 f2 f3 : α → ℤ) (l : List α)
    (hnd : l.Nodup) (hlen : 2 ≤ l.length)
    (hstep : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → 2 ≤ |f1 y - f1 x| + |f2 y - f2 x| + |f3 y - f3 x|) :
    2 * (l.length : ℤ) ≤ cyclicVar f1 l + cyclicVar f2 l + cyclicVar f3 l := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: t =>
    have hne : a :: b :: t ≠ [] := 𝒿                _ _
    rw [cyclicVar_eq_pathVar_add f1 _ hne, cyclicVar_eq_pathVar_add f2 _ hne,
        cyclicVar_eq_pathVar_add f3 _ hne]
    have hpath := pathVar_sum3_ge f1 f2 f3 (a :: b :: t) hnd hstep
    have hlast_mem : (a :: b :: t).getLast hne ∈ b :: t := by
      rw [𝓓                 (𝒿                b t)]
      exact 𝓃                (𝒿                b t)
    have hne_end : (a :: b :: t).getLast hne ≠ a := by
      intro h
      rw [h] at hlast_mem
      exact (𝓪.mp               hnd).1 hlast_mem
    have hwrap := hstep _ (𝓃                hne) a (by simp) hne_end
    simp only [𝓫             ] at hwrap ⊢
    linarith

/-! ### Part 2b: Plane-boundary cardinality bound -/

private def rankIn (S : Finset ℤ) (x : ℤ) : ℤ :=
  ((S.filter (· < x)).card : ℤ)

private lemma rankIn_nonneg (S : Finset ℤ) (x : ℤ) : 0 ≤ rankIn S x :=
  Nat.cast_nonneg _

private lemma rankIn_le_card_sub_one {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) :
    rankIn S x ≤ (S.card : ℤ) - 1 := by
  have hsub : S.filter (· < x) ⊆ S.erase x := by
    intro y hy
    simp only [𝒜                ] at hy
    exact 𝒱.mpr                ⟨ne_of_lt hy.2, hy.1⟩
  have hcard := 𝒰                   hsub
  rw [𝒲                        hx] at hcard
  have hpos : 1 ≤ S.card := 𝒢.mpr               ⟨x, hx⟩
  unfold rankIn
  omega

private lemma rankIn_strictMono {S : Finset ℤ} {x y : ℤ} (hx : x ∈ S) (hxy : x < y) :
    rankIn S x < rankIn S y := by
  unfold rankIn
  have hsub : S.filter (· < x) ⊂ S.filter (· < y) := by
    rw [𝓶                           ]
    · exact ⟨x, 𝒜.mpr                 ⟨hx, hxy⟩, by simp⟩
    · intro z hz
      simp only [𝒜                ] at hz ⊢
      exact ⟨hz.1, lt_trans hz.2 hxy⟩
  exact_mod_cast 𝓻                   hsub

private lemma rankIn_mono {S : Finset ℤ} {x y : ℤ} (hx : x ∈ S) (hxy : x ≤ y) :
    rankIn S x ≤ rankIn S y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (rankIn_strictMono hx hlt)

private lemma pairwise_append_of_le {α : Type*} {r : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.Pairwise r) (h2 : l2.Pairwise r)
    (h12 : ∀ a ∈ l1, ∀ b ∈ l2, r a b) :
    (l1 ++ l2).Pairwise r :=
  𝔀.mpr                    ⟨h1, h2, h12⟩

private lemma plane_boundary_card_le (X Y Z : Finset ℤ)
    (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card) (hZ : 2 ≤ Z.card) :
    let x0 := X.min' (𝒢.mp               (by omega))
    let x1 := X.max' (𝒢.mp               (by omega))
    let y0 := Y.min' (𝒢.mp               (by omega))
    let y1 := Y.max' (𝒢.mp               (by omega))
    let z0 := Z.min' (𝒢.mp               (by omega))
    let z1 := Z.max' (𝒢.mp               (by omega))
    ((X ×ˢ (Y ×ˢ Z)).filter fun p =>
      p.1 + p.2.1 + p.2.2 = 0 ∧
      (p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)).card
      ≤ X.card + Y.card + Z.card - 3 := by
  intro x0 x1 y0 y1 z0 z1
  set B0 := (X ×ˢ (Y ×ˢ Z)).filter fun p =>
    p.1 + p.2.1 + p.2.2 = 0 ∧
    (p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)
  by_cases hsmall : B0.card ≤ 1
  · omega
  push Not at hsmall
  have hx01 : x0 < x1 := by
    have hne : x0 ≠ x1 := by
      intro heq
      have hsub : X ⊆ {x0} := by
        intro a ha
        simp only [𝒥                   ]
        exact le_antisymm (heq ▸ 𝒷              X a ha) (𝒶              X a ha)
      have := 𝒰                   hsub
      simp at this; omega
    exact lt_of_le_of_ne (𝒶              X x1 (𝒽               X _)) hne
  have hy01 : y0 < y1 := by
    have hne : y0 ≠ y1 := by
      intro heq
      have hsub : Y ⊆ {y0} := by
        intro a ha
        simp only [𝒥                   ]
        exact le_antisymm (heq ▸ 𝒷              Y a ha) (𝒶              Y a ha)
      have := 𝒰                   hsub
      simp at this; omega
    exact lt_of_le_of_ne (𝒶              Y y1 (𝒽               Y _)) hne
  have hz01 : z0 < z1 := by
    have hne : z0 ≠ z1 := by
      intro heq
      have hsub : Z ⊆ {z0} := by
        intro a ha
        simp only [𝒥                   ]
        exact le_antisymm (heq ▸ 𝒷              Z a ha) (𝒶              Z a ha)
      have := 𝒰                   hsub
      simp at this; omega
    exact lt_of_le_of_ne (𝒶              Z z1 (𝒽               Z _)) hne
  -- Six boundary arcs covering B0
  set T1 := B0.filter fun p => p.1 = x0 ∧ p.2.1 < y1
  set T2 := B0.filter fun p => p.2.1 = y1 ∧ z0 < p.2.2
  set T3 := B0.filter fun p => p.2.2 = z0 ∧ p.1 < x1
  set T4 := B0.filter fun p => p.1 = x1 ∧ y0 < p.2.1
  set T5 := B0.filter fun p => p.2.1 = y0 ∧ p.2.2 < z1
  set T6 := B0.filter fun p => p.2.2 = z1 ∧ x0 < p.1
  -- Disjointify into S1..S6
  set S1 := T1
  set S2 := T2 \ S1
  set S3 := T3 \ (S1 ∪ S2)
  set S4 := T4 \ (S1 ∪ S2 ∪ S3)
  set S5 := T5 \ (S1 ∪ S2 ∪ S3 ∪ S4)
  set S6 := T6 \ (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5)
  -- Helper: mem of B0 gives bounds on coordinates
  have hB0_mem : ∀ p ∈ B0, p.1 ∈ X ∧ p.2.1 ∈ Y ∧ p.2.2 ∈ Z ∧ p.1 + p.2.1 + p.2.2 = 0 ∧
      x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1 ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1 := by
    intro p hp
    simp only [B0, 𝒜                , 𝒪                 ] at hp
    refine ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hp.2.1,
      𝒶              X _ hp.1.1, 𝒷              X _ hp.1.1,
      𝒶              Y _ hp.1.2.1, 𝒷              Y _ hp.1.2.1,
      𝒶              Z _ hp.1.2.2, 𝒷              Z _ hp.1.2.2⟩
  have hcover : ∀ p ∈ B0, p ∈ S1 ∨ p ∈ S2 ∨ p ∈ S3 ∨ p ∈ S4 ∨ p ∈ S5 ∨ p ∈ S6 := by
    intro p hp
    have hb := hB0_mem p hp
    have hbd : p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1 :=
      (𝒜.mp                 hp).2.2
    have hT : p ∈ T1 ∨ p ∈ T2 ∨ p ∈ T3 ∨ p ∈ T4 ∨ p ∈ T5 ∨ p ∈ T6 := by
      by_contra hnone
      simp only [T1, T2, T3, T4, T5, T6, 𝒜                , hp, true_and, not_or, not_and,
        not_lt] at hnone
      rcases hnone with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases hbd with hx | hx | hy | hy | hz | hz
      · have hy1 : p.2.1 = y1 := le_antisymm hb.2.2.2.2.2.2.2.1 (h1 hx)
        have hz0 : p.2.2 = z0 := le_antisymm (h2 hy1) hb.2.2.2.2.2.2.2.2.1
        have hx1' : p.1 = x1 := le_antisymm hb.2.2.2.2.2.1 (h3 hz0)
        omega
      · have hy0 : p.2.1 = y0 := le_antisymm (h4 hx) hb.2.2.2.2.2.2.1
        have hz1 : p.2.2 = z1 := le_antisymm hb.2.2.2.2.2.2.2.2.2 (h5 hy0)
        have hx0' : p.1 = x0 := le_antisymm (h6 hz1) hb.2.2.2.2.1
        omega
      · have hz1 : p.2.2 = z1 := le_antisymm hb.2.2.2.2.2.2.2.2.2 (h5 hy)
        have hx0' : p.1 = x0 := le_antisymm (h6 hz1) hb.2.2.2.2.1
        have hy1 : p.2.1 = y1 := le_antisymm hb.2.2.2.2.2.2.2.1 (h1 hx0')
        omega
      · have hz0 : p.2.2 = z0 := le_antisymm (h2 hy) hb.2.2.2.2.2.2.2.2.1
        have hx1' : p.1 = x1 := le_antisymm hb.2.2.2.2.2.1 (h3 hz0)
        have hy0 : p.2.1 = y0 := le_antisymm (h4 hx1') hb.2.2.2.2.2.2.1
        omega
      · have hx1' : p.1 = x1 := le_antisymm hb.2.2.2.2.2.1 (h3 hz)
        have hy0 : p.2.1 = y0 := le_antisymm (h4 hx1') hb.2.2.2.2.2.2.1
        have hz1 : p.2.2 = z1 := le_antisymm hb.2.2.2.2.2.2.2.2.2 (h5 hy0)
        omega
      · have hx0' : p.1 = x0 := le_antisymm (h6 hz) hb.2.2.2.2.1
        have hy1 : p.2.1 = y1 := le_antisymm hb.2.2.2.2.2.2.2.1 (h1 hx0')
        have hz0 : p.2.2 = z0 := le_antisymm (h2 hy1) hb.2.2.2.2.2.2.2.2.1
        omega
    by_cases m1 : p ∈ S1
    · exact Or.inl m1
    by_cases m2 : p ∈ S2
    · exact Or.inr (Or.inl m2)
    by_cases m3 : p ∈ S3
    · exact Or.inr (Or.inr (Or.inl m3))
    by_cases m4 : p ∈ S4
    · exact Or.inr (Or.inr (Or.inr (Or.inl m4)))
    by_cases m5 : p ∈ S5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m5))))
    right; right; right; right; right
    rcases hT with h | h | h | h | h | h
    · exact absurd h m1
    · exact absurd (𝒞.mpr                ⟨h, m1⟩) m2
    · exact absurd (𝒞.mpr                ⟨h, by simp [m1, m2]⟩) m3
    · exact absurd (𝒞.mpr                ⟨h, by simp [m1, m2, m3]⟩) m4
    · exact absurd (𝒞.mpr                ⟨h, by simp [m1, m2, m3, m4]⟩) m5
    · exact 𝒞.mpr                ⟨h, by simp [m1, m2, m3, m4, m5]⟩
  -- Build sorted lists for S1..S6 via mergeSort
  let L1 : List (ℤ × ℤ × ℤ) := S1.toList.mergeSort (fun p q => decide (p.2.1 ≤ q.2.1))
  let L2 : List (ℤ × ℤ × ℤ) := S2.toList.mergeSort (fun p q => decide (p.1 ≤ q.1))
  let L3 : List (ℤ × ℤ × ℤ) := S3.toList.mergeSort (fun p q => decide (p.1 ≤ q.1))
  let L4 : List (ℤ × ℤ × ℤ) := S4.toList.mergeSort (fun p q => decide (q.2.1 ≤ p.2.1))
  let L5 : List (ℤ × ℤ × ℤ) := S5.toList.mergeSort (fun p q => decide (q.1 ≤ p.1))
  let L6 : List (ℤ × ℤ × ℤ) := S6.toList.mergeSort (fun p q => decide (q.1 ≤ p.1))
  have hmem_ms : ∀ (S : Finset (ℤ × ℤ × ℤ)) (le : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → Bool) (p : ℤ × ℤ × ℤ),
      p ∈ S.toList.mergeSort le ↔ p ∈ S := fun S le p => by
    rw [𝔄                 , 𝓷                ]
  have hnodup_ms : ∀ (S : Finset (ℤ × ℤ × ℤ)) (le : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → Bool),
      (S.toList.mergeSort le).Nodup := fun S le =>
    (𝔂                   S.toList le).nodup_iff.mpr S.nodup_toList
  -- Membership lemmas
  have hS1 : ∀ p ∈ L1, p ∈ B0 ∧ p.1 = x0 := fun p hp => by
    have := (hmem_ms S1 _ p).mp hp
    have := 𝒜.mp                 this
    exact ⟨this.1, this.2.1⟩
  have hS2 : ∀ p ∈ L2, p ∈ B0 ∧ p.2.1 = y1 := fun p hp => by
    have := (hmem_ms S2 _ p).mp hp
    have := 𝒜.mp                 (𝒞.mp                this).1
    exact ⟨this.1, this.2.1⟩
  have hS3 : ∀ p ∈ L3, p ∈ B0 ∧ p.2.2 = z0 := fun p hp => by
    have := (hmem_ms S3 _ p).mp hp
    have := 𝒜.mp                 (𝒞.mp                this).1
    exact ⟨this.1, this.2.1⟩
  have hS4 : ∀ p ∈ L4, p ∈ B0 ∧ p.1 = x1 := fun p hp => by
    have := (hmem_ms S4 _ p).mp hp
    have := 𝒜.mp                 (𝒞.mp                this).1
    exact ⟨this.1, this.2.1⟩
  have hS5 : ∀ p ∈ L5, p ∈ B0 ∧ p.2.1 = y0 := fun p hp => by
    have := (hmem_ms S5 _ p).mp hp
    have := 𝒜.mp                 (𝒞.mp                this).1
    exact ⟨this.1, this.2.1⟩
  have hS6 : ∀ p ∈ L6, p ∈ B0 ∧ p.2.2 = z1 := fun p hp => by
    have := (hmem_ms S6 _ p).mp hp
    have := 𝒜.mp                 (𝒞.mp                this).1
    exact ⟨this.1, this.2.1⟩
  -- Pairwise sortedness on each Li
  have hpL1 : L1.Pairwise (fun p q => p.2.1 ≤ q.2.1) :=
    (𝓁                       (le := fun p q : ℤ × ℤ × ℤ => decide (p.2.1 ≤ q.2.1))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; exact le_total a.2.1 b.2.1) S1.toList).imp (by simp)
  have hpL2 : L2.Pairwise (fun p q => p.1 ≤ q.1) :=
    (𝓁                       (le := fun p q : ℤ × ℤ × ℤ => decide (p.1 ≤ q.1))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; exact le_total a.1 b.1) S2.toList).imp (by simp)
  have hpL3 : L3.Pairwise (fun p q => p.1 ≤ q.1) :=
    (𝓁                       (le := fun p q : ℤ × ℤ × ℤ => decide (p.1 ≤ q.1))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; exact le_total a.1 b.1) S3.toList).imp (by simp)
  have hpL4 : L4.Pairwise (fun p q => q.2.1 ≤ p.2.1) :=
    (𝓁                       (le := fun p q : ℤ × ℤ × ℤ => decide (q.2.1 ≤ p.2.1))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; exact le_total b.2.1 a.2.1) S4.toList).imp (by simp)
  have hpL5 : L5.Pairwise (fun p q => q.1 ≤ p.1) :=
    (𝓁                       (le := fun p q : ℤ × ℤ × ℤ => decide (q.1 ≤ p.1))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; exact le_total b.1 a.1) S5.toList).imp (by simp)
  have hpL6 : L6.Pairwise (fun p q => q.1 ≤ p.1) :=
    (𝓁                       (le := fun p q : ℤ × ℤ × ℤ => decide (q.1 ≤ p.1))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; exact le_total b.1 a.1) S6.toList).imp (by simp)
  -- Concatenate into L = L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6
  let L := L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6
  have hL_nodup : L.Nodup := by
    have h12 : 𝓋             L1 L2 := fun p hp1 hp2 =>
      (𝒞.mp                ((hmem_ms S2 _ p).mp hp2)).2 ((hmem_ms S1 _ p).mp hp1)
    have h123 : 𝓋             (L1 ++ L2) L3 := by
      intro p hp12 hp3
      have h3 := (hmem_ms S3 _ p).mp hp3
      rcases 𝒸.mp               hp12 with h1 | h2
      · exact (𝒞.mp                h3).2 (𝓇                     _ ((hmem_ms S1 _ p).mp h1))
      · exact (𝒞.mp                h3).2 (𝓔                      _ ((hmem_ms S2 _ p).mp h2))
    have h1234 : 𝓋             (L1 ++ L2 ++ L3) L4 := by
      intro p hp hp4
      have h4 := (hmem_ms S4 _ p).mp hp4
      simp only [𝒸              ] at hp
      rcases hp with ((h1 | h2) | h3)
      · exact (𝒞.mp                h4).2 (by simp [(hmem_ms S1 _ p).mp h1])
      · exact (𝒞.mp                h4).2 (by simp [(hmem_ms S2 _ p).mp h2])
      · exact (𝒞.mp                h4).2 (by simp [(hmem_ms S3 _ p).mp h3])
    have h12345 : 𝓋             (L1 ++ L2 ++ L3 ++ L4) L5 := by
      intro p hp hp5
      have h5 := (hmem_ms S5 _ p).mp hp5
      simp only [𝒸              ] at hp
      rcases hp with (((h1 | h2) | h3) | h4)
      · exact (𝒞.mp                h5).2 (by simp [(hmem_ms S1 _ p).mp h1])
      · exact (𝒞.mp                h5).2 (by simp [(hmem_ms S2 _ p).mp h2])
      · exact (𝒞.mp                h5).2 (by simp [(hmem_ms S3 _ p).mp h3])
      · exact (𝒞.mp                h5).2 (by simp [(hmem_ms S4 _ p).mp h4])
    have h123456 : 𝓋             (L1 ++ L2 ++ L3 ++ L4 ++ L5) L6 := by
      intro p hp hp6
      have h6 := (hmem_ms S6 _ p).mp hp6
      simp only [𝒸              ] at hp
      rcases hp with ((((h1 | h2) | h3) | h4) | h5)
      · exact (𝒞.mp                h6).2 (by simp [(hmem_ms S1 _ p).mp h1])
      · exact (𝒞.mp                h6).2 (by simp [(hmem_ms S2 _ p).mp h2])
      · exact (𝒞.mp                h6).2 (by simp [(hmem_ms S3 _ p).mp h3])
      · exact (𝒞.mp                h6).2 (by simp [(hmem_ms S4 _ p).mp h4])
      · exact (𝒞.mp                h6).2 (by simp [(hmem_ms S5 _ p).mp h5])
    have hd_ne : ∀ {A B : List (ℤ × ℤ × ℤ)}, 𝓋             A B → ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
      fun h a ha b hb heq => h (heq ▸ ha) hb
    exact 𝓅.mpr                 ⟨
      𝓅.mpr                 ⟨
        𝓅.mpr                 ⟨
          𝓅.mpr                 ⟨
            𝓅.mpr                 ⟨hnodup_ms S1 _, hnodup_ms S2 _, hd_ne h12⟩,
            hnodup_ms S3 _, hd_ne h123⟩,
          hnodup_ms S4 _, hd_ne h1234⟩,
        hnodup_ms S5 _, hd_ne h12345⟩,
      hnodup_ms S6 _, hd_ne h123456⟩
  have hL_sub : ∀ p ∈ B0, p ∈ L := by
    intro p hp
    simp only [L, 𝒸              , L1, L2, L3, L4, L5, L6, hmem_ms]
    rcases hcover p hp with h | h | h | h | h | h <;> simp [h]
  have hL_mem_B0 : ∀ p ∈ L, p ∈ B0 := by
    intro p hp
    simp only [L, 𝒸              ] at hp
    rcases hp with (((((h | h) | h) | h) | h) | h)
    · exact (hS1 p h).1
    · exact (hS2 p h).1
    · exact (hS3 p h).1
    · exact (hS4 p h).1
    · exact (hS5 p h).1
    · exact (hS6 p h).1
  have hcard_le : B0.card ≤ L.length := by
    calc B0.card ≤ L.toFinset.card := 𝒰                   (fun p hp => 𝔃.mpr                 (hL_sub p hp))
      _ = L.length := 𝓿                           hL_nodup
  -- Define the 3 rank functions
  let fx : (ℤ × ℤ × ℤ) → ℤ := fun p => rankIn X p.1
  let fy : (ℤ × ℤ × ℤ) → ℤ := fun p => rankIn Y p.2.1
  let fz : (ℤ × ℤ × ℤ) → ℤ := fun p => rankIn Z p.2.2
  -- Lower bound: 2 * L.length ≤ cyclicVar fx L + cyclicVar fy L + cyclicVar fz L
  have hlower : 2 * (L.length : ℤ) ≤ cyclicVar fx L + cyclicVar fy L + cyclicVar fz L := by
    apply cyclicVar_sum3_ge fx fy fz L hL_nodup (by omega)
    intro p hp q hq hpq
    have hpB := hB0_mem p (hL_mem_B0 p hp)
    have hqB := hB0_mem q (hL_mem_B0 q hq)
    have hdiff : ∀ (S : Finset ℤ) (a b : ℤ), a ∈ S → b ∈ S → a ≠ b → 1 ≤ |rankIn S b - rankIn S a| := by
      intro S a b ha hb hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have := rankIn_strictMono ha hlt
        rw [abs_of_pos (by linarith)]; linarith
      · have := rankIn_strictMono hb hgt
        rw [abs_of_neg (by linarith)]; linarith
    have hsum : p.1 + p.2.1 + p.2.2 = q.1 + q.2.1 + q.2.2 := by linarith [hpB.2.2.2.1, hqB.2.2.2.1]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2.1 = q.2.1
      · exfalso; apply hpq
        ext; exact h1; exact h2; linarith
      · have h3 : p.2.2 ≠ q.2.2 := by omega
        have d2 := hdiff Y p.2.1 q.2.1 hpB.2.1 hqB.2.1 h2
        have d3 := hdiff Z p.2.2 q.2.2 hpB.2.2.1 hqB.2.2.1 h3
        have d1 : 0 ≤ |fx q - fx p| := abs_nonneg _
        dsimp [fx, fy, fz] at *; linarith
    · by_cases h2 : p.2.1 = q.2.1
      · have h3 : p.2.2 ≠ q.2.2 := by omega
        have d1 := hdiff X p.1 q.1 hpB.1 hqB.1 h1
        have d3 := hdiff Z p.2.2 q.2.2 hpB.2.2.1 hqB.2.2.1 h3
        have d2 : 0 ≤ |fy q - fy p| := abs_nonneg _
        dsimp [fx, fy, fz] at *; linarith
      · have d1 := hdiff X p.1 q.1 hpB.1 hqB.1 h1
        have d2 := hdiff Y p.2.1 q.2.1 hpB.2.1 hqB.2.1 h2
        have d3 : 0 ≤ |fz q - fz p| := abs_nonneg _
        dsimp [fx, fy, fz] at *; linarith
  -- Upper bound on cyclicVar fx L
  have hfx : cyclicVar fx L ≤ 2 * ((X.card : ℤ) - 1) := by
    have hL_eq : L = (L1 ++ L2 ++ L3) ++ (L4 ++ L5 ++ L6) := by simp [L, 𝓧                ]
    rw [hL_eq]
    apply cyclicVar_unimodal_le fx ((X.card : ℤ) - 1) (by omega)
    · apply pairwise_append_of_le
      · apply pairwise_append_of_le
        · exact hpL1.imp_of_mem fun {p q} hp hq _ =>
            rankIn_mono (hB0_mem p (hS1 p hp).1).1 (by rw [(hS1 p hp).2, (hS1 q hq).2])
        · exact hpL2.imp_of_mem fun {p q} hp _ hle =>
            rankIn_mono (hB0_mem p (hS2 p hp).1).1 hle
        · intro p hp q hq
          exact rankIn_mono (hB0_mem p (hS1 p hp).1).1
            (by rw [(hS1 p hp).2]; exact (hB0_mem q (hS2 q hq).1).2.2.2.2.1)
      · exact hpL3.imp_of_mem fun {p q} hp _ hle =>
          rankIn_mono (hB0_mem p (hS3 p hp).1).1 hle
      · intro p hp q hq
        have hqB := hB0_mem q (hS3 q hq).1
        rcases 𝒸.mp               hp with hp1 | hp2
        · exact rankIn_mono (hB0_mem p (hS1 p hp1).1).1
            (by rw [(hS1 p hp1).2]; exact hqB.2.2.2.2.1)
        · have hpB := hB0_mem p (hS2 p hp2).1
          exact rankIn_mono hpB.1 (by linarith [(hS2 p hp2).2, (hS3 q hq).2,
            hpB.2.2.2.1, hqB.2.2.2.1, hpB.2.2.2.2.2.2.2.2.1, hqB.2.2.2.2.2.2.2.1])
    · apply pairwise_append_of_le
      · apply pairwise_append_of_le
        · exact hpL4.imp_of_mem fun {p q} hp hq _ =>
            rankIn_mono (hB0_mem q (hS4 q hq).1).1 (by rw [(hS4 p hp).2, (hS4 q hq).2])
        · exact hpL5.imp_of_mem fun {p q} _ hq hle =>
            rankIn_mono (hB0_mem q (hS5 q hq).1).1 hle
        · intro p hp q hq
          exact rankIn_mono (hB0_mem q (hS5 q hq).1).1
            (by rw [(hS4 p hp).2]; exact (hB0_mem q (hS5 q hq).1).2.2.2.2.2.1)
      · exact hpL6.imp_of_mem fun {p q} _ hq hle =>
          rankIn_mono (hB0_mem q (hS6 q hq).1).1 hle
      · intro p hp q hq
        have hqB := hB0_mem q (hS6 q hq).1
        rcases 𝒸.mp               hp with hp4 | hp5
        · exact rankIn_mono hqB.1 (by rw [(hS4 p hp4).2]; exact hqB.2.2.2.2.2.1)
        · have hpB := hB0_mem p (hS5 p hp5).1
          exact rankIn_mono hqB.1 (by linarith [(hS5 p hp5).2, (hS6 q hq).2,
            hpB.2.2.2.1, hqB.2.2.2.1, hpB.2.2.2.2.2.2.2.2.2, hqB.2.2.2.2.2.2.1])
    · intro p hp
      rw [← hL_eq] at hp
      exact ⟨rankIn_nonneg X p.1, rankIn_le_card_sub_one (hB0_mem p (hL_mem_B0 p hp)).1⟩
  -- Upper bound on cyclicVar fz L (anti on L1..L3, mono on L4..L6 -> rotate!)
  have hfz : cyclicVar fz L ≤ 2 * ((Z.card : ℤ) - 1) := by
    have hL_eq : L = (L1 ++ L2 ++ L3) ++ (L4 ++ L5 ++ L6) := by simp [L, 𝓧                ]
    rw [hL_eq, cyclicVar_append_comm]
    apply cyclicVar_unimodal_le fz ((Z.card : ℤ) - 1) (by omega)
    · -- mono on L4 ++ L5 ++ L6
      apply pairwise_append_of_le
      · apply pairwise_append_of_le
        · exact hpL4.imp_of_mem fun {p q} hp hq hle => by
            have hpB := hB0_mem p (hS4 p hp).1
            have hqB := hB0_mem q (hS4 q hq).1
            exact rankIn_mono hpB.2.2.1 (by linarith [(hS4 p hp).2, (hS4 q hq).2, hpB.2.2.2.1, hqB.2.2.2.1])
        · exact hpL5.imp_of_mem fun {p q} hp hq hle => by
            have hpB := hB0_mem p (hS5 p hp).1
            have hqB := hB0_mem q (hS5 q hq).1
            exact rankIn_mono hpB.2.2.1 (by linarith [(hS5 p hp).2, (hS5 q hq).2, hpB.2.2.2.1, hqB.2.2.2.1])
        · intro p hp q hq
          have hpB := hB0_mem p (hS4 p hp).1
          have hqB := hB0_mem q (hS5 q hq).1
          exact rankIn_mono hpB.2.2.1 (by linarith [(hS4 p hp).2, (hS5 q hq).2,
            hpB.2.2.2.1, hqB.2.2.2.1, hpB.2.2.2.2.2.2.1, hqB.2.2.2.2.2.1])
      · exact hpL6.imp_of_mem fun {p q} hp hq _ =>
          rankIn_mono (hB0_mem p (hS6 p hp).1).2.2.1 (by rw [(hS6 p hp).2, (hS6 q hq).2])
      · intro p hp q hq
        have hq6 := (hS6 q hq).2
        rcases 𝒸.mp               hp with hp4 | hp5
        · have hpB := hB0_mem p (hS4 p hp4).1
          exact rankIn_mono hpB.2.2.1 (by rw [hq6]; exact hpB.2.2.2.2.2.2.2.2.2)
        · have hpB := hB0_mem p (hS5 p hp5).1
          exact rankIn_mono hpB.2.2.1 (by rw [hq6]; exact hpB.2.2.2.2.2.2.2.2.2)
    · -- anti on L1 ++ L2 ++ L3
      apply pairwise_append_of_le
      · apply pairwise_append_of_le
        · exact hpL1.imp_of_mem fun {p q} hp hq hle => by
            have hpB := hB0_mem p (hS1 p hp).1
            have hqB := hB0_mem q (hS1 q hq).1
            exact rankIn_mono hqB.2.2.1 (by linarith [(hS1 p hp).2, (hS1 q hq).2, hpB.2.2.2.1, hqB.2.2.2.1])
        · exact hpL2.imp_of_mem fun {p q} hp hq hle => by
            have hpB := hB0_mem p (hS2 p hp).1
            have hqB := hB0_mem q (hS2 q hq).1
            exact rankIn_mono hqB.2.2.1 (by linarith [(hS2 p hp).2, (hS2 q hq).2, hpB.2.2.2.1, hqB.2.2.2.1])
        · intro p hp q hq
          have hpB := hB0_mem p (hS1 p hp).1
          have hqB := hB0_mem q (hS2 q hq).1
          exact rankIn_mono hqB.2.2.1 (by linarith [(hS1 p hp).2, (hS2 q hq).2,
            hpB.2.2.2.1, hqB.2.2.2.1, hpB.2.2.2.2.2.2.2.1, hqB.2.2.2.2.1])
      · exact hpL3.imp_of_mem fun {p q} hp hq _ =>
          rankIn_mono (hB0_mem q (hS3 q hq).1).2.2.1 (by rw [(hS3 p hp).2, (hS3 q hq).2])
      · intro p hp q hq
        have hq3 := (hS3 q hq).2
        have hqB := hB0_mem q (hS3 q hq).1
        rcases 𝒸.mp               hp with hp1 | hp2
        · have hpB := hB0_mem p (hS1 p hp1).1
          exact rankIn_mono hqB.2.2.1 (by rw [hq3]; exact hpB.2.2.2.2.2.2.2.2.1)
        · have hpB := hB0_mem p (hS2 p hp2).1
          exact rankIn_mono hqB.2.2.1 (by rw [hq3]; exact hpB.2.2.2.2.2.2.2.2.1)
    · intro p hp
      have hpL : p ∈ L := by
        rw [hL_eq]; rcases 𝒸.mp               hp with h | h
        · exact 𝓚                     _ h
        · exact 𝓛                    _ h
      exact ⟨rankIn_nonneg Z p.2.2, rankIn_le_card_sub_one (hB0_mem p (hL_mem_B0 p hpL)).2.2.1⟩
  -- Upper bound on cyclicVar fy L (mono on L6 ++ L1 ++ L2, anti on L3 ++ L4 ++ L5)
  have hfy : cyclicVar fy L ≤ 2 * ((Y.card : ℤ) - 1) := by
    have hL_eq : L = (L1 ++ L2 ++ L3 ++ L4 ++ L5) ++ L6 := rfl
    have hrot : cyclicVar fy L = cyclicVar fy ((L6 ++ L1 ++ L2) ++ (L3 ++ L4 ++ L5)) := by
      rw [hL_eq, cyclicVar_append_comm]
      simp [𝓧                ]
    rw [hrot]
    apply cyclicVar_unimodal_le fy ((Y.card : ℤ) - 1) (by omega)
    · -- mono on L6 ++ L1 ++ L2
      apply pairwise_append_of_le
      · apply pairwise_append_of_le
        · exact hpL6.imp_of_mem fun {p q} hp hq hle => by
            have hpB := hB0_mem p (hS6 p hp).1
            have hqB := hB0_mem q (hS6 q hq).1
            exact rankIn_mono hpB.2.1 (by linarith [(hS6 p hp).2, (hS6 q hq).2, hpB.2.2.2.1, hqB.2.2.2.1])
        · exact hpL1.imp_of_mem fun {p q} hp _ hle =>
            rankIn_mono (hB0_mem p (hS1 p hp).1).2.1 hle
        · intro p hp q hq
          have hpB := hB0_mem p (hS6 p hp).1
          have hqB := hB0_mem q (hS1 q hq).1
          exact rankIn_mono hpB.2.1 (by linarith [(hS6 p hp).2, (hS1 q hq).2,
            hpB.2.2.2.1, hqB.2.2.2.1, hpB.2.2.2.2.1, hqB.2.2.2.2.2.2.2.2.2])
      · exact hpL2.imp_of_mem fun {p q} hp hq _ =>
          rankIn_mono (hB0_mem p (hS2 p hp).1).2.1 (by rw [(hS2 p hp).2, (hS2 q hq).2])
      · intro p hp q hq
        have hq2 := (hS2 q hq).2
        rcases 𝒸.mp               hp with hp6 | hp1
        · have hpB := hB0_mem p (hS6 p hp6).1
          exact rankIn_mono hpB.2.1 (by rw [hq2]; exact hpB.2.2.2.2.2.2.2.1)
        · have hpB := hB0_mem p (hS1 p hp1).1
          exact rankIn_mono hpB.2.1 (by rw [hq2]; exact hpB.2.2.2.2.2.2.2.1)
    · -- anti on L3 ++ L4 ++ L5
      apply pairwise_append_of_le
      · apply pairwise_append_of_le
        · exact hpL3.imp_of_mem fun {p q} hp hq hle => by
            have hpB := hB0_mem p (hS3 p hp).1
            have hqB := hB0_mem q (hS3 q hq).1
            exact rankIn_mono hqB.2.1 (by linarith [(hS3 p hp).2, (hS3 q hq).2, hpB.2.2.2.1, hqB.2.2.2.1])
        · exact hpL4.imp_of_mem fun {p q} _ hq hle =>
            rankIn_mono (hB0_mem q (hS4 q hq).1).2.1 hle
        · intro p hp q hq
          have hpB := hB0_mem p (hS3 p hp).1
          have hqB := hB0_mem q (hS4 q hq).1
          exact rankIn_mono hqB.2.1 (by linarith [(hS3 p hp).2, (hS4 q hq).2,
            hpB.2.2.2.1, hqB.2.2.2.1, hpB.2.2.2.2.2.1, hqB.2.2.2.2.2.2.2.2.1])
      · exact hpL5.imp_of_mem fun {p q} hp hq _ =>
          rankIn_mono (hB0_mem q (hS5 q hq).1).2.1 (by rw [(hS5 p hp).2, (hS5 q hq).2])
      · intro p hp q hq
        have hq5 := (hS5 q hq).2
        have hqB := hB0_mem q (hS5 q hq).1
        rcases 𝒸.mp               hp with hp3 | hp4
        · have hpB := hB0_mem p (hS3 p hp3).1
          exact rankIn_mono hqB.2.1 (by rw [hq5]; exact hpB.2.2.2.2.2.2.1)
        · have hpB := hB0_mem p (hS4 p hp4).1
          exact rankIn_mono hqB.2.1 (by rw [hq5]; exact hpB.2.2.2.2.2.2.1)
    · intro p hp
      have hpL : p ∈ L := by
        simp only [L, 𝒸              ] at hp ⊢
        rcases hp with (((h | h) | h) | ((h | h) | h)) <;> simp [h]
      exact ⟨rankIn_nonneg Y p.2.1, rankIn_le_card_sub_one (hB0_mem p (hL_mem_B0 p hpL)).2.1⟩
  omega

/-! ### Part 2c: Peeling induction for `M(X, Y, Z)` -/

private def M_count (X Y Z : Finset ℤ) : ℕ :=
  ((X ×ˢ (Y ×ˢ Z)).filter fun p => p.1 + p.2.1 + p.2.2 = 0 ∨ p.1 + p.2.1 + p.2.2 = 1).card

private lemma M_count_single_X (x : ℤ) (Y Z : Finset ℤ) (hY : Y.Nonempty) (hZ : Z.Nonempty) :
    M_count {x} Y Z ≤ Y.card + Z.card - 1 := by
  unfold M_count
  let T := ({x} ×ˢ (Y ×ˢ Z)).filter fun p => p.1 + p.2.1 + p.2.2 = 0 ∨ p.1 + p.2.1 + p.2.2 = 1
  -- Inject T into Finset.Icc (-(Z.card - 1 : ℤ)) (Y.card - 1 : ℤ) via rankIn Y y - rankIn Z z
  let phi : (ℤ × ℤ × ℤ) → ℤ := fun p => rankIn Y p.2.1 - rankIn Z p.2.2
  have hinj : Set.InjOn phi T := by
    intro p hp q hq heq
    simp only [T, 𝒳             , 𝒜                , 𝒪                 , 𝒥                   ] at hp hq
    have hpx : p.1 = x := hp.1.1
    have hqx : q.1 = x := hq.1.1
    have hpy : p.2.1 ∈ Y := hp.1.2.1
    have hqy : q.2.1 ∈ Y := hq.1.2.1
    have hpz : p.2.2 ∈ Z := hp.1.2.2
    have hqz : q.2.2 ∈ Z := hq.1.2.2
    dsimp [phi] at heq
    rcases lt_trichotomy p.2.1 q.2.1 with hlt | heqy | hgt
    · have h1 : rankIn Y p.2.1 < rankIn Y q.2.1 := rankIn_strictMono hpy hlt
      have h2 : q.2.2 ≤ p.2.2 := by
        rcases hp.2 with hps | hps <;> rcases hq.2 with hqs | hqs <;> omega
      have h3 : rankIn Z q.2.2 ≤ rankIn Z p.2.2 := rankIn_mono hqz h2
      linarith
    · have hrz : rankIn Z p.2.2 = rankIn Z q.2.2 := by rw [heqy] at heq; linarith
      have heqz : p.2.2 = q.2.2 := by
        rcases lt_trichotomy p.2.2 q.2.2 with h | h | h
        · exact absurd (rankIn_strictMono hpz h) (by linarith)
        · exact h
        · exact absurd (rankIn_strictMono hqz h) (by linarith)
      ext <;> omega
    · have h1 : rankIn Y q.2.1 < rankIn Y p.2.1 := rankIn_strictMono hqy hgt
      have h2 : p.2.2 ≤ q.2.2 := by
        rcases hp.2 with hps | hps <;> rcases hq.2 with hqs | hqs <;> omega
      have h3 : rankIn Z p.2.2 ≤ rankIn Z q.2.2 := rankIn_mono hpz h2
      linarith
  have hmaps : ∀ p ∈ T, phi p ∈ 𝒩          (-((Z.card : ℤ) - 1)) ((Y.card : ℤ) - 1) := by
    intro p hp
    simp only [T, 𝒜                , 𝒪                 ] at hp
    simp only [𝒯             , phi]
    have h1 := rankIn_nonneg Y p.2.1
    have h2 := rankIn_le_card_sub_one hp.1.2.1
    have h3 := rankIn_nonneg Z p.2.2
    have h4 := rankIn_le_card_sub_one hp.1.2.2
    constructor <;> linarith
  have hcard : T.card ≤ (𝒩          (-((Z.card : ℤ) - 1)) ((Y.card : ℤ) - 1)).card :=
    𝒵                            phi (fun p hp => 𝒳.mpr              (hmaps p (𝒳.mp              hp))) hinj
  rw [𝓙           ] at hcard
  have hYc : 1 ≤ Y.card := 𝒢.mpr               hY
  have hZc : 1 ≤ Z.card := 𝒢.mpr               hZ
  dsimp only [T] at hcard
  omega

private lemma M_count_comm_XY (X Y Z : Finset ℤ) : M_count X Y Z = M_count Y X Z := by
  unfold M_count
  apply 𝓍               (fun p _ => (p.2.1, p.1, p.2.2))
  · intro p hp
    simp only [𝒜                , 𝒪                 ] at hp ⊢
    refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2⟩, ?_⟩
    rcases hp.2 with h | h <;> [left; right] <;> omega
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    ext <;> [exact h.2.1; exact h.1; exact h.2.2]
  · intro p hp
    simp only [𝒜                , 𝒪                 ] at hp
    refine ⟨(p.2.1, p.1, p.2.2), ?_, by simp⟩
    simp only [𝒜                , 𝒪                 ]
    refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2⟩, ?_⟩
    rcases hp.2 with h | h <;> [left; right] <;> omega

private lemma M_count_comm_XZ (X Y Z : Finset ℤ) : M_count X Y Z = M_count Z Y X := by
  unfold M_count
  apply 𝓍               (fun p _ => (p.2.2, p.2.1, p.1))
  · intro p hp
    simp only [𝒜                , 𝒪                 ] at hp ⊢
    refine ⟨⟨hp.1.2.2, hp.1.2.1, hp.1.1⟩, ?_⟩
    rcases hp.2 with h | h <;> [left; right] <;> omega
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    ext <;> [exact h.2.2; exact h.2.1; exact h.1]
  · intro p hp
    simp only [𝒜                , 𝒪                 ] at hp
    refine ⟨(p.2.2, p.2.1, p.1), ?_, by simp⟩
    simp only [𝒜                , 𝒪                 ]
    refine ⟨⟨hp.1.2.2, hp.1.2.1, hp.1.1⟩, ?_⟩
    rcases hp.2 with h | h <;> [left; right] <;> omega

private lemma six_mul_M_count_le (X Y Z : Finset ℤ) :
    6 * M_count X Y Z ≤ (X.card + Y.card + Z.card) ^ 2 := by
  -- Strong induction on X.card + Y.card + Z.card
  suffices ∀ N : ℕ, ∀ X Y Z : Finset ℤ, X.card + Y.card + Z.card = N →
      6 * M_count X Y Z ≤ N ^ 2 from this _ X Y Z rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro X Y Z hN
    -- Base cases where any set has card ≤ 1
    by_cases hX0 : X.card = 0
    · rw [𝓜.mp                   hX0]; simp [M_count]
    by_cases hY0 : Y.card = 0
    · rw [𝓜.mp                   hY0]; simp [M_count]
    by_cases hZ0 : Z.card = 0
    · rw [𝓜.mp                   hZ0]; simp [M_count]
    by_cases hX1 : X.card = 1
    · rcases 𝓐.mp                  hX1 with ⟨x, rfl⟩
      have hm := M_count_single_X x Y Z (𝒢.mp               (by omega)) (𝒢.mp               (by omega))
      simp only [𝓗                    ] at hN
      subst hN
      have hsq : 6 * (Y.card + Z.card - 1) ≤ (1 + Y.card + Z.card) ^ 2 := by
        zify [show 1 ≤ Y.card + Z.card by omega]
        nlinarith [sq_nonneg ((Y.card : ℤ) + (Z.card : ℤ) - 2)]
      omega
    by_cases hY1 : Y.card = 1
    · rw [M_count_comm_XY]
      rcases 𝓐.mp                  hY1 with ⟨y, rfl⟩
      have hm := M_count_single_X y X Z (𝒢.mp               (by omega)) (𝒢.mp               (by omega))
      simp only [𝓗                    ] at hN
      subst hN
      have hsq : 6 * (X.card + Z.card - 1) ≤ (X.card + 1 + Z.card) ^ 2 := by
        zify [show 1 ≤ X.card + Z.card by omega]
        nlinarith [sq_nonneg ((X.card : ℤ) + (Z.card : ℤ) - 2)]
      omega
    by_cases hZ1 : Z.card = 1
    · rw [M_count_comm_XZ]
      rcases 𝓐.mp                  hZ1 with ⟨z, rfl⟩
      have hm := M_count_single_X z Y X (𝒢.mp               (by omega)) (𝒢.mp               (by omega))
      simp only [𝓗                    ] at hN
      subst hN
      have hsq : 6 * (Y.card + X.card - 1) ≤ (X.card + Y.card + 1) ^ 2 := by
        zify [show 1 ≤ Y.card + X.card by omega]
        nlinarith [sq_nonneg ((Y.card : ℤ) + (X.card : ℤ) - 2)]
      omega
    -- Inductive step: X.card, Y.card, Z.card ≥ 2
    have hX2 : 2 ≤ X.card := by omega
    have hY2 : 2 ≤ Y.card := by omega
    have hZ2 : 2 ≤ Z.card := by omega
    set x0 := X.min' (𝒢.mp               (by omega))
    set x1 := X.max' (𝒢.mp               (by omega))
    set y0 := Y.min' (𝒢.mp               (by omega))
    set y1 := Y.max' (𝒢.mp               (by omega))
    set z0 := Z.min' (𝒢.mp               (by omega))
    set z1 := Z.max' (𝒢.mp               (by omega))
    have hx01 : x0 ≠ x1 := by
      intro heq
      have hsub : X ⊆ {x0} := fun a ha => 𝒥.mpr                   
        (le_antisymm (heq ▸ 𝒷              X a ha) (𝒶              X a ha))
      have := 𝒰                   hsub; simp at this; omega
    have hy01 : y0 ≠ y1 := by
      intro heq
      have hsub : Y ⊆ {y0} := fun a ha => 𝒥.mpr                   
        (le_antisymm (heq ▸ 𝒷              Y a ha) (𝒶              Y a ha))
      have := 𝒰                   hsub; simp at this; omega
    have hz01 : z0 ≠ z1 := by
      intro heq
      have hsub : Z ⊆ {z0} := fun a ha => 𝒥.mpr                   
        (le_antisymm (heq ▸ 𝒷              Z a ha) (𝒶              Z a ha))
      have := 𝒰                   hsub; simp at this; omega
    set X' := (X.erase x0).erase x1
    set Y' := (Y.erase y0).erase y1
    set Z' := (Z.erase z0).erase z1
    have hX'_card : X'.card = X.card - 2 := by
      rw [𝒲                        (𝒱.mpr                ⟨hx01.symm, 𝒽               X _⟩),
          𝒲                        (𝓌               X _)]
      omega
    have hY'_card : Y'.card = Y.card - 2 := by
      rw [𝒲                        (𝒱.mpr                ⟨hy01.symm, 𝒽               Y _⟩),
          𝒲                        (𝓌               Y _)]
      omega
    have hZ'_card : Z'.card = Z.card - 2 := by
      rw [𝒲                        (𝒱.mpr                ⟨hz01.symm, 𝒽               Z _⟩),
          𝒲                        (𝓌               Z _)]
      omega
    -- Bound B0 (sum = 0) and B1 (sum = 1)
    have hB0 : ((X ×ˢ (Y ×ˢ Z)).filter fun p =>
        p.1 + p.2.1 + p.2.2 = 0 ∧
        (p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)).card
        ≤ X.card + Y.card + Z.card - 3 := plane_boundary_card_le X Y Z hX2 hY2 hZ2
    have hB1 : ((X ×ˢ (Y ×ˢ Z)).filter fun p =>
        p.1 + p.2.1 + p.2.2 = 1 ∧
        (p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)).card
        ≤ X.card + Y.card + Z.card - 3 := by
      set X1 := X.image (· - 1)
      have hX1_card : X1.card = X.card := 𝓈                              X (fun a b h => by omega)
      have hX1_2 : 2 ≤ X1.card := by omega
      have hX1_min : X1.min' (𝒢.mp               (by omega)) = x0 - 1 := by
        apply le_antisymm
        · exact 𝒶              X1 _ (𝒾                       _ (𝓌               X _))
        · apply 𝓺             
          intro a ha
          rcases 𝒬.mp                ha with ⟨b, hb, rfl⟩
          have := 𝒶              X b hb; omega
      have hX1_max : X1.max' (𝒢.mp               (by omega)) = x1 - 1 := by
        apply le_antisymm
        · apply 𝓹             
          intro a ha
          rcases 𝒬.mp                ha with ⟨b, hb, rfl⟩
          have := 𝒷              X b hb; omega
        · exact 𝒷              X1 _ (𝒾                       _ (𝒽               X _))
      have hB1' : ((X1 ×ˢ (Y ×ˢ Z)).filter fun p =>
          p.1 + p.2.1 + p.2.2 = 0 ∧
          (p.1 = X1.min' (𝒢.mp               (by omega)) ∨
           p.1 = X1.max' (𝒢.mp               (by omega)) ∨
           p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)).card
          ≤ X1.card + Y.card + Z.card - 3 := plane_boundary_card_le X1 Y Z hX1_2 hY2 hZ2
      have hbij : ((X ×ˢ (Y ×ˢ Z)).filter fun p =>
          p.1 + p.2.1 + p.2.2 = 1 ∧
          (p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)).card =
          ((X1 ×ˢ (Y ×ˢ Z)).filter fun p =>
          p.1 + p.2.1 + p.2.2 = 0 ∧
          (p.1 = X1.min' (𝒢.mp               (by omega)) ∨
           p.1 = X1.max' (𝒢.mp               (by omega)) ∨
           p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)).card := by
        apply 𝓍               (fun p _ => (p.1 - 1, p.2.1, p.2.2))
        · intro p hp
          simp only [𝒜                , 𝒪                 ] at hp ⊢
          rw [hX1_min, hX1_max]
          refine ⟨⟨𝒾                       _ hp.1.1, hp.1.2.1, hp.1.2.2⟩, by omega, ?_⟩
          rcases hp.2.2 with h | h | h | h | h | h <;> simp [h]
        · intro p _ q _ h
          simp only [Prod.mk.injEq] at h
          ext <;> omega
        · intro p hp
          simp only [𝒜                , 𝒪                 ] at hp
          rw [hX1_min, hX1_max] at hp
          rcases 𝒬.mp                hp.1.1 with ⟨a, ha, ha_eq⟩
          refine ⟨(a, p.2.1, p.2.2), ?_, by ext <;> simp [ha_eq]⟩
          simp only [𝒜                , 𝒪                 ]
          refine ⟨⟨ha, hp.1.2.1, hp.1.2.2⟩, by omega, ?_⟩
          rcases hp.2.2 with h | h | h | h | h | h
          · left; omega
          · right; left; omega
          · right; right; left; exact h
          · right; right; right; left; exact h
          · right; right; right; right; left; exact h
          · right; right; right; right; right; exact h
      omega
    -- M_count X Y Z ≤ M_count X' Y' Z' + |B0| + |B1|
    have hsplit : M_count X Y Z ≤ M_count X' Y' Z' +
        ((X ×ˢ (Y ×ˢ Z)).filter fun p =>
          p.1 + p.2.1 + p.2.2 = 0 ∧
          (p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)).card +
        ((X ×ˢ (Y ×ˢ Z)).filter fun p =>
          p.1 + p.2.1 + p.2.2 = 1 ∧
          (p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)).card := by
      unfold M_count
      set All := (X ×ˢ (Y ×ˢ Z)).filter fun p => p.1 + p.2.1 + p.2.2 = 0 ∨ p.1 + p.2.1 + p.2.2 = 1
      set In := (X' ×ˢ (Y' ×ˢ Z')).filter fun p => p.1 + p.2.1 + p.2.2 = 0 ∨ p.1 + p.2.1 + p.2.2 = 1
      set B0 := (X ×ˢ (Y ×ˢ Z)).filter fun p =>
        p.1 + p.2.1 + p.2.2 = 0 ∧
        (p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)
      set B1 := (X ×ˢ (Y ×ˢ Z)).filter fun p =>
        p.1 + p.2.1 + p.2.2 = 1 ∧
        (p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1)
      have hsub : All ⊆ In ∪ B0 ∪ B1 := by
        intro p hp
        simp only [All, 𝒜                , 𝒪                 ] at hp
        by_cases hbd : p.1 = x0 ∨ p.1 = x1 ∨ p.2.1 = y0 ∨ p.2.1 = y1 ∨ p.2.2 = z0 ∨ p.2.2 = z1
        · rcases hp.2 with h0 | h1
          · exact 𝓇                     _ (𝓔                      _
              (𝒜.mpr                 ⟨𝒪.mpr                  ⟨hp.1.1, 𝒪.mpr                  hp.1.2⟩, h0, hbd⟩))
          · exact 𝓔                      _
              (𝒜.mpr                 ⟨𝒪.mpr                  ⟨hp.1.1, 𝒪.mpr                  hp.1.2⟩, h1, hbd⟩)
        · push Not at hbd
          apply 𝓇                    
          apply 𝓇                    
          simp only [In, X', Y', Z', 𝒜                , 𝒪                 , 𝒱               ]
          exact ⟨⟨⟨hbd.2.1, hbd.1, hp.1.1⟩, ⟨hbd.2.2.2.1, hbd.2.2.1, hp.1.2.1⟩,
            ⟨hbd.2.2.2.2.2, hbd.2.2.2.2.1, hp.1.2.2⟩⟩, hp.2⟩
      calc All.card ≤ (In ∪ B0 ∪ B1).card := 𝒰                   hsub
        _ ≤ (In ∪ B0).card + B1.card := 𝓭                    _ _
        _ ≤ In.card + B0.card + B1.card := Nat.add_le_add_right (𝓭                    _ _) _
    have hIH := ih (N - 6) (by omega) X' Y' Z' (by omega)
    have hN6 : 6 ≤ N := by omega
    have hstep : 6 * M_count X Y Z ≤ 6 * M_count X' Y' Z' + 6 * (2 * N - 6) := by omega
    have halg : (N - 6) ^ 2 + 6 * (2 * N - 6) = N ^ 2 := by
      zify [hN6, show 6 ≤ 2 * N by omega]; ring
    omega

/-! ### Part 2d: Honeycomb projection and edge-isoperimetric inequality -/

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (S.filter p).card + (S.filter (fun x => ¬p x)).card = S.card := by
  rw [← 𝒴                            ]
  · congr 1; ext x; simp only [𝒻               , 𝒜                ]; tauto
  · rw [𝓀                     ]; intro x _ h1 h2; exact h2 h1

private lemma honeycomb_isoperimetric (S : Finset (ℤ × ℤ)) :
    6 * S.card ≤ (3 * S.card - 2 * edges S) ^ 2 ∧ 2 * edges S ≤ 3 * S.card := by
  let A := S.image Prod.snd
  let B := S.image (fun p : ℤ × ℤ => (p.1 + p.2) / 2)
  let C := S.image (fun p : ℤ × ℤ => (p.2 - p.1) / 2)
  let E1 := (S.filter fun p => Even (p.1 + p.2) ∧ (p.1 + 1, p.2) ∈ S).card
  let E2 := (S.filter fun p => ¬Even (p.1 + p.2) ∧ (p.1 + 1, p.2) ∈ S).card
  let E3 := (S.filter fun p => Even (p.1 + p.2) ∧ (p.1, p.2 + 1) ∈ S).card
  have hEH : (S.filter fun p => (p.1 + 1, p.2) ∈ S).card = E1 + E2 := by
    have hdisj : Disjoint (S.filter fun p => Even (p.1 + p.2) ∧ (p.1 + 1, p.2) ∈ S)
        (S.filter fun p => ¬Even (p.1 + p.2) ∧ (p.1 + 1, p.2) ∈ S) := by
      rw [𝓀                     ]; intro p _ h1 h2; exact h2.1 h1.1
    rw [← 𝒴                             hdisj]
    congr 1; ext p
    simp only [𝒻               , 𝒜                ]
    tauto
  have hedges : edges S = E1 + E2 + E3 := by
    unfold edges; omega
  -- Bound 1: A.card + E1 + E2 ≤ S.card
  have hA : A.card + (E1 + E2) ≤ S.card := by
    rw [← hEH]
    have hcomp : (S.filter fun p => (p.1 + 1, p.2) ∉ S).card +
        (S.filter fun p => (p.1 + 1, p.2) ∈ S).card = S.card := by
      rw [add_comm]; exact card_filter_add_not S _
    suffices h : A.card ≤ (S.filter fun p => (p.1 + 1, p.2) ∉ S).card by omega
    have hex : ∀ y ∈ A, ∃ x, (x, y) ∈ S ∧ (x + 1, y) ∉ S := by
      intro y hy
      let F := (S.filter fun p => p.2 = y).image Prod.fst
      have hF : F.Nonempty := by
        rcases 𝒬.mp                hy with ⟨p, hp, rfl⟩
        exact ⟨p.1, 𝒬.mpr                ⟨p, 𝒜.mpr                 ⟨hp, rfl⟩, rfl⟩⟩
      let xm := F.max' hF
      have hxm : xm ∈ F := 𝒽               F hF
      rcases 𝒬.mp                hxm with ⟨p, hp, hpx⟩
      have hp' := 𝒜.mp                 hp
      refine ⟨xm, by rw [← hpx, ← hp'.2]; exact hp'.1, ?_⟩
      intro hmem
      have hmemF : xm + 1 ∈ F :=
        𝒬.mpr                ⟨(xm + 1, y), 𝒜.mpr                 ⟨hmem, rfl⟩, rfl⟩
      have := 𝒷              F (xm + 1) hmemF
      omega
    choose fx hfx using hex
    have hinj : Set.InjOn (fun y => if hy : y ∈ A then (fx y hy, y) else (0, 0)) A := by
      intro y1 hy1 y2 hy2 heq
      have hy1' : y1 ∈ A := 𝒳.mp              hy1
      have hy2' : y2 ∈ A := 𝒳.mp              hy2
      simp only [dif_pos hy1', dif_pos hy2', Prod.mk.injEq] at heq
      exact heq.2
    apply 𝒵                            (fun y => if hy : y ∈ A then (fx y hy, y) else (0, 0))
    · intro y hy
      have hy' : y ∈ A := 𝒳.mp              hy
      simp only [𝒳             , dif_pos hy', 𝒜                ]
      exact hfx y hy'
    · exact hinj
  -- Bound 2: B.card + E1 + E3 ≤ S.card
  have hB : B.card + (E1 + E3) ≤ S.card := by
    let nextU : ℤ × ℤ → ℤ × ℤ := fun p =>
      if Even (p.1 + p.2) then (p.1 + 1, p.2) else (p.1, p.2 - 1)
    have hE13 : (S.filter fun p => nextU p ∈ S).card = E1 + E3 := by
      have hdisj : Disjoint (S.filter fun p => Even (p.1 + p.2) ∧ nextU p ∈ S)
          (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextU p ∈ S) := by
        rw [𝓀                     ]; intro p _ h1 h2; exact h2.1 h1.1
      have hunion : (S.filter fun p => nextU p ∈ S) =
          (S.filter fun p => Even (p.1 + p.2) ∧ nextU p ∈ S) ∪
          (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextU p ∈ S) := by
        ext p; simp only [𝒻               , 𝒜                ]; tauto
      rw [hunion, 𝒴                             hdisj]
      have h1 : (S.filter fun p => Even (p.1 + p.2) ∧ nextU p ∈ S).card = E1 := by
        congr 1; ext p; simp only [𝒜                , nextU]
        constructor <;> rintro ⟨hp, he, hm⟩ <;> simp [he] at hm ⊢ <;> exact ⟨hp, hm⟩
      have h2 : (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextU p ∈ S).card = E3 := by
        apply 𝓍               (fun p _ => (p.1, p.2 - 1))
        · intro p hp
          simp only [𝒜                , nextU] at hp ⊢
          rw [if_neg hp.2.1] at hp
          refine ⟨hp.2.2, ?_, by simp [hp.1]⟩
          rw [𝒦                   ] at hp
          rcases hp.2.1 with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        · intro p _ q _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
        · intro p hp
          simp only [𝒜                ] at hp
          refine ⟨(p.1, p.2 + 1), ?_, by simp⟩
          simp only [𝒜                , nextU]
          have hodd : ¬Even (p.1 + (p.2 + 1)) := by
            rcases hp.2.1 with ⟨k, hk⟩
            rw [𝒦                   ]
            exact ⟨k, by omega⟩
          rw [if_neg hodd]
          exact ⟨hp.2.2, hodd, by simp [hp.1]⟩
      omega
    have hcomp : (S.filter fun p => nextU p ∉ S).card +
        (S.filter fun p => nextU p ∈ S).card = S.card := by
      rw [add_comm]; exact card_filter_add_not S _
    suffices h : B.card ≤ (S.filter fun p => nextU p ∉ S).card by omega
    have hex : ∀ u ∈ B, ∃ p ∈ S, (p.1 + p.2) / 2 = u ∧ nextU p ∉ S := by
      intro u hu
      let F := S.filter fun p => (p.1 + p.2) / 2 = u
      have hF : F.Nonempty := by
        rcases 𝒬.mp                hu with ⟨p, hp, rfl⟩
        exact ⟨p, 𝒜.mpr                 ⟨hp, rfl⟩⟩
      let G := F.image (fun p => p.1 - p.2)
      have hG : G.Nonempty := hF.image _
      let gm := G.max' hG
      rcases 𝒬.mp                (𝒽               G hG) with ⟨p, hpF, hpg⟩
      have hp := 𝒜.mp                 hpF
      refine ⟨p, hp.1, hp.2, ?_⟩
      intro hmem
      have hnu_u : ((nextU p).1 + (nextU p).2) / 2 = u := by
        dsimp [nextU]
        split_ifs with he
        · rcases he with ⟨k, hk⟩; omega
        · rw [𝒦                   ] at he; rcases he with ⟨k, hk⟩; omega
      have hnu_diff : (nextU p).1 - (nextU p).2 = gm + 1 := by
        dsimp [nextU]; split_ifs <;> omega
      have hmemG : gm + 1 ∈ G :=
        𝒬.mpr                ⟨nextU p, 𝒜.mpr                 ⟨hmem, hnu_u⟩, hnu_diff⟩
      have := 𝒷              G (gm + 1) hmemG
      omega
    choose fp hfp using hex
    apply 𝒵                            (fun u => if hu : u ∈ B then fp u hu else (0, 0))
    · intro u hu
      have hu' : u ∈ B := 𝒳.mp              hu
      simp only [𝒳             , dif_pos hu', 𝒜                ]
      exact ⟨(hfp u hu').1, (hfp u hu').2.2⟩
    · intro u1 hu1 u2 hu2 heq
      have hu1' : u1 ∈ B := 𝒳.mp              hu1
      have hu2' : u2 ∈ B := 𝒳.mp              hu2
      simp only [dif_pos hu1', dif_pos hu2'] at heq
      have h1 := (hfp u1 hu1').2.1
      have h2 := (hfp u2 hu2').2.1
      rw [heq] at h1; exact h1.symm.trans h2
  -- Bound 3: C.card + E2 + E3 ≤ S.card
  have hC : C.card + (E2 + E3) ≤ S.card := by
    let nextV : ℤ × ℤ → ℤ × ℤ := fun p =>
      if Even (p.1 + p.2) then (p.1, p.2 + 1) else (p.1 + 1, p.2)
    have hE23 : (S.filter fun p => nextV p ∈ S).card = E2 + E3 := by
      have hdisj : Disjoint (S.filter fun p => Even (p.1 + p.2) ∧ nextV p ∈ S)
          (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextV p ∈ S) := by
        rw [𝓀                     ]; intro p _ h1 h2; exact h2.1 h1.1
      have hunion : (S.filter fun p => nextV p ∈ S) =
          (S.filter fun p => Even (p.1 + p.2) ∧ nextV p ∈ S) ∪
          (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextV p ∈ S) := by
        ext p; simp only [𝒻               , 𝒜                ]; tauto
      rw [hunion, 𝒴                             hdisj]
      have h1 : (S.filter fun p => Even (p.1 + p.2) ∧ nextV p ∈ S).card = E3 := by
        congr 1; ext p; simp only [𝒜                , nextV]
        constructor <;> rintro ⟨hp, he, hm⟩ <;> simp [he] at hm ⊢ <;> exact ⟨hp, hm⟩
      have h2 : (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextV p ∈ S).card = E2 := by
        congr 1; ext p; simp only [𝒜                , nextV]
        constructor <;> rintro ⟨hp, he, hm⟩ <;> simp [he] at hm ⊢ <;> exact ⟨hp, hm⟩
      omega
    have hcomp : (S.filter fun p => nextV p ∉ S).card +
        (S.filter fun p => nextV p ∈ S).card = S.card := by
      rw [add_comm]; exact card_filter_add_not S _
    suffices h : C.card ≤ (S.filter fun p => nextV p ∉ S).card by omega
    have hex : ∀ v ∈ C, ∃ p ∈ S, (p.2 - p.1) / 2 = v ∧ nextV p ∉ S := by
      intro v hv
      let F := S.filter fun p => (p.2 - p.1) / 2 = v
      have hF : F.Nonempty := by
        rcases 𝒬.mp                hv with ⟨p, hp, rfl⟩
        exact ⟨p, 𝒜.mpr                 ⟨hp, rfl⟩⟩
      let G := F.image (fun p => p.1 + p.2)
      have hG : G.Nonempty := hF.image _
      let gm := G.max' hG
      rcases 𝒬.mp                (𝒽               G hG) with ⟨p, hpF, hpg⟩
      have hp := 𝒜.mp                 hpF
      refine ⟨p, hp.1, hp.2, ?_⟩
      intro hmem
      have hnv_v : ((nextV p).2 - (nextV p).1) / 2 = v := by
        dsimp [nextV]
        split_ifs with he
        · rcases he with ⟨k, hk⟩; omega
        · rw [𝒦                   ] at he; rcases he with ⟨k, hk⟩; omega
      have hnv_sum : (nextV p).1 + (nextV p).2 = gm + 1 := by
        dsimp [nextV]; split_ifs <;> omega
      have hmemG : gm + 1 ∈ G :=
        𝒬.mpr                ⟨nextV p, 𝒜.mpr                 ⟨hmem, hnv_v⟩, hnv_sum⟩
      have := 𝒷              G (gm + 1) hmemG
      omega
    choose fp hfp using hex
    apply 𝒵                            (fun v => if hv : v ∈ C then fp v hv else (0, 0))
    · intro v hv
      have hv' : v ∈ C := 𝒳.mp              hv
      simp only [𝒳             , dif_pos hv', 𝒜                ]
      exact ⟨(hfp v hv').1, (hfp v hv').2.2⟩
    · intro v1 hv1 v2 hv2 heq
      have hv1' : v1 ∈ C := 𝒳.mp              hv1
      have hv2' : v2 ∈ C := 𝒳.mp              hv2
      simp only [dif_pos hv1', dif_pos hv2'] at heq
      have h1 := (hfp v1 hv1').2.1
      have h2 := (hfp v2 hv2').2.1
      rw [heq] at h1; exact h1.symm.trans h2
  -- Combine: A.card + B.card + C.card ≤ 3 * S.card - 2 * edges S
  have hbd_sum : A.card + B.card + C.card ≤ 3 * S.card - 2 * edges S := by omega
  have h2e : 2 * edges S ≤ 3 * S.card := by omega
  -- Embed S into M_count (A.image (1 - ·)) B C
  let A' := A.image (fun y => 1 - y)
  have hA'_card : A'.card = A.card := 𝓈                              A (fun a b h => by omega)
  have hS_le_M : S.card ≤ M_count A' B C := by
    unfold M_count
    apply 𝒵                            (fun p : ℤ × ℤ => (1 - p.2, (p.1 + p.2) / 2, (p.2 - p.1) / 2))
    · intro p hp
      have hp' : p ∈ S := 𝒳.mp              hp
      simp only [𝒳             , 𝒜                , 𝒪                 ]
      refine ⟨⟨𝒾                       _ (𝒾                       _ hp'),
        𝒾                       _ hp', 𝒾                       _ hp'⟩, ?_⟩
      by_cases he : Even (p.1 + p.2)
      · rcases he with ⟨k, hk⟩; right; omega
      · rw [𝒦                   ] at he; rcases he with ⟨k, hk⟩; left; omega
    · intro p _ q _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
  have hM := six_mul_M_count_le A' B C
  rw [hA'_card] at hM
  refine ⟨?_, h2e⟩
  calc 6 * S.card ≤ 6 * M_count A' B C := Nat.mul_le_mul_left 6 hS_le_M
    _ ≤ (A.card + B.card + C.card) ^ 2 := hM
    _ ≤ (3 * S.card - 2 * edges S) ^ 2 := 𝓏                   hbd_sum 2

private lemma edges_upper_bound (n m : ℕ) (hm1 : (m - 1) ^ 2 < 3 * n)
    (S : Finset (ℤ × ℤ)) (hS : S.card = 2 * n) :
    edges S ≤ 3 * n - m := by
  have ⟨hiso, h2e⟩ := honeycomb_isoperimetric S
  rw [hS] at hiso h2e
  have hsq : 3 * n ≤ (3 * n - edges S) ^ 2 := by
    have : 4 * (3 * n - edges S) ^ 2 = (3 * (2 * n) - 2 * edges S) ^ 2 := by
      zify [h2e, show edges S ≤ 3 * n by omega]; ring
    omega
  have hge : m ≤ 3 * n - edges S := by
    by_contra hlt
    push Not at hlt
    have hle : 3 * n - edges S ≤ m - 1 := by omega
    have := 𝓏                   hle 2
    omega
  omega

/-! ### Part 3a: Universal two-vertex peeling lemma -/

private def nbrs (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if Even (p.1 + p.2) then {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1)}
  else {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 - 1)}

private lemma nbrs_card_le (p : ℤ × ℤ) : (nbrs p).card ≤ 3 := by
  unfold nbrs
  split_ifs <;> exact le_trans (𝓘                     _ _)
    (Nat.succ_le_succ (le_trans (𝓘                     _ _) (by simp)))

private lemma mem_nbrs_symm {p q : ℤ × ℤ} : q ∈ nbrs p ↔ p ∈ nbrs q := by
  unfold nbrs
  by_cases hp : Even (p.1 + p.2)
  · rcases hp with ⟨k, hk⟩
    have h1 : ¬Even ((p.1 + 1) + p.2) := by rw [𝒦                   ]; exact ⟨k, by omega⟩
    have h2 : ¬Even ((p.1 - 1) + p.2) := by rw [𝒦                   ]; exact ⟨k - 1, by omega⟩
    have h3 : ¬Even (p.1 + (p.2 + 1)) := by rw [𝒦                   ]; exact ⟨k, by omega⟩
    rw [if_pos ⟨k, hk⟩]
    by_cases hq : Even (q.1 + q.2)
    · rw [if_pos hq]
      constructor <;> intro h
      · simp only [𝒹                , 𝒥                   ] at h
        rcases h with rfl | rfl | rfl
        · exact absurd hq h1
        · exact absurd hq h2
        · exact absurd hq h3
      · simp only [𝒹                , 𝒥                   ] at h
        rcases hq with ⟨l, hl⟩
        rcases h with rfl | rfl | rfl <;> omega
    · rw [if_neg hq]
      simp only [𝒹                , 𝒥                   , Prod.ext_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · right; left; omega
        · left; omega
        · right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · right; left; omega
        · left; omega
        · right; right; omega
  · rw [if_neg hp]
    rw [𝒦                   ] at hp
    rcases hp with ⟨k, hk⟩
    by_cases hq : Even (q.1 + q.2)
    · rw [if_pos hq]
      simp only [𝒹                , 𝒥                   , Prod.ext_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · right; left; omega
        · left; omega
        · right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · right; left; omega
        · left; omega
        · right; right; omega
    · rw [if_neg hq]
      rw [𝒦                   ] at hq
      rcases hq with ⟨l, hl⟩
      simp only [𝒹                , 𝒥                   , Prod.ext_iff]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

private lemma self_not_mem_nbrs (p : ℤ × ℤ) : p ∉ nbrs p := by
  unfold nbrs
  split_ifs <;> simp [Prod.ext_iff] <;> omega

private lemma edges_erase (S : Finset (ℤ × ℤ)) {p : ℤ × ℤ} (hp : p ∈ S) :
    edges (S.erase p) + (S.filter (· ∈ nbrs p)).card = edges S := by
  unfold edges
  have hH : ((S.erase p).filter fun q => (q.1 + 1, q.2) ∈ S.erase p).card +
      (if (p.1 + 1, p.2) ∈ S then 1 else 0) + (if (p.1 - 1, p.2) ∈ S then 1 else 0) =
      (S.filter fun q => (q.1 + 1, q.2) ∈ S).card := by
    set A := S.filter fun q => (q.1 + 1, q.2) ∈ S
    set B := (S.erase p).filter fun q => (q.1 + 1, q.2) ∈ S.erase p
    have hsub : B ⊆ A := by
      intro q hq
      simp only [A, B, 𝒜                , 𝒱               ] at hq ⊢
      exact ⟨hq.1.2, hq.2.2⟩
    have hsdiff : A \ B =
        (if (p.1 + 1, p.2) ∈ S then {p} else ∅) ∪
        (if (p.1 - 1, p.2) ∈ S then {(p.1 - 1, p.2)} else ∅) := by
      ext q
      simp only [A, B, 𝒞               , 𝒜                , 𝒱               , 𝒻               ]
      constructor
      · rintro ⟨⟨hqS, hq1S⟩, hnot⟩
        by_cases hqp : q = p
        · left; subst hqp; simp [hq1S]
        · right
          have hq1p : (q.1 + 1, q.2) = p := by
            by_contra hne; exact hnot ⟨⟨hqp, hqS⟩, ⟨hne, hq1S⟩⟩
          have hqeq : q = (p.1 - 1, p.2) := by
            have := Prod.ext_iff.mp hq1p; ext <;> omega
          subst hqeq; simp [hqS]
      · rintro (h1 | h2)
        · split_ifs at h1 with hm
          · simp only [𝒥                   ] at h1; subst h1
            exact ⟨⟨hp, hm⟩, fun h => h.1.1 rfl⟩
          · simp at h1
        · split_ifs at h2 with hm
          · simp only [𝒥                   ] at h2; subst h2
            refine ⟨⟨hm, by simpa using hp⟩, fun h => h.2.1 (by ext <;> simp)⟩
          · simp at h2
    have hdisj : Disjoint (if (p.1 + 1, p.2) ∈ S then ({p} : Finset (ℤ × ℤ)) else ∅)
        (if (p.1 - 1, p.2) ∈ S then {(p.1 - 1, p.2)} else ∅) := by
      split_ifs <;> simp [Prod.ext_iff]
      omega
    have hcard := 𝓢                                  hsub
    rw [hsdiff, 𝒴                             hdisj] at hcard
    have hc1 : (if (p.1 + 1, p.2) ∈ S then ({p} : Finset (ℤ × ℤ)) else ∅).card =
        if (p.1 + 1, p.2) ∈ S then 1 else 0 := by split_ifs <;> simp
    have hc2 : (if (p.1 - 1, p.2) ∈ S then ({(p.1 - 1, p.2)} : Finset (ℤ × ℤ)) else ∅).card =
        if (p.1 - 1, p.2) ∈ S then 1 else 0 := by split_ifs <;> simp
    omega
  have hV : ((S.erase p).filter fun q => Even (q.1 + q.2) ∧ (q.1, q.2 + 1) ∈ S.erase p).card +
      (if Even (p.1 + p.2) then (if (p.1, p.2 + 1) ∈ S then 1 else 0)
       else (if (p.1, p.2 - 1) ∈ S then 1 else 0)) =
      (S.filter fun q => Even (q.1 + q.2) ∧ (q.1, q.2 + 1) ∈ S).card := by
    set A := S.filter fun q => Even (q.1 + q.2) ∧ (q.1, q.2 + 1) ∈ S
    set B := (S.erase p).filter fun q => Even (q.1 + q.2) ∧ (q.1, q.2 + 1) ∈ S.erase p
    have hsub : B ⊆ A := by
      intro q hq
      simp only [A, B, 𝒜                , 𝒱               ] at hq ⊢
      exact ⟨hq.1.2, hq.2.1, hq.2.2.2⟩
    have hcard := 𝓢                                  hsub
    by_cases he : Even (p.1 + p.2)
    · rw [if_pos he]
      have hsdiff : A \ B = if (p.1, p.2 + 1) ∈ S then {p} else ∅ := by
        ext q
        simp only [A, B, 𝒞               , 𝒜                , 𝒱               ]
        constructor
        · rintro ⟨⟨hqS, hqe, hq1S⟩, hnot⟩
          by_cases hqp : q = p
          · subst hqp; simp [hq1S]
          · exfalso
            have hq1p : (q.1, q.2 + 1) = p := by
              by_contra hne; exact hnot ⟨⟨hqp, hqS⟩, hqe, ⟨hne, hq1S⟩⟩
            rcases he with ⟨k, hk⟩
            rcases hqe with ⟨l, hl⟩
            have := Prod.ext_iff.mp hq1p; omega
        · intro h
          split_ifs at h with hm
          · simp only [𝒥                   ] at h; subst h
            exact ⟨⟨hp, he, hm⟩, fun h' => h'.1.1 rfl⟩
          · simp at h
      rw [hsdiff] at hcard
      have hc : (if (p.1, p.2 + 1) ∈ S then ({p} : Finset (ℤ × ℤ)) else ∅).card =
          if (p.1, p.2 + 1) ∈ S then 1 else 0 := by split_ifs <;> simp
      omega
    · rw [if_neg he]
      have hsdiff : A \ B = if (p.1, p.2 - 1) ∈ S then {(p.1, p.2 - 1)} else ∅ := by
        ext q
        simp only [A, B, 𝒞               , 𝒜                , 𝒱               ]
        constructor
        · rintro ⟨⟨hqS, hqe, hq1S⟩, hnot⟩
          have hqp : q ≠ p := fun h => he (h ▸ hqe)
          have hq1p : (q.1, q.2 + 1) = p := by
            by_contra hne; exact hnot ⟨⟨hqp, hqS⟩, hqe, ⟨hne, hq1S⟩⟩
          have hqeq : q = (p.1, p.2 - 1) := by
            have := Prod.ext_iff.mp hq1p; ext <;> omega
          subst hqeq; simp [hqS]
        · intro h
          split_ifs at h with hm
          · simp only [𝒥                   ] at h; subst h
            have he' : Even (p.1 + (p.2 - 1)) := by
              rw [𝒦                   ] at he; rcases he with ⟨k, hk⟩; exact ⟨k, by omega⟩
            exact ⟨⟨hm, he', by simpa using hp⟩, fun h' => h'.2.2.1 (by ext <;> simp)⟩
          · simp at h
      rw [hsdiff] at hcard
      have hc : (if (p.1, p.2 - 1) ∈ S then ({(p.1, p.2 - 1)} : Finset (ℤ × ℤ)) else ∅).card =
          if (p.1, p.2 - 1) ∈ S then 1 else 0 := by split_ifs <;> simp
      omega
  have hdeg : (S.filter (· ∈ nbrs p)).card =
      (if (p.1 + 1, p.2) ∈ S then 1 else 0) + (if (p.1 - 1, p.2) ∈ S then 1 else 0) +
      (if Even (p.1 + p.2) then (if (p.1, p.2 + 1) ∈ S then 1 else 0)
       else (if (p.1, p.2 - 1) ∈ S then 1 else 0)) := by
    have hfilt : S.filter (· ∈ nbrs p) = (nbrs p).filter (· ∈ S) := by
      ext q; simp [and_comm]
    rw [hfilt]; unfold nbrs
    by_cases he : Even (p.1 + p.2)
    · rw [if_pos he, if_pos he]
      have h12 : (p.1 + 1, p.2) ≠ (p.1 - 1, p.2) := by simp [Prod.ext_iff]; omega
      have h13 : (p.1 + 1, p.2) ≠ (p.1, p.2 + 1) := by simp [Prod.ext_iff]
      have h23 : (p.1 - 1, p.2) ≠ (p.1, p.2 + 1) := by simp [Prod.ext_iff]
      rw [𝓉                   , 𝓉                   , 𝓬                      ]
      split_ifs <;> simp [𝓩                           , h12, h13, h23]
    · rw [if_neg he, if_neg he]
      have h12 : (p.1 + 1, p.2) ≠ (p.1 - 1, p.2) := by simp [Prod.ext_iff]; omega
      have h13 : (p.1 + 1, p.2) ≠ (p.1, p.2 - 1) := by simp [Prod.ext_iff]
      have h23 : (p.1 - 1, p.2) ≠ (p.1, p.2 - 1) := by simp [Prod.ext_iff]
      rw [𝓉                   , 𝓉                   , 𝓬                      ]
      split_ifs <;> simp [𝓩                           , h12, h13, h23]
  omega

private lemma peel_two_vertices (S : Finset (ℤ × ℤ)) (hS : 2 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ edges ((S.erase p).erase q) + 3 ≥ edges S := by
  have hdeg_le : ∀ (T : Finset (ℤ × ℤ)) (v : ℤ × ℤ), (T.filter (· ∈ nbrs v)).card ≤ 3 := fun T v => by
    calc (T.filter (· ∈ nbrs v)).card ≤ (nbrs v).card := 𝒰                   (fun x hx => (𝒜.mp                 hx).2)
      _ ≤ 3 := nbrs_card_le v
  -- Case 1: some vertex has degree 0
  by_cases h0 : ∃ p ∈ S, (S.filter (· ∈ nbrs p)).card = 0
  · rcases h0 with ⟨p, hp, hdeg0⟩
    have hne : (S.erase p).Nonempty := 𝒢.mp               (by rw [𝒲                        hp]; omega)
    rcases hne with ⟨q, hq⟩
    have hqp : q ≠ p := (𝒱.mp                hq).1
    have hqS : q ∈ S := (𝒱.mp                hq).2
    refine ⟨p, hp, q, hqS, hqp.symm, ?_⟩
    have e1 := edges_erase S hp
    have e2 := edges_erase (S.erase p) hq
    have d2 := hdeg_le (S.erase p) q
    omega
  -- Case 2: some vertex has degree 1
  by_cases h1 : ∃ p ∈ S, (S.filter (· ∈ nbrs p)).card = 1
  · rcases h1 with ⟨p, hp, hdeg1⟩
    rcases 𝓐.mp                  hdeg1 with ⟨q, hqeq⟩
    have hqmem : q ∈ S.filter (· ∈ nbrs p) := by rw [hqeq]; simp
    have hqS : q ∈ S := (𝒜.mp                 hqmem).1
    have hqnbr : q ∈ nbrs p := (𝒜.mp                 hqmem).2
    have hqp : p ≠ q := fun h => self_not_mem_nbrs p (h ▸ hqnbr)
    have hqer : q ∈ S.erase p := 𝒱.mpr                ⟨hqp.symm, hqS⟩
    refine ⟨p, hp, q, hqS, hqp, ?_⟩
    have e1 := edges_erase S hp
    have e2 := edges_erase (S.erase p) hqer
    have hp_nbr_q : p ∈ nbrs q := mem_nbrs_symm.mp hqnbr
    have hsub : (S.erase p).filter (· ∈ nbrs q) ⊆ (nbrs q).erase p := by
      intro v hv
      simp only [𝒜                , 𝒱               ] at hv ⊢
      exact ⟨hv.1.1, hv.2⟩
    have d2 : ((S.erase p).filter (· ∈ nbrs q)).card ≤ 2 := by
      calc ((S.erase p).filter (· ∈ nbrs q)).card ≤ ((nbrs q).erase p).card := 𝒰                   hsub
        _ = (nbrs q).card - 1 := 𝒲                        hp_nbr_q
        _ ≤ 2 := by have := nbrs_card_le q; omega
    omega
  -- Case 3: every vertex has degree ≥ 2; pick leftmost on topmost row
  push Not at h0 h1
  have hge2 : ∀ v ∈ S, 2 ≤ (S.filter (· ∈ nbrs v)).card := fun v hv => by
    have := h0 v hv; have := h1 v hv; omega
  have hS_ne : S.Nonempty := 𝒢.mp               (by omega)
  let Ys := S.image Prod.snd
  let ym := Ys.max' (hS_ne.image _)
  let topRow := (S.filter fun v => v.2 = ym).image Prod.fst
  have htop_ne : topRow.Nonempty := by
    rcases 𝒬.mp                (𝒽               Ys (hS_ne.image _)) with ⟨v, hv, hvy⟩
    exact ⟨v.1, 𝒬.mpr                ⟨v, 𝒜.mpr                 ⟨hv, hvy⟩, rfl⟩⟩
  let xm := topRow.min' htop_ne
  let p : ℤ × ℤ := (xm, ym)
  have hp : p ∈ S := by
    rcases 𝒬.mp                (𝓌               topRow htop_ne) with ⟨v, hv, hvx⟩
    have hv' := 𝒜.mp                 hv
    have : v = p := by ext; exact hvx; exact hv'.2
    rw [← this]; exact hv'.1
  have hno_left : (xm - 1, ym) ∉ S := by
    intro hmem
    have : xm - 1 ∈ topRow := 𝒬.mpr                ⟨(xm - 1, ym), 𝒜.mpr                 ⟨hmem, rfl⟩, rfl⟩
    have := 𝒶              topRow (xm - 1) this
    omega
  have hno_above : ∀ x : ℤ, (x, ym + 1) ∉ S := by
    intro x hmem
    have : ym + 1 ∈ Ys := 𝒬.mpr                ⟨(x, ym + 1), hmem, rfl⟩
    have := 𝒷              Ys (ym + 1) this
    omega
  have hp_odd : ¬Even (xm + ym) := by
    intro he
    have hsub : S.filter (· ∈ nbrs p) ⊆ {(xm + 1, ym)} := by
      intro v hv
      simp only [𝒜                , nbrs, p, if_pos he, 𝒹                ,
        𝒥                   ] at hv ⊢
      rcases hv.2 with rfl | rfl | rfl
      · rfl
      · exact absurd hv.1 hno_left
      · exact absurd hv.1 (hno_above xm)
    have := 𝒰                   hsub
    simp at this
    have := hge2 p hp; omega
  -- So p has degree 2, with right neighbor q = (xm + 1, ym) ∈ S
  let q : ℤ × ℤ := (xm + 1, ym)
  have hp_deg : (S.filter (· ∈ nbrs p)).card ≤ 2 := by
    have hsub : S.filter (· ∈ nbrs p) ⊆ {q, (xm, ym - 1)} := by
      intro v hv
      simp only [𝒜                , nbrs, p, if_neg hp_odd, 𝒹                ,
        𝒥                   ] at hv ⊢
      rcases hv.2 with rfl | rfl | rfl
      · left; rfl
      · exact absurd hv.1 hno_left
      · right; rfl
    exact le_trans (𝒰                   hsub) (le_trans (𝓘                     _ _) (by simp))
  have hqS : q ∈ S := by
    by_contra hqnot
    have hsub : S.filter (· ∈ nbrs p) ⊆ {(xm, ym - 1)} := by
      intro v hv
      simp only [𝒜                , nbrs, p, if_neg hp_odd, 𝒹                ,
        𝒥                   ] at hv ⊢
      rcases hv.2 with rfl | rfl | rfl
      · exact absurd hv.1 hqnot
      · exact absurd hv.1 hno_left
      · rfl
    have := 𝒰                   hsub
    simp at this
    have := hge2 p hp; omega
  have hpq : p ≠ q := by simp [p, q, Prod.ext_iff]
  have hq_even : Even (q.1 + q.2) := by
    rw [𝒦                   ] at hp_odd
    rcases hp_odd with ⟨k, hk⟩
    exact ⟨k + 1, by dsimp [q]; omega⟩
  have hq_deg : ((S.erase p).filter (· ∈ nbrs q)).card ≤ 1 := by
    have hsub : (S.erase p).filter (· ∈ nbrs q) ⊆ {(xm + 2, ym)} := by
      intro v hv
      simp only [𝒜                , 𝒱               , nbrs, if_pos hq_even,
        𝒹                , 𝒥                   ] at hv ⊢
      rcases hv.2 with rfl | h2 | rfl
      · dsimp [q]; ext <;> omega
      · exfalso; apply hv.1.1; rw [h2]; dsimp [p, q]; ext <;> omega
      · exact absurd hv.1.2 (hno_above (xm + 1))
    exact le_trans (𝒰                   hsub) (by simp)
  have hqer : q ∈ S.erase p := 𝒱.mpr                ⟨hpq.symm, hqS⟩
  refine ⟨p, hp, q, hqS, hpq, ?_⟩
  have e1 := edges_erase S hp
  have e2 := edges_erase (S.erase p) hqer
  omega

/-! ### Part 3b: Explicit brick-wall box `B_m` -/

private noncomputable def brickBox (y0 y1 u0 u1 v0 v1 : ℤ) : Finset (ℤ × ℤ) :=
  (𝒩          y0 y1).biUnion fun y =>
    (𝒩          (max (2 * u0 - y) (y - 2 * v1 - 1))
                (min (2 * u1 + 1 - y) (y - 2 * v0))).image (fun x => (x, y))

private lemma mem_brickBox {y0 y1 u0 u1 v0 v1 : ℤ} {p : ℤ × ℤ} :
    p ∈ brickBox y0 y1 u0 u1 v0 v1 ↔
      y0 ≤ p.2 ∧ p.2 ≤ y1 ∧ u0 ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 ≤ u1 ∧
      v0 ≤ (p.2 - p.1) / 2 ∧ (p.2 - p.1) / 2 ≤ v1 := by
  simp only [brickBox, 𝓸                 , 𝒯             , 𝒬               ]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, x, ⟨hx0, hx1⟩, hxy⟩
    have hx : p.1 = x := (Prod.ext_iff.mp hxy).1.symm
    have hy : p.2 = y := (Prod.ext_iff.mp hxy).2.symm
    rw [hx, hy]
    simp only [max_le_iff, le_min_iff] at hx0 hx1
    omega
  · rintro ⟨hy0, hy1, hu0, hu1, hv0, hv1⟩
    refine ⟨p.2, ⟨hy0, hy1⟩, p.1, ⟨?_, ?_⟩, rfl⟩
    · simp only [max_le_iff]; omega
    · simp only [le_min_iff]; omega

private lemma brickBox_edges_ge (y0 y1 u0 u1 v0 v1 : ℤ)
    (hy : y0 ≤ y1) (hu : u0 ≤ u1) (hv : v0 ≤ v1) :
    let S := brickBox y0 y1 u0 u1 v0 v1
    3 * (S.card : ℤ) - ((y1 - y0 + 1) + (u1 - u0 + 1) + (v1 - v0 + 1)) ≤ 2 * (edges S : ℤ) := by
  intro S
  let E1 := (S.filter fun p => Even (p.1 + p.2) ∧ (p.1 + 1, p.2) ∈ S).card
  let E2 := (S.filter fun p => ¬Even (p.1 + p.2) ∧ (p.1 + 1, p.2) ∈ S).card
  let E3 := (S.filter fun p => Even (p.1 + p.2) ∧ (p.1, p.2 + 1) ∈ S).card
  have hEH : (S.filter fun p => (p.1 + 1, p.2) ∈ S).card = E1 + E2 := by
    have hdisj : Disjoint (S.filter fun p => Even (p.1 + p.2) ∧ (p.1 + 1, p.2) ∈ S)
        (S.filter fun p => ¬Even (p.1 + p.2) ∧ (p.1 + 1, p.2) ∈ S) := by
      rw [𝓀                     ]; intro p _ h1 h2; exact h2.1 h1.1
    rw [← 𝒴                             hdisj]
    congr 1; ext p; simp only [𝒻               , 𝒜                ]; tauto
  have hedges : edges S = E1 + E2 + E3 := by unfold edges; omega
  -- Missing horizontal right neighbors: at most 1 per y ∈ Icc y0 y1
  have hmissH : ((S.filter fun p => (p.1 + 1, p.2) ∉ S).card : ℤ) ≤ y1 - y0 + 1 := by
    have hle : (S.filter fun p => (p.1 + 1, p.2) ∉ S).card ≤ (𝒩          y0 y1).card := by
      apply 𝒵                            Prod.snd
      · intro p hp
        have hpS := mem_brickBox.mp (𝒜.mp                 hp).1
        exact 𝒯.mpr              ⟨hpS.1, hpS.2.1⟩
      · intro p hp q hq hpy
        have hp1 := mem_brickBox.mp (𝒜.mp                 hp).1
        have hp2 : ¬((p.1 + 1, p.2) ∈ S) := (𝒜.mp                 hp).2
        have hq1 := mem_brickBox.mp (𝒜.mp                 hq).1
        have hq2 : ¬((q.1 + 1, q.2) ∈ S) := (𝒜.mp                 hq).2
        rw [mem_brickBox] at hp2 hq2
        dsimp only at hp2 hq2
        ext
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hp2 ⟨hp1.1, hp1.2.1, by omega, by omega, by omega, by omega⟩
          · exact hq2 ⟨hq1.1, hq1.2.1, by omega, by omega, by omega, by omega⟩
        · exact hpy
    rw [𝓙           ] at hle; omega
  -- Missing nextU neighbors: at most 1 per u ∈ Icc u0 u1
  let nextU : ℤ × ℤ → ℤ × ℤ := fun p =>
    if Even (p.1 + p.2) then (p.1 + 1, p.2) else (p.1, p.2 - 1)
  have hE13 : (S.filter fun p => nextU p ∈ S).card = E1 + E3 := by
    have hdisj : Disjoint (S.filter fun p => Even (p.1 + p.2) ∧ nextU p ∈ S)
        (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextU p ∈ S) := by
      rw [𝓀                     ]; intro p _ h1 h2; exact h2.1 h1.1
    have hunion : (S.filter fun p => nextU p ∈ S) =
        (S.filter fun p => Even (p.1 + p.2) ∧ nextU p ∈ S) ∪
        (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextU p ∈ S) := by
      ext p; simp only [𝒻               , 𝒜                ]; tauto
    rw [hunion, 𝒴                             hdisj]
    have h1 : (S.filter fun p => Even (p.1 + p.2) ∧ nextU p ∈ S).card = E1 := by
      congr 1; ext p; simp only [𝒜                , nextU]
      constructor <;> rintro ⟨hp, he, hm⟩ <;> simp [he] at hm ⊢ <;> exact ⟨hp, hm⟩
    have h2 : (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextU p ∈ S).card = E3 := by
      apply 𝓍               (fun p _ => (p.1, p.2 - 1))
      · intro p hp
        simp only [𝒜                , nextU] at hp ⊢
        rw [if_neg hp.2.1] at hp
        refine ⟨hp.2.2, ?_, by simp [hp.1]⟩
        rw [𝒦                   ] at hp; rcases hp.2.1 with ⟨k, hk⟩; exact ⟨k, by omega⟩
      · intro p _ q _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
      · intro p hp
        simp only [𝒜                ] at hp
        refine ⟨(p.1, p.2 + 1), ?_, by simp⟩
        simp only [𝒜                , nextU]
        have hodd : ¬Even (p.1 + (p.2 + 1)) := by
          rcases hp.2.1 with ⟨k, hk⟩; rw [𝒦                   ]; exact ⟨k, by omega⟩
        rw [if_neg hodd]; exact ⟨hp.2.2, hodd, by simp [hp.1]⟩
    omega
  have hmissU : ((S.filter fun p => nextU p ∉ S).card : ℤ) ≤ u1 - u0 + 1 := by
    have hle : (S.filter fun p => nextU p ∉ S).card ≤ (𝒩          u0 u1).card := by
      apply 𝒵                            (fun p => (p.1 + p.2) / 2)
      · intro p hp
        have hpS := mem_brickBox.mp (𝒜.mp                 hp).1
        exact 𝒯.mpr              ⟨hpS.2.2.1, hpS.2.2.2.1⟩
      · intro p hp q hq hpu
        dsimp only at hpu
        have hp1 := mem_brickBox.mp (𝒜.mp                 hp).1
        have hp2 : nextU p ∉ S := (𝒜.mp                 hp).2
        have hq1 := mem_brickBox.mp (𝒜.mp                 hq).1
        have hq2 : nextU q ∉ S := (𝒜.mp                 hq).2
        dsimp [nextU] at hp2 hq2
        rw [mem_brickBox] at hp2 hq2
        by_cases hpe : Even (p.1 + p.2) <;> by_cases hqe : Even (q.1 + q.2)
        · rw [if_pos hpe] at hp2; rw [if_pos hqe] at hq2
          dsimp only at hp2 hq2
          rcases hpe with ⟨kp, hkp⟩; rcases hqe with ⟨kq, hkq⟩
          have hpv : (p.2 - p.1) / 2 = v0 := by
            by_contra hne; exact hp2 ⟨hp1.1, hp1.2.1, by omega, by omega, by omega, by omega⟩
          have hqv : (q.2 - q.1) / 2 = v0 := by
            by_contra hne; exact hq2 ⟨hq1.1, hq1.2.1, by omega, by omega, by omega, by omega⟩
          have hkeq : kp = kq := by omega
          ext <;> omega
        · rw [if_pos hpe] at hp2; rw [if_neg hqe] at hq2
          dsimp only at hp2 hq2
          rcases hpe with ⟨kp, hkp⟩
          rw [𝒦                   ] at hqe; rcases hqe with ⟨kq, hkq⟩
          have hpv : (p.2 - p.1) / 2 = v0 := by
            by_contra hne; exact hp2 ⟨hp1.1, hp1.2.1, by omega, by omega, by omega, by omega⟩
          have hqy : q.2 = y0 := by
            by_contra hne; exact hq2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hkeq : kp = kq := by omega
          omega
        · rw [if_neg hpe] at hp2; rw [if_pos hqe] at hq2
          dsimp only at hp2 hq2
          rw [𝒦                   ] at hpe; rcases hpe with ⟨kp, hkp⟩
          rcases hqe with ⟨kq, hkq⟩
          have hpy : p.2 = y0 := by
            by_contra hne; exact hp2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hqv : (q.2 - q.1) / 2 = v0 := by
            by_contra hne; exact hq2 ⟨hq1.1, hq1.2.1, by omega, by omega, by omega, by omega⟩
          have hkeq : kp = kq := by omega
          omega
        · rw [if_neg hpe] at hp2; rw [if_neg hqe] at hq2
          dsimp only at hp2 hq2
          rw [𝒦                   ] at hpe hqe
          rcases hpe with ⟨kp, hkp⟩; rcases hqe with ⟨kq, hkq⟩
          have hpy : p.2 = y0 := by
            by_contra hne; exact hp2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hqy : q.2 = y0 := by
            by_contra hne; exact hq2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hkeq : kp = kq := by omega
          ext <;> omega
    rw [𝓙           ] at hle; omega
  -- Missing nextV neighbors: at most 1 per v ∈ Icc v0 v1
  let nextV : ℤ × ℤ → ℤ × ℤ := fun p =>
    if Even (p.1 + p.2) then (p.1, p.2 + 1) else (p.1 + 1, p.2)
  have hE23 : (S.filter fun p => nextV p ∈ S).card = E2 + E3 := by
    have hdisj : Disjoint (S.filter fun p => Even (p.1 + p.2) ∧ nextV p ∈ S)
        (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextV p ∈ S) := by
      rw [𝓀                     ]; intro p _ h1 h2; exact h2.1 h1.1
    have hunion : (S.filter fun p => nextV p ∈ S) =
        (S.filter fun p => Even (p.1 + p.2) ∧ nextV p ∈ S) ∪
        (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextV p ∈ S) := by
      ext p; simp only [𝒻               , 𝒜                ]; tauto
    rw [hunion, 𝒴                             hdisj]
    have h1 : (S.filter fun p => Even (p.1 + p.2) ∧ nextV p ∈ S).card = E3 := by
      congr 1; ext p; simp only [𝒜                , nextV]
      constructor <;> rintro ⟨hp, he, hm⟩ <;> simp [he] at hm ⊢ <;> exact ⟨hp, hm⟩
    have h2 : (S.filter fun p => ¬Even (p.1 + p.2) ∧ nextV p ∈ S).card = E2 := by
      congr 1; ext p; simp only [𝒜                , nextV]
      constructor <;> rintro ⟨hp, he, hm⟩ <;> simp [he] at hm ⊢ <;> exact ⟨hp, hm⟩
    omega
  have hmissV : ((S.filter fun p => nextV p ∉ S).card : ℤ) ≤ v1 - v0 + 1 := by
    have hle : (S.filter fun p => nextV p ∉ S).card ≤ (𝒩          v0 v1).card := by
      apply 𝒵                            (fun p => (p.2 - p.1) / 2)
      · intro p hp
        have hpS := mem_brickBox.mp (𝒜.mp                 hp).1
        exact 𝒯.mpr              ⟨hpS.2.2.2.2.1, hpS.2.2.2.2.2⟩
      · intro p hp q hq hpv
        dsimp only at hpv
        have hp1 := mem_brickBox.mp (𝒜.mp                 hp).1
        have hp2 : nextV p ∉ S := (𝒜.mp                 hp).2
        have hq1 := mem_brickBox.mp (𝒜.mp                 hq).1
        have hq2 : nextV q ∉ S := (𝒜.mp                 hq).2
        dsimp [nextV] at hp2 hq2
        rw [mem_brickBox] at hp2 hq2
        by_cases hpe : Even (p.1 + p.2) <;> by_cases hqe : Even (q.1 + q.2)
        · rw [if_pos hpe] at hp2; rw [if_pos hqe] at hq2
          dsimp only at hp2 hq2
          rcases hpe with ⟨kp, hkp⟩; rcases hqe with ⟨kq, hkq⟩
          have hpy : p.2 = y1 := by
            by_contra hne; exact hp2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hqy : q.2 = y1 := by
            by_contra hne; exact hq2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hvp : p.2 - p.1 = 2 * ((p.2 - p.1) / 2) := by omega
          have hvq : q.2 - q.1 = 2 * ((q.2 - q.1) / 2) := by omega
          ext <;> omega
        · rw [if_pos hpe] at hp2; rw [if_neg hqe] at hq2
          dsimp only at hp2 hq2
          rcases hpe with ⟨kp, hkp⟩
          rw [𝒦                   ] at hqe; rcases hqe with ⟨kq, hkq⟩
          have hpy : p.2 = y1 := by
            by_contra hne; exact hp2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hqu : (q.1 + q.2) / 2 = u1 := by
            by_contra hne; exact hq2 ⟨hq1.1, hq1.2.1, by omega, by omega, by omega, by omega⟩
          have hvp : p.2 - p.1 = 2 * ((p.2 - p.1) / 2) := by omega
          have hvq : q.2 - q.1 = 2 * ((q.2 - q.1) / 2) + 1 := by omega
          have hqu2 : q.1 + q.2 = 2 * u1 + 1 := by omega
          omega
        · rw [if_neg hpe] at hp2; rw [if_pos hqe] at hq2
          dsimp only at hp2 hq2
          rw [𝒦                   ] at hpe; rcases hpe with ⟨kp, hkp⟩
          rcases hqe with ⟨kq, hkq⟩
          have hpu : (p.1 + p.2) / 2 = u1 := by
            by_contra hne; exact hp2 ⟨hp1.1, hp1.2.1, by omega, by omega, by omega, by omega⟩
          have hqy : q.2 = y1 := by
            by_contra hne; exact hq2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hvp : p.2 - p.1 = 2 * ((p.2 - p.1) / 2) + 1 := by omega
          have hvq : q.2 - q.1 = 2 * ((q.2 - q.1) / 2) := by omega
          have hpu2 : p.1 + p.2 = 2 * u1 + 1 := by omega
          omega
        · rw [if_neg hpe] at hp2; rw [if_neg hqe] at hq2
          dsimp only at hp2 hq2
          rw [𝒦                   ] at hpe hqe
          rcases hpe with ⟨kp, hkp⟩; rcases hqe with ⟨kq, hkq⟩
          have hpu : (p.1 + p.2) / 2 = u1 := by
            by_contra hne; exact hp2 ⟨hp1.1, hp1.2.1, by omega, by omega, by omega, by omega⟩
          have hqu : (q.1 + q.2) / 2 = u1 := by
            by_contra hne; exact hq2 ⟨hq1.1, hq1.2.1, by omega, by omega, by omega, by omega⟩
          have hvp : p.2 - p.1 = 2 * ((p.2 - p.1) / 2) + 1 := by omega
          have hvq : q.2 - q.1 = 2 * ((q.2 - q.1) / 2) + 1 := by omega
          have hpu2 : p.1 + p.2 = 2 * u1 + 1 := by omega
          have hqu2 : q.1 + q.2 = 2 * u1 + 1 := by omega
          ext <;> omega
    rw [𝓙           ] at hle; omega
  have hcompH := card_filter_add_not S (fun p => (p.1 + 1, p.2) ∈ S)
  have hcompU := card_filter_add_not S (fun p => nextU p ∈ S)
  have hcompV := card_filter_add_not S (fun p => nextV p ∈ S)
  omega

private lemma brickBox_card (y0 y1 u0 u1 v0 v1 : ℤ) :
    ((brickBox y0 y1 u0 u1 v0 v1).card : ℤ) =
      ∑ y ∈ 𝒩          y0 y1,
        max 0 (min (2 * u1 + 1 - y) (y - 2 * v0) - max (2 * u0 - y) (y - 2 * v1 - 1) + 1) := by
  unfold brickBox
  rw [𝓼                  ]
  · push_cast
    apply 𝓂                rfl
    intro y _
    rw [𝓈                              _ (fun a b h => (Prod.ext_iff.mp h).1), 𝓙           ]
    omega
  · intro y1' _ y2' _ hne
    exact 𝓊.mpr                    fun p hp1 hp2 => by
      rcases 𝒬.mp                hp1 with ⟨x1, _, rfl⟩
      rcases 𝒬.mp                hp2 with ⟨x2, _, h⟩
      exact hne (Prod.ext_iff.mp h).2.symm

private lemma sum_Icc_linear_pos (k : ℕ) (c : ℤ) :
    ∑ y ∈ 𝒩          (1 : ℤ) (k : ℤ), (c - 2 * y) = (k : ℤ) * c - (k : ℤ) * ((k : ℤ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : 𝒩          (1 : ℤ) ((k + 1 : ℕ) : ℤ) =
        insert ((k + 1 : ℕ) : ℤ) (𝒩          (1 : ℤ) (k : ℤ)) := by
      ext y; simp only [𝒯             , 𝒹                ]; omega
    rw [hsplit, 𝓥                 (by simp), ih]
    push_cast; ring

private lemma sum_Icc_linear_neg (k : ℕ) (c : ℤ) :
    ∑ y ∈ 𝒩          (-(k : ℤ) + 1) 0, (c + 2 * y) = (k : ℤ) * c - (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : 𝒩          (-((k + 1 : ℕ) : ℤ) + 1) 0 =
        insert (-((k : ℤ))) (𝒩          (-(k : ℤ) + 1) 0) := by
      ext y; simp only [𝒯             , 𝒹                ]; omega
    rw [hsplit, 𝓥                 (by simp), ih]
    push_cast; ring

private lemma exists_box_m (m : ℕ) (hm : 2 ≤ m) :
    ∃ S : Finset (ℤ × ℤ), S.card = 2 * (m ^ 2 / 3) ∧ 3 * (m ^ 2 / 3) - m ≤ edges S := by
  set k : ℕ := m / 3
  have hmod : m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · -- m = 3k (with k ≥ 1)
    have hk : 1 ≤ k := by omega
    let S := brickBox (-(k : ℤ) + 1) k (-(k : ℤ) + 1) k (-(k : ℤ)) (k - 1)
    have hcard : (S.card : ℤ) = 6 * (k : ℤ) ^ 2 := by
      rw [brickBox_card]
      have hsplit : 𝒩          (-(k : ℤ) + 1) k =
          𝒩          (-(k : ℤ) + 1) 0 ∪ 𝒩          1 k := by
        ext y; simp only [𝒯             , 𝒻               ]; omega
      have hdisj : Disjoint (𝒩          (-(k : ℤ) + 1) 0) (𝒩          (1 : ℤ) k) := by
        rw [𝓊                   ]; intro y h1 h2
        simp only [𝒯             ] at h1 h2; omega
      rw [hsplit, 𝓨                hdisj]
      have s1 : ∑ y ∈ 𝒩          (-(k : ℤ) + 1) 0,
          max 0 (min (2 * (k : ℤ) + 1 - y) (y - 2 * -(k : ℤ)) -
            max (2 * (-(k : ℤ) + 1) - y) (y - 2 * ((k : ℤ) - 1) - 1) + 1) =
          ∑ y ∈ 𝒩          (-(k : ℤ) + 1) 0, (4 * (k : ℤ) - 1 + 2 * y) := by
        apply 𝓂                rfl; intro y hy
        simp only [𝒯             ] at hy; omega
      have s2 : ∑ y ∈ 𝒩          (1 : ℤ) k,
          max 0 (min (2 * (k : ℤ) + 1 - y) (y - 2 * -(k : ℤ)) -
            max (2 * (-(k : ℤ) + 1) - y) (y - 2 * ((k : ℤ) - 1) - 1) + 1) =
          ∑ y ∈ 𝒩          (1 : ℤ) k, (4 * (k : ℤ) + 1 - 2 * y) := by
        apply 𝓂                rfl; intro y hy
        simp only [𝒯             ] at hy; omega
      rw [s1, s2, sum_Icc_linear_neg, sum_Icc_linear_pos]; ring
    have hedge := brickBox_edges_ge (-(k : ℤ) + 1) k (-(k : ℤ) + 1) k (-(k : ℤ)) (k - 1)
      (by omega) (by omega) (by omega)
    have hdiv : m ^ 2 / 3 = 3 * k ^ 2 := by
      rw [hm0]; have : (3 * k) ^ 2 = 3 * (3 * k ^ 2) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    refine ⟨S, ?_, ?_⟩
    · have : S.card = 6 * k ^ 2 := by exact_mod_cast hcard
      omega
    · dsimp only at hedge
      have hc : (S.card : ℤ) = 6 * (k : ℤ) ^ 2 := hcard
      have hdiv_z : ((m ^ 2 / 3 : ℕ) : ℤ) = 3 * (k : ℤ) ^ 2 := by exact_mod_cast hdiv
      have hm_z : (m : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hm0
      have hge_z : 3 * ((m ^ 2 / 3 : ℕ) : ℤ) - (m : ℤ) ≤ (edges S : ℤ) := by
        dsimp only [S] at hc ⊢; linarith
      omega
  · -- m = 3k + 1 (with k ≥ 1)
    have hk : 1 ≤ k := by omega
    let S := brickBox (-(k : ℤ) + 1) k (-(k : ℤ)) k (-(k : ℤ)) k
    have hcard : (S.card : ℤ) = 6 * (k : ℤ) ^ 2 + 4 * (k : ℤ) := by
      rw [brickBox_card]
      have hsplit : 𝒩          (-(k : ℤ) + 1) k =
          𝒩          (-(k : ℤ) + 1) 0 ∪ 𝒩          1 k := by
        ext y; simp only [𝒯             , 𝒻               ]; omega
      have hdisj : Disjoint (𝒩          (-(k : ℤ) + 1) 0) (𝒩          (1 : ℤ) k) := by
        rw [𝓊                   ]; intro y h1 h2
        simp only [𝒯             ] at h1 h2; omega
      rw [hsplit, 𝓨                hdisj]
      have s1 : ∑ y ∈ 𝒩          (-(k : ℤ) + 1) 0,
          max 0 (min (2 * (k : ℤ) + 1 - y) (y - 2 * -(k : ℤ)) -
            max (2 * -(k : ℤ) - y) (y - 2 * (k : ℤ) - 1) + 1) =
          ∑ y ∈ 𝒩          (-(k : ℤ) + 1) 0, (4 * (k : ℤ) + 1 + 2 * y) := by
        apply 𝓂                rfl; intro y hy
        simp only [𝒯             ] at hy; omega
      have s2 : ∑ y ∈ 𝒩          (1 : ℤ) k,
          max 0 (min (2 * (k : ℤ) + 1 - y) (y - 2 * -(k : ℤ)) -
            max (2 * -(k : ℤ) - y) (y - 2 * (k : ℤ) - 1) + 1) =
          ∑ y ∈ 𝒩          (1 : ℤ) k, (4 * (k : ℤ) + 3 - 2 * y) := by
        apply 𝓂                rfl; intro y hy
        simp only [𝒯             ] at hy; omega
      rw [s1, s2, sum_Icc_linear_neg, sum_Icc_linear_pos]; ring
    have hedge := brickBox_edges_ge (-(k : ℤ) + 1) k (-(k : ℤ)) k (-(k : ℤ)) k
      (by omega) (by omega) (by omega)
    have hdiv : m ^ 2 / 3 = 3 * k ^ 2 + 2 * k := by
      rw [hm1]; have : (3 * k + 1) ^ 2 = 3 * (3 * k ^ 2 + 2 * k) + 1 := by ring
      omega
    refine ⟨S, ?_, ?_⟩
    · have : S.card = 6 * k ^ 2 + 4 * k := by exact_mod_cast hcard
      omega
    · dsimp only at hedge
      have hc : (S.card : ℤ) = 6 * (k : ℤ) ^ 2 + 4 * (k : ℤ) := hcard
      have hdiv_z : ((m ^ 2 / 3 : ℕ) : ℤ) = 3 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by exact_mod_cast hdiv
      have hm_z : (m : ℤ) = 3 * (k : ℤ) + 1 := by exact_mod_cast hm1
      have hge_z : 3 * ((m ^ 2 / 3 : ℕ) : ℤ) - (m : ℤ) ≤ (edges S : ℤ) := by
        dsimp only [S] at hc ⊢; linarith
      omega
  · -- m = 3k + 2 (k ≥ 0)
    let S := brickBox (-(k : ℤ)) k (-(k : ℤ)) k (-(k : ℤ) - 1) k
    have hcard : (S.card : ℤ) = 6 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 2 := by
      rw [brickBox_card]
      have hsplit : 𝒩          (-(k : ℤ)) k =
          insert (0 : ℤ) (𝒩          (-(k : ℤ)) (-1) ∪ 𝒩          1 k) := by
        ext y; simp only [𝒯             , 𝒹                , 𝒻               ]; omega
      have h0not : (0 : ℤ) ∉ 𝒩          (-(k : ℤ)) (-1) ∪ 𝒩          1 k := by
        simp only [𝒻               , 𝒯             ]; omega
      have hdisj : Disjoint (𝒩          (-(k : ℤ)) (-1)) (𝒩          (1 : ℤ) k) := by
        rw [𝓊                   ]; intro y h1 h2
        simp only [𝒯             ] at h1 h2; omega
      rw [hsplit, 𝓥                 h0not, 𝓨                hdisj]
      have s0 : max (0 : ℤ) (min (2 * (k : ℤ) + 1 - 0) (0 - 2 * (-(k : ℤ) - 1)) -
          max (2 * -(k : ℤ) - 0) (0 - 2 * (k : ℤ) - 1) + 1) = 4 * (k : ℤ) + 2 := by omega
      have s1 : ∑ y ∈ 𝒩          (-(k : ℤ)) (-1),
          max 0 (min (2 * (k : ℤ) + 1 - y) (y - 2 * (-(k : ℤ) - 1)) -
            max (2 * -(k : ℤ) - y) (y - 2 * (k : ℤ) - 1) + 1) =
          ∑ y ∈ 𝒩          (1 : ℤ) k, (4 * (k : ℤ) + 3 - 2 * y) := by
        apply 𝓵              (fun y _ => -y)
        · intro y hy; simp only [𝒯             ] at hy ⊢; omega
        · intro y1 _ y2 _ h; omega
        · intro y hy; exact ⟨-y, by simp only [𝒯             ] at hy ⊢; omega, by omega⟩
        · intro y hy; simp only [𝒯             ] at hy; omega
      have s2 : ∑ y ∈ 𝒩          (1 : ℤ) k,
          max 0 (min (2 * (k : ℤ) + 1 - y) (y - 2 * (-(k : ℤ) - 1)) -
            max (2 * -(k : ℤ) - y) (y - 2 * (k : ℤ) - 1) + 1) =
          ∑ y ∈ 𝒩          (1 : ℤ) k, (4 * (k : ℤ) + 3 - 2 * y) := by
        apply 𝓂                rfl; intro y hy
        simp only [𝒯             ] at hy; omega
      rw [s0, s1, s2, sum_Icc_linear_pos]; ring
    have hedge := brickBox_edges_ge (-(k : ℤ)) k (-(k : ℤ)) k (-(k : ℤ) - 1) k
      (by omega) (by omega) (by omega)
    have hdiv : m ^ 2 / 3 = 3 * k ^ 2 + 4 * k + 1 := by
      rw [hm2]; have : (3 * k + 2) ^ 2 = 3 * (3 * k ^ 2 + 4 * k + 1) + 1 := by ring
      omega
    refine ⟨S, ?_, ?_⟩
    · have : S.card = 6 * k ^ 2 + 8 * k + 2 := by exact_mod_cast hcard
      omega
    · dsimp only at hedge
      have hc : (S.card : ℤ) = 6 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 2 := hcard
      have hdiv_z : ((m ^ 2 / 3 : ℕ) : ℤ) = 3 * (k : ℤ) ^ 2 + 4 * (k : ℤ) + 1 := by exact_mod_cast hdiv
      have hm_z : (m : ℤ) = 3 * (k : ℤ) + 2 := by exact_mod_cast hm2
      have hge_z : 3 * ((m ^ 2 / 3 : ℕ) : ℤ) - (m : ℤ) ≤ (edges S : ℤ) := by
        dsimp only [S] at hc ⊢; linarith
      omega

private lemma peel_pairs (t : ℕ) :
    ∀ (S : Finset (ℤ × ℤ)) (n m : ℕ), S.card = 2 * (n + t) → 3 * (n + t) - m ≤ edges S →
      ∃ T : Finset (ℤ × ℤ), T.card = 2 * n ∧ 3 * n - m ≤ edges T := by
  induction t with
  | zero =>
    intro S n m hcard hedge
    exact ⟨S, by simpa using hcard, by simpa using hedge⟩
  | succ t ih =>
    intro S n m hcard hedge
    have hS2 : 2 ≤ S.card := by omega
    rcases peel_two_vertices S hS2 with ⟨p, hp, q, hq, hpq, hpeel⟩
    have hqer : q ∈ S.erase p := 𝒱.mpr                ⟨hpq.symm, hq⟩
    let S' := (S.erase p).erase q
    have hcard' : S'.card = 2 * (n + t) := by
      dsimp [S']
      rw [𝒲                        hqer, 𝒲                        hp]
      omega
    have hedge' : 3 * (n + t) - m ≤ edges S' := by
      dsimp only [S']; omega
    exact ih S' n m hcard' hedge'

private lemma exists_lower_bound (n m : ℕ) (hn : 0 < n) (hm2 : 3 * n ≤ m ^ 2) :
    ∃ S : Finset (ℤ × ℤ), S.card = 2 * n ∧ 3 * n - m ≤ edges S := by
  have hm_ge2 : 2 ≤ m := by
    by_contra h; push Not at h
    have : m ≤ 1 := by omega
    have := 𝓏                   this 2
    omega
  rcases exists_box_m m hm_ge2 with ⟨B, hBcard, hBedge⟩
  have hle : n ≤ m ^ 2 / 3 := by omega
  set t := m ^ 2 / 3 - n
  have hnt : n + t = m ^ 2 / 3 := by omega
  rw [← hnt] at hBcard hBedge
  exact peel_pairs t B n m hBcard hBedge

/-! ### Part 4: Main theorem -/

private lemma a_two_mul_eq (n : ℕ) (hn : 0 < n) :
    a (2 * n) = 3 * n - (𝓆        (3 * n - 1) + 1) := by
  set m := 𝓆        (3 * n - 1) + 1
  have hm1 : (m - 1) ^ 2 < 3 * n := by
    have : (m - 1) ^ 2 = 𝓆        (3 * n - 1) ^ 2 := by simp [m]
    rw [this]
    have hle := 𝓳           (3 * n - 1)
    have : 𝓆        (3 * n - 1) ^ 2 = 𝓆        (3 * n - 1) * 𝓆        (3 * n - 1) := sq _
    omega
  have hm2 : 3 * n ≤ m ^ 2 := by
    have hlt := 𝓯                (3 * n - 1)
    have hlt' : 3 * n - 1 < m * m := by simpa [m, 𝓮                  ] using hlt
    have : m ^ 2 = m * m := sq _
    omega
  rcases exists_lower_bound n m hn hm2 with ⟨S0, hS0_card, hS0_edge⟩
  have hS0_upper := edges_upper_bound n m hm1 S0 hS0_card
  have hS0_eq : edges S0 = 3 * n - m := by omega
  unfold a
  apply le_antisymm
  · apply csSup_le
    · exact ⟨edges S0, S0, hS0_card, rfl⟩
    · rintro e ⟨S, hS, rfl⟩
      exact edges_upper_bound n m hm1 S hS
  · apply le_csSup
    · exact ⟨3 * n - m, by rintro e ⟨S, hS, rfl⟩; exact edges_upper_bound n m hm1 S hS⟩
    · exact ⟨S0, hS0_card, hS0_eq⟩

theorem solution : type_of% @OMA.S_oeis_a263135.main := by
  intro n hn
  rw [a_two_mul_eq n hn]
  set m := 𝓆        (3 * n - 1) + 1
  have hm1 : (m - 1) ^ 2 < 3 * n := by
    have : (m - 1) ^ 2 = 𝓆        (3 * n - 1) ^ 2 := by simp [m]
    rw [this]
    have hle := 𝓳           (3 * n - 1)
    have : 𝓆        (3 * n - 1) ^ 2 = 𝓆        (3 * n - 1) * 𝓆        (3 * n - 1) := sq _
    omega
  have hm2 : 3 * n ≤ m ^ 2 := by
    have hlt := 𝓯                (3 * n - 1)
    have hlt' : 3 * n - 1 < m * m := by simpa [m, 𝓮                  ] using hlt
    have : m ^ 2 = m * m := sq _
    omega
  have hle : m ≤ 3 * n := by
    by_contra hgt; push Not at hgt
    have : m - 1 ≥ 3 * n := by omega
    have h1 : (3 * n) ^ 2 ≤ (m - 1) ^ 2 := 𝓏                   this 2
    nlinarith
  have hform := formula_sum n m hn hm1 hm2
  have hcast : ((3 * n - m : ℕ) : ℤ) = 3 * (n : ℤ) - (m : ℤ) := 𝓲             hle
  omega

end OMA.A263135Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a263135.main :=
  OMA.A263135Proof.solution
