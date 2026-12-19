import OMAReductions.R_gillibert_fair_traversal_R1_H2_R2

open SimpleGraph
open Finset Pointwise

namespace OMAFairTraversal

/- The rational greedy-vector lemma below is adapted from FTAbelian.lean,
   Copyright 2026 Ming-Chih Kao, Apache-2.0, left-to-solve-palomar. -/

section Weber
variable {ι : Type*} [DecidableEq ι] (v : Finset ι → ℚ)

/-- Greedy (marginal) vector of `v` along the ordering `L`, starting from the placed set `F`. -/
def greedy : Finset ι → List ι → ι → ℚ
  | _, [] => 0
  | F, a :: L => Pi.single a (v (insert a F) - v F) + greedy (insert a F) L

@[simp] lemma greedy_nil (F : Finset ι) : greedy v F [] = 0 := rfl

lemma greedy_cons (F : Finset ι) (a : ι) (L : List ι) :
    greedy v F (a :: L) = Pi.single a (v (insert a F) - v F) + greedy v (insert a F) L := rfl

lemma greedy_append (F : Finset ι) (L₁ L₂ : List ι) :
    greedy v F (L₁ ++ L₂) = greedy v F L₁ + greedy v (F ∪ L₁.toFinset) L₂ := by
  induction L₁ generalizing F with
  | nil => simp
  | cons a L ih =>
    rw [List.cons_append, greedy_cons, greedy_cons, ih, add_assoc,
      show insert a F ∪ L.toFinset = F ∪ (a :: L).toFinset by
        ext; simp only [mem_union, mem_insert, List.toFinset_cons]; tauto]

/-- The greedy vectors of orderings of `R` (relative to `F`). -/
def Gset (F R : Finset ι) : Set (ι → ℚ) :=
  {y | ∃ L : List ι, L.Nodup ∧ L.toFinset = R ∧ y = greedy v F L}

/-- `x` lies in the anticore of the contracted game on `R`. -/
def Adm (F R : Finset ι) (x : ι → ℚ) : Prop :=
  (∀ j, j ∉ R → x j = 0) ∧ (∀ U ⊆ R, ∑ j ∈ U, x j ≤ v (F ∪ U) - v F) ∧
    ∑ j ∈ R, x j = v (F ∪ R) - v F

lemma split_step (R : Finset ι)
    (IH : ∀ R' : Finset ι, R'.card < R.card → ∀ F x, Adm v F R' x → x ∈ convexHull ℚ (Gset v F R'))
    (F : Finset ι) (x : ι → ℚ) (hx : Adm v F R x) (U : Finset ι) (hU : U ⊆ R) (hU0 : U.Nonempty)
    (hUR : U ≠ R) (ht : ∑ j ∈ U, x j = v (F ∪ U) - v F) :
    x ∈ convexHull ℚ (Gset v F R) := by
  obtain ⟨hsupp, hle, heq⟩ := hx
  set x₁ : ι → ℚ := fun j => if j ∈ U then x j else 0 with hx₁
  set x₂ : ι → ℚ := fun j => if j ∈ U then 0 else x j with hx₂
  have hsplit : x = x₁ + x₂ := by
    funext j; simp only [Pi.add_apply, hx₁, hx₂]; split_ifs <;> simp
  have hs₁ : ∀ W ⊆ U, ∑ j ∈ W, x₁ j = ∑ j ∈ W, x j := fun W hW =>
    sum_congr rfl fun j hj => by simp [hx₁, hW hj]
  have hs₂ : ∀ W, Disjoint W U → ∑ j ∈ W, x₂ j = ∑ j ∈ W, x j := fun W hW =>
    sum_congr rfl fun j hj => by simp [hx₂, Finset.disjoint_left.1 hW hj]
  have hA₁ : Adm v F U x₁ := by
    refine ⟨fun j hj => by simp [hx₁, hj], fun W hW => ?_, ?_⟩
    · rw [hs₁ W hW]; exact hle W (hW.trans hU)
    · rw [hs₁ U le_rfl, ht]
  have hA₂ : Adm v (F ∪ U) (R \ U) x₂ := by
    refine ⟨fun j hj => ?_, fun W hW => ?_, ?_⟩
    · by_cases hjU : j ∈ U
      · simp [hx₂, hjU]
      · simp only [hx₂, hjU, if_false]
        exact hsupp j (fun hjR => hj (mem_sdiff.2 ⟨hjR, hjU⟩))
    · have hWU : Disjoint W U := disjoint_of_subset_left hW sdiff_disjoint
      rw [hs₂ W hWU]
      have h1 := hle (U ∪ W) (union_subset hU (hW.trans sdiff_subset))
      rw [sum_union hWU.symm, ht, ← union_assoc] at h1
      linarith
    · have hWU : Disjoint (R \ U) U := sdiff_disjoint
      rw [hs₂ _ hWU]
      have h1 := heq
      rw [← union_sdiff_of_subset hU, sum_union hWU.symm, ht, ← union_assoc] at h1
      linarith
  have hc₁ : U.card < R.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hU, hUR⟩)
  have hc₂ : (R \ U).card < R.card := by
    rw [card_sdiff_of_subset hU]
    have := hU0.card_pos
    have := card_le_card hU
    omega
  have h₁ := IH U hc₁ F x₁ hA₁
  have h₂ := IH (R \ U) hc₂ (F ∪ U) x₂ hA₂
  have hmem : x ∈ convexHull ℚ (Gset v F U + Gset v (F ∪ U) (R \ U)) := by
    rw [convexHull_add, hsplit]; exact Set.add_mem_add h₁ h₂
  refine convexHull_mono ?_ hmem
  rintro y ⟨y₁, ⟨L₁, hn₁, hL₁, rfl⟩, y₂, ⟨L₂, hn₂, hL₂, rfl⟩, rfl⟩
  refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 : a ∈ U := by rw [← hL₁]; exact List.mem_toFinset.2 ha
    have h2 : a ∈ R \ U := by rw [← hL₂]; exact List.mem_toFinset.2 hb
    exact (mem_sdiff.1 h2).2 h1
  · rw [List.toFinset_append, hL₁, hL₂, union_sdiff_of_subset hU]
  · rw [greedy_append, hL₁]

/-- slack of a set -/
def slack (F : Finset ι) (x : ι → ℚ) (U : Finset ι) : ℚ := v (F ∪ U) - v F - ∑ j ∈ U, x j

/-- `e_i - e_j` -/
def dlt (i j : ι) : ι → ℚ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)

lemma sum_dlt (i j : ι) (U : Finset ι) :
    ∑ k ∈ U, dlt i j k = (if i ∈ U then 1 else 0) - (if j ∈ U then 1 else 0) := by
  simp [dlt, sum_sub_distrib, sum_ite_eq']

lemma perturb (R : Finset ι)
    (IH : ∀ R' : Finset ι, R'.card < R.card → ∀ F x, Adm v F R' x → x ∈ convexHull ℚ (Gset v F R'))
    (F : Finset ι) (x : ι → ℚ) (hx : Adm v F R x)
    (hnt : ∀ U ⊆ R, U.Nonempty → U ≠ R → ∑ j ∈ U, x j < v (F ∪ U) - v F)
    (i j : ι) (hi : i ∈ R) (hj : j ∈ R) (hij : i ≠ j) :
    ∃ ε : ℚ, 0 < ε ∧ x + ε • dlt i j ∈ convexHull ℚ (Gset v F R) := by
  obtain ⟨hsupp, hle, heq⟩ := hx
  set P := R.powerset.filter (fun U => i ∈ U ∧ j ∉ U) with hP
  have hPne : (P.image (slack v F x)).Nonempty := by
    refine (Finset.Nonempty.image ⟨{i}, ?_⟩ _)
    simp [hP, hi, Ne.symm hij]
  set ε := (P.image (slack v F x)).min' hPne with hε
  obtain ⟨U₀, hU₀P, hU₀ε⟩ := Finset.mem_image.1 (min'_mem _ hPne)
  have hU₀ : U₀ ⊆ R ∧ i ∈ U₀ ∧ j ∉ U₀ := by
    simp only [hP, mem_filter, mem_powerset] at hU₀P; exact ⟨hU₀P.1, hU₀P.2⟩
  have hεle : ∀ U ∈ P, ε ≤ slack v F x U := fun U hU =>
    min'_le _ _ (mem_image_of_mem _ hU)
  have hpos : ∀ U ∈ P, 0 < slack v F x U := by
    intro U hU
    simp only [hP, mem_filter, mem_powerset] at hU
    have := hnt U hU.1 ⟨i, hU.2.1⟩ (fun h => hU.2.2 (h ▸ hj))
    simp only [slack]; linarith
  have hεpos : 0 < ε := by
    have h := hpos U₀ hU₀P; rw [hU₀ε] at h; exact h
  refine ⟨ε, hεpos, ?_⟩
  set x' := x + ε • dlt i j with hx'
  have hsum' : ∀ U : Finset ι, ∑ k ∈ U, x' k =
      ∑ k ∈ U, x k + ε * ((if i ∈ U then 1 else 0) - (if j ∈ U then 1 else 0)) := by
    intro U
    simp only [hx', Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_dlt]
  have hA' : Adm v F R x' := by
    refine ⟨fun k hk => ?_, fun U hU => ?_, ?_⟩
    · simp only [hx', Pi.add_apply, Pi.smul_apply, smul_eq_mul, dlt, hsupp k hk]
      have h1 : k ≠ i := fun h => hk (h ▸ hi)
      have h2 : k ≠ j := fun h => hk (h ▸ hj)
      simp [h1, h2]
    · rw [hsum']
      by_cases h1 : i ∈ U
      · by_cases h2 : j ∈ U
        · simp only [h1, h2, if_true, sub_self, mul_zero, add_zero]; exact hle U hU
        · have : U ∈ P := by simp [hP, hU, h1, h2]
          have := hεle U this
          simp only [slack] at this
          simp only [h1, h2, if_true, if_false, sub_zero, mul_one]; linarith
      · by_cases h2 : j ∈ U
        · simp only [h1, h2, if_true, if_false, zero_sub, mul_neg, mul_one]
          linarith [hle U hU]
        · simp only [h1, h2, if_false, sub_self, mul_zero, add_zero]; exact hle U hU
    · rw [hsum']; simp [hi, hj, heq]
  apply split_step v R IH F x' hA' U₀ hU₀.1 ⟨i, hU₀.2.1⟩ (fun h => hU₀.2.2 (h ▸ hj))
  rw [hsum']
  have : slack v F x U₀ = ε := hU₀ε
  simp only [slack] at this
  simp only [hU₀.2.1, hU₀.2.2, if_true, if_false, sub_zero, mul_one]
  linarith

theorem weber : ∀ (n : ℕ) (R : Finset ι), R.card = n → ∀ (F : Finset ι) (x : ι → ℚ),
    Adm v F R x → x ∈ convexHull ℚ (Gset v F R) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro R hR F x hx
  have IH : ∀ R' : Finset ι, R'.card < R.card → ∀ F x, Adm v F R' x →
      x ∈ convexHull ℚ (Gset v F R') := fun R' h F x hx => ihn R'.card (hR ▸ h) R' rfl F x hx
  rcases Nat.lt_or_ge R.card 2 with hlt | hge
  · -- |R| ≤ 1
    apply subset_convexHull
    rcases Nat.lt_or_ge R.card 1 with h0 | h1
    · have hR0 : R = ∅ := card_eq_zero.1 (by omega : R.card = 0)
      refine ⟨[], List.nodup_nil, by simp [hR0], ?_⟩
      funext k; simp [hx.1 k (by simp [hR0])]
    · obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : R.card = 1)
      refine ⟨[a], List.nodup_singleton a, by simp [ha], ?_⟩
      have h3 := hx.2.2
      simp only [ha, sum_singleton] at h3
      funext k
      simp only [greedy_cons, greedy_nil, add_zero]
      by_cases hk : k = a
      · subst hk; simp [h3]
      · simp [hk, hx.1 k (by simp [ha, hk])]
  · by_cases hT : ∃ U ⊆ R, U.Nonempty ∧ U ≠ R ∧ ∑ j ∈ U, x j = v (F ∪ U) - v F
    · obtain ⟨U, hU, hU0, hUR, ht⟩ := hT
      exact split_step v R IH F x hx U hU hU0 hUR ht
    · push Not at hT
      have hnt : ∀ U ⊆ R, U.Nonempty → U ≠ R → ∑ j ∈ U, x j < v (F ∪ U) - v F :=
        fun U hU h0 h1 => lt_of_le_of_ne (hx.2.1 U hU) (hT U hU h0 h1)
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < R.card)
      obtain ⟨ε₁, hε₁, h₁⟩ := perturb v R IH F x hx hnt i j hi hj hij
      obtain ⟨ε₂, hε₂, h₂⟩ := perturb v R IH F x hx hnt j i hj hi hij.symm
      have hconv := convex_convexHull ℚ (Gset v F R) h₁ h₂
        (div_nonneg hε₂.le (by linarith) : 0 ≤ ε₂ / (ε₁ + ε₂))
        (div_nonneg hε₁.le (by linarith) : 0 ≤ ε₁ / (ε₁ + ε₂))
        (by field_simp; ring)
      convert hconv using 1
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dlt]
      field_simp
      split_ifs <;> ring

end Weber

section Paths

variable {A : Type} [Group A]

private def verts : A → List A → List A
  | a, [] => [a]
  | a, d :: ds => a :: verts (a * d) ds

private lemma verts_mul (a c : A) (ds : List A) :
    verts (c * a) ds = (verts a ds).map (c * ·) := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih => simp only [verts, List.map_cons, mul_assoc, ih]

private lemma verts_shift (c : A) (ds : List A) :
    verts c ds = (verts 1 ds).map (c * ·) := by
  simpa using verts_mul 1 c ds

private lemma verts_append (a d : A) (ds es : List A) :
    verts a (ds ++ d :: es) = verts a ds ++ verts (a * ds.prod * d) es := by
  induction ds generalizing a with
  | nil => simp [verts]
  | cons c ds ih => simp [verts, ih, mul_assoc]

private lemma head_mem_verts (ds : List A) (a : A) : a ∈ verts a ds := by
  cases ds <;> simp [verts]

private lemma prod_mem_verts (ds : List A) (a : A) : a * ds.prod ∈ verts a ds := by
  induction ds generalizing a with
  | nil => simp [verts]
  | cons d ds ih =>
    exact List.mem_cons_of_mem _ (by simpa only [List.prod_cons, mul_assoc] using ih (a * d))

private def extend (ds : List A) (s : A) : ℕ → List A
  | 0 => ds
  | t + 1 => ds ++ s :: extend ds s t

private lemma verts_extend (ds : List A) (s : A) (t : ℕ) :
    verts 1 (extend ds s t) = (List.range (t + 1)).flatMap
      (fun i => (verts 1 ds).map ((ds.prod * s) ^ i * ·)) := by
  induction t with
  | zero => simp [extend]
  | succ t ih =>
    rw [extend, verts_append, one_mul, verts_shift (ds.prod * s), ih, List.map_flatMap,
      List.range_succ_eq_map (n := t + 1), List.flatMap_cons, List.flatMap_map]
    simp only [pow_zero, one_mul, List.map_map, Function.comp_def,
      Nat.succ_eq_add_one, pow_succ', mul_assoc]
    simp

private lemma extend_mem (ds : List A) (s x : A) (t : ℕ) :
    x ∈ extend ds s t → x ∈ ds ∨ x = s := by
  induction t with
  | zero => exact Or.inl
  | succ t ih =>
    simp only [extend, List.mem_append, List.mem_cons]
    rintro (h | rfl | h)
    · exact Or.inl h
    · exact Or.inr rfl
    · exact ih h

private lemma extend_count (p : A → Bool) (ds : List A) (s : A) (t : ℕ) :
    (extend ds s t).countP p = (t + 1) * ds.countP p + t * (if p s then 1 else 0) := by
  induction t with
  | zero => simp [extend]
  | succ t ih =>
    rw [extend, List.countP_append, List.countP_cons, ih]
    split <;> simp <;> ring

private lemma card_of_list (H : Subgroup A) (l : List A) (hn : l.Nodup)
    (hm : ∀ a, a ∈ l ↔ a ∈ H) : Nat.card H = l.length := by
  classical
  rw [← List.toFinset_card_of_nodup hn]
  have e : H ≃ (l.toFinset : Set A) :=
    Equiv.subtypeEquivRight (fun a => by simp [hm])
  rw [Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma extend_cover [Finite A] (H : Subgroup A) (s : A)
    (hs : s ∈ Subgroup.normalizer (H : Set A))
    (ds : List A) (hnd : (verts 1 ds).Nodup)
    (hmem : ∀ a, a ∈ verts 1 ds ↔ a ∈ H) :
    ∃ t : ℕ, (verts 1 (extend ds s t)).Nodup ∧
      (∀ a, a ∈ verts 1 (extend ds s t) ↔ a ∈ Subgroup.closure (insert s (H : Set A))) ∧
      (verts 1 (extend ds s t)).length = (t + 1) * (verts 1 ds).length := by
  classical
  let N := Subgroup.normalizer (H : Set A)
  let D := H.subgroupOf N
  let π : N →* N ⧸ D := QuotientGroup.mk' D
  have hd : ds.prod ∈ H := (hmem _).1 (by simpa using prod_mem_verts ds (1 : A))
  let u : N := ⟨ds.prod * s, N.mul_mem (H.le_normalizer hd) hs⟩
  let K := Subgroup.closure (insert s (H : Set A))
  have hHK : H ≤ K := fun _ ha => Subgroup.subset_closure (Set.mem_insert_of_mem _ ha)
  have hsK : s ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have huK : (u : A) ∈ K := K.mul_mem (hHK hd) hsK
  have hKN : K ≤ N := (Subgroup.closure_le N).2 (by
    rintro a (rfl | ha)
    · exact hs
    · exact H.le_normalizer ha)
  have hq : ∀ v : N, π v = 1 ↔ (v : A) ∈ H :=
    fun v => QuotientGroup.eq_one_iff v
  let r := orderOf (π u)
  have hr : 0 < r := orderOf_pos _
  let blk (i : ℕ) := (verts 1 ds).map ((u : A) ^ i * ·)
  have hblk : ∀ i a, a ∈ blk i ↔ ∃ h ∈ H, (u : A) ^ i * h = a := by
    intro i a
    simp only [blk, List.mem_map, hmem]
  have himage : ∀ a : K, π ⟨a, hKN a.2⟩ ∈ Subgroup.zpowers (π u) := by
    have hle : K ≤ ((Subgroup.zpowers (π u)).comap π).map N.subtype := by
      refine (Subgroup.closure_le _).2 ?_
      intro a ha
      rcases Set.mem_insert_iff.1 ha with he | ha
      · subst a
        refine ⟨⟨s, hs⟩, ?_, rfl⟩
        have heq : π (⟨s, hs⟩ : N) = π u := by
          have hu : u = (⟨ds.prod, H.le_normalizer hd⟩ : N) * ⟨s, hs⟩ := rfl
          rw [hu, map_mul, (hq ⟨ds.prod, H.le_normalizer hd⟩).2 hd, one_mul]
        change π (⟨s, hs⟩ : N) ∈ Subgroup.zpowers (π u)
        rw [heq]
        exact Subgroup.mem_zpowers _
      · refine ⟨⟨a, H.le_normalizer ha⟩, ?_, rfl⟩
        change π _ ∈ Subgroup.zpowers (π u)
        rw [(hq (⟨a, H.le_normalizer ha⟩ : N)).2 ha]
        exact one_mem _
    intro a
    obtain ⟨v, hv, hv'⟩ := hle a.2
    have : v = ⟨a, hKN a.2⟩ := Subtype.ext hv'
    change π v ∈ Subgroup.zpowers (π u) at hv
    simpa only [← this] using hv
  have hpow : ∀ i j : ℕ, i < r → j < r → π u ^ i = π u ^ j → i = j := by
    intro i j hi hj he
    wlog hij : i ≤ j generalizing i j
    · exact (this j i hj hi he.symm (by omega)).symm
    have hp : π u ^ (j - i) = 1 := by
      apply mul_left_cancel (a := π u ^ i)
      rw [← pow_add, Nat.add_sub_of_le hij, mul_one, he]
    have hdvd := orderOf_dvd_of_pow_eq_one hp
    change r ∣ j - i at hdvd
    by_contra hn
    have := Nat.le_of_dvd (by omega : 0 < j - i) hdvd
    omega
  have hdis : ∀ i j : ℕ, i < r → j < r → i ≠ j → List.Disjoint (blk i) (blk j) := by
    intro i j hi hj hne a hai haj
    obtain ⟨x, hx, ex⟩ := (hblk _ _).1 hai
    obtain ⟨y, hy, ey⟩ := (hblk _ _).1 haj
    have he : u ^ i * (⟨x, H.le_normalizer hx⟩ : N) =
        u ^ j * (⟨y, H.le_normalizer hy⟩ : N) := Subtype.ext (ex.trans ey.symm)
    apply hne (hpow i j hi hj ?_)
    simpa only [map_mul, map_pow, (hq ⟨x, H.le_normalizer hx⟩).2 hx,
      (hq ⟨y, H.le_normalizer hy⟩).2 hy, mul_one] using congrArg π he
  refine ⟨r - 1, ?_, ?_, ?_⟩
  all_goals rw [verts_extend, Nat.sub_add_cancel hr]
  · change ((List.range r).flatMap blk).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => hnd.map (mul_right_injective _), ?_⟩
    apply (List.nodup_range (n := r)).pairwise_of_forall_ne
    intro i hi j hj hne
    exact hdis i j (List.mem_range.1 hi) (List.mem_range.1 hj) hne
  · intro a
    change a ∈ (List.range r).flatMap blk ↔ a ∈ K
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, -, hi⟩
      obtain ⟨x, hx, rfl⟩ := (hblk _ _).1 hi
      exact K.mul_mem (K.pow_mem huK i) (hHK hx)
    · intro ha
      let aN : N := ⟨a, hKN ha⟩
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (himage ⟨a, ha⟩)
      have hm0 := Int.emod_nonneg m (by exact_mod_cast hr.ne' : (r : ℤ) ≠ 0)
      have hm1 := Int.emod_lt_of_pos m (by exact_mod_cast hr : (0 : ℤ) < r)
      let i := (m % (r : ℤ)).toNat
      have hi : (i : ℤ) = m % (r : ℤ) := Int.toNat_of_nonneg hm0
      have hir : i < r := by omega
      have he : π (u ^ i) = π aN := by
        rw [map_pow, ← zpow_natCast, hi, show (r : ℤ) = orderOf (π u) from rfl,
          zpow_mod_orderOf, hm]
      have hh : ((u : A) ^ i)⁻¹ * a ∈ H := by
        exact (hq ((u ^ i)⁻¹ * aN)).1 (by simp [he])
      exact ⟨i, List.mem_range.2 hir,
        (hblk _ _).2 ⟨_, hh, by simp⟩⟩
  · change ((List.range r).flatMap blk).length = _
    simp [List.length_flatMap, blk, List.map_const']

end Paths

section Classes

open scoped Classical

variable {A : Type} [Group A]

private def related (a b : A) : Prop := IsConj a b ∨ IsConj a⁻¹ b

private lemma conj_inv' {a b : A} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨g, conj_inv.symm⟩

private lemma related_refl (a : A) : related a a := Or.inl (IsConj.refl a)

private lemma related_symm {a b : A} : related a b → related b a := by
  rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using (conj_inv' h).symm)

private lemma related_trans {a b c : A} : related a b → related b c → related a c := by
  rintro (h | h) (k | k)
  · exact Or.inl (h.trans k)
  · exact Or.inr ((conj_inv' h).trans k)
  · exact Or.inr (h.trans k)
  · exact Or.inl ((by simpa using conj_inv' h : IsConj a b⁻¹).trans k)

private lemma related_iff {a b : A} (h : related a b) (d : A) : related d a ↔ related d b :=
  ⟨fun ha => related_trans ha h, fun hb => related_trans hb (related_symm h)⟩

private lemma related_inv (a : A) : related a a⁻¹ := Or.inr (IsConj.refl _)

private lemma related_conj (a g : A) : related a (g * a * g⁻¹) :=
  Or.inl (isConj_iff.2 ⟨g, rfl⟩)

variable [Fintype A] [DecidableEq A]

private noncomputable def pairedCount (d : A) (ds : List A) : ℕ :=
  open scoped Classical in ds.countP (fun a => decide (related d a))

private noncomputable def capacity (H : Subgroup A) : ℚ :=
  (Fintype.card A : ℚ) - Fintype.card A / (Nat.card H : ℚ)

private def PathInv (S : Finset A) (H : Subgroup A) (ds : List A) (η : A → ℚ) : Prop :=
  (∀ a ∈ ds, a ∈ S) ∧ (verts 1 ds).Nodup ∧
    (∀ a, a ∈ verts 1 ds ↔ a ∈ H) ∧
    ∀ d, (Fintype.card A : ℚ) / (Nat.card H : ℚ) * pairedCount d ds = η d

private lemma path_step (S : Finset A) (H : Subgroup A) (ds : List A) (η : A → ℚ)
    (h : PathInv S H ds η) (s : A) (hs : s ∈ S)
    (hn : s ∈ Subgroup.normalizer (H : Set A)) :
    let K := Subgroup.closure (insert s (H : Set A))
    ∃ es, PathInv S K es
      (η + fun d => if related d s then capacity K - capacity H else 0) := by
  classical
  obtain ⟨hst, hnd, hm, hcnt⟩ := h
  obtain ⟨t, htnd, htm, htl⟩ := extend_cover H s hn ds hnd hm
  dsimp only
  set K := Subgroup.closure (insert s (H : Set A))
  have hcards : Nat.card K = (t + 1) * Nat.card H := by
    rw [card_of_list K _ htnd htm, htl, card_of_list H _ hnd hm]
  refine ⟨extend ds s t, ?_, htnd, htm, ?_⟩
  · intro a ha
    rcases extend_mem ds s a t ha with ha | rfl
    · exact hst _ ha
    · exact hs
  intro d
  have hc := hcnt d
  unfold pairedCount at hc
  simp only [pairedCount, extend_count, decide_eq_true_eq, Pi.add_apply, capacity, hcards]
  push_cast
  have hH : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  have ht : (t : ℚ) + 1 ≠ 0 := by positivity
  split_ifs with hr <;> field_simp at hc ⊢ <;> linear_combination (t + 1 : ℚ) * hc

private noncomputable def normalSpan (T : Finset A) : Subgroup A :=
  Subgroup.normalClosure (T : Set A)

private noncomputable def rankCap (T : Finset A) : ℚ := capacity (normalSpan T)

private noncomputable def classSum (γ : A → ℚ) (d : A) : ℚ :=
  open scoped Classical in ∑ s : A, if related d s then γ s else 0

private lemma classSum_zero : classSum (0 : A → ℚ) = 0 := by
  classical
  funext d
  simp [classSum]

private lemma classSum_add (x y : A → ℚ) : classSum (x + y) = classSum x + classSum y := by
  classical
  funext d
  simp only [classSum, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl (fun s _ => by split_ifs <;> simp)

private lemma classSum_single (s : A) (c : ℚ) :
    classSum (Pi.single s c) = fun d => if related d s then c else 0 := by
  classical
  funext d
  simp only [classSum, Pi.single_apply]
  rw [sum_congr rfl (g := fun x => if x = s then (if related d s then c else 0) else 0)]
  · simp
  · intro x _
    by_cases he : x = s <;> simp [he]

private lemma conj_set (s : A) :
    Group.conjugatesOfSet ({s} : Set A) = {a | IsConj s a} := by
  ext a
  simp [Group.conjugatesOfSet, conjugatesOf]

private lemma span_step (S T : Finset A) (hstable : ∀ g s, s ∈ S → g * s * g⁻¹ ∈ S)
    (hcomm : ∀ s ∈ S, ∀ g h : A, Commute (g * s * g⁻¹) (h * s * h⁻¹))
    (s : A) (hs : s ∈ S) (ds : List A) (η : A → ℚ)
    (h : PathInv S (normalSpan T) ds η) :
    ∃ es, PathInv S (normalSpan (insert s T)) es
      (η + fun d => if related d s then rankCap (insert s T) - rankCap T else 0) := by
  classical
  let H := normalSpan T
  let C : Set A := {a | IsConj s a}
  let L : Finset A := Finset.univ.filter (fun a => IsConj s a)
  have hL : (L : Set A) = C := by ext a; simp [L, C]
  let K (U : Finset A) := H ⊔ Subgroup.closure (U : Set A)
  have hk0 : K ∅ = H := by simp [K]
  have hkL : K L = normalSpan (insert s T) := by
    rw [normalSpan, Finset.coe_insert, ← Set.singleton_union, Subgroup.normalClosure_union,
      show Subgroup.normalClosure ({s} : Set A) = Subgroup.closure C by rw [Subgroup.normalClosure, conj_set],
      show K L = H ⊔ Subgroup.closure (L : Set A) from rfl, hL, sup_comm]
    rfl
  have hcl (a : A) (U : Finset A) :
      Subgroup.closure (insert a (K U : Set A)) = K (insert a U) := by
    simp only [← Set.singleton_union, Subgroup.closure_union, Subgroup.closure_eq,
      Finset.coe_insert, K]
    ac_rfl
  letI : H.Normal := Subgroup.normalClosure_normal
  have hnorm (a : A) (ha : a ∈ L) (U : Finset A) (hU : U ⊆ L) :
      a ∈ Subgroup.normalizer (K U : Set A) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.2
    rw [show K U = H ⊔ Subgroup.closure (U : Set A) from rfl]
    have hHa : a ∈ Subgroup.normalizer (H : Set A) :=
      Subgroup.subset_normalizer_of_normal (H := H) (Set.mem_univ a)
    rw [Subgroup.map_sup, Subgroup.mem_normalizer_iff_map_conj_eq.1 hHa,
      MonoidHom.map_closure]
    have hfix : ∀ b ∈ U, (MulAut.conj a) b = b := by
      intro b hb
      have hac := (Finset.mem_filter.1 ha).2
      have hbc := (Finset.mem_filter.1 (hU hb)).2
      obtain ⟨g, rfl⟩ := isConj_iff.1 hac
      obtain ⟨k, rfl⟩ := isConj_iff.1 hbc
      have he := (hcomm s hs g k).eq
      change (g * s * g⁻¹) * (k * s * k⁻¹) * (g * s * g⁻¹)⁻¹ = k * s * k⁻¹
      rw [he, mul_assoc, mul_inv_cancel, mul_one]
    have him : (MulAut.conj a) '' (U : Set A) = ↑U := by
      ext b
      constructor
      · rintro ⟨c, hc, rfl⟩
        rwa [hfix _ hc]
      · intro hb
        exact ⟨b, hb, hfix _ hb⟩
    rw [MonoidHom.coe_coe, him]
  have hu : ∀ U : Finset A, U ⊆ L → ∃ es, PathInv S (K U) es
      (η + fun d => if related d s then capacity (K U) - capacity H else 0) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨ds, ?_⟩
      simp only [hk0, sub_self, ite_self]
      change PathInv S H ds (η + (0 : A → ℚ))
      rwa [add_zero]
    | @insert a U ha ih =>
      intro hsub
      have haL := hsub (Finset.mem_insert_self _ _)
      have hUL := (Finset.subset_insert _ _).trans hsub
      obtain ⟨ls, hls⟩ := ih hUL
      have hsa := (Finset.mem_filter.1 haL).2
      obtain ⟨g, hg⟩ := isConj_iff.1 hsa
      have haS : a ∈ S := hg ▸ hstable g s hs
      obtain ⟨es, he⟩ := path_step S (K U) ls _ hls a haS (hnorm a haL U hUL)
      rw [hcl] at he
      refine ⟨es, ?_⟩
      convert he using 1
      funext d
      simp only [Pi.add_apply, related_iff (Or.inl hsa) d]
      split_ifs <;> ring
  obtain ⟨es, he⟩ := hu L le_rfl
  exact ⟨es, by simpa only [hkL, rankCap, H] using he⟩

private lemma path_init (S : Finset A) : PathInv S (normalSpan ∅) [] 0 := by
  simp [PathInv, normalSpan, verts, Subgroup.mem_bot, pairedCount]

private lemma path_greedy (S : Finset A) (hstable : ∀ g s, s ∈ S → g * s * g⁻¹ ∈ S)
    (hcomm : ∀ s ∈ S, ∀ g h : A, Commute (g * s * g⁻¹) (h * s * h⁻¹))
    (L : List A) (hL : ∀ s ∈ L, s ∈ S) :
    ∀ T ds γ, PathInv S (normalSpan T) ds (classSum γ) →
      ∃ es, PathInv S (normalSpan (T ∪ L.toFinset)) es
        (classSum (γ + greedy rankCap T L)) := by
  classical
  induction L with
  | nil => intro T ds γ h; exact ⟨ds, by simpa using h⟩
  | cons s L ih =>
    intro T ds γ h
    obtain ⟨ls, hls⟩ := span_step S T hstable hcomm s (hL s (by simp)) ds _ h
    rw [← classSum_single, ← classSum_add] at hls
    obtain ⟨es, he⟩ := ih (fun a ha => hL a (List.mem_cons_of_mem _ ha)) (insert s T) ls _ hls
    refine ⟨es, ?_⟩
    rw [greedy_cons, ← add_assoc,
      show T ∪ (s :: L).toFinset = insert s T ∪ L.toFinset by
        ext; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto]
    exact he

end Classes

section Rank

variable {A : Type} [Group A] [Fintype A] [DecidableEq A]

private lemma closure_top (S : Finset A) (G : SimpleGraph A)
    (hG : ∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S) (hc : G.Connected) :
    Subgroup.closure (S : Set A) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  obtain ⟨p⟩ := hc.preconnected 1 a
  suffices h : ∀ u v (p : G.Walk u v), u ∈ Subgroup.closure (S : Set A) →
      v ∈ Subgroup.closure (S : Set A) from h 1 a p (one_mem _)
  intro u v p
  induction p with
  | nil => exact id
  | @cons u v w h p ih =>
    intro hu
    apply ih
    have hs := (hG u v).1 h
    have hv := mul_mem hu (Subgroup.subset_closure hs)
    rwa [mul_inv_cancel_left] at hv

private lemma no_one (S : Finset A) (G : SimpleGraph A)
    (hG : ∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S) : (1 : A) ∉ S := by
  intro h
  exact G.irrefl ((hG 1 1).2 (by simpa using h))

private lemma inv_mem_of_graph (S : Finset A) (G : SimpleGraph A)
    (hG : ∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S) (a : A) (ha : a ∈ S) : a⁻¹ ∈ S := by
  have he := (hG 1 a).2 (by simpa using ha)
  simpa using (hG a 1).1 he.symm

private lemma S_nonempty (S : Finset A) (hgen : normalSpan S = ⊤)
    (hn : 2 ≤ Fintype.card A) : S.Nonempty := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  by_contra hS
  rw [Finset.not_nonempty_iff_eq_empty] at hS
  have h1 : a ∈ normalSpan S := by rw [hgen]; exact Subgroup.mem_top a
  rw [normalSpan, hS, Finset.coe_empty, Subgroup.normalClosure_empty, Subgroup.mem_bot] at h1
  exact ha h1

private noncomputable def uniform (S : Finset A) (s : A) : ℚ :=
  if s ∈ S then ((Fintype.card A : ℚ) - 1) / S.card else 0

private lemma card_le_of_subset (H : Subgroup A) (F : Finset A) (hF : ∀ a ∈ F, a ∈ H) :
    F.card ≤ Nat.card H := by
  have h1 : Nat.card (F : Set A) = F.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [← h1]
  exact Nat.card_le_card_of_injective (fun a : (F : Set A) => (⟨a.1, hF a.1 a.2⟩ : H))
    (fun a b h => Subtype.ext (congrArg (fun x : H => (x : A)) h))

private lemma rank_adm (S : Finset A) (hgen : normalSpan S = ⊤) (h0 : (1 : A) ∉ S)
    (hn : 2 ≤ Fintype.card A) : Adm rankCap ∅ S (uniform S) := by
  classical
  have hv0 : rankCap (∅ : Finset A) = 0 := by
    simp [rankCap, capacity, normalSpan]
  have hσ : (0 : ℚ) < S.card := by exact_mod_cast (S_nonempty S hgen hn).card_pos
  have hn' : (2 : ℚ) ≤ Fintype.card A := by exact_mod_cast hn
  have htot : rankCap S = (Fintype.card A : ℚ) - 1 := by
    rw [rankCap, capacity, hgen, Subgroup.card_top, Nat.card_eq_fintype_card]
    have : (Fintype.card A : ℚ) ≠ 0 := by positivity
    field_simp
  have hsum : ∀ U ⊆ S, ∑ j ∈ U, uniform S j =
      U.card * (((Fintype.card A : ℚ) - 1) / S.card) := by
    intro U hU
    unfold uniform
    rw [sum_congr rfl (fun j hj => if_pos (hU hj)), Finset.sum_const, nsmul_eq_mul]
  have htotal : ∑ j ∈ S, uniform S j = rankCap S := by
    rw [hsum S le_rfl, htot]
    field_simp
  refine ⟨fun j hj => by simp [uniform, hj], fun U hU => ?_, ?_⟩
  · rw [Finset.empty_union, hv0, sub_zero]
    by_cases hUS : U = S
    · rw [hUS, htotal]
    rw [hsum U hU, rankCap, capacity]
    have hUS' : U.card + 1 ≤ S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hU, hUS⟩)
    have hUh : U.card + 1 ≤ Nat.card (normalSpan U) := by
      have h0U : (1 : A) ∉ U := fun h => h0 (hU h)
      have := card_le_of_subset (normalSpan U) (insert 1 U) (by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact one_mem _
        · exact Subgroup.subset_normalClosure ha)
      rwa [Finset.card_insert_of_notMem h0U] at this
    generalize Nat.card (normalSpan U) = h at hUh ⊢
    have hσ' : (U.card : ℚ) + 1 ≤ S.card := by exact_mod_cast hUS'
    have hh' : (U.card : ℚ) + 1 ≤ h := by exact_mod_cast hUh
    have hu : (0 : ℚ) ≤ U.card := by positivity
    have hh : (0 : ℚ) < h := by linarith
    rw [show (Fintype.card A : ℚ) - Fintype.card A / h = Fintype.card A * (h - 1) / h by
      field_simp, mul_div_assoc', div_le_div_iff₀ hσ hh]
    nlinarith [mul_le_mul_of_nonneg_left hσ'
        (by nlinarith : (0 : ℚ) ≤ Fintype.card A * (h - 1)),
      mul_nonneg hu hh.le,
      mul_nonneg (by linarith : (0 : ℚ) ≤ Fintype.card A) (by linarith : (0 : ℚ) ≤ h - U.card - 1)]
  · simpa only [Finset.empty_union, hv0, sub_zero] using htotal

end Rank

section Average

open scoped Classical

variable {A : Type} [Group A] [Fintype A] [DecidableEq A]

private def conj (g a : A) := g * a * g⁻¹

private lemma conj_comp (g k a : A) : conj g (conj k a) = conj (g * k) a := by
  simp only [conj, mul_inv_rev, mul_assoc]

private def stepMatches (d a : A) : ℕ := (if a = d then 1 else 0) + (if a = d⁻¹ then 1 else 0)

private def orbitCount (d a : A) : ℕ := ∑ g : A, stepMatches d (conj g a)

private lemma orbitCount_conj (d a k : A) : orbitCount d (conj k a) = orbitCount d a := by
  unfold orbitCount
  simp only [conj_comp]
  exact Equiv.sum_comp (Equiv.mulRight k) (fun g => stepMatches d (conj g a))

private lemma matches_inv (d a : A) : stepMatches d a⁻¹ = stepMatches d a := by
  unfold stepMatches
  simp only [inv_eq_iff_eq_inv, inv_inv]
  exact Nat.add_comm _ _

private lemma orbitCount_inv (d a : A) : orbitCount d a⁻¹ = orbitCount d a := by
  unfold orbitCount
  simp only [conj, ← conj_inv, matches_inv]

private lemma orbitCount_eq (d a : A) :
    orbitCount d a = (if related d a then orbitCount d d else 0) := by
  classical
  by_cases h : related d a
  · rw [if_pos h]
    rcases h with h | h
    · obtain ⟨g, rfl⟩ := isConj_iff.1 h
      exact orbitCount_conj d d g
    · obtain ⟨g, rfl⟩ := isConj_iff.1 h
      exact (orbitCount_conj d d⁻¹ g).trans (orbitCount_inv d d)
  · rw [if_neg h, orbitCount]
    apply Finset.sum_eq_zero
    intro g _
    have h₁ : conj g a ≠ d := fun he =>
      h (related_symm (Or.inl (isConj_iff.2 ⟨g, he⟩)))
    have h₂ : conj g a ≠ d⁻¹ := fun he =>
      h (Or.inr (isConj_iff.2 ⟨g, he⟩).symm)
    simp [stepMatches, h₁, h₂]

private lemma sum_orbitCount (d : A) : ∑ a : A, orbitCount d a = 2 * Fintype.card A := by
  unfold orbitCount
  rw [Finset.sum_comm]
  have h (g : A) : ∑ a : A, stepMatches d (conj g a) = 2 := by
    calc
      _ = ∑ a : A, stepMatches d a := Equiv.sum_comp (MulAut.conj g).toEquiv (stepMatches d)
      _ = 2 := by simp [stepMatches, Finset.sum_add_distrib]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private lemma classSum_uniform (S : Finset A) (hstable : ∀ g s, s ∈ S → conj g s ∈ S)
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (d : A) (hd : d ∈ S) :
    (orbitCount d d : ℚ) * classSum (uniform S) d =
      (2 * Fintype.card A) * (((Fintype.card A : ℚ) - 1) / S.card) := by
  classical
  have hs (a : A) : related d a → a ∈ S := by
    rintro (h | h)
    · obtain ⟨g, rfl⟩ := isConj_iff.1 h
      exact hstable g d hd
    · obtain ⟨g, rfl⟩ := isConj_iff.1 h
      exact hstable g d⁻¹ (hinv d hd)
  have h (a : A) : (orbitCount d d : ℚ) * (if related d a then uniform S a else 0) =
      (orbitCount d a : ℚ) * (((Fintype.card A : ℚ) - 1) / S.card) := by
    rw [orbitCount_eq d a]
    by_cases he : related d a <;> simp [uniform, he, hs a]
  rw [classSum, Finset.mul_sum, Finset.sum_congr rfl (fun a _ => h a), ← Finset.sum_mul]
  exact congrArg (fun z : ℚ => z * (((Fintype.card A : ℚ) - 1) / S.card))
    (by exact_mod_cast sum_orbitCount d)

private def edgesOf : A → List A → List (Sym2 A)
  | _, [] => []
  | a, d :: ds => s(a, a * d) :: edgesOf (a * d) ds

private def walkOf (S : Finset A) (G : SimpleGraph A)
    (hG : ∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S) :
    (a : A) → (ds : List A) → (∀ x ∈ ds, x ∈ S) → Σ b, G.Walk a b
  | a, [], _ => ⟨a, SimpleGraph.Walk.nil⟩
  | a, d :: ds, h =>
    ⟨(walkOf S G hG (a * d) ds (fun x hx => h x (List.mem_cons_of_mem d hx))).1,
      SimpleGraph.Walk.cons ((hG a (a * d)).2 (by simpa using h d (by simp)))
        (walkOf S G hG (a * d) ds (fun x hx => h x (List.mem_cons_of_mem d hx))).2⟩

private lemma walkOf_support (S : Finset A) (G : SimpleGraph A)
    (hG : ∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)
    (a : A) (ds : List A) (h : ∀ x ∈ ds, x ∈ S) :
    (walkOf S G hG a ds h).2.support = verts a ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih => simp [walkOf, verts, ih]

private lemma walkOf_edges (S : Finset A) (G : SimpleGraph A)
    (hG : ∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)
    (a : A) (ds : List A) (h : ∀ x ∈ ds, x ∈ S) :
    (walkOf S G hG a ds h).2.edges = edgesOf a ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih => simp [walkOf, edgesOf, ih]

private lemma verts_conj (g a : A) (ds : List A) :
    verts (conj g a) (ds.map (conj g)) = (verts a ds).map (conj g) := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    simp only [verts, List.map_cons, show conj g a * conj g d = conj g (a * d) from conj_mul, ih]

private lemma ind_pair (u d a c : A) (hd : d ≠ 1) :
    (if s(c, c * a) = s(u, u * d) then 1 else 0 : ℕ) =
      (if c = u ∧ a = d then 1 else 0) + (if c = u * d ∧ a = d⁻¹ then 1 else 0) := by
  have hne : u ≠ u * d := fun h => hd (mul_left_cancel (show u * d = u * 1 by simpa using h.symm))
  have hiff : s(c, c * a) = s(u, u * d) ↔
      (c = u ∧ a = d) ∨ (c = u * d ∧ a = d⁻¹) := by
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact Or.inl ⟨rfl, mul_left_cancel h⟩
      · exact Or.inr ⟨rfl, mul_left_cancel (h.trans (by simp [mul_assoc]))⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, by simp [mul_assoc]⟩
  by_cases h₁ : c = u ∧ a = d
  · have h₂ : ¬(c = u * d ∧ a = d⁻¹) := fun h => hne (h₁.1.symm.trans h.1)
    rw [if_pos (hiff.2 (Or.inl h₁)), if_pos h₁, if_neg h₂, add_zero]
  · by_cases h₂ : c = u * d ∧ a = d⁻¹
    · rw [if_pos (hiff.2 (Or.inr h₂)), if_neg h₁, if_pos h₂, zero_add]
    · rw [if_neg (fun h => (hiff.1 h).elim h₁ h₂), if_neg h₁, if_neg h₂, add_zero]

private lemma sum_edge_count (u d : A) (hd : d ≠ 1) (ds : List A) :
    ∑ c : A, (edgesOf c ds).count s(u, u * d) = (ds.map (stepMatches d)).sum := by
  induction ds with
  | nil => simp [edgesOf]
  | cons a ds ih =>
    have h₁ : ∑ c : A, (edgesOf (c * a) ds).count s(u, u * d) =
        ∑ c : A, (edgesOf c ds).count s(u, u * d) :=
      Equiv.sum_comp (Equiv.mulRight a) (fun c => (edgesOf c ds).count s(u, u * d))
    have h₂ : ∑ c : A, (if s(c, c * a) = s(u, u * d) then 1 else 0 : ℕ) = stepMatches d a := by
      simp only [ind_pair u d a _ hd, Finset.sum_add_distrib, stepMatches]
      congr 1 <;> split_ifs <;> simp [*]
    simp only [edgesOf, List.count_cons, beq_iff_eq, Finset.sum_add_distrib, h₁, h₂, ih,
      List.map_cons, List.sum_cons]
    omega

private lemma sum_orbit_edge_count (u d : A) (hd : d ≠ 1) (ds : List A) :
    ∑ g : A, ∑ c : A, (edgesOf c (ds.map (conj g))).count s(u, u * d) =
      orbitCount d d * pairedCount d ds := by
  classical
  induction ds with
  | nil => simp [edgesOf, pairedCount]
  | cons a ds ih =>
    simp only [sum_edge_count u d hd, List.map_cons, List.sum_cons,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    change orbitCount d a + orbitCount d d * pairedCount d ds = _
    rw [orbitCount_eq d a]
    simp only [pairedCount, List.countP_cons, decide_eq_true_eq]
    split_ifs <;> simp [mul_add, add_comm]

end Average

section Final

variable {A : Type} [Group A] [Fintype A] [DecidableEq A]

private theorem fair_family (S : Finset A) (G : SimpleGraph A)
    (hc : G.Connected) (hn : 2 ≤ Fintype.card A)
    (hstable : ∀ g s, s ∈ S → g * s * g⁻¹ ∈ S)
    (hcomm : ∀ s ∈ S, ∀ g h : A, Commute (g * s * g⁻¹) (h * s * h⁻¹))
    (hG : ∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
      ∃ (a b : Fin r → A) (P : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  have ht := closure_top S G hG hc
  have hgen : normalSpan S = ⊤ := by
    apply top_unique
    rw [← ht]
    exact Subgroup.closure_le_normalClosure
  have h0 := no_one S G hG
  have hne := S_nonempty S hgen hn
  have hx := weber rankCap S.card S rfl ∅ _ (rank_adm S hgen h0 hn)
  obtain ⟨ι, hιf, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hz' : ∀ i, ∃ L : List A, L.Nodup ∧ L.toFinset = S ∧ z i = greedy rankCap ∅ L := hz
  choose L _ hLS hLz using hz'
  have hdsi : ∀ i, ∃ ds, PathInv S (normalSpan S) ds (classSum (z i)) := by
    intro i
    have p := path_greedy S hstable hcomm (L i) (by
      intro a ha
      rw [← hLS i]
      exact List.mem_toFinset.2 ha) ∅ [] 0
    rw [classSum_zero] at p
    simpa only [empty_union, hLS i, zero_add, ← hLz i] using p (path_init S)
  choose ds hds using hdsi
  have hall (i : ι) (a : A) : a ∈ verts 1 (ds i) :=
    ((hds i).2.2.1 a).2 (by rw [hgen]; exact Subgroup.mem_top a)
  have hpc (i : ι) (d : A) : (pairedCount d (ds i) : ℚ) = classSum (z i) d := by
    have h := (hds i).2.2.2 d
    rw [hgen, Subgroup.card_top, Nat.card_eq_fintype_card, div_self (by positivity), one_mul] at h
    exact h
  have hweighted (d : A) : ∑ i, w i * classSum (z i) d = classSum (uniform S) d := by
    unfold classSum
    simp only [mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases ha : related d a
    · have h := congrFun hsum a
      simpa only [ha, if_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    · simp [ha]

  -- Clearing the rational denominators gives integer multiplicities.
  set D : ℕ := ∏ i, (w i).den with hD
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => (w i).den_pos)
  set m : ι → ℕ := fun i => D / (w i).den * (w i).num.toNat with hmdef
  have hm : ∀ i, (m i : ℚ) = D * w i := by
    intro i
    have hdvd : (w i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hnum : (0 : ℤ) ≤ (w i).num := Rat.num_nonneg.2 (hw0 i)
    have h1 : ((w i).num.toNat : ℚ) = ((w i).num : ℚ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg hnum)
    have hden : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).den_ne_zero
    simp only [hmdef]
    rw [Nat.cast_mul, Nat.cast_div hdvd hden, h1]
    conv_rhs => rw [← Rat.num_div_den (w i)]
    field_simp

  let J := Σ i : ι, Fin (m i) × (A × A)
  let eqv := Fintype.equivFin J
  let steps (j : J) := (ds j.1).map (conj j.2.2.1)
  let start (j : J) := j.2.2.2
  have hsteps (j : J) (a : A) : a ∈ steps j → a ∈ S := by
    rintro ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    exact hstable _ _ ((hds j.1).1 d hd)
  let W (j : J) : Σ b, G.Walk (start j) b := walkOf S G hG (start j) (steps j) (hsteps j)
  have hWsupp (j : J) :
      (W j).2.support = (verts 1 (ds j.1)).map (fun a => start j * conj j.2.2.1 a) := by
    have hone : conj j.2.2.1 (1 : A) = 1 := by simp [conj]
    rw [show (W j).2.support = verts (start j) (steps j) from walkOf_support S G hG _ _ _,
      verts_shift (start j)]
    have h := verts_conj j.2.2.1 1 (ds j.1)
    rw [hone] at h
    rw [show steps j = (ds j.1).map (conj j.2.2.1) from rfl, h, List.map_map]
    rfl
  have hbij (j : J) : Function.Bijective (fun a => start j * conj j.2.2.1 a) :=
    (Equiv.mulLeft (start j)).bijective.comp (MulAut.conj j.2.2.1).bijective
  have hWnd (j : J) : (W j).2.support.Nodup := by
    rw [hWsupp]
    exact (hds j.1).2.1.map (hbij j).1
  have hWham (j : J) : (W j).2.IsHamiltonian := by
    intro a
    apply List.count_eq_one_of_mem (hWnd j)
    rw [hWsupp, List.mem_map]
    obtain ⟨b, hb⟩ := (hbij j).2 a
    exact ⟨b, hall _ _, hb⟩
  have hWedge (j : J) (e : Sym2 A) :
      (if e ∈ (W j).2.edges then 1 else 0 : ℕ) = (edgesOf (start j) (steps j)).count e := by
    have hnd := (SimpleGraph.Walk.IsPath.mk' (hWnd j)).isTrail.edges_nodup
    have hWe : (W j).2.edges = edgesOf (start j) (steps j) := walkOf_edges S G hG _ _ _
    rw [← hWe]
    split_ifs with h
    · exact (List.count_eq_one_of_mem hnd h).symm
    · exact (List.count_eq_zero_of_not_mem h).symm

  have hcnt (u d : A) (hd : d ∈ S) :
      ((Finset.univ.filter fun t : Fin (Fintype.card J) =>
          s(u, u * d) ∈ (W (eqv.symm t)).2.edges).card : ℚ) =
        D * (2 * Fintype.card A) * (((Fintype.card A : ℚ) - 1) / S.card) := by
    have hd0 : d ≠ 1 := fun h => h0 (h ▸ hd)
    rw [Finset.card_filter, Equiv.sum_comp eqv.symm
      (fun j => if s(u, u * d) ∈ (W j).2.edges then 1 else 0)]
    simp only [hWedge]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type, start, steps, sum_orbit_edge_count u d hd0,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast
    simp only [hm, hpc]
    calc
      _ = (D * orbitCount d d : ℚ) * ∑ i, w i * classSum (z i) d := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [hweighted, mul_assoc, classSum_uniform S hstable (inv_mem_of_graph S G hG) d hd,
          ← mul_assoc]

  have hσ : (0 : ℚ) < S.card := by exact_mod_cast hne.card_pos
  obtain ⟨d0, hd0⟩ := hne
  let k := (Finset.univ.filter fun t : Fin (Fintype.card J) => s((1 : A), 1 * d0) ∈
    (W (eqv.symm t)).2.edges).card
  have hkq := hcnt 1 d0 hd0
  change (k : ℚ) = _ at hkq
  have hkpos : 0 < k := by
    have hD' : (0 : ℚ) < D := by exact_mod_cast hDpos
    have hn' : (2 : ℚ) ≤ Fintype.card A := by exact_mod_cast hn
    have hn1 : (0 : ℚ) < (Fintype.card A : ℚ) - 1 := by linarith
    have hk : (0 : ℚ) < k := by rw [hkq]; positivity
    exact_mod_cast hk
  have hkr : k ≤ Fintype.card J := (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨Fintype.card J, k, lt_of_lt_of_le hkpos hkr, hkpos,
    fun t => start (eqv.symm t), fun t => (W (eqv.symm t)).1, fun t => (W (eqv.symm t)).2,
    fun t => hWham _, ?_⟩
  intro e
  refine Sym2.ind (fun a b he => ?_) e
  rw [SimpleGraph.mem_edgeSet, hG] at he
  have hb : s(a, b) = s(a, a * (a⁻¹ * b)) := by simp
  rw [hb]
  exact_mod_cast (hcnt a (a⁻¹ * b) he).trans hkq.symm

end Final

end OMAFairTraversal

theorem OMA.solution : OMA.R_gillibert_fair_traversal_R1_H2_R2.H1 := by
  classical
  intro V _ _ G hc hn h
  obtain ⟨grp, S, hstable, hcomm, hadj⟩ := h
  letI : Group V := grp
  let SF : Finset V := Finset.univ.filter (fun v => v ∈ S)
  have hs (s : V) : s ∈ SF ↔ s ∈ S := by simp [SF]
  exact OMAFairTraversal.fair_family SF G hc hn
    (fun g s h => (hs _).2 (hstable _ _ ((hs _).1 h)))
    (fun s h => hcomm s ((hs _).1 h))
    (fun a b => (hadj a b).trans (hs _).symm)
