import OMAStatements.S_forest_quiver_topological_zero_pole
import Mathlib

open Filter Finset OMA.S_forest_quiver_topological_zero_pole
open scoped Topology Classical
noncomputable section
namespace ForestPole

variable {P : Type*} [PartialOrder P] [Fintype P] {n : ℕ}

open SimpleGraph in
lemma forest_bound (G : (hasse P).IsAcyclic) (r : P)
    (v : P → ℤ) (w : P → P → ℤ) (hv : ∀ x, 0 ≤ v x)
    (hw : ∀ x y, x ⋖ y → w y x ≤ v x ∧ w y x ≤ v y) :
    (∑ y, ∑ x ∈ lowerCovers y, w y x) ≤ ∑ x ∈ univ.erase r, v x := by
  let _ : Nonempty P := ⟨r⟩
  obtain ⟨T, ht, -, hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top G
  choose p hp hl using fun x => (hT.connected r x).exists_path_of_dist
  let f (x : P) := (p x).penultimate
  have fr : f r = r := by simp [f, Walk.penultimate, hl]
  have hpar (x y : P) (h : x ⋖ y) : f x = y ∨ f y = x := by
    have e : T.Adj x y := ht (hasse_adj.mpr (.inl h))
    by_cases h' : y ∈ (p x).support
    · exact .inl (hT.isAcyclic.eq_penultimate_of_adj_end (hp x) e h').symm
    · exact .inr (hT.isAcyclic.eq_penultimate_of_adj_end (hp y) e.symm
        (hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp y) (hp x) e.symm h')).symm
  let E := (univ : Finset P).sigma lowerCovers
  let c (a : Σ _ : P, P) := if f a.2 = a.1 then a.2 else a.1
  have hc (a : Σ _ : P, P) (ha : a ∈ E) :
      a.2 ⋖ a.1 ∧ ((c a = a.2 ∧ f (c a) = a.1) ∨ (c a = a.1 ∧ f (c a) = a.2)) := by
    have e := (mem_filter.mp (mem_sigma.mp ha).2).2
    refine ⟨e, ?_⟩
    unfold c
    split_ifs with h
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨rfl, (hpar _ _ e).resolve_left h⟩
  have hi : Set.InjOn c E := by
    rintro ⟨y,x⟩ ha ⟨z,t⟩ hb he
    have A := hc _ ha
    have B := hc _ hb
    have h₁ := A.1.lt
    have h₂ := B.1.lt
    simp only at A B h₁ h₂
    grind [lt_asymm]
  rw [sum_sigma']
  refine le_trans (b := ∑ a ∈ E, v (c a)) (sum_le_sum ?_) ?_
  · intro a ha
    obtain ⟨e, h|h⟩ := hc a ha
    · rw [h.1]; exact (hw _ _ e).1
    · rw [h.1]; exact (hw _ _ e).2
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hv i)
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  have A := hc a ha
  have h := A.1.lt.ne
  exact mem_erase.mpr ⟨by grind, mem_univ _⟩

lemma den_ne (G : (SimpleGraph.hasse P).IsAcyclic) {h : P → ℕ}
    (hm : Antitone h) (hb : ∀ x, h x ≤ n) {r : P} (hr : 0 < h r) (ht : h r < n) :
    stepDenominator n h 0 ≠ 0 := by
  let v (x : P) := (h x : ℤ) * (n - (h x : ℤ))
  let w (y x : P) := ((n : ℤ) - h x) * h y
  have hn (x : P) : 0 ≤ (n : ℤ) - h x := sub_nonneg.mpr (by exact_mod_cast hb x)
  have he := forest_bound G r v w (fun x => mul_nonneg (by positivity) (hn x)) (by
    intro x y e
    have le : (h y : ℤ) ≤ h x := by exact_mod_cast hm e.le
    unfold w v
    rw [mul_comm _ (h y : ℤ)]
    exact ⟨mul_le_mul_of_nonneg_right le (hn x),
      mul_le_mul_of_nonneg_left (sub_le_sub_left le _) (by positivity)⟩)
  have hpos : 0 < v r := mul_pos (by exact_mod_cast hr) (sub_pos.mpr (by exact_mod_cast ht))
  have hl : (∑ y, ∑ x ∈ lowerCovers y, w y x) < ∑ x, v x := by
    conv_rhs => rw [← add_sum_erase _ v (mem_univ r)]
    exact he.trans_lt (lt_add_of_pos_left _ hpos)
  have hc : ((∑ y, ∑ x ∈ lowerCovers y, w y x : ℤ) : ℂ) ≠ ((∑ x, v x : ℤ) : ℂ) := by
    exact_mod_cast hl.ne
  unfold w v at hc
  push_cast at hc
  simp only [stepDenominator, zero_sub, mul_neg, sum_neg_distrib, ne_eq, neg_add_eq_zero]
  exact Ne.symm hc

abbrev Ext (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)
abbrev Chain (P : Type*) [Fintype P] (n : ℕ) := Ext (P × Fin (n+1))

variable {σ : Chain P n}

omit [PartialOrder P] in
lemma height_le (σ : Chain P n) (a : P × Fin (n+1)) (x : P) :
    heights σ a x ≤ n+1 := by
  unfold heights
  exact (card_filter_le _ _).trans (by simp)

lemma height_mono (hσ : StrictMono σ) (a : P × Fin (n+1)) :
    Antitone (heights σ a) := by
  intro x y h
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, (hσ.monotone (show (x,j) ≤ (y,j) from
    ⟨h, le_rfl⟩)).trans (mem_filter.mp hj).2⟩

lemma col (hσ : StrictMono σ) (y : P) : StrictMono (fun j => σ (y,j)) :=
  fun _ _ h => hσ (Prod.mk_lt_mk_of_le_of_lt le_rfl h)

lemma height_self (hσ : StrictMono σ) (y : P) (j : Fin (n+1)) :
    heights σ (y,j) y = j.val + 1 := by
  unfold heights
  simp_rw [(col hσ y).le_iff_le]
  rw [show univ.filter (fun x => x ≤ j) = Iic j by ext; simp]
  simp

lemma den_linear (n : ℕ) (h : P → ℕ) (s : ℂ) :
    stepDenominator n h s = (∑ x, (h x : ℂ)) * s + stepDenominator n h 0 := by
  simp only [stepDenominator, sum_mul, mul_sub, sum_sub_distrib, mul_zero, sum_const_zero]
  ring

lemma rank_exists {α β : Type*} [Fintype α] [LinearOrder β]
    (f : α → β) (hf : Function.Injective f) :
    ∃ e : Ext α, ∀ x y, e x < e y ↔ f x < f y := by
  let _ := LinearOrder.lift' f hf
  let e := (Fintype.orderIsoFinOfCardEq α rfl).symm
  exact ⟨e.toEquiv, fun x y => e.lt_iff_lt⟩

lemma extensions_pos (P : Type*) [PartialOrder P] [Fintype P] :
    0 < (linearExtensions P).card := by
  obtain ⟨e, he⟩ := rank_exists (toLinearExtension (α := P)) (fun _ _ h => h)
  refine card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro x y h
  exact (he x y).mpr ((toLinearExtension.monotone h.le).lt_of_ne (fun eq => h.ne eq))

def block (n : ℕ) (e : Ext P) : Chain P n :=
  ((Equiv.prodCongr e (Equiv.refl (Fin (n+1)))).trans finProdFinEquiv).trans
    (finCongr (by simp))

omit [PartialOrder P] in
lemma block_lt (e : Ext P) (x y : P) (i j : Fin (n+1)) (h : e x < e y) :
    block n e (x,i) < block n e (y,j) := by
  change i.val + (n+1) * (e x).val < j.val + (n+1) * (e y).val
  have H := Nat.mul_le_mul_left (n+1) (show (e x).val + 1 ≤ (e y).val from h)
  rw [Nat.mul_add, Nat.mul_one] at H
  omega

omit [PartialOrder P] in
lemma block_col (e : Ext P) (x : P) : StrictMono (fun j : Fin (n+1) => block n e (x,j)) := by
  intro i j h
  exact Nat.add_lt_add_right (show i.val < j.val from h) ((n+1) * (e x).val)

lemma block_mono {e : Ext P} (he : StrictMono e) : StrictMono (block n e) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  rcases (show x ≤ y from h.le.1).eq_or_lt with rfl|hlt
  · exact block_col e x ((show i ≤ j from h.le.2).lt_of_ne (fun e => h.ne (by rw [e])))
  exact block_lt e x y i j (he hlt)

lemma ext_unique {α : Type*} [Fintype α] (e f : Ext α)
    (h : ∀ a b, e a < e b → f a < f b) : e = f := by
  have hh : StrictMono (fun j => f (e.symm j)) := by
    intro i j hij
    exact h _ _ (by simpa)
  have heq := (orderEmbOfFin_unique (card_univ (α := Fin (Fintype.card α)) |>.trans
    (Fintype.card_fin _)) (fun _ => mem_univ _) hh).trans
      (orderEmbOfFin_unique (by simp) (fun _ => mem_univ _) strictMono_id).symm
  apply Equiv.ext
  intro a
  simpa using (congrFun heq (e a)).symm

omit [PartialOrder P] in
lemma block_inj (n : ℕ) : Function.Injective (block (P := P) n) := by
  intro e f hef
  apply ext_unique
  intro x y h
  have hh := block_lt e x y (0 : Fin (n+1)) 0 h
  rw [hef] at hh
  by_contra! h'
  rcases h'.eq_or_lt with h'|h'
  · exact h.ne (congrArg e (f.injective h'.symm))
  exact (block_lt f y x 0 0 h').not_ge hh.le

lemma is_block (G : (SimpleGraph.hasse P).IsAcyclic) (hσ : StrictMono σ)
    (hz : ∀ y, stepDenominator (n+1) (heights σ (y,Fin.last n)) 0 = 0) :
    σ ∈ (linearExtensions P).image (block n) := by
  let f (x : P) := σ (x,Fin.last n)
  have hf : StrictMono f := fun _ _ h => hσ (Prod.mk_lt_mk_of_lt_of_le h le_rfl)
  obtain ⟨e, he⟩ := rank_exists f (fun x y h => congrArg Prod.fst (σ.injective h))
  refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, fun x y h => (he x y).mpr (hf h)⟩, ?_⟩
  apply ext_unique
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  rcases lt_trichotomy (e x) (e y) with l|l|l
  · have l' : σ (x, Fin.last n) < σ (y, Fin.last n) := (he x y).mp l
    apply lt_of_le_of_lt ((col hσ x).monotone (Fin.le_last i))
    by_contra! hle
    let a := (x,Fin.last n)
    have pos : 0 < heights σ a y := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hle⟩⟩
    have lt : heights σ a y < n+1 := by
      apply lt_of_lt_of_eq _ (show #(univ : Finset (Fin (n+1))) = n+1 by simp)
      apply card_lt_card
      exact ⟨filter_subset _ _, fun hh => l'.not_ge (mem_filter.mp
        (hh (mem_univ (Fin.last n)))).2⟩
    exact den_ne G (height_mono hσ a) (height_le σ a) pos lt (hz x)
  · obtain rfl := e.injective l
    exact col hσ x ((block_col e x).lt_iff_lt.mp h)
  · exact False.elim ((block_lt e y x j i l).not_ge h.le)

variable {e : Ext P}

omit [PartialOrder P] in
lemma full (e : Ext P) {x y : P} (i : Fin (n+1)) (l : e x < e y) :
    heights (block n e) (y,i) x = n+1 := by
  unfold heights
  rw [filter_true_of_mem (fun j _ => (block_lt e x y j i l).le)]
  simp

omit [PartialOrder P] in
lemma vacant (e : Ext P) {x y : P} (i : Fin (n+1)) (l : e y < e x) :
    heights (block n e) (y,i) x = 0 := by
  unfold heights
  rw [filter_false_of_mem (fun j _ => (block_lt e y x i j l).not_ge)]
  simp

lemma weight (he : StrictMono e) (y : P) (i : Fin (n+1)) :
    stepWeight (n+1) (heights (block n e) (y,i)) y = (i.rev.val : ℂ) + 1 := by
  have eq : ((n+1 : ℕ) : ℂ) - ↑(i.val + 1 : ℕ) + 1 = (i.rev.val : ℂ) + 1 := by
    have H : ((n+1 : ℕ) : ℂ) = (i.rev.val : ℂ) + ↑(i.val + 1 : ℕ) := by
      exact_mod_cast (show n+1 = i.rev.val + (i.val+1) by simp [Fin.val_rev]; omega)
    rw [H]; ring
  unfold stepWeight
  dsimp only
  rw [height_self (block_mono he), eq, prod_eq_one, mul_one]
  intro x hx
  rw [full e i (he (mem_filter.mp hx).2.lt), eq,
    div_self (by exact_mod_cast Nat.succ_ne_zero i.rev.val)]

lemma den_block (he : StrictMono e) (y : P) (i : Fin (n+1)) :
    stepDenominator (n+1) (heights (block n e) (y,i)) 0 =
      -((i.val : ℂ) + 1) * (i.rev.val : ℂ) := by
  unfold stepDenominator
  rw [sum_eq_zero (s := (univ : Finset P)) (f := fun z =>
    ∑ x ∈ lowerCovers z, (((n+1 : ℕ) : ℂ) - ↑(heights (block n e) (y,i) x)) *
      ↑(heights (block n e) (y,i) z)), add_zero]
  · rw [sum_eq_single y, height_self (block_mono he)]
    · have H : ((n+1 : ℕ) : ℂ) = (i.rev.val : ℂ) + ↑(i.val + 1 : ℕ) := by
        exact_mod_cast (show n+1 = i.rev.val + (i.val+1) by simp [Fin.val_rev]; omega)
      rw [H]; push_cast; ring
    · intro x _ h
      rcases lt_or_gt_of_ne (e.injective.ne h) with l|l
      · simp [full e i l]
      · simp [vacant e i l]
    · simp
  intro z _
  apply sum_eq_zero
  intro x hx
  rcases le_or_gt (e z) (e y) with l|l
  · simp [full e i ((he (mem_filter.mp hx).2.lt).trans_le l)]
  · simp [vacant e i l]

lemma slope (he : StrictMono e) (y : P) (n : ℕ) :
    (∑ x, (heights (block n e) (y,Fin.last n) x : ℂ)) =
      ((n : ℂ) + 1) * ((e y).val + 1 : ℂ) := by
  calc
    _ = ∑ j : Fin (Fintype.card P), if j ≤ e y then ((n : ℂ)+1) else 0 := by
      apply Fintype.sum_equiv e
      intro x
      rcases lt_trichotomy (e x) (e y) with h|h|h
      · simp [full e _ h, h.le]
      · obtain rfl := e.injective h
        simp [height_self (block_mono he)]
      · simp [vacant e _ h, h.not_ge]
    _ = _ := by
      rw [← sum_filter, show univ.filter (fun j => j ≤ e y) = Iic (e y) by ext; simp]
      simp [mul_comm]; ring

def regular (σ : Chain P n) (a : P × Fin (n+1)) (s : ℂ) : ℂ :=
  let h := heights σ a
  let w := stepWeight (n+1) h a.1
  if a.2 = Fin.last n ∧ stepDenominator (n+1) h 0 = 0 then
    w / ∑ x, (h x : ℂ)
  else
    w / stepDenominator (n+1) h s * (s - (a.2.rev.val : ℂ))

lemma regular_eq (σ : Chain P n) (a : P × Fin (n+1)) {s : ℂ} (hs : s ≠ 0) :
    regular σ a s =
      stepWeight (n+1) (heights σ a) a.1 / stepDenominator (n+1) (heights σ a) s *
      (s - (a.2.rev.val : ℂ)) := by
  unfold regular
  dsimp only
  split_ifs with h
  · rw [den_linear, h.2, add_zero, h.1, Fin.rev_last, Fin.val_zero, Nat.cast_zero, sub_zero,
      ← div_div, div_mul_cancel₀ _ hs]
  rfl

lemma rev_ne {i : Fin (n+1)} (hi : i ≠ Fin.last n) : (i.rev.val : ℂ) ≠ 0 := by
  have := Fin.val_last n
  exact_mod_cast (show i.rev.val ≠ 0 by simp [Fin.val_rev]; omega)

lemma regular_an (G : (SimpleGraph.hasse P).IsAcyclic) (hσ : StrictMono σ)
    (a : P × Fin (n+1)) : AnalyticAt ℂ (regular σ a) 0 := by
  obtain ⟨y,i⟩ := a
  unfold regular
  dsimp only
  split_ifs with h
  · exact analyticAt_const
  have hn : stepDenominator (n+1) (heights σ (y,i)) 0 ≠ 0 := by
    intro hz
    refine h ⟨?_, hz⟩
    by_contra hi
    have := Fin.val_last n
    apply den_ne G (height_mono hσ (y,i)) (height_le σ (y,i)) (r := y) _ _ hz
    · rw [height_self hσ]; omega
    · rw [height_self hσ]; omega
  have hd : AnalyticAt ℂ (stepDenominator (n+1) (heights σ (y,i))) 0 := by
    rw [funext (den_linear (n+1) (heights σ (y,i)))]
    fun_prop
  exact (analyticAt_const.div hd hn).mul (analyticAt_id.sub analyticAt_const)

lemma regular_block (he : StrictMono e) (y : P) (i : Fin (n+1)) :
    regular (block n e) (y,i) 0 =
      ((i.rev.val : ℂ) + 1) / ((i.val : ℂ) + 1) *
        (if i = Fin.last n then (((e y).val : ℂ) + 1)⁻¹ else 1) := by
  unfold regular
  dsimp only
  rw [weight he, den_block he]
  by_cases hi : i = Fin.last n
  · subst i
    simp [slope he, div_eq_mul_inv, mul_comm]
  rw [if_neg hi, if_neg (fun h => hi h.1), mul_one]
  have h := rev_ne hi
  rw [zero_sub, neg_mul, div_neg, neg_mul_neg, ← div_div, div_mul_cancel₀ _ h]

lemma factorial_prod (m : ℕ) :
    (∏ i : Fin m, ((i.val : ℂ) + 1)) = (m.factorial : ℂ) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => (j : ℂ) + 1),
    ← prod_range_add_one_eq_factorial]
  push_cast
  rfl

lemma block_prod (he : StrictMono e) (n : ℕ) :
    (∏ a, regular (block n e) a 0) = ((Fintype.card P).factorial : ℂ)⁻¹ := by
  rw [Fintype.prod_prod_type, ← factorial_prod, ← Equiv.prod_comp e (fun j => (j.val : ℂ)+1),
    ← prod_inv_distrib]
  apply prod_congr rfl
  intro y _
  simp_rw [regular_block he]
  rw [prod_mul_distrib, prod_div_distrib,
    show (∏ i : Fin (n+1), ((i.rev.val : ℂ)+1)) = ∏ i : Fin (n+1), ((i.val : ℂ)+1) from
      Equiv.prod_comp Fin.revPerm (fun j : Fin (n+1) => (j.val : ℂ)+1),
    factorial_prod, div_self (by exact_mod_cast Nat.factorial_ne_zero (n+1))]
  simp

def normalized (P : Type*) [PartialOrder P] [Fintype P] (n : ℕ) (s : ℂ) : ℂ :=
  ∑ σ ∈ linearExtensions (P × Fin (n+1)), ∏ a, regular σ a s

lemma mem_ext {e : Ext P} : e ∈ linearExtensions P ↔ StrictMono e := by
  simp [linearExtensions]

lemma normalized_an (G : (SimpleGraph.hasse P).IsAcyclic) (n : ℕ) :
    AnalyticAt ℂ (normalized P n) 0 :=
  analyticAt_fun_sum _ fun _ hσ => analyticAt_fun_prod _ fun a _ =>
    regular_an G (mem_ext.mp hσ) a

lemma normalized_zero (G : (SimpleGraph.hasse P).IsAcyclic) (n : ℕ) :
    normalized P n 0 = ((linearExtensions P).card : ℂ) / (Fintype.card P).factorial := by
  have sub : (linearExtensions P).image (block n) ⊆ linearExtensions (P × Fin (n+1)) := by
    intro σ h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact mem_ext.mpr (block_mono (mem_ext.mp he))
  unfold normalized
  rw [← sum_subset sub, sum_image (block_inj n).injOn]
  · rw [sum_congr (s₁ := linearExtensions P) rfl (g := fun _ => ((Fintype.card P).factorial : ℂ)⁻¹)
        (fun e he => block_prod (mem_ext.mp he) n)]
    simp [div_eq_mul_inv]
  intro σ hσ hn
  by_contra hp
  apply hn
  apply is_block G (mem_ext.mp hσ)
  intro y
  by_contra hy
  exact hp (prod_eq_zero (mem_univ (y,Fin.last n)) (by simp [regular, hy]))

lemma normalized_eq (P : Type*) [PartialOrder P] [Fintype P] (n : ℕ) {s : ℂ} (hs : s ≠ 0) :
    normalized P n s = topologicalZeta P (n+1) s / moduleZeta (n+1) s ^ Fintype.card P := by
  have h : (∏ a : P × Fin (n+1), (s - (a.2.rev.val : ℂ))) =
      (moduleZeta (n+1) s ^ Fintype.card P)⁻¹ := by
    have hr : (∏ i : Fin (n+1), (s - (i.rev.val : ℂ))) =
        ∏ j ∈ range (n+1), (s - (j : ℂ)) :=
      (Equiv.prod_comp Fin.revPerm (fun i : Fin (n+1) => s - (i.val : ℂ))).trans
        (Fin.prod_univ_eq_prod_range (fun j => s - (j : ℂ)) _)
    rw [Fintype.prod_prod_type]
    simp only [hr, prod_const, card_univ]
    simp [moduleZeta, prod_inv_distrib, inv_pow]
  unfold normalized topologicalZeta
  simp_rw [regular_eq _ _ hs, prod_mul_distrib, h]
  rw [← sum_mul, div_eq_mul_inv]

lemma pole {Z A : ℂ → ℂ} {m : ℕ} (hm : m ≠ 0) (ha : AnalyticAt ℂ A 0)
    (h0 : A 0 ≠ 0) (heq : ∀ s : ℂ, s ≠ 0 → A s = Z s / moduleZeta (n+1) s ^ m) :
    hasPoleOrderAtZero Z m := by
  let U (s : ℂ) := ∏ j ∈ range n, (s - ((j+1 : ℕ) : ℂ))⁻¹
  have hn (j : ℕ) : (0 : ℂ) - ↑(j+1 : ℕ) ≠ 0 := by
    rw [zero_sub, neg_ne_zero]
    exact_mod_cast Nat.succ_ne_zero j
  have hu : AnalyticAt ℂ U 0 :=
    analyticAt_fun_prod _ fun j _ => (analyticAt_id.sub analyticAt_const).inv (hn j)
  have hu0 : U 0 ≠ 0 := prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hn j)
  let g (s : ℂ) := A s * U s ^ m
  have hg : AnalyticAt ℂ g 0 := ha.mul (hu.pow _)
  have hg0 : g 0 ≠ 0 := mul_ne_zero h0 (pow_ne_zero _ hu0)
  have h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Z s = (s - 0) ^ (-(m : ℤ)) • g s := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (hu.continuousAt.eventually_ne hu0)]
      with s hs hU
    change s ≠ 0 at hs
    have H : moduleZeta (n+1) s = U s * s⁻¹ := by
      rw [moduleZeta, prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, U]
    change Z s = (s - 0) ^ (-(m : ℤ)) * (A s * U s ^ m)
    rw [heq s hs, H, sub_zero, zpow_neg, zpow_natCast, mul_pow, inv_pow]
    field_simp
  have hmZ : MeromorphicAt Z 0 := by
    have H : MeromorphicAt (fun s : ℂ => (s - 0) ^ (-(m : ℤ)) * g s) 0 :=
      (((analyticAt_id.sub analyticAt_const).meromorphicAt).fun_zpow _).mul hg.meromorphicAt
    exact H.congr (h.mono fun _ eq => eq.symm)
  rw [hasPoleOrderAtZero, if_neg hm]
  exact ⟨hmZ, (meromorphicOrderAt_eq_int_iff hmZ).mpr ⟨g, hg, hg0, h⟩⟩

end ForestPole
open ForestPole

theorem OMA.solution : type_of% @OMA.S_forest_quiver_topological_zero_pole.main := by
  intro P _ _ G n hn
  obtain _ | n := n
  · omega
  dsimp only
  have ha := normalized_an G n
  have h0 : normalized P n 0 ≠ 0 := by
    rw [normalized_zero G]
    exact div_ne_zero (by exact_mod_cast (extensions_pos P).ne')
      (by exact_mod_cast Nat.factorial_ne_zero _)
  have ht : Tendsto (fun s => topologicalZeta P (n+1) s / moduleZeta (n+1) s ^ Fintype.card P)
      (𝓝[≠] 0) (𝓝 (normalized P n 0)) := by
    apply (ha.continuousAt.continuousWithinAt (s := {0}ᶜ)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs using normalized_eq P n hs
  refine ⟨?_, by rwa [normalized_zero G] at ht⟩
  by_cases hm : Fintype.card P = 0
  · have := Fintype.card_eq_zero_iff.mp hm
    have hZ : topologicalZeta P (n+1) = fun _ => ((linearExtensions (P × Fin (n+1))).card : ℂ) := by
      funext s
      simp [topologicalZeta]
    rw [hasPoleOrderAtZero, if_pos hm, hZ]
    exact ⟨analyticAt_const, by dsimp only; exact_mod_cast (extensions_pos (P × Fin (n+1))).ne'⟩
  exact pole (n := n) hm ha h0 (fun _ hs => normalized_eq P n hs)

end
