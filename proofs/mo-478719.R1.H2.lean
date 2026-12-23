import OMAReductions.R_mo_478719_R1

open scoped Cardinal Ordinal
open Finset

noncomputable section
namespace MO478719Cover

private def misses {X : Type} [DecidableEq X] (g : Finset X → Finset X) (s : Finset X) : Finset X :=
  s.filter (fun x => x ∉ g (s.erase x))

private def Restrict {X : Type} (r : X → X → Prop) [DecidableRel r] (a : X) (s : Finset X) :
    Finset {x // r x a} := s.subtype (fun x => r x a)

private theorem erase_restrict {X : Type} [DecidableEq X] (r : X → X → Prop)
    [DecidableRel r] (s : Finset X) (a x : X) (hx : r x a) :
    Restrict r a (s.erase x) = (Restrict r a s).erase ⟨x, hx⟩ := by
  ext z
  simp [Restrict, Subtype.ext_iff]

private theorem cover (k : ℕ) : ∀ (X : Type) [DecidableEq X], Cardinal.mk X ≤ Cardinal.aleph k →
    ∃ g : Finset X → Finset X, (∀ s, s ⊆ g s) ∧ ∀ s, (misses g s).card ≤ k+1 := by
  classical
  induction k with
  | zero =>
    intro X dec card
    have hb : Cardinal.mk X ≤ Cardinal.mk ℕ := by simpa using card
    obtain ⟨e⟩ := (Cardinal.le_def X ℕ).mp hb
    let g : Finset X → Finset X := fun s => (Finset.range ((s.image e).max.getD 0 + 1)).preimage e e.injective.injOn
    have include_below {s : Finset X} {x y : X} (hy : y ∈ s) (hxy : e x ≤ e y) : x ∈ g s := by
      have hm : e y ∈ s.image e := Finset.mem_image_of_mem e hy
      rw [show g s = _ from rfl, Finset.mem_preimage, Finset.mem_range]
      have hn : (s.image e).Nonempty := ⟨e y, hm⟩
      have hl := Finset.le_max' (s.image e) (e y) hm
      rw [← Finset.coe_max' (s := s.image e) hn] at *
      exact Nat.lt_succ_of_le (hxy.trans hl)
    refine ⟨g, fun s x hx => include_below hx le_rfl, fun s => ?_⟩
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rw [misses, Finset.mem_filter] at hx hy
    by_contra hn
    rcases le_total (e x) (e y) with h | h
    · exact hx.2 (include_below (Finset.mem_erase.mpr ⟨Ne.symm hn, hy.1⟩) h)
    · exact hy.2 (include_below (Finset.mem_erase.mpr ⟨hn, hx.1⟩) h)
  | succ k ih =>
    intro X dec card
    let c : Cardinal := Cardinal.aleph (k+1 : ℕ)
    let T := c.ord.ToType
    have hXT : Cardinal.mk X ≤ Cardinal.mk T := by simpa [T, c, Nat.succ_eq_add_one] using card
    obtain ⟨e⟩ := (Cardinal.le_def X T).mp hXT
    let r : X → X → Prop := fun x a => e x < e a
    have hb (a : X) : Cardinal.mk {x // r x a} ≤ Cardinal.aleph k := by
      let f : {x // r x a} → Set.Iio (e a) := fun x => ⟨e x, x.2⟩
      have hf : Function.Injective f := fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h))
      have ht : Cardinal.mk (Set.Iio (e a)) < c := by
        have hs : (Cardinal.mk T).ord = typeLT T := by simp [T, Ordinal.type_toType]
        simpa [T] using Cardinal.mk_Iio_lt (e a) hs
      have hh := (Cardinal.mk_le_of_injective hf).trans_lt ht
      have hc : c = Order.succ (Cardinal.aleph k) := by
        dsimp [c]
        rw [Nat.cast_add, Nat.cast_one, Cardinal.succ_aleph]
      rw [hc] at hh
      exact Order.le_of_lt_succ hh
    choose G hinc hcard using fun a : X => ih {x // r x a} (hb a)
    let top (s : Finset X) (hs : s.Nonempty) : X :=
      Classical.choose (Finset.mem_image.mp (Finset.max'_mem (s.image e) (hs.image e)))
    have tops (s : Finset X) (hs : s.Nonempty) : top s hs ∈ s ∧ e (top s hs) = (s.image e).max' (hs.image e) :=
      Classical.choose_spec (Finset.mem_image.mp (Finset.max'_mem (s.image e) (hs.image e)))
    have top_le (s : Finset X) (hs : s.Nonempty) {x : X} (hx : x ∈ s) : e x ≤ e (top s hs) := by
      rw [(tops s hs).2]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem e hx)
    let g : Finset X → Finset X := fun s => s ∪ (if hs : s.Nonempty then
      (G (top s hs) (Restrict r (top s hs) s)).map (Function.Embedding.subtype (fun x => r x (top s hs))) else ∅)
    refine ⟨g, fun s => Finset.subset_union_left, fun s => ?_⟩
    by_cases hs : s.Nonempty
    · let a := top s hs
      have ha : a ∈ s := (tops s hs).1
      let D := (misses (G a) (Restrict r a s)).map (Function.Embedding.subtype (fun x => r x a))
      have hsub : misses g s ⊆ insert a D := by
        intro x hx
        rw [misses, Finset.mem_filter] at hx
        by_cases hxa : x = a
        · simp [hxa]
        have hxt : r x a := lt_of_le_of_ne (top_le s hs hx.1) (fun h => hxa (e.injective h))
        have hae : a ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxa, ha⟩
        have hse : (s.erase x).Nonempty := ⟨a, hae⟩
        have htop : top (s.erase x) hse = a := e.injective (le_antisymm
          (top_le s hs (Finset.mem_of_mem_erase (tops (s.erase x) hse).1)) (top_le _ hse hae))
        have hn : (⟨x, hxt⟩ : {x // r x a}) ∉ G a ((Restrict r a s).erase ⟨x, hxt⟩) := by
          intro h
          apply hx.2
          unfold g
          rw [dif_pos hse, htop, erase_restrict r s a x hxt]
          exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨x, hxt⟩, h, rfl⟩)
        apply Finset.mem_insert_of_mem
        exact Finset.mem_map.mpr ⟨⟨x, hxt⟩, Finset.mem_filter.mpr ⟨by simpa [Restrict] using hx.1, hn⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by
        dsimp [D]
        rw [Finset.card_map]
        exact Nat.add_le_add_right (hcard a _) 1))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs, misses]


private def obs {X : Type} [DecidableEq X] {m : ℕ} (a : Fin m → X) : Finset X :=
  Finset.univ.image a

private def skipObs {X : Type} [DecidableEq X] {m : ℕ} (a : Fin m → X) (i : Fin m) : Finset X :=
  (Finset.univ.erase i).image a

private theorem mem_omit {X : Type} [DecidableEq X] {m : ℕ} (a : Fin m → X) (i : Fin m) (x : X) :
    x ∈ skipObs a i ↔ ∃ j, j ≠ i ∧ a j = x := by
  simp [skipObs]

private theorem few_bad {X : Type} [DecidableEq X] {m k : ℕ} (a : Fin m → X)
    (g : Finset X → Finset X) (hin : ∀ s, s ⊆ g s) (hcard : ∀ s, (misses g s).card ≤ k+1) :
    (Finset.univ.filter fun i => ¬ a i ∈ g (skipObs a i)).card ≤ k+1 := by
  classical
  let B := Finset.univ.filter fun i => ¬ a i ∈ g (skipObs a i)
  have bad (i : Fin m) (hi : i ∈ B) (j : Fin m) (hj : j ≠ i) : a j ≠ a i := by
    have hb : a i ∉ g (skipObs a i) := (Finset.mem_filter.mp hi).2
    exact fun h => hb (hin _ ((mem_omit _ _ _).mpr ⟨j, hj, h⟩))
  have hout (i : Fin m) (hi : i ∈ B) : skipObs a i = (obs a).erase (a i) := by
    ext x
    rw [mem_omit, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨bad i hi j hj, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · intro hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx.2
      exact ⟨j, fun h => hx.1 (congrArg a h), rfl⟩
  refine (Finset.card_le_card_of_injOn a (t := misses g (obs a)) ?_ ?_).trans (hcard (obs a))
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [← hout i hi]
    exact (Finset.mem_filter.mp hi).2
  · intro i hi j _ heq
    by_contra hn
    exact bad i hi j (Ne.symm hn) heq.symm

private def tupleWeight {S : Type} {m : ℕ} (w : S → ℝ) (a : Fin m → S) : ℝ :=
  ∏ i, w (a i)

private theorem sum_cons {S : Type} [Fintype S] {m : ℕ} (f : (Fin (m+1) → S) → ℝ) :
    (∑ a, f a) = ∑ x : S, ∑ b : Fin m → S, f (Fin.cons x b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => S)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem obs_cons {X : Type} [DecidableEq X] {m : ℕ} (x : X) (a : Fin m → X) :
    obs (Fin.cons x a) = insert x (obs a) := by
  ext y
  simp only [obs, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun ⟨i, hi⟩ => Fin.cases (fun h => Or.inl (h.symm)) (fun j h => Or.inr ⟨j, h⟩) i hi,
    fun h => h.elim (fun h => ⟨0, h.symm⟩) (fun ⟨j,h⟩ => ⟨j.succ,h⟩)⟩

private theorem omit_zero {X : Type} [DecidableEq X] {m : ℕ} (x : X) (a : Fin m → X) :
    skipObs (Fin.cons x a) 0 = obs a := by
  ext y
  simp only [mem_omit, obs, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, h⟩ => Fin.cases (fun hn _ => (hn rfl).elim) (fun j _ hj => ⟨j,hj⟩) i hi h,
    fun ⟨j,h⟩ => ⟨j.succ, Fin.succ_ne_zero _, h⟩⟩

private theorem cons_weight {S : Type} {m : ℕ} (w : S → ℝ) (x : S) (a : Fin m → S) :
    tupleWeight w (Fin.cons x a) = w x * tupleWeight w a := by
  simp [tupleWeight, Fin.prod_univ_succ]

private theorem weight_total {S : Type} [Fintype S] (w : S → ℝ) (hw : ∑ x, w x = 1) (m : ℕ) :
    (∑ a : Fin m → S, tupleWeight w a) = 1 := by
  induction m with
  | zero => simp [tupleWeight]
  | succ m ih => simp only [sum_cons, cons_weight, ← Finset.mul_sum, ih, mul_one, hw]

private theorem swap_omit {X : Type} [DecidableEq X] {m : ℕ} (a : Fin m → X) (i j : Fin m) :
    skipObs (a ∘ Equiv.swap i j) i = skipObs a j := by
  ext x
  rw [mem_omit, mem_omit]
  let e := Equiv.swap i j
  change (∃ h, h ≠ i ∧ a (e h) = x) ↔ _
  have he : e i = j := Equiv.swap_apply_left _ _
  constructor
  · rintro ⟨h, hn, hh⟩
    exact ⟨e h, fun h' => hn (e.injective (h'.trans he.symm)), hh⟩
  · rintro ⟨h, hn, hh⟩
    exact ⟨e.symm h, fun h' => hn (by rw [← he, ← h', e.apply_symm_apply]), by simpa using hh⟩

private def byIndex {S X : Type} [DecidableEq X] {m : ℕ}
    (v : S → X) (g : Finset X → Finset X) (a : Fin m → S) (i : Fin m) : ℝ :=
  if v (a i) ∈ g (skipObs (v ∘ a) i) then 1 else 0

private theorem index_sum {X S : Type} [DecidableEq X] [Fintype S] {m : ℕ}
    (v : S → X) (g : Finset X → Finset X) (w : S → ℝ) (i j : Fin m) :
    (∑ a, tupleWeight w a * byIndex v g a i) = ∑ a, tupleWeight w a * byIndex v g a j := by
  classical
  let t := Equiv.swap j i
  let e : (Fin m → S) ≃ (Fin m → S) := {
    toFun := fun a => a ∘ t
    invFun := fun a => a ∘ t.symm
    left_inv := fun a => by ext h; simp
    right_inv := fun a => by ext h; simp }
  apply Fintype.sum_equiv e
  intro a
  have hw : tupleWeight w (e a) = tupleWeight w a := Equiv.prod_comp t (w ∘ a)
  have hb : byIndex v g (e a) j = byIndex v g a i := by
    unfold byIndex
    change (if v (a (t j)) ∈ g (skipObs ((v ∘ a) ∘ t) j) then 1 else 0) = _
    rw [swap_omit, Equiv.swap_apply_left]
  rw [hw, hb]

private theorem probability {X S : Type} [DecidableEq X] [Fintype S] (v : S → X)
    (g : Finset X → Finset X) (w : S → ℝ) (hw : ∑ x, w x = 1) (hn : ∀ x, 0 ≤ w x)
    (k n : ℕ) (hin : ∀ s, s ⊆ g s) (hcard : ∀ s, (misses g s).card ≤ k+1) :
    (((n-k : ℕ) : ℝ) / (n+1)) ≤
      ∑ a : Fin (n+1) → S, tupleWeight w a * byIndex v g a 0 := by
  classical
  let m := n+1
  let P (i : Fin m) := ∑ a : Fin m → S, tupleWeight w a * byIndex v g a i
  have hsum : (∑ i, P i) = (n+1 : ℝ) * P 0 := by
    have eq (i : Fin m) : P i = P 0 := index_sum v g w _ _
    simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, m]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).2
  change ((n-k : ℕ) : ℝ) ≤ P 0 * ((n : ℝ)+1)
  rw [mul_comm (P 0), ← hsum]
  unfold P
  rw [Finset.sum_comm]
  have good (a : Fin m → S) : ((n-k : ℕ) : ℝ) ≤ ∑ i, byIndex v g a i := by
    let hit := fun i : Fin m => (v ∘ a) i ∈ g (skipObs (v ∘ a) i)
    have hb := few_bad (v ∘ a) g hin hcard
    change (Finset.univ.filter fun i => ¬ hit i).card ≤ k+1 at hb
    have ha := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) hit
    rw [Finset.card_univ, Fintype.card_fin] at ha
    have hh : n-k ≤ (Finset.univ.filter hit).card := by change _ + _ = n+1 at ha; omega
    calc
      ((n-k : ℕ) : ℝ) ≤ ((Finset.univ.filter hit).card : ℝ) := by exact_mod_cast hh
      _ = ∑ i, byIndex v g a i := by simp [byIndex, hit]
  calc
    ((n-k : ℕ) : ℝ) = ∑ a : Fin m → S, tupleWeight w a * ((n-k : ℕ) : ℝ) := by
      rw [← Finset.sum_mul, weight_total w hw, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (good a) (Finset.prod_nonneg fun i _ => hn (a i))

open OMA.S_mo_478719

private theorem win_tuple {X : Type} [DecidableEq X] (g : Finset X → Finset X)
    (s : Finset X) (w : X → ℝ) (n : ℕ) (l : List X) :
    win s w (fun l => g l.toFinset) n l =
      ∑ a : Fin n → (↑s : Type), tupleWeight (w ∘ Subtype.val) a *
        ∑ y : (↑s : Type), if y.val ∈ g (obs (Subtype.val ∘ a) ∪ l.toFinset) then w y.val else 0 := by
  classical
  induction n generalizing l with
  | zero =>
    rw [win]
    have hz (a : Fin 0 → (↑s : Type)) : obs (Subtype.val ∘ a) = ∅ := by simp [obs]
    simp only [tupleWeight, Fin.prod_univ_zero, one_mul, hz, Finset.empty_union, Fintype.sum_unique]
    convert (Finset.sum_coe_sort s (fun y : X => if y ∈ g l.toFinset then w y else 0)).symm using 1 <;>
      apply Finset.sum_congr rfl <;> intro y hy <;> split <;> rfl
  | succ n ih =>
    rw [win]
    simp_rw [ih]
    rw [sum_cons]
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [cons_weight, mul_assoc]
    congr 1
    have hc : (Subtype.val ∘ Fin.cons x a) = Fin.cons x.val (Subtype.val ∘ a) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hc, obs_cons, List.toFinset_cons]
    congr 2
    ext z
    simp

private theorem win_target {X : Type} [DecidableEq X] (g : Finset X → Finset X)
    (s : Finset X) (w : X → ℝ) (n : ℕ) :
    win s w (fun l => g l.toFinset) n [] =
      ∑ a : Fin (n+1) → (↑s : Type), tupleWeight (w ∘ Subtype.val) a * byIndex Subtype.val g a 0 := by
  classical
  rw [win_tuple, sum_cons]
  simp only [List.toFinset_nil, Finset.union_empty, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  have hc : (Subtype.val ∘ Fin.cons x a) = Fin.cons x.val (Subtype.val ∘ a) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [cons_weight, byIndex, hc, omit_zero, Fin.cons_zero]
  by_cases h : x.val ∈ g (obs (Subtype.val ∘ a)) <;> simp [h, mul_comm]

private theorem lower : OMA.R_mo_478719_R1.H2 := by
  classical
  intro k n X card
  obtain ⟨g, inc, few⟩ := cover k X card.le
  refine ⟨fun l => g l.toFinset, fun s w hw hs => ?_⟩
  rw [win_target]
  exact probability Subtype.val g (w ∘ Subtype.val)
    (by simpa only [Function.comp_apply, Finset.sum_coe_sort] using hs)
    (fun x => hw x.val x.property) k n inc few

end MO478719Cover

open MO478719Cover

theorem OMA.solution : OMA.R_mo_478719_R1.H2 := lower
