import OMAReductions.R_arxiv_2504_08938_R1

-- Step arxiv-2504.08938.R1.H2: hypothesis H2 of reduction arxiv-2504.08938.R1
-- Credit: @pankajarm

namespace OMA.P_arxiv_2504_08938_R1_H2

open scoped BigOperators

private abbrev Box (d n : ℕ) :=
  {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2 * n}

private abbrev Edge (d n : ℕ) := Sym2 (Box d n)

private def adjacent {d n : ℕ} (x y : Box d n) : Prop :=
  (∑ i : Fin d, (x.val i - y.val i).natAbs) = 1

private def isGridEdge {d n : ℕ} (e : Edge d n) : Prop :=
  ∃ x y : Box d n, adjacent x y ∧ e = s(x, y)

private noncomputable def passageTime {d n : ℕ} (a b : ℝ)
    (ω : Edge d n → Bool) (x y : Box d n) : ℝ :=
  sInf {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
    p.Nodup ∧ p.IsChain adjacent ∧
    t = ((p.zip p.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum}

private noncomputable def mixedDifference {d n : ℕ} (a b : ℝ)
    (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool) : ℝ := by
  classical
  exact ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y

private def normalizedValues (d k : ℕ) (a b : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool),
    0 < n ∧ x ≠ y ∧ S.card = k ∧ (∀ e ∈ S, isGridEdge e) ∧
      r = mixedDifference a b x y S ω / (b - a)}

private def l1 {d n : ℕ} (u v : Box d n) : ℕ :=
  ∑ i : Fin d, (u.val i - v.val i).natAbs

private lemma l1_self {d n : ℕ} (u : Box d n) : l1 u u = 0 := by
  simp [l1]

private lemma l1_symm {d n : ℕ} (u v : Box d n) : l1 u v = l1 v u := by
  unfold l1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

private lemma l1_triangle {d n : ℕ} (u v w : Box d n) : l1 u w ≤ l1 u v + l1 v w := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : u.val i - w.val i = (u.val i - v.val i) + (v.val i - w.val i) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

private lemma l1_le_chain_length {d n : ℕ} :
    ∀ (p : List (Box d n)) (x y : Box d n),
      p.head? = some x → p.getLast? = some y → p.IsChain adjacent →
      l1 x y ≤ (p.zip p.tail).length := by
  intro p
  induction p with
  | nil => intro _ _ h; simp at h
  | cons u t ih =>
    intro x y hx hy hc
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      simp [l1_self]
    | cons v rest =>
      have hadj : adjacent u v := (List.isChain_cons_cons.mp hc).1
      have hct : (v :: rest).IsChain adjacent := (List.isChain_cons_cons.mp hc).2
      have hyt : (v :: rest).getLast? = some y := by simpa using hy
      have hrec := ih v y rfl hyt hct
      have htri := l1_triangle u v y
      have hlen : ((u :: v :: rest).zip (u :: v :: rest).tail).length =
          1 + ((v :: rest).zip (v :: rest).tail).length := by
        simp [List.length_zip]
        omega
      change l1 u v = 1 at hadj
      omega

private lemma potential_le_high_count {d n : ℕ} (ω : Edge d n → Bool) (φ : Box d n → ℕ)
    (hstep : ∀ u v : Box d n, adjacent u v →
      φ v ≤ φ u + if ω s(u, v) then 1 else 0) :
    ∀ (p : List (Box d n)) (x y : Box d n),
      p.head? = some x → p.getLast? = some y → p.IsChain adjacent →
      φ y ≤ φ x + ((p.zip p.tail).filter (fun uv => ω s(uv.1, uv.2))).length := by
  intro p
  induction p with
  | nil => intro _ _ h; simp at h
  | cons u t ih =>
    intro x y hx hy hc
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      simp
    | cons v rest =>
      have hadj : adjacent u v := (List.isChain_cons_cons.mp hc).1
      have hct : (v :: rest).IsChain adjacent := (List.isChain_cons_cons.mp hc).2
      have hyt : (v :: rest).getLast? = some y := by simpa using hy
      have hrec := ih v y rfl hyt hct
      have hs := hstep u v hadj
      have hfilt : (((u :: v :: rest).zip (u :: v :: rest).tail).filter
          (fun uv => ω s(uv.1, uv.2))).length =
          (if ω s(u, v) then 1 else 0) +
            (((v :: rest).zip (v :: rest).tail).filter (fun uv => ω s(uv.1, uv.2))).length := by
        change (((u, v) :: (v :: rest).zip rest).filter (fun uv => ω s(uv.1, uv.2))).length = _
        cases h : ω s(u, v) <;> simp [h, Nat.add_comm]
      omega

private lemma weighted_list_sum {A : Type*} (xs : List A) (f : A → Bool) (a b : ℝ) :
    (xs.map fun z => if f z then b else a).sum =
      a * xs.length + (b - a) * (xs.filter f).length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    cases h : f z <;> simp [h, ih, Nat.cast_add] <;> ring

private def pt {d n : ℕ} (i j : ℤ) (hi : i.natAbs ≤ 2 * n) (hj : j.natAbs ≤ 2 * n) : Box d n :=
  ⟨fun r => if r.val = 0 then i else if r.val = 1 then j else 0, by
    intro r
    dsimp only
    split_ifs
    · exact hi
    · exact hj
    · simp⟩

private lemma l1_pt {d n : ℕ} (hd : 3 ≤ d) (i₁ j₁ i₂ j₂ : ℤ)
    (h1 : i₁.natAbs ≤ 2 * n) (h2 : j₁.natAbs ≤ 2 * n)
    (h3 : i₂.natAbs ≤ 2 * n) (h4 : j₂.natAbs ≤ 2 * n) :
    l1 (pt (d := d) (n := n) i₁ j₁ h1 h2) (pt i₂ j₂ h3 h4) =
      (i₁ - i₂).natAbs + (j₁ - j₂).natAbs := by
  unfold l1 pt
  let r0 : Fin d := ⟨0, by omega⟩
  let r1 : Fin d := ⟨1, by omega⟩
  have hr01 : r1 ≠ r0 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  have h1mem : r1 ∈ (Finset.univ : Finset (Fin d)).erase r0 :=
    Finset.mem_erase.mpr ⟨hr01, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
    ← Finset.add_sum_erase _ _ h1mem]
  have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin d)).erase r0).erase r1,
      ((if x.val = 0 then i₁ else if x.val = 1 then j₁ else 0) -
       (if x.val = 0 then i₂ else if x.val = 1 then j₂ else 0)).natAbs = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx1 : x ≠ r1 := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxv0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
    have hxv1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
    simp [hxv0, hxv1]
  rw [hrest, add_zero]
  simp [r0, r1]

private def v1 {d k : ℕ} (t : ℕ) (ht : t ≤ 6 * k) : Box d (6 * k) :=
  if t ≤ 3 * k then
    pt (t : ℤ) 0 (by omega) (by simp)
  else
    pt ((3 * k : ℕ) : ℤ) ((t - 3 * k : ℕ) : ℤ) (by omega) (by omega)

private def v2 {d k : ℕ} (t : ℕ) (ht : t ≤ 6 * k) : Box d (6 * k) :=
  if t ≤ 3 * k then
    pt 0 (t : ℤ) (by simp) (by omega)
  else
    pt ((t - 3 * k : ℕ) : ℤ) ((3 * k : ℕ) : ℤ) (by omega) (by omega)

private def e1 {d k : ℕ} (t : ℕ) (ht : t < 6 * k) : Edge d (6 * k) :=
  s(v1 t (by omega), v1 (t + 1) (by omega))

private def e2 {d k : ℕ} (t : ℕ) (ht : t < 6 * k) : Edge d (6 * k) :=
  s(v2 t (by omega), v2 (t + 1) (by omega))

private lemma v1_val0 {d k : ℕ} (hd : 3 ≤ d) (t : ℕ) (ht : t ≤ 6 * k) :
    (v1 (d := d) t ht).val ⟨0, by omega⟩ = if t ≤ 3 * k then (t : ℤ) else (3 * k : ℤ) := by
  unfold v1 pt
  split_ifs <;> simp

private lemma v1_val1 {d k : ℕ} (hd : 3 ≤ d) (t : ℕ) (ht : t ≤ 6 * k) :
    (v1 (d := d) t ht).val ⟨1, by omega⟩ = if t ≤ 3 * k then 0 else ((t - 3 * k : ℕ) : ℤ) := by
  unfold v1 pt
  split_ifs <;> simp

private lemma v2_val0 {d k : ℕ} (hd : 3 ≤ d) (t : ℕ) (ht : t ≤ 6 * k) :
    (v2 (d := d) t ht).val ⟨0, by omega⟩ = if t ≤ 3 * k then 0 else ((t - 3 * k : ℕ) : ℤ) := by
  unfold v2 pt
  split_ifs <;> simp

private lemma v2_val1 {d k : ℕ} (hd : 3 ≤ d) (t : ℕ) (ht : t ≤ 6 * k) :
    (v2 (d := d) t ht).val ⟨1, by omega⟩ = if t ≤ 3 * k then (t : ℤ) else (3 * k : ℤ) := by
  unfold v2 pt
  split_ifs <;> simp

private lemma v1_sum_coords {d k : ℕ} (hd : 3 ≤ d) (t : ℕ) (ht : t ≤ 6 * k) :
    (v1 (d := d) t ht).val ⟨0, by omega⟩ + (v1 (d := d) t ht).val ⟨1, by omega⟩ = (t : ℤ) := by
  rw [v1_val0 hd, v1_val1 hd]
  split_ifs <;> omega

private lemma v2_sum_coords {d k : ℕ} (hd : 3 ≤ d) (t : ℕ) (ht : t ≤ 6 * k) :
    (v2 (d := d) t ht).val ⟨0, by omega⟩ + (v2 (d := d) t ht).val ⟨1, by omega⟩ = (t : ℤ) := by
  rw [v2_val0 hd, v2_val1 hd]
  split_ifs <;> omega

private lemma l1_v1_v1 {d k : ℕ} (hd : 3 ≤ d) (s t : ℕ) (hs : s ≤ 6 * k) (ht : t ≤ 6 * k) :
    l1 (v1 (d := d) s hs) (v1 t ht) = ((s : ℤ) - (t : ℤ)).natAbs := by
  unfold v1
  split_ifs <;> rw [l1_pt hd] <;> omega

private lemma l1_v2_v2 {d k : ℕ} (hd : 3 ≤ d) (s t : ℕ) (hs : s ≤ 6 * k) (ht : t ≤ 6 * k) :
    l1 (v2 (d := d) s hs) (v2 t ht) = ((s : ℤ) - (t : ℤ)).natAbs := by
  unfold v2
  split_ifs <;> rw [l1_pt hd] <;> omega

private lemma v1_adj {d k : ℕ} (hd : 3 ≤ d) (t : ℕ) (ht : t < 6 * k) :
    adjacent (v1 (d := d) (k := k) t (by omega)) (v1 (d := d) (k := k) (t + 1) (by omega)) := by
  change l1 (v1 (d := d) (k := k) t (by omega)) (v1 (d := d) (k := k) (t + 1) (by omega)) = 1
  rw [l1_v1_v1 hd]
  omega

private lemma v2_adj {d k : ℕ} (hd : 3 ≤ d) (t : ℕ) (ht : t < 6 * k) :
    adjacent (v2 (d := d) (k := k) t (by omega)) (v2 (d := d) (k := k) (t + 1) (by omega)) := by
  change l1 (v2 (d := d) (k := k) t (by omega)) (v2 (d := d) (k := k) (t + 1) (by omega)) = 1
  rw [l1_v2_v2 hd]
  omega

private lemma v1_inj {d k : ℕ} (hd : 3 ≤ d) {s t : ℕ} (hs : s ≤ 6 * k) (ht : t ≤ 6 * k)
    (h : v1 (d := d) s hs = v1 t ht) : s = t := by
  have h1 := v1_sum_coords hd s hs
  have h2 := v1_sum_coords hd t ht
  rw [h] at h1
  omega

private lemma v2_inj {d k : ℕ} (hd : 3 ≤ d) {s t : ℕ} (hs : s ≤ 6 * k) (ht : t ≤ 6 * k)
    (h : v2 (d := d) s hs = v2 t ht) : s = t := by
  have h1 := v2_sum_coords hd s hs
  have h2 := v2_sum_coords hd t ht
  rw [h] at h1
  omega

private lemma e1_inj {d k : ℕ} (hd : 3 ≤ d) {s t : ℕ} (hs : s < 6 * k) (ht : t < 6 * k)
    (h : e1 (d := d) s hs = e1 t ht) : s = t := by
  unfold e1 at h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact v1_inj hd _ _ h1
  · have := v1_inj hd _ _ h1
    have := v1_inj hd _ _ h2
    omega

private lemma e2_inj {d k : ℕ} (hd : 3 ≤ d) {s t : ℕ} (hs : s < 6 * k) (ht : t < 6 * k)
    (h : e2 (d := d) s hs = e2 t ht) : s = t := by
  unfold e2 at h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact v2_inj hd _ _ h1
  · have := v2_inj hd _ _ h1
    have := v2_inj hd _ _ h2
    omega

private lemma e1_ne_e2 {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) {s t : ℕ}
    (hs : s < 6 * k) (ht : t < 6 * k) :
    e1 (d := d) s hs ≠ e2 t ht := by
  intro h
  unfold e1 e2 at h
  have h12 : ∀ a b : ℕ, (ha : a ≤ 6 * k) → (hb : b ≤ 6 * k) →
      v1 (d := d) a ha = v2 b hb → (a = 0 ∧ b = 0) ∨ (a = 6 * k ∧ b = 6 * k) := by
    intro a b ha hb hab
    have h0 : (v1 (d := d) a ha).val ⟨0, by omega⟩ = (v2 (d := d) b hb).val ⟨0, by omega⟩ :=
      congrFun (congrArg Subtype.val hab) ⟨0, by omega⟩
    have h1 : (v1 (d := d) a ha).val ⟨1, by omega⟩ = (v2 (d := d) b hb).val ⟨1, by omega⟩ :=
      congrFun (congrArg Subtype.val hab) ⟨1, by omega⟩
    rw [v1_val0 hd, v2_val0 hd] at h0
    rw [v1_val1 hd, v2_val1 hd] at h1
    split_ifs at h0 h1 <;> omega
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := h12 s t _ _ ha
    have := h12 (s + 1) (t + 1) _ _ hb
    omega
  · have := h12 s (t + 1) _ _ ha
    have := h12 (s + 1) t _ _ hb
    omega

private noncomputable def rectEnv {d k : ℕ} (H1 H2 : Finset ℕ) : Edge d (6 * k) → Bool := by
  classical
  exact fun e =>
    decide (¬ ((∃ t, ∃ ht : t < 6 * k, t ∉ H1 ∧ e = e1 t ht) ∨
               (∃ t, ∃ ht : t < 6 * k, t ∉ H2 ∧ e = e2 t ht)))

private lemma rectEnv_e1 {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (H1 H2 : Finset ℕ)
    (t : ℕ) (ht : t < 6 * k) :
    rectEnv (d := d) (k := k) H1 H2 (e1 t ht) = decide (t ∈ H1) := by
  classical
  unfold rectEnv
  by_cases hm : t ∈ H1
  · simp only [hm, decide_true, decide_eq_true_eq]
    rintro (⟨s, hs, hsH, heq⟩ | ⟨s, hs, -, heq⟩)
    · have hst := e1_inj hd ht hs heq
      subst hst; exact hsH hm
    · exact e1_ne_e2 hd hk ht hs heq
  · simp only [hm, decide_false, decide_eq_false_iff_not, not_not]
    exact Or.inl ⟨t, ht, hm, rfl⟩

private lemma rectEnv_e2 {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (H1 H2 : Finset ℕ)
    (t : ℕ) (ht : t < 6 * k) :
    rectEnv (d := d) (k := k) H1 H2 (e2 t ht) = decide (t ∈ H2) := by
  classical
  unfold rectEnv
  by_cases hm : t ∈ H2
  · simp only [hm, decide_true, decide_eq_true_eq]
    rintro (⟨s, hs, -, heq⟩ | ⟨s, hs, hsH, heq⟩)
    · exact e1_ne_e2 hd hk hs ht heq.symm
    · have hst := e2_inj hd ht hs heq
      subst hst; exact hsH hm
  · simp only [hm, decide_false, decide_eq_false_iff_not, not_not]
    exact Or.inr ⟨t, ht, hm, rfl⟩

set_option maxHeartbeats 400000 in
private lemma rect_potential_exists {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k)
    (H1 H2 : Finset ℕ) (hH1 : H1 ⊆ Finset.Ico k (2 * k)) (hH2 : H2 ⊆ Finset.Ico k (2 * k)) :
    ∃ φ : Box d (6 * k) → ℕ,
      φ (v1 0 (by omega)) = 0 ∧
      φ (v1 (6 * k) (by omega)) = min H1.card H2.card ∧
      ∀ u v : Box d (6 * k), adjacent u v →
        φ v ≤ φ u + if rectEnv (d := d) (k := k) H1 H2 s(u, v) then 1 else 0 := by
  classical
  set ω := rectEnv (d := d) (k := k) H1 H2
  set x : Box d (6 * k) := v1 0 (by omega)
  set y : Box d (6 * k) := v1 (6 * k) (by omega)
  have hy2 : v2 (d := d) (k := k) (6 * k) (by omega) = y := by
    apply Subtype.ext; funext r; unfold y v1 v2 pt
    have h1 : ¬ 6 * k ≤ 3 * k := by omega
    simp [h1, show 6 * k - 3 * k = 3 * k by omega]
  let c1 (t : ℕ) : ℕ := (H1.filter (fun j => j < t)).card
  let c2 (t : ℕ) : ℕ := (H2.filter (fun j => j < t)).card
  have hc1_step : ∀ t : ℕ, c1 (t + 1) = c1 t + if t ∈ H1 then 1 else 0 := by
    intro t
    by_cases hm : t ∈ H1
    · have heq : H1.filter (fun j => j < t + 1) = insert t (H1.filter (fun j => j < t)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨hj, hlt⟩; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | rfl
          · exact Or.inr ⟨hj, h⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hj, hlt⟩)
          · exact ⟨hm, Nat.lt_succ_self _⟩
          · exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
      have hnot : t ∉ H1.filter (fun j => j < t) := by simp
      dsimp [c1]; rw [heq, Finset.card_insert_of_notMem hnot, if_pos hm]
    · have heq : H1.filter (fun j => j < t + 1) = H1.filter (fun j => j < t) := by
        ext j; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hj, hlt⟩; refine ⟨hj, ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | rfl
          · exact h
          · exact absurd hj hm
        · rintro ⟨hj, hlt⟩; exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
      dsimp [c1]; rw [heq, if_neg hm, add_zero]
  have hc2_step : ∀ t : ℕ, c2 (t + 1) = c2 t + if t ∈ H2 then 1 else 0 := by
    intro t
    by_cases hm : t ∈ H2
    · have heq : H2.filter (fun j => j < t + 1) = insert t (H2.filter (fun j => j < t)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨hj, hlt⟩; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | rfl
          · exact Or.inr ⟨hj, h⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hj, hlt⟩)
          · exact ⟨hm, Nat.lt_succ_self _⟩
          · exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
      have hnot : t ∉ H2.filter (fun j => j < t) := by simp
      dsimp [c2]; rw [heq, Finset.card_insert_of_notMem hnot, if_pos hm]
    · have heq : H2.filter (fun j => j < t + 1) = H2.filter (fun j => j < t) := by
        ext j; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hj, hlt⟩; refine ⟨hj, ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | rfl
          · exact h
          · exact absurd hj hm
        · rintro ⟨hj, hlt⟩; exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
      dsimp [c2]; rw [heq, if_neg hm, add_zero]
  have hc1_lip : ∀ s t : ℕ, c1 t ≤ c1 s + ((s : ℤ) - (t : ℤ)).natAbs := by
    intro s t
    rcases le_total t s with hts | hst
    · have hsub : H1.filter (fun j => j < t) ⊆ H1.filter (fun j => j < s) := by
        intro j hj; obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hj1, lt_of_lt_of_le hj2 hts⟩
      have := Finset.card_le_card hsub
      dsimp [c1]; omega
    · have hsub : H1.filter (fun j => j < t) ⊆ H1.filter (fun j => j < s) ∪ Finset.Ico s t := by
        intro j hj
        obtain ⟨hjH, hjt⟩ := Finset.mem_filter.mp hj
        by_cases hjs : j < s
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjH, hjs⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hjt⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Nat.card_Ico] at hle
      dsimp [c1]; omega
  have hc2_lip : ∀ s t : ℕ, c2 t ≤ c2 s + ((s : ℤ) - (t : ℤ)).natAbs := by
    intro s t
    rcases le_total t s with hts | hst
    · have hsub : H2.filter (fun j => j < t) ⊆ H2.filter (fun j => j < s) := by
        intro j hj; obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hj1, lt_of_lt_of_le hj2 hts⟩
      have := Finset.card_le_card hsub
      dsimp [c2]; omega
    · have hsub : H2.filter (fun j => j < t) ⊆ H2.filter (fun j => j < s) ∪ Finset.Ico s t := by
        intro j hj
        obtain ⟨hjH, hjt⟩ := Finset.mem_filter.mp hj
        by_cases hjs : j < s
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjH, hjs⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hjt⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Nat.card_Ico] at hle
      dsimp [c2]; omega
  have hc1_end : ∀ t : ℕ, 2 * k ≤ t → c1 t = H1.card := by
    intro t ht
    dsimp [c1]
    congr 1
    rw [Finset.filter_eq_self]
    intro j hj; have := Finset.mem_Ico.mp (hH1 hj); omega
  have hc2_end : ∀ t : ℕ, 2 * k ≤ t → c2 t = H2.card := by
    intro t ht
    dsimp [c2]
    congr 1
    rw [Finset.filter_eq_self]
    intro j hj; have := Finset.mem_Ico.mp (hH2 hj); omega
  have hc1_start : ∀ t : ℕ, t ≤ k → c1 t = 0 := by
    intro t ht
    dsimp [c1]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj; have := Finset.mem_Ico.mp (hH1 hj); omega
  have hc2_start : ∀ t : ℕ, t ≤ k → c2 t = 0 := by
    intro t ht
    dsimp [c2]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj; have := Finset.mem_Ico.mp (hH2 hj); omega
  have hH1_le : H1.card ≤ k := by
    have := Finset.card_le_card hH1; rw [Nat.card_Ico] at this; omega
  have hH2_le : H2.card ≤ k := by
    have := Finset.card_le_card hH2; rw [Nat.card_Ico] at this; omega
  let Sidx : Finset (Fin (6 * k + 1)) := Finset.univ
  have hSidx : Sidx.Nonempty := Finset.univ_nonempty
  let φ (u : Box d (6 * k)) : ℕ :=
    min (min H1.card H2.card)
      (min (Sidx.inf' hSidx fun i => c1 i.val + l1 u (v1 i.val (by omega)))
           (Sidx.inf' hSidx fun i => c2 i.val + l1 u (v2 i.val (by omega))))
  have hφ_x : φ x = 0 := by
    have h0 : Sidx.inf' hSidx (fun i => c1 i.val + l1 x (v1 i.val (by omega))) ≤ 0 := by
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (6 * k + 1)))) ?_
      change c1 0 + l1 x x ≤ 0
      rw [hc1_start 0 (by omega), l1_self]
    have hle : φ x ≤ 0 := (min_le_right _ _).trans ((min_le_left _ _).trans h0)
    omega
  have hφ_y : φ y = min H1.card H2.card := by
    apply le_antisymm (min_le_left _ _)
    refine le_min le_rfl (le_min ?_ ?_)
    · rw [Finset.le_inf'_iff]
      intro i _
      have h1 := hc1_lip i.val (6 * k)
      rw [hc1_end (6 * k) (by omega)] at h1
      have h2 : l1 y (v1 i.val (by omega)) = ((i.val : ℤ) - ((6 * k : ℕ) : ℤ)).natAbs := by
        rw [l1_symm, l1_v1_v1 hd]
      rw [h2]
      exact (min_le_left _ _).trans h1
    · rw [Finset.le_inf'_iff]
      intro i _
      have h1 := hc2_lip i.val (6 * k)
      rw [hc2_end (6 * k) (by omega)] at h1
      have h2 : l1 y (v2 i.val (by omega)) = ((i.val : ℤ) - ((6 * k : ℕ) : ℤ)).natAbs := by
        rw [← hy2, l1_symm, l1_v2_v2 hd]
      rw [h2]
      exact (min_le_right _ _).trans h1
  have hφ_v1 : ∀ t : ℕ, (ht : t ≤ 6 * k) → φ (v1 t ht) = min (c1 t) H2.card := by
    intro t ht
    apply le_antisymm
    · have h1 : φ (v1 t ht) ≤ c1 t := by
        refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨t, by omega⟩ : Fin (6 * k + 1)))) ?_
        rw [l1_self, add_zero]
      have h2 : φ (v1 t ht) ≤ H2.card := (min_le_left _ _).trans (min_le_right _ _)
      exact le_min h1 h2
    · refine le_min (le_min ?_ (min_le_right _ _)) (le_min ?_ ?_)
      · exact (min_le_left _ _).trans (Finset.card_le_card (Finset.filter_subset _ _))
      · rw [Finset.le_inf'_iff]
        intro i _
        rw [l1_symm, l1_v1_v1 hd]
        exact (min_le_left _ _).trans (hc1_lip i.val t)
      · rw [Finset.le_inf'_iff]
        intro i _
        by_cases htk : t ≤ k
        · rw [hc1_start t htk]; omega
        · by_cases hik : 2 * k ≤ i.val
          · rw [hc2_end i.val hik]; exact (min_le_right _ _).trans (Nat.le_add_right _ _)
          · have hdist : k ≤ l1 (v1 (d := d) (k := k) t ht) (v2 (d := d) (k := k) i.val (by omega)) := by
              have h0le : ((v1 (d := d) (k := k) t ht).val ⟨0, by omega⟩ -
                  (v2 (d := d) (k := k) i.val (by omega)).val ⟨0, by omega⟩).natAbs ≤
                  l1 (v1 (d := d) (k := k) t ht) (v2 (d := d) (k := k) i.val (by omega)) :=
                Finset.single_le_sum (f := fun r => ((v1 (d := d) (k := k) t ht).val r -
                  (v2 (d := d) (k := k) i.val (by omega)).val r).natAbs)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin d))
              rw [v1_val0 hd, v2_val0 hd] at h0le
              split_ifs at h0le <;> omega
            have : min (c1 t) H2.card ≤ k := (min_le_right _ _).trans hH2_le
            omega
  have hφ_v2 : ∀ t : ℕ, (ht : t ≤ 6 * k) → φ (v2 t ht) = min H1.card (c2 t) := by
    intro t ht
    apply le_antisymm
    · have h1 : φ (v2 t ht) ≤ c2 t := by
        refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨t, by omega⟩ : Fin (6 * k + 1)))) ?_
        rw [l1_self, add_zero]
      have h2 : φ (v2 t ht) ≤ H1.card := (min_le_left _ _).trans (min_le_left _ _)
      exact le_min h2 h1
    · refine le_min (le_min (min_le_left _ _) ?_) (le_min ?_ ?_)
      · exact (min_le_right _ _).trans (Finset.card_le_card (Finset.filter_subset _ _))
      · rw [Finset.le_inf'_iff]
        intro i _
        by_cases htk : t ≤ k
        · rw [hc2_start t htk]; omega
        · by_cases hik : 2 * k ≤ i.val
          · rw [hc1_end i.val hik]; exact (min_le_left _ _).trans (Nat.le_add_right _ _)
          · have hdist : k ≤ l1 (v2 (d := d) (k := k) t ht) (v1 (d := d) (k := k) i.val (by omega)) := by
              have h1le : ((v2 (d := d) (k := k) t ht).val ⟨1, by omega⟩ -
                  (v1 (d := d) (k := k) i.val (by omega)).val ⟨1, by omega⟩).natAbs ≤
                  l1 (v2 (d := d) (k := k) t ht) (v1 (d := d) (k := k) i.val (by omega)) :=
                Finset.single_le_sum (f := fun r => ((v2 (d := d) (k := k) t ht).val r -
                  (v1 (d := d) (k := k) i.val (by omega)).val r).natAbs)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨1, by omega⟩ : Fin d))
              rw [v2_val1 hd, v1_val1 hd] at h1le
              split_ifs at h1le <;> omega
            have : min H1.card (c2 t) ≤ k := (min_le_left _ _).trans hH1_le
            omega
      · rw [Finset.le_inf'_iff]
        intro i _
        rw [l1_symm, l1_v2_v2 hd]
        exact (min_le_right _ _).trans (hc2_lip i.val t)
  have hφ_step : ∀ u v : Box d (6 * k), adjacent u v →
      φ v ≤ φ u + if ω s(u, v) then 1 else 0 := by
    intro u v huv
    cases hω : ω s(u, v)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hlow : (∃ t, ∃ ht : t < 6 * k, t ∉ H1 ∧ s(u, v) = e1 t ht) ∨
          (∃ t, ∃ ht : t < 6 * k, t ∉ H2 ∧ s(u, v) = e2 t ht) := by
        dsimp [ω, rectEnv] at hω
        simpa only [decide_eq_false_iff_not, not_not] using hω
      rcases hlow with ⟨t, ht, htH, heq⟩ | ⟨t, ht, htH, heq⟩
      · have hceq : c1 (t + 1) = c1 t := by rw [hc1_step, if_neg htH, add_zero]
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hφ_v1, hφ_v1, hceq]
        · rw [hφ_v1, hφ_v1, hceq]
      · have hceq : c2 (t + 1) = c2 t := by rw [hc2_step, if_neg htH, add_zero]
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hφ_v2, hφ_v2, hceq]
        · rw [hφ_v2, hφ_v2, hceq]
    · simp only [↓reduceIte]
      have huv1 : l1 v u = 1 := by rw [l1_symm]; exact huv
      have hinf1 : Sidx.inf' hSidx (fun i => c1 i.val + l1 v (v1 i.val (by omega))) ≤
          Sidx.inf' hSidx (fun i => c1 i.val + l1 u (v1 i.val (by omega))) + 1 := by
        obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hSidx
          (fun i => c1 i.val + l1 u (v1 i.val (by omega)))
        rw [hi]
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ i)) ?_
        have htri := l1_triangle v u (v1 i.val (by omega))
        omega
      have hinf2 : Sidx.inf' hSidx (fun i => c2 i.val + l1 v (v2 i.val (by omega))) ≤
          Sidx.inf' hSidx (fun i => c2 i.val + l1 u (v2 i.val (by omega))) + 1 := by
        obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hSidx
          (fun i => c2 i.val + l1 u (v2 i.val (by omega)))
        rw [hi]
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ i)) ?_
        have htri := l1_triangle v u (v2 i.val (by omega))
        omega
      dsimp only [φ]
      omega
  exact ⟨φ, hφ_x, hφ_y, hφ_step⟩

private lemma passageTime_rectEnv {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (H1 H2 : Finset ℕ)
    (hH1 : H1 ⊆ Finset.Ico k (2 * k)) (hH2 : H2 ⊆ Finset.Ico k (2 * k)) :
    passageTime a b (rectEnv (d := d) (k := k) H1 H2)
      (v1 0 (by omega)) (v1 (6 * k) (by omega)) =
      a * (6 * k : ℕ) + (b - a) * (min H1.card H2.card : ℕ) := by
  classical
  set ω := rectEnv (d := d) (k := k) H1 H2
  set x : Box d (6 * k) := v1 0 (by omega)
  set y : Box d (6 * k) := v1 (6 * k) (by omega)
  have hx2 : v2 (d := d) (k := k) 0 (by omega) = x := by
    apply Subtype.ext; funext r; unfold x v1 v2 pt; simp
  have hy2 : v2 (d := d) (k := k) (6 * k) (by omega) = y := by
    apply Subtype.ext; funext r; unfold y v1 v2 pt
    have h1 : ¬ 6 * k ≤ 3 * k := by omega
    simp [h1, show 6 * k - 3 * k = 3 * k by omega]
  -- Build paths P1 and P2
  let P1 : List (Box d (6 * k)) := List.ofFn fun i : Fin (6 * k + 1) => v1 i.val (by omega)
  let P2 : List (Box d (6 * k)) := List.ofFn fun i : Fin (6 * k + 1) => v2 i.val (by omega)
  have hP1_head : P1.head? = some x := by
    rw [List.head?_eq_getElem?]
    simp [P1, x]
  have hP1_last : P1.getLast? = some y := by
    rw [List.getLast?_eq_getElem?]
    simp only [P1, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn, lt_add_one, ↓reduceDIte]
    rfl
  have hP1_nodup : P1.Nodup := by
    rw [List.nodup_ofFn]
    intro i j hij
    exact Fin.ext (v1_inj hd _ _ hij)
  have hP1_chain : P1.IsChain adjacent := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [P1, List.length_ofFn] at hi ⊢
    simp only [List.getElem_ofFn]
    exact v1_adj hd i (by omega)
  have hP2_head : P2.head? = some x := by
    rw [List.head?_eq_getElem?]
    simp [P2, hx2]
  have hP2_last : P2.getLast? = some y := by
    rw [List.getLast?_eq_getElem?]
    simp only [P2, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn, lt_add_one, ↓reduceDIte]
    exact congrArg some hy2
  have hP2_nodup : P2.Nodup := by
    rw [List.nodup_ofFn]
    intro i j hij
    exact Fin.ext (v2_inj hd _ _ hij)
  have hP2_chain : P2.IsChain adjacent := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [P2, List.length_ofFn] at hi ⊢
    simp only [List.getElem_ofFn]
    exact v2_adj hd i (by omega)
  have hP1_zip : P1.zip P1.tail =
      List.ofFn fun i : Fin (6 * k) => (v1 i.val (by omega), v1 (i.val + 1) (by omega)) := by
    apply List.ext_getElem
    · simp [P1]
    · intro i h1 h2
      simp only [P1, List.getElem_zip, List.getElem_tail, List.getElem_ofFn]
  have hP2_zip : P2.zip P2.tail =
      List.ofFn fun i : Fin (6 * k) => (v2 i.val (by omega), v2 (i.val + 1) (by omega)) := by
    apply List.ext_getElem
    · simp [P2]
    · intro i h1 h2
      simp only [P2, List.getElem_zip, List.getElem_tail, List.getElem_ofFn]
  have hcount_ofFn : ∀ (H : Finset ℕ), H ⊆ Finset.Ico k (2 * k) →
      ((List.ofFn fun i : Fin (6 * k) => decide (i.val ∈ H)).filter (· = true)).length = H.card := by
    intro H hH
    have h1 : ((List.ofFn fun i : Fin (6 * k) => decide (i.val ∈ H)).filter (· = true)).length =
        (Finset.univ.filter (fun i : Fin (6 * k) => i.val ∈ H)).card := by
      have hl : (List.ofFn fun i : Fin (6 * k) => decide (i.val ∈ H)) =
          (List.finRange (6 * k)).map (fun i => decide (i.val ∈ H)) := by
        rw [List.ofFn_eq_map]
      rw [hl, List.filter_map, List.length_map]
      have hnd : (List.finRange (6 * k)).Nodup := List.nodup_finRange _
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext i
      simp
    rw [h1]
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact Fin.ext h
    · intro t ht
      have htb := Finset.mem_Ico.mp (hH ht)
      exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
  have hP1_cost : ((P1.zip P1.tail).map fun uv => if ω s(uv.1, uv.2) then b else a).sum =
      a * (6 * k : ℕ) + (b - a) * (H1.card : ℝ) := by
    rw [weighted_list_sum, hP1_zip, List.length_ofFn]
    have hfilt : ((List.ofFn fun i : Fin (6 * k) => (v1 i.val (by omega), v1 (i.val + 1) (by omega))).filter
        (fun uv => ω s(uv.1, uv.2))).length = H1.card := by
      have hmap : ((List.ofFn fun i : Fin (6 * k) => (v1 i.val (by omega), v1 (i.val + 1) (by omega))).filter
          (fun uv => ω s(uv.1, uv.2))).length =
          ((List.ofFn fun i : Fin (6 * k) => decide (i.val ∈ H1)).filter (· = true)).length := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filter_map, List.filter_map,
          List.length_map, List.length_map]
        congr 1
        refine List.filter_congr fun i _ => ?_
        simp only [Function.comp_apply, Bool.decide_eq_true]
        exact rectEnv_e1 hd hk H1 H2 i.val (by omega)
      rw [hmap]
      exact hcount_ofFn H1 hH1
    rw [hfilt]
  have hP2_cost : ((P2.zip P2.tail).map fun uv => if ω s(uv.1, uv.2) then b else a).sum =
      a * (6 * k : ℕ) + (b - a) * (H2.card : ℝ) := by
    rw [weighted_list_sum, hP2_zip, List.length_ofFn]
    have hfilt : ((List.ofFn fun i : Fin (6 * k) => (v2 i.val (by omega), v2 (i.val + 1) (by omega))).filter
        (fun uv => ω s(uv.1, uv.2))).length = H2.card := by
      have hmap : ((List.ofFn fun i : Fin (6 * k) => (v2 i.val (by omega), v2 (i.val + 1) (by omega))).filter
          (fun uv => ω s(uv.1, uv.2))).length =
          ((List.ofFn fun i : Fin (6 * k) => decide (i.val ∈ H2)).filter (· = true)).length := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filter_map, List.filter_map,
          List.length_map, List.length_map]
        congr 1
        refine List.filter_congr fun i _ => ?_
        simp only [Function.comp_apply, Bool.decide_eq_true]
        exact rectEnv_e2 hd hk H1 H2 i.val (by omega)
      rw [hmap]
      exact hcount_ofFn H2 hH2
    rw [hfilt]
  obtain ⟨φ, hφ_x, hφ_y, hφ_step⟩ := rect_potential_exists hd hk H1 H2 hH1 hH2
  -- Combine upper and lower bounds for passageTime = sInf S_paths
  unfold passageTime
  have hmem1 : a * (6 * k : ℕ) + (b - a) * (H1.card : ℝ) ∈
      {t : ℝ | ∃ p : List (Box d (6 * k)), p.head? = some x ∧ p.getLast? = some y ∧
        p.Nodup ∧ p.IsChain adjacent ∧
        t = ((p.zip p.tail).map fun uv => if ω s(uv.1, uv.2) then b else a).sum} :=
    ⟨P1, hP1_head, hP1_last, hP1_nodup, hP1_chain, hP1_cost.symm⟩
  have hmem2 : a * (6 * k : ℕ) + (b - a) * (H2.card : ℝ) ∈
      {t : ℝ | ∃ p : List (Box d (6 * k)), p.head? = some x ∧ p.getLast? = some y ∧
        p.Nodup ∧ p.IsChain adjacent ∧
        t = ((p.zip p.tail).map fun uv => if ω s(uv.1, uv.2) then b else a).sum} :=
    ⟨P2, hP2_head, hP2_last, hP2_nodup, hP2_chain, hP2_cost.symm⟩
  have hlow : ∀ t ∈ {t : ℝ | ∃ p : List (Box d (6 * k)), p.head? = some x ∧ p.getLast? = some y ∧
      p.Nodup ∧ p.IsChain adjacent ∧
      t = ((p.zip p.tail).map fun uv => if ω s(uv.1, uv.2) then b else a).sum},
      a * (6 * k : ℕ) + (b - a) * (min H1.card H2.card : ℕ) ≤ t := by
    rintro t ⟨p, hp1, hp2, -, hp4, rfl⟩
    rw [weighted_list_sum]
    have hlen : 6 * k ≤ (p.zip p.tail).length := by
      have h1 := l1_le_chain_length p x y hp1 hp2 hp4
      have h2 : l1 x y = 6 * k := by
        dsimp [x, y]
        rw [l1_v1_v1 hd]
        omega
      omega
    have hhi : min H1.card H2.card ≤ ((p.zip p.tail).filter (fun uv => ω s(uv.1, uv.2))).length := by
      have h1 := potential_le_high_count ω φ hφ_step p x y hp1 hp2 hp4
      rw [hφ_x, hφ_y] at h1
      omega
    have hlenR : ((6 * k : ℕ) : ℝ) ≤ ((p.zip p.tail).length : ℝ) := by exact_mod_cast hlen
    have hhiR : ((min H1.card H2.card : ℕ) : ℝ) ≤
        (((p.zip p.tail).filter (fun uv => ω s(uv.1, uv.2))).length : ℝ) := by exact_mod_cast hhi
    nlinarith
  have hne : {t : ℝ | ∃ p : List (Box d (6 * k)), p.head? = some x ∧ p.getLast? = some y ∧
      p.Nodup ∧ p.IsChain adjacent ∧
      t = ((p.zip p.tail).map fun uv => if ω s(uv.1, uv.2) then b else a).sum}.Nonempty :=
    ⟨_, hmem1⟩
  have hbdd : BddBelow {t : ℝ | ∃ p : List (Box d (6 * k)), p.head? = some x ∧ p.getLast? = some y ∧
      p.Nodup ∧ p.IsChain adjacent ∧
      t = ((p.zip p.tail).map fun uv => if ω s(uv.1, uv.2) then b else a).sum} :=
    ⟨a * (6 * k : ℕ) + (b - a) * (min H1.card H2.card : ℕ), hlow⟩
  apply le_antisymm
  · rcases le_total H1.card H2.card with h12 | h21
    · rw [min_eq_left h12]
      exact csInf_le hbdd hmem1
    · rw [min_eq_right h21]
      exact csInf_le hbdd hmem2
  · exact le_csInf hne hlow

/-! ### Alternating binomial identities -/

private lemma alt_choose_sum_zero {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) = 0 := by
  have h := add_pow (1 : ℝ) (-1 : ℝ) k
  rw [add_neg_cancel, zero_pow (by omega : k ≠ 0)] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, one_mul, mul_comm]

private lemma alt_choose_partial {k : ℕ} (hk : 1 ≤ k) :
    ∀ r : ℕ, r < k →
      ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) =
        (-1 : ℝ) ^ (k - r) * ((k - 1).choose r : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hr
    rw [Finset.sum_range_succ, ih (by omega)]
    have hk1 : k = (k - 1) + 1 := by omega
    have hpas : (k.choose (r + 1) : ℝ) = ((k - 1).choose r : ℝ) + ((k - 1).choose (r + 1) : ℝ) := by
      conv_lhs => rw [hk1]
      exact_mod_cast Nat.choose_succ_succ (k - 1) r
    have hpow : (-1 : ℝ) ^ (k - r) = -((-1 : ℝ) ^ (k - (r + 1))) := by
      have hexp : k - r = (k - (r + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hpas, hpow]
    ring

private lemma alt_choose_tail {k r : ℕ} (hk : 1 ≤ k) (hr : r < k) :
    ∑ j ∈ Finset.range (k + 1),
      (if r < j then (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) else 0) =
      (-1 : ℝ) ^ (k - 1 - r) * ((k - 1).choose r : ℝ) := by
  have hsplit : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) =
      (∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) +
      (∑ j ∈ Finset.range (k + 1),
        if r < j then (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) else 0) := by
    have hsub : Finset.range (r + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_sdiff hsub]
    rw [add_comm]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
    omega
  rw [alt_choose_sum_zero hk, alt_choose_partial hk r hr] at hsplit
  have hpow : -((-1 : ℝ) ^ (k - r)) = (-1 : ℝ) ^ (k - 1 - r) := by
    have hexp : k - r = (k - 1 - r) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  linarith [congrArg (· * ((k - 1).choose r : ℝ)) hpow]

private lemma alt_choose_min {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m < k) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (min j m : ℝ) =
      (-1 : ℝ) ^ (k - m) * ((k - 2).choose (m - 1) : ℝ) := by
  have hmin : ∀ j : ℕ, (min j m : ℝ) = ∑ r ∈ Finset.range m, if r < j then (1 : ℝ) else 0 := by
    intro j
    rw [← Finset.sum_filter]
    have heq : (Finset.range m).filter (fun r => r < j) = Finset.range (min j m) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      tauto
    rw [heq]
    simp
  simp_rw [hmin, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range m,
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * if r < j then (1 : ℝ) else 0) =
      (-1 : ℝ) ^ ((k - 1) - r) * ((k - 1).choose r : ℝ) := by
    intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    have hrk : r < k := by omega
    have hrew : ∀ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (if r < j then (1 : ℝ) else 0) =
          if r < j then (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) else 0 := by
      intro j _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew]
    exact alt_choose_tail (by omega) hrk
  rw [Finset.sum_congr rfl hinner]
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm_eq]
  rw [alt_choose_partial (k := k - 1) (by omega) (m - 1) (by omega)]
  have he1 : k - 1 - (m - 1) = k - m := by omega
  have he2 : k - 1 - 1 = k - 2 := by omega
  rw [he1, he2]

private lemma sum_powerset_card_fn {α : Type*} [DecidableEq α] (S : Finset α) (f : ℕ → ℝ) :
    ∑ T ∈ S.powerset, f T.card = ∑ j ∈ Finset.range (S.card + 1), (S.card.choose j : ℝ) * f j := by
  have hpart : S.powerset = (Finset.range (S.card + 1)).biUnion (fun j => S.powersetCard j) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hT
      exact ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card hT), hT, rfl⟩
    · rintro ⟨_, _, hT, _⟩
      exact hT
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∀ T ∈ S.powersetCard j, f T.card = f j := fun T hT => by
      rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hi hj
    exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

/-! ### Construction A: all k perturbed edges on P1, m fixed high edges on P2 -/

private lemma attain_constA {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    let m : ℕ := (k + 1) / 2
    ((-1 : ℝ) ^ (k - m) * ((k - 2).choose (m - 1) : ℝ)) ∈ normalizedValues d k a b := by
  classical
  intro m
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hmk : m < k := by omega
  let S : Finset (Edge d (6 * k)) := (Finset.Ico k (2 * k)).attach.image fun t =>
    e1 t.val (by have := (Finset.mem_Ico.mp t.prop).2; omega)
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]; omega
    · intro t₁ t₂ h
      exact Subtype.ext (e1_inj hd _ _ h)
  let H2 : Finset ℕ := Finset.Ico k (k + m)
  have hH2sub : H2 ⊆ Finset.Ico k (2 * k) := by
    intro t ht; simp only [H2, Finset.mem_Ico] at ht ⊢; omega
  have hH2card : H2.card = m := by simp [H2]
  let ω : Edge d (6 * k) → Bool := rectEnv (d := d) (k := k) ∅ H2
  refine ⟨6 * k, v1 0 (by omega), v1 (6 * k) (by omega), S, ω, by omega, ?_, hScard, ?_, ?_⟩
  · intro heq
    have := v1_inj hd _ _ heq
    omega
  · intro e he
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨v1 (k := k) t.val (by have := (Finset.mem_Ico.mp t.prop).2; omega),
      v1 (k := k) (t.val + 1) (by have := (Finset.mem_Ico.mp t.prop).2; omega),
      v1_adj (k := k) hd t.val (by have := (Finset.mem_Ico.mp t.prop).2; omega), rfl⟩
  · have hpt_eval : ∀ T ∈ S.powerset,
        passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e)
          (v1 0 (by omega)) (v1 (6 * k) (by omega)) =
        a * (6 * k : ℕ) + (b - a) * (min T.card m : ℝ) := by
      intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      let H1 : Finset ℕ := (Finset.Ico k (2 * k)).filter fun t =>
        ∃ ht : t < 6 * k, e1 (d := d) t ht ∈ T
      have hH1sub : H1 ⊆ Finset.Ico k (2 * k) := Finset.filter_subset _ _
      have hH1card : H1.card = T.card := by
        refine Finset.card_bij (fun t ht =>
          e1 t (by have := (Finset.mem_Ico.mp (hH1sub ht)).2; omega)) ?_ ?_ ?_
        · intro t ht
          obtain ⟨htI, ht', heT⟩ := Finset.mem_filter.mp ht
          exact heT
        · intro t₁ _ t₂ _ heq
          exact e1_inj hd _ _ heq
        · intro e heT
          have heS := hTS heT
          obtain ⟨⟨t, htI⟩, -, rfl⟩ := Finset.mem_image.mp heS
          refine ⟨t, Finset.mem_filter.mpr ⟨htI, ?_, heT⟩, rfl⟩
          have := (Finset.mem_Ico.mp htI).2; omega
      have henv : (fun e => if e ∈ S then decide (e ∈ T) else ω e) =
          rectEnv (d := d) (k := k) H1 H2 := by
        funext e
        by_cases heS : e ∈ S
        · rw [if_pos heS]
          obtain ⟨⟨t, htI⟩, -, rfl⟩ := Finset.mem_image.mp heS
          have htlt : t < 6 * k := by have := (Finset.mem_Ico.mp htI).2; omega
          rw [rectEnv_e1 hd hk1 H1 H2 t htlt]
          have hiff : e1 (d := d) t htlt ∈ T ↔ t ∈ H1 := by
            simp only [H1, Finset.mem_filter, htI, true_and]
            constructor
            · intro h; exact ⟨htlt, h⟩
            · rintro ⟨_, h⟩; exact h
          simp [hiff]
        · rw [if_neg heS]
          -- e ∉ S means e is not e1 t for any t ∈ Ico k (2*k), so both ω and rectEnv H1 H2 agree
          dsimp only [ω, rectEnv]
          congr 1
          apply propext
          apply not_congr
          apply or_congr_left
          constructor
          · rintro ⟨t, ht, -, rfl⟩
            refine ⟨t, ht, ?_, rfl⟩
            intro htH1
            apply heS
            have htI := hH1sub htH1
            exact Finset.mem_image.mpr ⟨⟨t, htI⟩, Finset.mem_attach _ _, rfl⟩
          · rintro ⟨t, ht, -, rfl⟩
            exact ⟨t, ht, Finset.notMem_empty t, rfl⟩
      rw [henv, passageTime_rectEnv hd hk1 a b ha hab H1 H2 hH1sub hH2sub, hH1card, hH2card]
      simp [Nat.cast_min]
    unfold mixedDifference
    have hsum : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
        passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e)
          (v1 0 (by omega)) (v1 (6 * k) (by omega))) =
        (b - a) * ((-1 : ℝ) ^ (k - m) * ((k - 2).choose (m - 1) : ℝ)) := by
      rw [Finset.sum_congr rfl fun T hT => by rw [hpt_eval T hT]]
      have hsplit : ∀ T ∈ S.powerset,
          (-1 : ℝ) ^ (S.card - T.card) * (a * (6 * k : ℕ) + (b - a) * (min T.card m : ℝ)) =
            (a * (6 * k : ℕ)) * (-1 : ℝ) ^ (S.card - T.card) +
            (b - a) * ((-1 : ℝ) ^ (S.card - T.card) * (min T.card m : ℝ)) := by
        intro T _; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [sum_powerset_card_fn S (fun j => (-1 : ℝ) ^ (S.card - j)),
        sum_powerset_card_fn S (fun j => (-1 : ℝ) ^ (S.card - j) * (min j m : ℝ)), hScard]
      have hz : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) = 0 := by
        rw [← alt_choose_sum_zero hk1]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hm_sum : ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ((-1 : ℝ) ^ (k - j) * (min j m : ℝ)) =
          (-1 : ℝ) ^ (k - m) * ((k - 2).choose (m - 1) : ℝ) := by
        rw [← alt_choose_min hk hm1 hmk]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hz, hm_sum]
      ring
    rw [hsum, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_gt hab))]

/-! ### Construction B: k-1 perturbed edges on P1, 1 perturbed edge + m fixed high edges on P2 -/

set_option maxHeartbeats 600000 in
private lemma attain_constB {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    let m : ℕ := (k - 1) / 2
    ((-1 : ℝ) ^ (k - m) * ((k - 2).choose m : ℝ)) ∈ normalizedValues d k a b := by
  classical
  intro m
  have hk1 : 1 ≤ k := by omega
  have hmk : m < k - 1 := by omega
  let S1 : Finset (Edge d (6 * k)) := (Finset.Ico k (2 * k - 1)).attach.image fun t =>
    e1 t.val (by have := (Finset.mem_Ico.mp t.prop).2; omega)
  have hS1card : S1.card = k - 1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]; omega
    · intro t₁ t₂ h; exact Subtype.ext (e1_inj hd _ _ h)
  let e0 : Edge d (6 * k) := e2 (k + m) (by omega)
  have he0_not : e0 ∉ S1 := by
    intro hm'
    obtain ⟨⟨t, htI⟩, -, heq⟩ := Finset.mem_image.mp hm'
    exact e1_ne_e2 hd hk1 _ _ heq
  let S : Finset (Edge d (6 * k)) := insert e0 S1
  have hScard : S.card = k := by
    rw [Finset.card_insert_of_notMem he0_not, hS1card]; omega
  let H2_base : Finset ℕ := Finset.Ico k (k + m)
  have hH2base_sub : H2_base ⊆ Finset.Ico k (2 * k) := by
    intro t ht; simp only [H2_base, Finset.mem_Ico] at ht ⊢; omega
  have hH2base_card : H2_base.card = m := by simp [H2_base]
  have hkm_not : k + m ∉ H2_base := by simp [H2_base]
  let ω : Edge d (6 * k) → Bool := rectEnv (d := d) (k := k) ∅ H2_base
  refine ⟨6 * k, v1 0 (by omega), v1 (6 * k) (by omega), S, ω, by omega, ?_, hScard, ?_, ?_⟩
  · intro heq; have := v1_inj hd _ _ heq; omega
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he1
    · exact ⟨v2 (k := k) (k + m) (by omega), v2 (k := k) (k + m + 1) (by omega),
        v2_adj (k := k) hd (k + m) (by omega), rfl⟩
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he1
      exact ⟨v1 (k := k) t.val (by have := (Finset.mem_Ico.mp t.prop).2; omega),
        v1 (k := k) (t.val + 1) (by have := (Finset.mem_Ico.mp t.prop).2; omega),
        v1_adj (k := k) hd t.val (by have := (Finset.mem_Ico.mp t.prop).2; omega), rfl⟩
  · have hpt_eval : ∀ T ∈ S.powerset,
        passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e)
          (v1 0 (by omega)) (v1 (6 * k) (by omega)) =
        a * (6 * k : ℕ) +
          (b - a) * (min (T.erase e0).card (if e0 ∈ T then m + 1 else m) : ℝ) := by
      intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      let T1 : Finset (Edge d (6 * k)) := T.erase e0
      have hT1S1 : T1 ⊆ S1 := by
        intro e he
        obtain ⟨hne, heT⟩ := Finset.mem_erase.mp he
        rcases Finset.mem_insert.mp (hTS heT) with rfl | h1
        · exact absurd rfl hne
        · exact h1
      let H1 : Finset ℕ := (Finset.Ico k (2 * k - 1)).filter fun t =>
        ∃ ht : t < 6 * k, e1 (d := d) t ht ∈ T1
      have hH1sub : H1 ⊆ Finset.Ico k (2 * k) := by
        intro t ht
        have := Finset.mem_Ico.mp (Finset.filter_subset _ _ ht)
        exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
      have hH1card : H1.card = T1.card := by
        refine Finset.card_bij (fun t ht =>
          e1 t (by have := (Finset.mem_Ico.mp (hH1sub ht)).2; omega)) ?_ ?_ ?_
        · intro t ht; exact (Finset.mem_filter.mp ht).2.choose_spec
        · intro t₁ _ t₂ _ heq; exact e1_inj hd _ _ heq
        · intro e heT1
          obtain ⟨⟨t, htI⟩, -, rfl⟩ := Finset.mem_image.mp (hT1S1 heT1)
          refine ⟨t, Finset.mem_filter.mpr ⟨htI, ?_, heT1⟩, rfl⟩
          have := (Finset.mem_Ico.mp htI).2; omega
      let H2 : Finset ℕ := if e0 ∈ T then insert (k + m) H2_base else H2_base
      have hH2sub : H2 ⊆ Finset.Ico k (2 * k) := by
        by_cases he0 : e0 ∈ T
        · simp only [H2, if_pos he0]
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | hbase
          · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · exact hH2base_sub hbase
        · simp only [H2, if_neg he0]
          exact hH2base_sub
      have hH2card : H2.card = if e0 ∈ T then m + 1 else m := by
        by_cases he0 : e0 ∈ T
        · simp only [H2, if_pos he0, Finset.card_insert_of_notMem hkm_not, hH2base_card]
        · simp only [H2, if_neg he0, hH2base_card]
      have henv : (fun e => if e ∈ S then decide (e ∈ T) else ω e) =
          rectEnv (d := d) (k := k) H1 H2 := by
        funext e
        by_cases heS : e ∈ S
        · rw [if_pos heS]
          rcases Finset.mem_insert.mp heS with rfl | heS1
          · rw [rectEnv_e2 hd hk1 H1 H2 (k + m) (by omega)]
            by_cases he0 : e0 ∈ T
            · simp [H2, he0]
            · simp [H2, he0, hkm_not]
          · obtain ⟨⟨t, htI⟩, -, rfl⟩ := Finset.mem_image.mp heS1
            have htlt : t < 6 * k := by have := (Finset.mem_Ico.mp htI).2; omega
            rw [rectEnv_e1 hd hk1 H1 H2 t htlt]
            have hne0 : e1 (d := d) t htlt ≠ e0 := e1_ne_e2 hd hk1 htlt (by omega)
            have hiff : e1 (d := d) t htlt ∈ T ↔ t ∈ H1 := by
              simp only [H1, T1, Finset.mem_filter, htI, true_and, Finset.mem_erase]
              constructor
              · intro h; exact ⟨htlt, hne0, h⟩
              · rintro ⟨_, _, h⟩; exact h
            simp [hiff]
        · rw [if_neg heS]
          dsimp only [ω, rectEnv]
          congr 1
          apply propext
          apply not_congr
          apply or_congr
          · constructor
            · rintro ⟨t, ht, -, rfl⟩
              refine ⟨t, ht, ?_, rfl⟩
              intro htH1
              apply heS
              have htI := (Finset.mem_filter.mp htH1).1
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨t, htI⟩, Finset.mem_attach _ _, rfl⟩)
            · rintro ⟨t, ht, -, rfl⟩
              exact ⟨t, ht, Finset.notMem_empty t, rfl⟩
          · constructor
            · rintro ⟨t, ht, htnot, rfl⟩
              refine ⟨t, ht, ?_, rfl⟩
              intro htH2
              by_cases he0 : e0 ∈ T
              · simp only [H2, if_pos he0, Finset.mem_insert] at htH2
                rcases htH2 with rfl | hbase
                · exact heS (Finset.mem_insert_self e0 S1)
                · exact htnot hbase
              · simp only [H2, if_neg he0] at htH2
                exact htnot htH2
            · rintro ⟨t, ht, htnot, rfl⟩
              refine ⟨t, ht, ?_, rfl⟩
              intro hbase
              apply htnot
              by_cases he0 : e0 ∈ T
              · simp only [H2, if_pos he0]; exact Finset.mem_insert_of_mem hbase
              · simp only [H2, if_neg he0]; exact hbase
      rw [henv, passageTime_rectEnv hd hk1 a b ha hab H1 H2 hH1sub hH2sub, hH1card, hH2card]
      simp [T1, Nat.cast_min]
    unfold mixedDifference
    -- Split powerset of S = insert e0 S1 into subsets without e0 and subsets with e0
    have hpow_split : S.powerset = S1.powerset ∪ S1.powerset.image (insert e0) := by
      ext T
      simp only [S, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hT
        by_cases he0 : e0 ∈ T
        · right
          refine ⟨T.erase e0, ?_, Finset.insert_erase he0⟩
          intro e he
          obtain ⟨hne, heT⟩ := Finset.mem_erase.mp he
          rcases Finset.mem_insert.mp (hT heT) with rfl | h1
          · exact absurd rfl hne
          · exact h1
        · left
          intro e he
          rcases Finset.mem_insert.mp (hT he) with rfl | h1
          · exact absurd he he0
          · exact h1
      · rintro (h1 | ⟨T1, hT1, rfl⟩)
        · exact h1.trans (Finset.subset_insert _ _)
        · exact Finset.insert_subset_insert e0 hT1
    have hdisj : Disjoint S1.powerset (S1.powerset.image (insert e0)) := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      obtain ⟨T1, -, rfl⟩ := Finset.mem_image.mp h2
      exact he0_not (Finset.mem_powerset.mp h1 (Finset.mem_insert_self e0 T1))
    have hins_inj : Set.InjOn (insert e0) (S1.powerset : Set (Finset (Edge d (6 * k)))) := by
      intro T1 h1 T2 h2 heq
      have hn1 : e0 ∉ T1 := fun h => he0_not (Finset.mem_powerset.mp h1 h)
      have hn2 : e0 ∉ T2 := fun h => he0_not (Finset.mem_powerset.mp h2 h)
      have := congrArg (fun U => U.erase e0) heq
      simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this
    have hsum : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
        passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e)
          (v1 0 (by omega)) (v1 (6 * k) (by omega))) =
        (b - a) * ((-1 : ℝ) ^ (k - m) * ((k - 2).choose m : ℝ)) := by
      rw [Finset.sum_congr rfl fun T hT => by rw [hpt_eval T hT]]
      rw [hpow_split, Finset.sum_union hdisj, Finset.sum_image hins_inj]
      rw [← Finset.sum_add_distrib]
      have hpair : ∀ T1 ∈ S1.powerset,
          (-1 : ℝ) ^ (S.card - T1.card) *
            (a * (6 * k : ℕ) + (b - a) * (min (T1.erase e0).card (if e0 ∈ T1 then m + 1 else m) : ℝ)) +
          (-1 : ℝ) ^ (S.card - (insert e0 T1).card) *
            (a * (6 * k : ℕ) + (b - a) *
              (min ((insert e0 T1).erase e0).card (if e0 ∈ insert e0 T1 then m + 1 else m) : ℝ)) =
          (b - a) *
            (if m < T1.card then (-1 : ℝ) ^ ((k - 1) - T1.card) else 0) := by
        intro T1 hT1
        have hT1S1 : T1 ⊆ S1 := Finset.mem_powerset.mp hT1
        have hT1card : T1.card ≤ k - 1 := by
          rw [← hS1card]; exact Finset.card_le_card hT1S1
        have hn1 : e0 ∉ T1 := fun h => he0_not (hT1S1 h)
        have hcard_ins : (insert e0 T1).card = T1.card + 1 := Finset.card_insert_of_notMem hn1
        have her1 : T1.erase e0 = T1 := Finset.erase_eq_of_notMem hn1
        have her2 : (insert e0 T1).erase e0 = T1 := Finset.erase_insert hn1
        have hexp1 : S.card - T1.card = ((k - 1) - T1.card) + 1 := by rw [hScard]; omega
        have hexp2 : S.card - (insert e0 T1).card = (k - 1) - T1.card := by
          rw [hScard, hcard_ins]; omega
        rw [her1, her2, if_neg hn1, if_pos (Finset.mem_insert_self e0 T1), hexp1, hexp2, pow_succ]
        by_cases hlt : m < T1.card
        · have hm1 : min (T1.card : ℝ) (m : ℝ) = (m : ℝ) := min_eq_right (by exact_mod_cast le_of_lt hlt)
          have hm2 : min (T1.card : ℝ) ((m : ℝ) + 1) = (m : ℝ) + 1 := min_eq_right (by exact_mod_cast hlt)
          rw [if_pos hlt, hm1, hm2]
          ring
        · have hm1 : min (T1.card : ℝ) (m : ℝ) = (T1.card : ℝ) := min_eq_left (by exact_mod_cast Nat.le_of_not_lt hlt)
          have hm2 : min (T1.card : ℝ) ((m : ℝ) + 1) = (T1.card : ℝ) := min_eq_left (by exact_mod_cast Nat.le_succ_of_le (Nat.le_of_not_lt hlt))
          rw [if_neg hlt, hm1, hm2]
          ring
      rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
      congr 1
      rw [sum_powerset_card_fn S1 (fun j => if m < j then (-1 : ℝ) ^ ((k - 1) - j) else 0),
        hS1card]
      have hrew : ∀ j ∈ Finset.range (k - 1 + 1),
          ((k - 1).choose j : ℝ) * (if m < j then (-1 : ℝ) ^ (k - 1 - j) else 0) =
            if m < j then (-1 : ℝ) ^ (k - 1 - j) * ((k - 1).choose j : ℝ) else 0 := by
        intro j _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hrew, alt_choose_tail (k := k - 1) (by omega) hmk]
      have he1 : k - 1 - 1 = k - 2 := by omega
      have hpow : (-1 : ℝ) ^ (k - 1 - 1 - m) = (-1 : ℝ) ^ (k - m) := by
        have h2 : k - m = (k - 1 - 1 - m) + 2 := by omega
        rw [h2, pow_add]
        norm_num
      rw [hpow, he1]
    rw [hsum, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_gt hab))]

end OMA.P_arxiv_2504_08938_R1_H2

theorem OMA.solution : OMA.R_arxiv_2504_08938_R1.H2 := by
  open OMA.P_arxiv_2504_08938_R1_H2 in
  intro d hd k hk a b ha hab
  dsimp only
  change (((k - 2).choose ((k - 1) / 2) : ℝ)) ∈ normalizedValues d k a b ∧
    -(((k - 2).choose ((k - 1) / 2) : ℝ)) ∈ normalizedValues d k a b
  have hA := attain_constA hd hk a b ha hab
  have hB := attain_constB hd hk a b ha hab
  dsimp only at hA hB
  have hm_eq : (k + 1) / 2 - 1 = (k - 1) / 2 := by omega
  have hstep : k - (k - 1) / 2 = (k - (k + 1) / 2) + 1 := by omega
  rw [hm_eq] at hA
  rw [hstep, pow_succ] at hB
  rcases Nat.even_or_odd (k - (k + 1) / 2) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h2r : k - (k + 1) / 2 = 2 * r := by omega
    rw [h2r, pow_mul, neg_one_sq, one_pow, one_mul] at hA hB
    refine ⟨hA, ?_⟩
    simpa [neg_mul] using hB
  · rw [hr, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hA hB
    refine ⟨?_, ?_⟩
    · simpa using hB
    · simpa using hA

