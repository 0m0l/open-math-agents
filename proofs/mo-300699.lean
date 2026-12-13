import OMAStatements.S_mo_300699
open OMA.S_mo_300699

private lemma grow_cons (s : Finset Edge) (e : Edge) (l : List Edge) :
    grows s (e :: l) = true ↔ (∃ f ∈ s, touches e f = true) ∧ grows (insert e s) l = true := by
  simp only [grows, Bool.and_eq_true, decide_eq_true_eq, Finset.Nonempty, Finset.mem_filter]

private lemma grow_append (s : Finset Edge) (a b : List Edge) :
    grows s (a ++ b) = true ↔ grows s a = true ∧ grows (s ∪ a.toFinset) b = true := by
  induction a generalizing s with
  | nil => simp [grows]
  | cons e a ih =>
    rw [List.cons_append, grow_cons, ih, grow_cons]
    simp only [List.toFinset_cons]
    have h : insert e s ∪ a.toFinset = s ∪ insert e a.toFinset := by
      ext f
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [h]
    tauto

private lemma grow_mono (a b : Finset Edge) (h : a ⊆ b) (l : List Edge)
    (hl : grows a l = true) : grows b l = true := by
  induction l generalizing a b with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨⟨f, hf, ht⟩, hg⟩ := (grow_cons a e l).mp hl
    exact (grow_cons b e l).mpr ⟨⟨f, h hf, ht⟩, ih _ _ (Finset.insert_subset_insert _ h) hg⟩

private lemma order_iff (G : Finset Edge) (l : List Edge) :
    l ∈ orders G ↔ l.Nodup ∧ (∀ e, e ∈ l ↔ e ∈ G.erase seed) ∧ grows {seed} l = true := by
  classical
  simp only [orders, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  have hn := (G.erase seed).nodup_toList
  constructor
  · rintro ⟨hp, hg⟩
    exact ⟨hp.nodup_iff.mpr hn, fun e => hp.mem_iff.trans Finset.mem_toList, hg⟩
  · rintro ⟨hl, hm, hg⟩
    exact ⟨(List.perm_ext_iff_of_nodup hl hn).mpr (by simpa using hm), hg⟩

private def row (x : ℕ) : Edge := ((x, 0), true)
private def right (e : Edge) : ℤ := (tip e).1

private lemma touch_iff (e f : Edge) : touches e f = true ↔
    e.1 = f.1 ∨ e.1 = tip f ∨ tip e = f.1 ∨ tip e = tip f := by
  simp only [touches, Bool.or_eq_true, beq_iff_eq]
  tauto

private lemma left_le (e : Edge) : e.1.1 ≤ right e := by
  rcases e with ⟨⟨x,y⟩,b⟩
  cases b <;> simp [right, tip]

private lemma touch_le {e f : Edge} (h : touches e f = true) : e.1.1 ≤ right f := by
  rcases (touch_iff e f).mp h with h|h|h|h
  · rw [h]; exact left_le f
  · exact le_of_eq (congrArg Prod.fst h)
  · exact (left_le e).trans (by rw [right, h]; exact left_le f)
  · exact (left_le e).trans (le_of_eq (congrArg Prod.fst h))

private lemma right_le (e : Edge) : right e ≤ e.1.1 + 1 := by
  rcases e with ⟨⟨x,y⟩,b⟩
  cases b <;> simp [right, tip]

private lemma bound_grow (s : Finset Edge) (l : List Edge) (x : ℤ)
    (hs : ∀ e ∈ s, right e ≤ x) (hg : grows s l = true) :
    ∀ e ∈ l, right e ≤ x + l.length := by
  induction l generalizing s x with
  | nil => simp
  | cons a l ih =>
    obtain ⟨⟨f,hf,ht⟩,hg⟩ := (grow_cons s a l).mp hg
    have ha := (right_le a).trans (Int.add_le_add_right ((touch_le ht).trans (hs f hf)) 1)
    have hs' : ∀ e ∈ insert a s, right e ≤ x + 1 := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ha
      · have := hs e he
        omega
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
    · have := ih _ _ hs' hg e he
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega

private lemma seed_right : right seed = 1 := rfl
private lemma row_right (i : ℕ) : right (row i) = (i : ℤ) + 1 := rfl
private lemma seed_row : seed = row 0 := rfl

private lemma bad_right {e : Edge} (ht : touches e seed = true) (he : e ≠ row 1) :
    right e ≤ 1 := by
  rcases e with ⟨⟨x,y⟩,b⟩
  have hh := (touch_le ht).trans (le_of_eq seed_right)
  change x ≤ 1 at hh
  cases b
  · exact hh
  · by_contra hn
    have hx : x = 1 := by
      change ¬ x + 1 ≤ 1 at hn
      omega
    subst x
    have hy : y = 0 := by
      simpa [touch_iff, seed, tip] using ht
    subst y
    exact he rfl

private def chain (i : ℕ) : ℕ → List Edge
  | 0 => []
  | k+1 => row i :: chain (i+1) k

private lemma mem_chain {i k : ℕ} {e : Edge} :
    e ∈ chain i k ↔ ∃ j : ℕ, i ≤ j ∧ j < i+k ∧ e = row j := by
  induction k generalizing i with
  | zero => simp [chain]; omega
  | succ k ih =>
    rw [chain, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j,h₁,h₂,rfl⟩)
      · exact ⟨i, by omega, by omega, rfl⟩
      · exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j,h₁,h₂,rfl⟩
      by_cases h : j = i
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨j, by omega, by omega, rfl⟩

private lemma chain_length (i k : ℕ) : (chain i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [chain, ih]

private lemma chain_nodup (i k : ℕ) : (chain i k).Nodup := by
  induction k generalizing i with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro h
    obtain ⟨j,hj,_,he⟩ := mem_chain.mp h
    have hr := congrArg right he
    simp only [row_right] at hr
    omega

private lemma chain_grows (i k : ℕ) (s : Finset Edge) (hs : row i ∈ s) :
    grows s (chain (i+1) k) = true := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    apply (grow_cons _ _ _).mpr
    refine ⟨⟨row i, hs, ?_⟩, ih _ _ (Finset.mem_insert_self _ _)⟩
    apply (touch_iff _ _).mpr
    exact Or.inr (Or.inl (by simp [row, tip]))

private noncomputable def box (m : ℕ) : Finset Vertex :=
  (Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)

private noncomputable def patch (m : ℕ) : Finset Edge :=
  ((box m) ×ˢ (Finset.univ : Finset Bool)).filter (fun e => tip e ∈ box m)

private lemma mem_box {m : ℕ} {v : Vertex} :
    v ∈ box m ↔ (-(m : ℤ) ≤ v.1 ∧ v.1 ≤ m) ∧ (-(m : ℤ) ≤ v.2 ∧ v.2 ≤ m) := by
  simp [box]

private lemma mem_patch {m : ℕ} {e : Edge} :
    e ∈ patch m ↔ e.1 ∈ box m ∧ tip e ∈ box m := by
  simp [patch]

private lemma patch_bound {m : ℕ} {e : Edge} (he : e ∈ patch m) : right e ≤ m :=
  (mem_box.mp (mem_patch.mp he).2).1.2

private lemma row_patch {m j : ℕ} (hj : j < m) : row j ∈ patch m := by
  apply mem_patch.mpr
  rw [mem_box, mem_box]
  simp only [row, tip, if_true]
  omega

private lemma patch_square (N m : ℕ) (hm : N ≤ m) : containsSquare (patch m) N := by
  intro e h₁ h₂
  apply mem_patch.mpr
  have hv : ∀ v : Vertex, inSquare N v → v ∈ box m := by
    intro v hv
    rw [inSquare, abs_le, abs_le] at hv
    rw [mem_box]
    omega
  exact ⟨hv _ h₁, hv _ h₂⟩

private def reached (s : Finset Edge) (v : Vertex) : Prop :=
  ∃ e ∈ s, v = e.1 ∨ v = tip e

private lemma closed_patch (m : ℕ) (s : Finset Edge) (hs : seed ∈ s)
    (hc : ∀ e ∈ patch m, (∃ f ∈ s, touches e f = true) → e ∈ s) :
    patch m ⊆ s := by
  have addEdge (e : Edge) (he : e ∈ patch m)
      (hv : reached s e.1 ∨ reached s (tip e)) : e ∈ s := by
    apply hc e he
    rcases hv with ⟨f,hf,h|h⟩ | ⟨f,hf,h|h⟩
    all_goals exact ⟨f,hf,(touch_iff e f).mpr (by tauto)⟩
  have stepX (x y : ℤ) (h₁ : (x,y) ∈ box m) (h₂ : (x+1,y) ∈ box m) :
      reached s (x,y) ↔ reached s (x+1,y) := by
    let e : Edge := ((x,y),true)
    have he : e ∈ patch m := mem_patch.mpr ⟨h₁,h₂⟩
    exact ⟨fun h => ⟨e,addEdge e he (Or.inl h),Or.inr rfl⟩,
      fun h => ⟨e,addEdge e he (Or.inr h),Or.inl rfl⟩⟩
  have stepY (x y : ℤ) (h₁ : (x,y) ∈ box m) (h₂ : (x,y+1) ∈ box m) :
      reached s (x,y) ↔ reached s (x,y+1) := by
    let e : Edge := ((x,y),false)
    have he : e ∈ patch m := mem_patch.mpr ⟨h₁,h₂⟩
    exact ⟨fun h => ⟨e,addEdge e he (Or.inl h),Or.inr rfl⟩,
      fun h => ⟨e,addEdge e he (Or.inr h),Or.inl rfl⟩⟩
  have walk (P : ℤ → Prop) (h₀ : P 0)
      (hh : ∀ x : ℤ, -(m : ℤ) ≤ x → x < m → (P x ↔ P (x+1))) :
      ∀ x : ℤ, -(m : ℤ) ≤ x → x ≤ m → P x := by
    have hp (n : ℕ) (hn : n ≤ m) : P (n : ℤ) := by
      induction n with
      | zero => exact h₀
      | succ n ih =>
        exact (hh n (by omega) (by omega)).mp (ih (by omega))
    have hn (n : ℕ) (hb : n ≤ m) : P (-(n : ℤ)) := by
      induction n with
      | zero => simpa using h₀
      | succ n ih =>
        apply (hh (-(↑(n+1) : ℤ)) (by omega) (by omega)).mpr
        convert ih (by omega) using 1 <;> omega
    intro x h₁ h₂
    by_cases h : 0 ≤ x
    · convert hp x.toNat (by omega) using 1 <;> omega
    · convert hn (-x).toNat (by omega) using 1 <;> omega
  have hori (x : ℤ) (hx₁ : -(m : ℤ) ≤ x) (hx₂ : x ≤ m) : reached s (x,0) := by
    refine walk (fun t => reached s (t,0)) ⟨seed,hs,Or.inl rfl⟩ ?_ x hx₁ hx₂
    intro t ht₁ ht₂
    exact stepX t 0 (mem_box.mpr (by dsimp; omega)) (mem_box.mpr (by dsimp; omega))
  intro e he
  obtain ⟨⟨hx₁,hx₂⟩,hy₁,hy₂⟩ := mem_box.mp (mem_patch.mp he).1
  apply addEdge e he
  left
  refine walk (fun t => reached s (e.1.1,t)) (hori _ hx₁ hx₂) ?_ _ hy₁ hy₂
  intro t ht₁ ht₂
  exact stepY _ t (mem_box.mpr (by dsimp; omega)) (mem_box.mpr (by dsimp; omega))

private lemma complete_patch (m : ℕ) (s : Finset Edge) (hs : seed ∈ s) :
    ∃ l : List Edge, l.Nodup ∧ (∀ e, e ∈ l ↔ e ∈ patch m \ s) ∧ grows s l = true := by
  classical
  generalize hn : (patch m \ s).card = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases h : ∃ e ∈ patch m \ s, ∃ f ∈ s, touches e f = true
    · obtain ⟨e,he,hf⟩ := h
      have hh : patch m \ insert e s = (patch m \ s).erase e := by
        ext t
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hlt : (patch m \ insert e s).card < n := by
        rw [hh, ← hn]
        exact Finset.card_erase_lt_of_mem he
      obtain ⟨l,hl,hm,hg⟩ := ih _ hlt (insert e s) (Finset.mem_insert_of_mem hs) rfl
      refine ⟨e :: l, List.nodup_cons.mpr ⟨?_,hl⟩, ?_, (grow_cons _ _ _).mpr ⟨hf,hg⟩⟩
      · simpa [hm, hh]
      · intro t
        rw [List.mem_cons, hm, hh, Finset.mem_erase]
        by_cases ht : t = e
        · simpa [ht] using he
        · simp [ht]
    · have hsub : patch m ⊆ s := by
        apply closed_patch m s hs
        intro e he hf
        by_contra hn
        exact h ⟨e, Finset.mem_sdiff.mpr ⟨he,hn⟩, hf⟩
      refine ⟨[], by simp, ?_, rfl⟩
      intro e
      simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub]

private def weave : List Edge → List Edge → Finset (List Edge)
  | [], b => {b}
  | a :: as, [] => {a :: as}
  | a :: as, b :: bs =>
    ((weave as (b :: bs)).image (List.cons a)) ∪
      ((weave (a :: as) bs).image (List.cons b))
termination_by a b => a.length + b.length
decreasing_by all_goals simp_wf

private lemma weave_left (a : Edge) {as bs l : List Edge} (h : l ∈ weave as bs) :
    a :: l ∈ weave (a :: as) bs := by
  cases bs with
  | nil => cases as <;> simpa [weave] using h
  | cons b bs => exact (by
      rw [weave]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))

private lemma weave_right (b : Edge) {as bs l : List Edge} (h : l ∈ weave as bs) :
    b :: l ∈ weave as (b :: bs) := by
  cases as with
  | nil => simpa [weave] using h
  | cons a as => exact (by
      rw [weave]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))

private lemma weave_cons {a b : Edge} {as bs l : List Edge} :
    l ∈ weave (a :: as) (b :: bs) ↔
      (∃ t ∈ weave as (b :: bs), l = a :: t) ∨
      (∃ t ∈ weave (a :: as) bs, l = b :: t) := by
  simp only [weave, Finset.mem_union, Finset.mem_image]
  constructor <;> rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
  all_goals first | exact Or.inl ⟨t,ht,rfl⟩ | exact Or.inr ⟨t,ht,rfl⟩

private lemma weave_perm {as bs l : List Edge} (h : l ∈ weave as bs) :
    l.Perm (as ++ bs) := by
  induction as generalizing bs l with
  | nil =>
    simp [weave] at h
    subst l
    simp
  | cons a as ia =>
    induction bs generalizing l with
    | nil =>
      simp [weave] at h
      subst l
      simp
    | cons b bs ib =>
      rcases weave_cons.mp h with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact (ia ht).cons a
      · exact ((ib ht).cons b).trans List.perm_middle.symm

private lemma weave_grows {as bs l : List Edge} (h : l ∈ weave as bs)
    (s : Finset Edge) (ha : grows s as = true) (hb : grows s bs = true) :
    grows s l = true := by
  induction as generalizing bs l s with
  | nil =>
    simp [weave] at h
    rwa [h]
  | cons a as ia =>
    induction bs generalizing l s with
    | nil =>
      simp [weave] at h
      rwa [h]
    | cons b bs ib =>
      rcases weave_cons.mp h with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · obtain ⟨h₁,h₂⟩ := (grow_cons _ _ _).mp ha
        exact (grow_cons _ _ _).mpr ⟨h₁, ia ht _ h₂ (grow_mono _ _ (Finset.subset_insert _ _) _ hb)⟩
      · obtain ⟨h₁,h₂⟩ := (grow_cons _ _ _).mp hb
        exact (grow_cons _ _ _).mpr ⟨h₁, ib ht _ (grow_mono _ _ (Finset.subset_insert _ _) _ ha) h₂⟩

private lemma weave_card (as bs : List Edge)
    (hd : ∀ a ∈ as, a ∉ bs) :
    (weave as bs).card = (as.length + bs.length).choose as.length := by
  induction as generalizing bs with
  | nil => simp [weave]
  | cons a as ia =>
    induction bs with
    | nil => simp [weave]
    | cons b bs ib =>
      have hab : a ≠ b := fun he => hd a (by simp) (he ▸ List.mem_cons_self)
      have hd' : ∀ x ∈ as, x ∉ b :: bs := fun x hx => hd x (List.mem_cons_of_mem _ hx)
      have hd'' : ∀ x ∈ a :: as, x ∉ bs :=
        fun x hx hs => hd x hx (List.mem_cons_of_mem _ hs)
      rw [weave, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          ia _ hd', ib hd'']
        simp only [List.length_cons]
        rw [show as.length + 1 + (bs.length + 1) = (as.length + bs.length + 1) + 1 by omega,
          Nat.choose_succ_succ]
        congr 2 <;> omega
      · refine Finset.disjoint_left.mpr ?_
        intro l hl hr
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hr
        exact hab (List.cons.inj hv).1.symm

private lemma partition_weave (B : Finset Edge) (l : List Edge) (s : Finset Edge) (i k : ℕ)
    (hB : ∀ e ∈ B, right e ≤ i) (hs : ∀ e ∈ s, right e ≤ i)
    (hg : grows s l = true) (hn : l.Nodup)
    (hm : ∀ e ∈ l, e ∈ B ∨ e ∈ chain i k)
    (hc : ∀ e ∈ chain i k, e ∈ l) :
    l ∈ weave (l.filter (fun e => decide (e ∈ B))) (chain i k) := by
  induction l generalizing s i k with
  | nil =>
    cases k with
    | zero => simp [chain, weave]
    | succ k => simpa [chain] using hc (row i) (by simp [chain])
  | cons a l ih =>
    obtain ⟨⟨f,hf,ht⟩,hg⟩ := (grow_cons _ _ _).mp hg
    obtain ⟨hna,hnl⟩ := List.nodup_cons.mp hn
    have hl := fun e (he : e ∈ l) => hm e (List.mem_cons_of_mem _ he)
    by_cases ha : a ∈ B
    · simp only [List.filter_cons, decide_eq_true ha, if_true]
      apply weave_left a
      refine ih (insert a s) i k hB ?_ hg hnl hl ?_
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hB _ ha
        · exact hs _ he
      · intro e he
        rcases List.mem_cons.mp (hc e he) with rfl | he'
        · obtain ⟨j,hj,_,rfl⟩ := mem_chain.mp he
          have h := hB _ ha
          rw [row_right] at h
          omega
        · exact he'
    · have hca := (hm a List.mem_cons_self).resolve_left ha
      obtain ⟨j,hj,_,rfl⟩ := mem_chain.mp hca
      have hj' := (touch_le ht).trans (hs _ hf)
      change (j : ℤ) ≤ i at hj'
      have hie : j = i := by omega
      subst j
      cases k with
      | zero => simp [chain] at hca
      | succ k =>
        simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, if_false, chain]
        apply weave_right
        apply ih (insert (row i) s) (i+1) k
        · intro e he
          have := hB e he
          omega
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he
          · rw [row_right]
            omega
          · have := hs e he
            omega
        · exact hg
        · exact hnl
        · intro e he
          rcases hl e he with heB | heC
          · exact Or.inl heB
          · rw [chain, List.mem_cons] at heC
            exact Or.inr (heC.resolve_left (by rintro rfl; exact hna he))
        · intro e he
          have hh := hc e (by rw [chain]; exact List.mem_cons_of_mem _ he)
          rcases List.mem_cons.mp hh with rfl | h
          · exact False.elim ((List.nodup_cons.mp (chain_nodup i (k+1))).1 he)
          · exact h

private lemma choose_identity (M r : ℕ) :
    (r+1) * (M+r+1).choose (r+1) = (M+r+1) * (M+r).choose r := by
  have h := Nat.choose_mul_succ_eq (M+r) M
  have h₁ := Nat.choose_symm (show M ≤ M+r by omega)
  have h₂ := Nat.choose_symm (show M ≤ M+r+1 by omega)
  rw [show M+r-M = r by omega] at h₁
  rw [show M+r+1-M = r+1 by omega] at h₂ h
  rw [← h₁, ← h₂] at h
  simpa only [Nat.mul_comm] using h.symm

private noncomputable def perms (B : Finset Edge) : Finset (List Edge) :=
  B.toList.permutations.toFinset

private lemma mem_perms {B : Finset Edge} {l : List Edge} :
    l ∈ perms B ↔ l.Nodup ∧ ∀ e, e ∈ l ↔ e ∈ B := by
  simp only [perms, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr B.nodup_toList, fun e => h.mem_iff.trans Finset.mem_toList⟩
  · rintro ⟨hn,hm⟩
    exact (List.perm_ext_iff_of_nodup hn B.nodup_toList).mpr (by simpa using hm)

private lemma perms_length {B : Finset Edge} {l : List Edge} (hl : l ∈ perms B) :
    l.length = B.card := by
  have hp : l.Perm B.toList := by
    simpa only [perms, List.mem_toFinset, List.mem_permutations] using hl
  simpa using hp.length_eq

private lemma bad_prefix (m : ℕ) (l : List Edge) (hg : grows {seed} (l.take m) = true)
    (hb : l.head? ≠ some (row 1)) : ∀ e ∈ l.take m, right e ≤ m := by
  cases hpre : l.take m with
  | nil => simp
  | cons a t =>
    rw [hpre] at hg
    have hh := List.take_append_drop m l
    rw [hpre] at hh
    have hhead : l.head? = some a := by rw [← hh]; rfl
    obtain ⟨⟨f,hf,ht⟩,hg⟩ := (grow_cons _ _ _).mp hg
    have ha := bad_right (by simpa [Finset.mem_singleton.mp hf] using ht)
      (fun he => hb (he ▸ hhead))
    have htlen : t.length + 1 ≤ m := by
      have hh := congrArg List.length hpre
      simp only [List.length_take, List.length_cons] at hh
      omega
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ha.trans (by omega)
    · have h := bound_grow (insert a {seed}) t 1 (by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ha
        · simpa [Finset.mem_singleton.mp hu, seed_right]) hg e he
      omega

private lemma filter_keep (B : Finset Edge) (a : List Edge) (h : ∀ e ∈ a, e ∈ B) :
    a.filter (fun e => decide (e ∈ B)) = a := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    simp [h e (by simp), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private noncomputable def good (G : Finset Edge) : Finset (List Edge) :=
  (orders G).filter (fun l => l.head? = some (row 1))

private noncomputable def bad (G : Finset Edge) : Finset (List Edge) :=
  (orders G).filter (fun l => l.head? ≠ some (row 1))

private lemma order_count (G : Finset Edge) : (orders G).card = (good G).card + (bad G).card := by
  have he : good G ∪ bad G = orders G := by
    ext l
    simp only [good,bad,Finset.mem_union,Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint (s := good G) (t := bad G), he]
  exact Finset.disjoint_left.mpr (fun l hl hr =>
    (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hl).2)

private lemma bad_bound (B : Finset Edge) (m k r : ℕ)
    (hB : ∀ e ∈ B, right e ≤ m) (hm₀ : 1 ≤ m) (hk : 0 < k) (hlen : (B.erase seed).card = m+r) :
    (bad (B ∪ (chain m k).toFinset)).card ≤
      (perms (B.erase seed)).card * (k+r).choose r := by
  classical
  let T := chain m k
  let B₀ := B.erase seed
  let C := (perms B₀).biUnion (fun a =>
    (weave (a.drop m) T).image (fun t => a.take m ++ t))
  have hdis (e : Edge) (he : e ∈ T) : (m : ℤ) < right e := by
    obtain ⟨j,hj,_,rfl⟩ := mem_chain.mp he
    rw [row_right]
    omega
  have hsub : bad (B ∪ T.toFinset) ⊆ C := by
    intro l hl
    obtain ⟨hl,hb⟩ := Finset.mem_filter.mp hl
    obtain ⟨hn,hm,hg⟩ := (order_iff _ _).mp hl
    have hsplit := List.take_append_drop m l
    obtain ⟨hg₁,hg₂⟩ := (grow_append _ _ _).mp (hsplit ▸ hg)
    have hpre := bad_prefix m l hg₁ hb
    have hpreB : ∀ e ∈ l.take m, e ∈ B₀ := by
      intro e he
      have hel : e ∈ l := List.mem_of_mem_take he
      obtain ⟨hne,heG⟩ := Finset.mem_erase.mp ((hm e).mp hel)
      rcases Finset.mem_union.mp heG with heB | heT
      · exact Finset.mem_erase.mpr ⟨hne,heB⟩
      · have := hdis e (List.mem_toFinset.mp heT)
        have := hpre e he
        omega
    have htail : ∀ e ∈ T, e ∈ l.drop m := by
      intro e he
      have hh := hdis e he
      have heG : e ∈ (B ∪ T.toFinset).erase seed := by
        apply Finset.mem_erase.mpr
        refine ⟨?_,Finset.mem_union_right _ (List.mem_toFinset.mpr he)⟩
        rintro rfl
        rw [seed_right] at hh
        omega
      have hel := (hm e).mpr heG
      rw [← hsplit, List.mem_append] at hel
      exact hel.resolve_left (by
        intro h
        have := hpre e h
        omega)
    have hmle : m ≤ l.length := by
      by_contra hh
      have he := htail (row m) (mem_chain.mpr ⟨m, by omega, by omega, rfl⟩)
      have hd : l.drop m = [] := List.drop_eq_nil_of_le (by omega)
      simpa [hd] using he
    let a := l.filter (fun e => decide (e ∈ B₀))
    have ha : a ∈ perms B₀ := by
      apply mem_perms.mpr
      refine ⟨hn.filter _,?_⟩
      intro e
      simp only [a, List.mem_filter, decide_eq_true_eq]
      constructor
      · exact And.right
      · intro he
        refine ⟨(hm e).mpr ?_,he⟩
        obtain ⟨hne,heB⟩ := Finset.mem_erase.mp he
        exact Finset.mem_erase.mpr ⟨hne,Finset.mem_union_left _ heB⟩
    have hdec : a = l.take m ++ (l.drop m).filter (fun e => decide (e ∈ B₀)) := by
      dsimp [a]
      conv_lhs => rw [← hsplit]
      rw [List.filter_append, filter_keep _ _ hpreB]
    have hplen : (l.take m).length = m := by simp [Nat.min_eq_left hmle]
    have hatake : a.take m = l.take m := by
      rw [hdec, ← hplen]
      simp
    have hadrop : a.drop m = (l.drop m).filter (fun e => decide (e ∈ B₀)) := by
      rw [hdec, ← hplen]
      simp
    apply Finset.mem_biUnion.mpr
    refine ⟨a,ha,Finset.mem_image.mpr ⟨l.drop m,?_ , by rw [hatake,hsplit]⟩⟩
    rw [hadrop]
    apply partition_weave B₀ _ ({seed} ∪ (l.take m).toFinset) m k
    · exact fun e he => hB e (Finset.mem_of_mem_erase he)
    · intro e he
      rcases Finset.mem_union.mp he with h | h
      · have hr := Finset.mem_singleton.mp h
        subst e
        rw [seed_right]
        omega
      · exact hpre e (List.mem_toFinset.mp h)
    · exact hg₂
    · exact hn.sublist (List.drop_sublist _ _)
    · intro e he
      have hel : e ∈ l := List.mem_of_mem_drop he
      obtain ⟨hne,heG⟩ := Finset.mem_erase.mp ((hm e).mp hel)
      rcases Finset.mem_union.mp heG with heB | heT
      · exact Or.inl (Finset.mem_erase.mpr ⟨hne,heB⟩)
      · exact Or.inr (List.mem_toFinset.mp heT)
    · exact htail
  calc
    _ ≤ C.card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ perms B₀, ((weave (a.drop m) T).image (fun t => a.take m ++ t)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ perms B₀, (k+r).choose r := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.card_image_le.trans
      rw [weave_card]
      · have hl := perms_length ha
        rw [show B₀.card = m+r from hlen] at hl
        simp [List.length_drop, hl, T, chain_length, Nat.add_comm]
      · intro e he ht
        have h₁ := hB e (Finset.mem_of_mem_erase ((mem_perms.mp ha).2 _ |>.mp (List.mem_of_mem_drop he)))
        have h₂ := hdis e ht
        omega
    _ = _ := by simp [B₀]

private lemma patch_order (m : ℕ) (hm : 2 ≤ m) :
    ∃ b : List Edge, 0 < b.length ∧ chain 1 (m-1) ++ b ∈ orders (patch m) := by
  let a := chain 1 (m-1)
  let s : Finset Edge := {seed} ∪ a.toFinset
  have hs : seed ∈ s := Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have ha (e : Edge) (he : e ∈ a) : e ∈ (patch m).erase seed := by
    obtain ⟨j,hj,hjm,rfl⟩ := mem_chain.mp he
    apply Finset.mem_erase.mpr
    refine ⟨?_, row_patch (by omega)⟩
    intro he
    have hh := congrArg right he
    rw [row_right,seed_right] at hh
    omega
  obtain ⟨b,hb,hmb,hgb⟩ := complete_patch m s hs
  have hv : ((0,0),false) ∈ patch m \ s := by
    apply Finset.mem_sdiff.mpr
    constructor
    · apply mem_patch.mpr
      rw [mem_box,mem_box]
      simp only [tip, Bool.false_eq_true, if_false]
      omega
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · have hh := congrArg Prod.snd (Finset.mem_singleton.mp he)
        contradiction
      · obtain ⟨j,_,_,hj⟩ := mem_chain.mp (List.mem_toFinset.mp he)
        have hh := congrArg Prod.snd hj
        contradiction
  have hbpos : 0 < b.length := by
    cases b with
    | nil => simpa using (hmb _).mpr hv
    | cons e b => simp
  refine ⟨b,hbpos,?_⟩
  apply (order_iff _ _).mpr
  refine ⟨?_,?_,(grow_append _ _ _).mpr ⟨?_,hgb⟩⟩
  · rw [List.nodup_append]
    refine ⟨chain_nodup _ _,hb,?_⟩
    rintro e hea _ heb rfl
    exact (Finset.mem_sdiff.mp ((hmb e).mp heb)).2
      (Finset.mem_union_right _ (List.mem_toFinset.mpr hea))
  · intro e
    rw [List.mem_append,hmb]
    constructor
    · rintro (he | he)
      · exact ha e he
      · obtain ⟨heB,heS⟩ := Finset.mem_sdiff.mp he
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact heS hs,heB⟩
    · intro he
      by_cases hh : e ∈ a
      · exact Or.inl hh
      · obtain ⟨hne,heB⟩ := Finset.mem_erase.mp he
        exact Or.inr (Finset.mem_sdiff.mpr ⟨heB, by simpa [s,hne] using hh⟩)
  · exact chain_grows 0 _ _ (Finset.mem_singleton_self seed)

private lemma good_bound (m k : ℕ) (hm : 2 ≤ m) (b : List Edge)
    (hb : chain 1 (m-1) ++ b ∈ orders (patch m)) :
    (k+b.length).choose b.length ≤ (good (patch m ∪ (chain m k).toFinset)).card := by
  classical
  let a := chain 1 (m-1)
  let T := chain m k
  let s : Finset Edge := {seed} ∪ a.toFinset
  have hT (e : Edge) (he : e ∈ T) : (m : ℤ) < right e := by
    obtain ⟨j,hj,_,rfl⟩ := mem_chain.mp he
    rw [row_right]
    omega
  obtain ⟨hn,hmemb,hg⟩ := (order_iff _ _).mp hb
  have hd : ∀ e ∈ a ++ b, e ∉ T := by
    intro e he ht
    have heB := patch_bound (Finset.mem_of_mem_erase ((hmemb e).mp he))
    exact (not_lt_of_ge heB) (hT e ht)
  obtain ⟨ha,hgb⟩ := (grow_append _ _ _).mp hg
  have hgt : grows s T = true := by
    have he : row (m-1) ∈ s := by
      apply Finset.mem_union_right
      apply List.mem_toFinset.mpr
      exact mem_chain.mpr ⟨m-1, by omega, by omega, rfl⟩
    have hh := chain_grows (m-1) k s he
    rwa [show m-1+1 = m by omega] at hh
  have hsub : ((weave b T).image (fun t => a ++ t)) ⊆ good (patch m ∪ T.toFinset) := by
    intro l hl
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hl
    have hp : (a ++ u).Perm ((a ++ b) ++ T) := by
      simpa only [List.append_assoc] using (weave_perm hu).append_left a
    apply Finset.mem_filter.mpr
    refine ⟨(order_iff _ _).mpr ⟨?_,?_,?_⟩,?_⟩
    · exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hn,chain_nodup _ _, by rintro e he _ ht rfl; exact hd e he ht⟩)
    · intro e
      rw [hp.mem_iff,List.mem_append,hmemb]
      constructor
      · rintro (he | he)
        · obtain ⟨hne,heB⟩ := Finset.mem_erase.mp he
          exact Finset.mem_erase.mpr ⟨hne,Finset.mem_union_left _ heB⟩
        · refine Finset.mem_erase.mpr ⟨?_,Finset.mem_union_right _ (List.mem_toFinset.mpr he)⟩
          rintro rfl
          have hh := hT seed he
          rw [seed_right] at hh
          omega
      · intro he
        obtain ⟨hne,heG⟩ := Finset.mem_erase.mp he
        rcases Finset.mem_union.mp heG with heB | heT
        · exact Or.inl (Finset.mem_erase.mpr ⟨hne,heB⟩)
        · exact Or.inr (List.mem_toFinset.mp heT)
    · exact (grow_append _ _ _).mpr ⟨ha,weave_grows hu s hgb hgt⟩
    · cases h : m-1 with
      | zero => omega
      | succ n => simp [a,h,chain]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h),
    weave_card b T (fun e he => hd e (List.mem_append.mpr (Or.inr he)))] at hc
  simpa [T,chain_length,Nat.add_comm] using hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300699.main) := by
  classical
  rintro ⟨p,q,hp,hq,hsum,h⟩
  have hpmax : p ≤ 1/2 := by
    have := hq.1
    linarith
  obtain ⟨N,hN,hclose⟩ := h (1/10) (by norm_num)
  let m := N
  have hm : 2 ≤ m := by omega
  obtain ⟨b,hbl,hb⟩ := patch_order m hm
  let r := b.length - 1
  have hr : r + 1 = b.length := by dsimp [r]; omega
  let K := (perms ((patch m).erase seed)).card
  let k := 2*K*(r+1)+1
  have hk : 0 < k := by dsimp [k]; omega
  let G := patch m ∪ (chain m k).toFinset
  have hL : (k+r+1).choose (r+1) ≤ (good G).card := by
    have hh := good_bound m k hm b hb
    simpa only [hr, Nat.add_assoc] using hh
  have hU : (bad G).card ≤ K * (k+r).choose r := by
    have hh : chain 1 (m-1) ++ b ∈ perms ((patch m).erase seed) := by
      obtain ⟨hn,hmem,_⟩ := (order_iff _ _).mp hb
      exact mem_perms.mpr ⟨hn,hmem⟩
    have hlen := perms_length hh
    simp only [List.length_append,chain_length] at hlen
    exact bad_bound _ m k r (fun _ he => patch_bound he) (by omega) hk (by omega)
  have hratio : 2*(bad G).card ≤ (good G).card := by
    have hh : 2*K*(r+1) ≤ k+r+1 := by dsimp [k]; omega
    have hmul := Nat.mul_le_mul_right ((k+r).choose r) hh
    rw [← choose_identity] at hmul
    have hm' : (r+1) * (2*(bad G).card) ≤ (r+1) * (good G).card := by
      calc
        _ ≤ (r+1) * (2*(K * (k+r).choose r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hU)
        _ = (2*K*(r+1)) * (k+r).choose r := by ring
        _ ≤ (r+1) * (k+r+1).choose (r+1) := hmul
        _ ≤ (r+1) * (good G).card := Nat.mul_le_mul_left _ hL
    exact Nat.le_of_mul_le_mul_left hm' (by omega)
  have hpos : 0 < (good G).card :=
    (Nat.choose_pos (by omega : r+1 ≤ k+r+1)).trans_le hL
  have hnum : (2/3 : ℝ) ≤ firstProbability G (row 1) := by
    change (2/3 : ℝ) ≤ ((good G).card : ℝ) / ((orders G).card : ℝ)
    rw [order_count,Nat.cast_add]
    have hpos' : (0 : ℝ) < (good G).card := by exact_mod_cast hpos
    have hbad : (0 : ℝ) ≤ (bad G).card := by positivity
    have hh : (2 : ℝ) * (bad G).card ≤ (good G).card := by exact_mod_cast hratio
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hseed : seed ∈ G := Finset.mem_union_left _ (row_patch (show 0 < m by omega))
  have horders : (orders G).Nonempty := by
    obtain ⟨l,hl⟩ := Finset.card_pos.mp hpos
    exact ⟨l,(Finset.mem_filter.mp hl).1⟩
  have hsq : containsSquare G N := fun e h₁ h₂ =>
    Finset.mem_union_left _ (patch_square N m (by omega) e h₁ h₂)
  have ht := hclose G hseed horders hsq (row 1) (by decide) (by decide)
  change |firstProbability G (row 1) - p| < (1/10 : ℝ) at ht
  have := (abs_lt.mp ht).2
  linarith
