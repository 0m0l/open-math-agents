import OMAStatements.S_mo_300699
open OMA.S_mo_300699

private lemma q0 (s : Finset Edge) (e : Edge) (l : List Edge) :
    grows s (e :: l) = true ↔ (∃ f ∈ s, touches e f = true) ∧ grows (insert e s) l = true := by
  simp only [grows, Bool.and_eq_true, decide_eq_true_eq, Finset.Nonempty, Finset.mem_filter]

private lemma q1 (s : Finset Edge) (a b : List Edge) :
    grows s (a ++ b) = true ↔ grows s a = true ∧ grows (s ∪ a.toFinset) b = true := by
  induction a generalizing s with
  | nil => simp [grows]
  | cons e a ih =>
    rw [List.cons_append, q0, ih, q0]
    simp only [List.toFinset_cons]
    have h : insert e s ∪ a.toFinset = s ∪ insert e a.toFinset := by
      ext f
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [h]
    tauto

private lemma q2 (a b : Finset Edge) (h : a ⊆ b) (l : List Edge)
    (hl : grows a l = true) : grows b l = true := by
  induction l generalizing a b with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨⟨f, hf, ht⟩, hg⟩ := (q0 a e l).mp hl
    exact (q0 b e l).mpr ⟨⟨f, h hf, ht⟩, ih _ _ (Finset.insert_subset_insert _ h) hg⟩

private lemma q3 (G : Finset Edge) (l : List Edge) :
    l ∈ orders G ↔ l.Nodup ∧ (∀ e, e ∈ l ↔ e ∈ G.erase seed) ∧ grows {seed} l = true := by
  classical
  simp only [orders, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  have hn := (G.erase seed).nodup_toList
  constructor
  · rintro ⟨hp, hg⟩
    exact ⟨hp.nodup_iff.mpr hn, fun e => hp.mem_iff.trans Finset.mem_toList, hg⟩
  · rintro ⟨hl, hm, hg⟩
    exact ⟨(List.perm_ext_iff_of_nodup hl hn).mpr (by simpa using hm), hg⟩

private def q4 (x : ℕ) : Edge := ((x, 0), true)
private def q5 (e : Edge) : ℤ := (tip e).1

private lemma q6 (e f : Edge) : touches e f = true ↔
    e.1 = f.1 ∨ e.1 = tip f ∨ tip e = f.1 ∨ tip e = tip f := by
  simp only [touches, Bool.or_eq_true, beq_iff_eq]
  tauto

private lemma q7 (e : Edge) : e.1.1 ≤ q5 e := by
  rcases e with ⟨⟨x,y⟩,b⟩
  cases b <;> simp [q5, tip]

private lemma q8 {e f : Edge} (h : touches e f = true) : e.1.1 ≤ q5 f := by
  rcases (q6 e f).mp h with h|h|h|h
  · rw [h]; exact q7 f
  · exact le_of_eq (congrArg Prod.fst h)
  · exact (q7 e).trans (by rw [q5, h]; exact q7 f)
  · exact (q7 e).trans (le_of_eq (congrArg Prod.fst h))

private lemma q9 (e : Edge) : q5 e ≤ e.1.1 + 1 := by
  rcases e with ⟨⟨x,y⟩,b⟩
  cases b <;> simp [q5, tip]

private lemma q10 (s : Finset Edge) (l : List Edge) (x : ℤ)
    (hs : ∀ e ∈ s, q5 e ≤ x) (hg : grows s l = true) :
    ∀ e ∈ l, q5 e ≤ x + l.length := by
  induction l generalizing s x with
  | nil => simp
  | cons a l ih =>
    obtain ⟨⟨f,hf,ht⟩,hg⟩ := (q0 s a l).mp hg
    have ha := (q9 a).trans (Int.add_le_add_right ((q8 ht).trans (hs f hf)) 1)
    have hs' : ∀ e ∈ insert a s, q5 e ≤ x + 1 := by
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

private lemma q11 : q5 seed = 1 := rfl
private lemma q12 (i : ℕ) : q5 (q4 i) = (i : ℤ) + 1 := rfl
private lemma q13 : seed = q4 0 := rfl

private lemma q14 {e : Edge} (ht : touches e seed = true) (he : e ≠ q4 1) :
    q5 e ≤ 1 := by
  rcases e with ⟨⟨x,y⟩,b⟩
  have hh := (q8 ht).trans (le_of_eq q11)
  change x ≤ 1 at hh
  cases b
  · exact hh
  · by_contra hn
    have hx : x = 1 := by
      change ¬ x + 1 ≤ 1 at hn
      omega
    subst x
    have hy : y = 0 := by
      simpa [q6, seed, tip] using ht
    subst y
    exact he rfl

private def q15 (i : ℕ) : ℕ → List Edge
  | 0 => []
  | k+1 => q4 i :: q15 (i+1) k

private lemma q16 {i k : ℕ} {e : Edge} :
    e ∈ q15 i k ↔ ∃ j : ℕ, i ≤ j ∧ j < i+k ∧ e = q4 j := by
  induction k generalizing i with
  | zero => simp [q15]; omega
  | succ k ih =>
    rw [q15, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j,h₁,h₂,rfl⟩)
      · exact ⟨i, by omega, by omega, rfl⟩
      · exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j,h₁,h₂,rfl⟩
      by_cases h : j = i
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨j, by omega, by omega, rfl⟩

private lemma q17 (i k : ℕ) : (q15 i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [q15, ih]

private lemma q18 (i k : ℕ) : (q15 i k).Nodup := by
  induction k generalizing i with
  | zero => simp [q15]
  | succ k ih =>
    rw [q15, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro h
    obtain ⟨j,hj,_,he⟩ := q16.mp h
    have hr := congrArg q5 he
    simp only [q12] at hr
    omega

private lemma q19 (i k : ℕ) (s : Finset Edge) (hs : q4 i ∈ s) :
    grows s (q15 (i+1) k) = true := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    apply (q0 _ _ _).mpr
    refine ⟨⟨q4 i, hs, ?_⟩, ih _ _ (Finset.mem_insert_self _ _)⟩
    apply (q6 _ _).mpr
    exact Or.inr (Or.inl (by simp [q4, tip]))

private noncomputable def q20 (m : ℕ) : Finset Vertex :=
  (Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)

private noncomputable def q21 (m : ℕ) : Finset Edge :=
  ((q20 m) ×ˢ (Finset.univ : Finset Bool)).filter (fun e => tip e ∈ q20 m)

private lemma q22 {m : ℕ} {v : Vertex} :
    v ∈ q20 m ↔ (-(m : ℤ) ≤ v.1 ∧ v.1 ≤ m) ∧ (-(m : ℤ) ≤ v.2 ∧ v.2 ≤ m) := by
  simp [q20]

private lemma q23 {m : ℕ} {e : Edge} :
    e ∈ q21 m ↔ e.1 ∈ q20 m ∧ tip e ∈ q20 m := by
  simp [q21]

private lemma q24 {m : ℕ} {e : Edge} (he : e ∈ q21 m) : q5 e ≤ m :=
  (q22.mp (q23.mp he).2).1.2

private lemma q25 {m j : ℕ} (hj : j < m) : q4 j ∈ q21 m := by
  apply q23.mpr
  rw [q22, q22]
  simp only [q4, tip, if_true]
  omega

private lemma q26 (N m : ℕ) (hm : N ≤ m) : containsSquare (q21 m) N := by
  intro e h₁ h₂
  apply q23.mpr
  have hv : ∀ v : Vertex, inSquare N v → v ∈ q20 m := by
    intro v hv
    rw [inSquare, abs_le, abs_le] at hv
    rw [q22]
    omega
  exact ⟨hv _ h₁, hv _ h₂⟩

private def q27 (s : Finset Edge) (v : Vertex) : Prop :=
  ∃ e ∈ s, v = e.1 ∨ v = tip e

private lemma q28 (m : ℕ) (s : Finset Edge) (hs : seed ∈ s)
    (hc : ∀ e ∈ q21 m, (∃ f ∈ s, touches e f = true) → e ∈ s) :
    q21 m ⊆ s := by
  have addEdge (e : Edge) (he : e ∈ q21 m)
      (hv : q27 s e.1 ∨ q27 s (tip e)) : e ∈ s := by
    apply hc e he
    rcases hv with ⟨f,hf,h|h⟩ | ⟨f,hf,h|h⟩
    all_goals exact ⟨f,hf,(q6 e f).mpr (by tauto)⟩
  have stepX (x y : ℤ) (h₁ : (x,y) ∈ q20 m) (h₂ : (x+1,y) ∈ q20 m) :
      q27 s (x,y) ↔ q27 s (x+1,y) := by
    let e : Edge := ((x,y),true)
    have he : e ∈ q21 m := q23.mpr ⟨h₁,h₂⟩
    exact ⟨fun h => ⟨e,addEdge e he (Or.inl h),Or.inr rfl⟩,
      fun h => ⟨e,addEdge e he (Or.inr h),Or.inl rfl⟩⟩
  have stepY (x y : ℤ) (h₁ : (x,y) ∈ q20 m) (h₂ : (x,y+1) ∈ q20 m) :
      q27 s (x,y) ↔ q27 s (x,y+1) := by
    let e : Edge := ((x,y),false)
    have he : e ∈ q21 m := q23.mpr ⟨h₁,h₂⟩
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
  have hori (x : ℤ) (hx₁ : -(m : ℤ) ≤ x) (hx₂ : x ≤ m) : q27 s (x,0) := by
    refine walk (fun t => q27 s (t,0)) ⟨seed,hs,Or.inl rfl⟩ ?_ x hx₁ hx₂
    intro t ht₁ ht₂
    exact stepX t 0 (q22.mpr (by dsimp; omega)) (q22.mpr (by dsimp; omega))
  intro e he
  obtain ⟨⟨hx₁,hx₂⟩,hy₁,hy₂⟩ := q22.mp (q23.mp he).1
  apply addEdge e he
  left
  refine walk (fun t => q27 s (e.1.1,t)) (hori _ hx₁ hx₂) ?_ _ hy₁ hy₂
  intro t ht₁ ht₂
  exact stepY _ t (q22.mpr (by dsimp; omega)) (q22.mpr (by dsimp; omega))

private lemma q29 (m : ℕ) (s : Finset Edge) (hs : seed ∈ s) :
    ∃ l : List Edge, l.Nodup ∧ (∀ e, e ∈ l ↔ e ∈ q21 m \ s) ∧ grows s l = true := by
  classical
  generalize hn : (q21 m \ s).card = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases h : ∃ e ∈ q21 m \ s, ∃ f ∈ s, touches e f = true
    · obtain ⟨e,he,hf⟩ := h
      have hh : q21 m \ insert e s = (q21 m \ s).erase e := by
        ext t
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hlt : (q21 m \ insert e s).card < n := by
        rw [hh, ← hn]
        exact Finset.card_erase_lt_of_mem he
      obtain ⟨l,hl,hm,hg⟩ := ih _ hlt (insert e s) (Finset.mem_insert_of_mem hs) rfl
      refine ⟨e :: l, List.nodup_cons.mpr ⟨?_,hl⟩, ?_, (q0 _ _ _).mpr ⟨hf,hg⟩⟩
      · simpa [hm, hh]
      · intro t
        rw [List.mem_cons, hm, hh, Finset.mem_erase]
        by_cases ht : t = e
        · simpa [ht] using he
        · simp [ht]
    · have hsub : q21 m ⊆ s := by
        apply q28 m s hs
        intro e he hf
        by_contra hn
        exact h ⟨e, Finset.mem_sdiff.mpr ⟨he,hn⟩, hf⟩
      refine ⟨[], by simp, ?_, rfl⟩
      intro e
      simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub]

private def q30 : List Edge → List Edge → Finset (List Edge)
  | [], b => {b}
  | a :: as, [] => {a :: as}
  | a :: as, b :: bs =>
    ((q30 as (b :: bs)).image (List.cons a)) ∪
      ((q30 (a :: as) bs).image (List.cons b))
termination_by a b => a.length + b.length
decreasing_by all_goals simp_wf

private lemma q31 (a : Edge) {as bs l : List Edge} (h : l ∈ q30 as bs) :
    a :: l ∈ q30 (a :: as) bs := by
  cases bs with
  | nil => cases as <;> simpa [q30] using h
  | cons b bs => exact (by
      rw [q30]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))

private lemma q32 (b : Edge) {as bs l : List Edge} (h : l ∈ q30 as bs) :
    b :: l ∈ q30 as (b :: bs) := by
  cases as with
  | nil => simpa [q30] using h
  | cons a as => exact (by
      rw [q30]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))

private lemma q33 {a b : Edge} {as bs l : List Edge} :
    l ∈ q30 (a :: as) (b :: bs) ↔
      (∃ t ∈ q30 as (b :: bs), l = a :: t) ∨
      (∃ t ∈ q30 (a :: as) bs, l = b :: t) := by
  simp only [q30, Finset.mem_union, Finset.mem_image]
  constructor <;> rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
  all_goals first | exact Or.inl ⟨t,ht,rfl⟩ | exact Or.inr ⟨t,ht,rfl⟩

private lemma q34 {as bs l : List Edge} (h : l ∈ q30 as bs) :
    l.Perm (as ++ bs) := by
  induction as generalizing bs l with
  | nil =>
    simp [q30] at h
    subst l
    simp
  | cons a as ia =>
    induction bs generalizing l with
    | nil =>
      simp [q30] at h
      subst l
      simp
    | cons b bs ib =>
      rcases q33.mp h with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact (ia ht).cons a
      · exact ((ib ht).cons b).trans List.perm_middle.symm

private lemma q35 {as bs l : List Edge} (h : l ∈ q30 as bs)
    (s : Finset Edge) (ha : grows s as = true) (hb : grows s bs = true) :
    grows s l = true := by
  induction as generalizing bs l s with
  | nil =>
    simp [q30] at h
    rwa [h]
  | cons a as ia =>
    induction bs generalizing l s with
    | nil =>
      simp [q30] at h
      rwa [h]
    | cons b bs ib =>
      rcases q33.mp h with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · obtain ⟨h₁,h₂⟩ := (q0 _ _ _).mp ha
        exact (q0 _ _ _).mpr ⟨h₁, ia ht _ h₂ (q2 _ _ (Finset.subset_insert _ _) _ hb)⟩
      · obtain ⟨h₁,h₂⟩ := (q0 _ _ _).mp hb
        exact (q0 _ _ _).mpr ⟨h₁, ib ht _ (q2 _ _ (Finset.subset_insert _ _) _ ha) h₂⟩

private lemma q36 (as bs : List Edge)
    (hd : ∀ a ∈ as, a ∉ bs) :
    (q30 as bs).card = (as.length + bs.length).choose as.length := by
  induction as generalizing bs with
  | nil => simp [q30]
  | cons a as ia =>
    induction bs with
    | nil => simp [q30]
    | cons b bs ib =>
      have hab : a ≠ b := fun he => hd a (by simp) (he ▸ List.mem_cons_self)
      have hd' : ∀ x ∈ as, x ∉ b :: bs := fun x hx => hd x (List.mem_cons_of_mem _ hx)
      have hd'' : ∀ x ∈ a :: as, x ∉ bs :=
        fun x hx hs => hd x hx (List.mem_cons_of_mem _ hs)
      rw [q30, Finset.card_union_of_disjoint]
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

private lemma q37 (B : Finset Edge) (l : List Edge) (s : Finset Edge) (i k : ℕ)
    (hB : ∀ e ∈ B, q5 e ≤ i) (hs : ∀ e ∈ s, q5 e ≤ i)
    (hg : grows s l = true) (hn : l.Nodup)
    (hm : ∀ e ∈ l, e ∈ B ∨ e ∈ q15 i k)
    (hc : ∀ e ∈ q15 i k, e ∈ l) :
    l ∈ q30 (l.filter (fun e => decide (e ∈ B))) (q15 i k) := by
  induction l generalizing s i k with
  | nil =>
    cases k with
    | zero => simp [q15, q30]
    | succ k => simpa [q15] using hc (q4 i) (by simp [q15])
  | cons a l ih =>
    obtain ⟨⟨f,hf,ht⟩,hg⟩ := (q0 _ _ _).mp hg
    obtain ⟨hna,hnl⟩ := List.nodup_cons.mp hn
    have hl := fun e (he : e ∈ l) => hm e (List.mem_cons_of_mem _ he)
    by_cases ha : a ∈ B
    · simp only [List.filter_cons, decide_eq_true ha, if_true]
      apply q31 a
      refine ih (insert a s) i k hB ?_ hg hnl hl ?_
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hB _ ha
        · exact hs _ he
      · intro e he
        rcases List.mem_cons.mp (hc e he) with rfl | he'
        · obtain ⟨j,hj,_,rfl⟩ := q16.mp he
          have h := hB _ ha
          rw [q12] at h
          omega
        · exact he'
    · have hca := (hm a List.mem_cons_self).resolve_left ha
      obtain ⟨j,hj,_,rfl⟩ := q16.mp hca
      have hj' := (q8 ht).trans (hs _ hf)
      change (j : ℤ) ≤ i at hj'
      have hie : j = i := by omega
      subst j
      cases k with
      | zero => simp [q15] at hca
      | succ k =>
        simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, if_false, q15]
        apply q32
        apply ih (insert (q4 i) s) (i+1) k
        · intro e he
          have := hB e he
          omega
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he
          · rw [q12]
            omega
          · have := hs e he
            omega
        · exact hg
        · exact hnl
        · intro e he
          rcases hl e he with heB | heC
          · exact Or.inl heB
          · rw [q15, List.mem_cons] at heC
            exact Or.inr (heC.resolve_left (by rintro rfl; exact hna he))
        · intro e he
          have hh := hc e (by rw [q15]; exact List.mem_cons_of_mem _ he)
          rcases List.mem_cons.mp hh with rfl | h
          · exact False.elim ((List.nodup_cons.mp (q18 i (k+1))).1 he)
          · exact h

private lemma q38 (M r : ℕ) :
    (r+1) * (M+r+1).choose (r+1) = (M+r+1) * (M+r).choose r := by
  have h := Nat.choose_mul_succ_eq (M+r) M
  have h₁ := Nat.choose_symm (show M ≤ M+r by omega)
  have h₂ := Nat.choose_symm (show M ≤ M+r+1 by omega)
  rw [show M+r-M = r by omega] at h₁
  rw [show M+r+1-M = r+1 by omega] at h₂ h
  rw [← h₁, ← h₂] at h
  simpa only [Nat.mul_comm] using h.symm

private noncomputable def q39 (B : Finset Edge) : Finset (List Edge) :=
  B.toList.permutations.toFinset

private lemma q40 {B : Finset Edge} {l : List Edge} :
    l ∈ q39 B ↔ l.Nodup ∧ ∀ e, e ∈ l ↔ e ∈ B := by
  simp only [q39, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr B.nodup_toList, fun e => h.mem_iff.trans Finset.mem_toList⟩
  · rintro ⟨hn,hm⟩
    exact (List.perm_ext_iff_of_nodup hn B.nodup_toList).mpr (by simpa using hm)

private lemma q41 {B : Finset Edge} {l : List Edge} (hl : l ∈ q39 B) :
    l.length = B.card := by
  have hp : l.Perm B.toList := by
    simpa only [q39, List.mem_toFinset, List.mem_permutations] using hl
  simpa using hp.length_eq

private lemma q42 (m : ℕ) (l : List Edge) (hg : grows {seed} (l.take m) = true)
    (hb : l.head? ≠ some (q4 1)) : ∀ e ∈ l.take m, q5 e ≤ m := by
  cases hpre : l.take m with
  | nil => simp
  | cons a t =>
    rw [hpre] at hg
    have hh := List.take_append_drop m l
    rw [hpre] at hh
    have hhead : l.head? = some a := by rw [← hh]; rfl
    obtain ⟨⟨f,hf,ht⟩,hg⟩ := (q0 _ _ _).mp hg
    have ha := q14 (by simpa [Finset.mem_singleton.mp hf] using ht)
      (fun he => hb (he ▸ hhead))
    have htlen : t.length + 1 ≤ m := by
      have hh := congrArg List.length hpre
      simp only [List.length_take, List.length_cons] at hh
      omega
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ha.trans (by omega)
    · have h := q10 (insert a {seed}) t 1 (by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ha
        · simpa [Finset.mem_singleton.mp hu, q11]) hg e he
      omega

private lemma q43 (B : Finset Edge) (a : List Edge) (h : ∀ e ∈ a, e ∈ B) :
    a.filter (fun e => decide (e ∈ B)) = a := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    simp [h e (by simp), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private noncomputable def q44 (G : Finset Edge) : Finset (List Edge) :=
  (orders G).filter (fun l => l.head? = some (q4 1))

private noncomputable def q45 (G : Finset Edge) : Finset (List Edge) :=
  (orders G).filter (fun l => l.head? ≠ some (q4 1))

private lemma q46 (G : Finset Edge) : (orders G).card = (q44 G).card + (q45 G).card := by
  have he : q44 G ∪ q45 G = orders G := by
    ext l
    simp only [q44,q45,Finset.mem_union,Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint (s := q44 G) (t := q45 G), he]
  exact Finset.disjoint_left.mpr (fun l hl hr =>
    (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hl).2)

private lemma q47 (B : Finset Edge) (m k r : ℕ)
    (hB : ∀ e ∈ B, q5 e ≤ m) (hm₀ : 1 ≤ m) (hk : 0 < k) (hlen : (B.erase seed).card = m+r) :
    (q45 (B ∪ (q15 m k).toFinset)).card ≤
      (q39 (B.erase seed)).card * (k+r).choose r := by
  classical
  let T := q15 m k
  let B₀ := B.erase seed
  let C := (q39 B₀).biUnion (fun a =>
    (q30 (a.drop m) T).image (fun t => a.take m ++ t))
  have hdis (e : Edge) (he : e ∈ T) : (m : ℤ) < q5 e := by
    obtain ⟨j,hj,_,rfl⟩ := q16.mp he
    rw [q12]
    omega
  have hsub : q45 (B ∪ T.toFinset) ⊆ C := by
    intro l hl
    obtain ⟨hl,hb⟩ := Finset.mem_filter.mp hl
    obtain ⟨hn,hm,hg⟩ := (q3 _ _).mp hl
    have hsplit := List.take_append_drop m l
    obtain ⟨hg₁,hg₂⟩ := (q1 _ _ _).mp (hsplit ▸ hg)
    have hpre := q42 m l hg₁ hb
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
        rw [q11] at hh
        omega
      have hel := (hm e).mpr heG
      rw [← hsplit, List.mem_append] at hel
      exact hel.resolve_left (by
        intro h
        have := hpre e h
        omega)
    have hmle : m ≤ l.length := by
      by_contra hh
      have he := htail (q4 m) (q16.mpr ⟨m, by omega, by omega, rfl⟩)
      have hd : l.drop m = [] := List.drop_eq_nil_of_le (by omega)
      simpa [hd] using he
    let a := l.filter (fun e => decide (e ∈ B₀))
    have ha : a ∈ q39 B₀ := by
      apply q40.mpr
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
      rw [List.filter_append, q43 _ _ hpreB]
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
    apply q37 B₀ _ ({seed} ∪ (l.take m).toFinset) m k
    · exact fun e he => hB e (Finset.mem_of_mem_erase he)
    · intro e he
      rcases Finset.mem_union.mp he with h | h
      · have hr := Finset.mem_singleton.mp h
        subst e
        rw [q11]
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
    _ ≤ ∑ a ∈ q39 B₀, ((q30 (a.drop m) T).image (fun t => a.take m ++ t)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ q39 B₀, (k+r).choose r := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.card_image_le.trans
      rw [q36]
      · have hl := q41 ha
        rw [show B₀.card = m+r from hlen] at hl
        simp [List.length_drop, hl, T, q17, Nat.add_comm]
      · intro e he ht
        have h₁ := hB e (Finset.mem_of_mem_erase ((q40.mp ha).2 _ |>.mp (List.mem_of_mem_drop he)))
        have h₂ := hdis e ht
        omega
    _ = _ := by simp [B₀]

private lemma q48 (m : ℕ) (hm : 2 ≤ m) :
    ∃ b : List Edge, 0 < b.length ∧ q15 1 (m-1) ++ b ∈ orders (q21 m) := by
  let a := q15 1 (m-1)
  let s : Finset Edge := {seed} ∪ a.toFinset
  have hs : seed ∈ s := Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have ha (e : Edge) (he : e ∈ a) : e ∈ (q21 m).erase seed := by
    obtain ⟨j,hj,hjm,rfl⟩ := q16.mp he
    apply Finset.mem_erase.mpr
    refine ⟨?_, q25 (by omega)⟩
    intro he
    have hh := congrArg q5 he
    rw [q12,q11] at hh
    omega
  obtain ⟨b,hb,hmb,hgb⟩ := q29 m s hs
  have hv : ((0,0),false) ∈ q21 m \ s := by
    apply Finset.mem_sdiff.mpr
    constructor
    · apply q23.mpr
      rw [q22,q22]
      simp only [tip, Bool.false_eq_true, if_false]
      omega
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · have hh := congrArg Prod.snd (Finset.mem_singleton.mp he)
        contradiction
      · obtain ⟨j,_,_,hj⟩ := q16.mp (List.mem_toFinset.mp he)
        have hh := congrArg Prod.snd hj
        contradiction
  have hbpos : 0 < b.length := by
    cases b with
    | nil => simpa using (hmb _).mpr hv
    | cons e b => simp
  refine ⟨b,hbpos,?_⟩
  apply (q3 _ _).mpr
  refine ⟨?_,?_,(q1 _ _ _).mpr ⟨?_,hgb⟩⟩
  · rw [List.nodup_append]
    refine ⟨q18 _ _,hb,?_⟩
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
  · exact q19 0 _ _ (Finset.mem_singleton_self seed)

private lemma q49 (m k : ℕ) (hm : 2 ≤ m) (b : List Edge)
    (hb : q15 1 (m-1) ++ b ∈ orders (q21 m)) :
    (k+b.length).choose b.length ≤ (q44 (q21 m ∪ (q15 m k).toFinset)).card := by
  classical
  let a := q15 1 (m-1)
  let T := q15 m k
  let s : Finset Edge := {seed} ∪ a.toFinset
  have hT (e : Edge) (he : e ∈ T) : (m : ℤ) < q5 e := by
    obtain ⟨j,hj,_,rfl⟩ := q16.mp he
    rw [q12]
    omega
  obtain ⟨hn,hmemb,hg⟩ := (q3 _ _).mp hb
  have hd : ∀ e ∈ a ++ b, e ∉ T := by
    intro e he ht
    have heB := q24 (Finset.mem_of_mem_erase ((hmemb e).mp he))
    exact (not_lt_of_ge heB) (hT e ht)
  obtain ⟨ha,hgb⟩ := (q1 _ _ _).mp hg
  have hgt : grows s T = true := by
    have he : q4 (m-1) ∈ s := by
      apply Finset.mem_union_right
      apply List.mem_toFinset.mpr
      exact q16.mpr ⟨m-1, by omega, by omega, rfl⟩
    have hh := q19 (m-1) k s he
    rwa [show m-1+1 = m by omega] at hh
  have hsub : ((q30 b T).image (fun t => a ++ t)) ⊆ q44 (q21 m ∪ T.toFinset) := by
    intro l hl
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hl
    have hp : (a ++ u).Perm ((a ++ b) ++ T) := by
      simpa only [List.append_assoc] using (q34 hu).append_left a
    apply Finset.mem_filter.mpr
    refine ⟨(q3 _ _).mpr ⟨?_,?_,?_⟩,?_⟩
    · exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hn,q18 _ _, by rintro e he _ ht rfl; exact hd e he ht⟩)
    · intro e
      rw [hp.mem_iff,List.mem_append,hmemb]
      constructor
      · rintro (he | he)
        · obtain ⟨hne,heB⟩ := Finset.mem_erase.mp he
          exact Finset.mem_erase.mpr ⟨hne,Finset.mem_union_left _ heB⟩
        · refine Finset.mem_erase.mpr ⟨?_,Finset.mem_union_right _ (List.mem_toFinset.mpr he)⟩
          rintro rfl
          have hh := hT seed he
          rw [q11] at hh
          omega
      · intro he
        obtain ⟨hne,heG⟩ := Finset.mem_erase.mp he
        rcases Finset.mem_union.mp heG with heB | heT
        · exact Or.inl (Finset.mem_erase.mpr ⟨hne,heB⟩)
        · exact Or.inr (List.mem_toFinset.mp heT)
    · exact (q1 _ _ _).mpr ⟨ha,q35 hu s hgb hgt⟩
    · cases h : m-1 with
      | zero => omega
      | succ n => simp [a,h,q15]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h),
    q36 b T (fun e he => hd e (List.mem_append.mpr (Or.inr he)))] at hc
  simpa [T,q17,Nat.add_comm] using hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300699.main) := by
  classical
  rintro ⟨p,q,hp,hq,hsum,h⟩
  have hpmax : p ≤ 1/2 := by
    have := hq.1
    linarith
  obtain ⟨N,hN,hclose⟩ := h (1/10) (by norm_num)
  let m := N
  have hm : 2 ≤ m := by omega
  obtain ⟨b,hbl,hb⟩ := q48 m hm
  let r := b.length - 1
  have hr : r + 1 = b.length := by dsimp [r]; omega
  let K := (q39 ((q21 m).erase seed)).card
  let k := 2*K*(r+1)+1
  have hk : 0 < k := by dsimp [k]; omega
  let G := q21 m ∪ (q15 m k).toFinset
  have hL : (k+r+1).choose (r+1) ≤ (q44 G).card := by
    have hh := q49 m k hm b hb
    simpa only [hr, Nat.add_assoc] using hh
  have hU : (q45 G).card ≤ K * (k+r).choose r := by
    have hh : q15 1 (m-1) ++ b ∈ q39 ((q21 m).erase seed) := by
      obtain ⟨hn,hmem,_⟩ := (q3 _ _).mp hb
      exact q40.mpr ⟨hn,hmem⟩
    have hlen := q41 hh
    simp only [List.length_append,q17] at hlen
    exact q47 _ m k r (fun _ he => q24 he) (by omega) hk (by omega)
  have hratio : 2*(q45 G).card ≤ (q44 G).card := by
    have hh : 2*K*(r+1) ≤ k+r+1 := by dsimp [k]; omega
    have hmul := Nat.mul_le_mul_right ((k+r).choose r) hh
    rw [← q38] at hmul
    have hm' : (r+1) * (2*(q45 G).card) ≤ (r+1) * (q44 G).card := by
      calc
        _ ≤ (r+1) * (2*(K * (k+r).choose r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hU)
        _ = (2*K*(r+1)) * (k+r).choose r := by ring
        _ ≤ (r+1) * (k+r+1).choose (r+1) := hmul
        _ ≤ (r+1) * (q44 G).card := Nat.mul_le_mul_left _ hL
    exact Nat.le_of_mul_le_mul_left hm' (by omega)
  have hpos : 0 < (q44 G).card :=
    (Nat.choose_pos (by omega : r+1 ≤ k+r+1)).trans_le hL
  have hnum : (2/3 : ℝ) ≤ firstProbability G (q4 1) := by
    change (2/3 : ℝ) ≤ ((q44 G).card : ℝ) / ((orders G).card : ℝ)
    rw [q46,Nat.cast_add]
    have hpos' : (0 : ℝ) < (q44 G).card := by exact_mod_cast hpos
    have hbad : (0 : ℝ) ≤ (q45 G).card := by positivity
    have hh : (2 : ℝ) * (q45 G).card ≤ (q44 G).card := by exact_mod_cast hratio
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hseed : seed ∈ G := Finset.mem_union_left _ (q25 (show 0 < m by omega))
  have horders : (orders G).Nonempty := by
    obtain ⟨l,hl⟩ := Finset.card_pos.mp hpos
    exact ⟨l,(Finset.mem_filter.mp hl).1⟩
  have hsq : containsSquare G N := fun e h₁ h₂ =>
    Finset.mem_union_left _ (q26 N m (by omega) e h₁ h₂)
  have ht := hclose G hseed horders hsq (q4 1) (by decide) (by decide)
  change |firstProbability G (q4 1) - p| < (1/10 : ℝ) at ht
  have := (abs_lt.mp ht).2
  linarith
