import OMAStatements.S_mo_180171

open OMA.S_mo_180171

namespace OMA.P_mo_180171

/-! ### Part A: Basic `𝔽₂` linear algebra and `foldXor` -/

@[simp] lemma xor_self_false (b : Bool) : xor b b = false := by cases b <;> rfl
@[simp] lemma xor_false_right (b : Bool) : xor b false = b := by cases b <;> rfl
@[simp] lemma xor_false_left (b : Bool) : xor false b = b := by cases b <;> rfl
lemma xor_comm' (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
lemma xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
lemma and_xor_left' (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl
lemma and_xor_right' (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma vecAdd_self {m : Nat} (v : F2Vec m) : vecAdd v v = vecZero m := by
  funext i; simp [vecAdd, vecZero]

lemma vecAdd_comm {m : Nat} (u v : F2Vec m) : vecAdd u v = vecAdd v u := by
  funext i; exact xor_comm' (u i) (v i)

lemma vecAdd_zero_right {m : Nat} (v : F2Vec m) : vecAdd v (vecZero m) = v := by
  funext i; simp [vecAdd, vecZero]

lemma vecAdd_zero_left {m : Nat} (v : F2Vec m) : vecAdd (vecZero m) v = v := by
  funext i; simp [vecAdd, vecZero]

lemma vecAdd_cancel_left {m : Nat} (u v : F2Vec m) : vecAdd u (vecAdd u v) = v := by
  funext i; simp only [vecAdd]; cases u i <;> cases v i <;> rfl

lemma foldXor_congr {m : Nat} {f g : Fin m → Bool} (h : ∀ i, f i = g i) :
    foldXor f = foldXor g := by
  have : f = g := funext h
  rw [this]

lemma foldXor_false (m : Nat) : foldXor (m := m) (fun _ => false) = false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [foldXor, ih]

lemma foldXor_xor {m : Nat} (f g : Fin m → Bool) :
    foldXor (fun i => xor (f i) (g i)) = xor (foldXor f) (foldXor g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [foldXor, ih]
    rw [xor_assoc', ← xor_assoc' (g ⟨0, Nat.zero_lt_succ _⟩), xor_comm' (g ⟨0, Nat.zero_lt_succ _⟩),
      xor_assoc', ← xor_assoc']

lemma foldXor_and_right {m : Nat} (f : Fin m → Bool) (c : Bool) :
    foldXor (fun i => f i && c) = (foldXor f && c) := by
  induction m with
  | zero => simp [foldXor]
  | succ m ih => simp only [foldXor, ih, and_xor_right']

lemma foldXor_and_left {m : Nat} (c : Bool) (f : Fin m → Bool) :
    foldXor (fun i => c && f i) = (c && foldXor f) := by
  induction m with
  | zero => simp [foldXor]
  | succ m ih => simp only [foldXor, ih, and_xor_left']

lemma foldXor_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    foldXor (fun i => foldXor (fun j => f i j)) = foldXor (fun j => foldXor (fun i => f i j)) := by
  induction m with
  | zero => simp only [foldXor]; exact (foldXor_false n).symm
  | succ m ih =>
    simp only [foldXor]
    rw [ih (fun i j => f i.succ j), ← foldXor_xor]

lemma foldXor_eq_false_of_all_false {m : Nat} (f : Fin m → Bool) (h : ∀ i, f i = false) :
    foldXor f = false := by
  rw [foldXor_congr h]
  exact foldXor_false m

lemma foldXor_single {m : Nat} (f : Fin m → Bool) (j₀ : Fin m)
    (h : ∀ j, j ≠ j₀ → f j = false) : foldXor f = f j₀ := by
  induction m with
  | zero => exact j₀.elim0
  | succ m ih =>
    simp only [foldXor]
    cases j₀ using Fin.cases with
    | zero =>
      have htail : foldXor (fun i : Fin m => f i.succ) = false :=
        foldXor_eq_false_of_all_false _ (fun i => h i.succ (Fin.succ_ne_zero i))
      rw [htail, xor_false_right]; rfl
    | succ k =>
      have h0 : f ⟨0, Nat.zero_lt_succ _⟩ = false := h 0 (Fin.succ_ne_zero k).symm
      rw [h0, xor_false_left]
      exact ih (fun i => f i.succ) k (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

lemma foldXor_pair {m : Nat} (f : Fin m → Bool) (j₁ j₂ : Fin m) (hne : j₁ ≠ j₂)
    (h : ∀ j, j ≠ j₁ → j ≠ j₂ → f j = false) : foldXor f = xor (f j₁) (f j₂) := by
  let f₁ : Fin m → Bool := fun j => if j = j₁ then f j₁ else false
  let f₂ : Fin m → Bool := fun j => if j = j₂ then f j₂ else false
  have hsplit : ∀ j, f j = xor (f₁ j) (f₂ j) := by
    intro j
    by_cases h1 : j = j₁
    · subst h1; simp [f₁, f₂, hne]
    · by_cases h2 : j = j₂
      · subst h2; simp [f₁, f₂, h1]
      · simp [f₁, f₂, h1, h2, h j h1 h2]
  rw [foldXor_congr hsplit, foldXor_xor]
  rw [foldXor_single f₁ j₁ (fun j hj => by simp [f₁, hj])]
  rw [foldXor_single f₂ j₂ (fun j hj => by simp [f₂, hj])]
  simp [f₁, f₂]

lemma foldXor_eq_of_bij {m n : Nat} (f : Fin m → Bool) (g : Fin n → Bool)
    (e : Fin m → Fin n) (he_inj : ∀ i j, e i = e j → i = j)
    (he_surj : ∀ j, g j = true → ∃ i, e i = j)
    (he_eq : ∀ i, f i = g (e i)) :
    foldXor f = foldXor g := by
  induction m generalizing n with
  | zero =>
    simp only [foldXor]
    symm
    refine foldXor_eq_false_of_all_false g (fun j => ?_)
    cases hgj : g j with
    | false => rfl
    | true =>
      obtain ⟨i, _⟩ := he_surj j hgj
      exact i.elim0
  | succ m ih =>
    simp only [foldXor]
    let g' : Fin n → Bool := fun j => if j = e 0 then false else g j
    have hg_split : ∀ j, g j = xor (if j = e 0 then f 0 else false) (g' j) := by
      intro j
      by_cases hj : j = e 0
      · subst hj; simp [g', he_eq 0]
      · simp [g', hj]
    rw [foldXor_congr hg_split, foldXor_xor]
    rw [foldXor_single (fun j => if j = e 0 then f 0 else false) (e 0) (fun j hj => by simp [hj])]
    simp only [↓reduceIte]
    congr 1
    exact ih (fun i => f i.succ) g' (fun i => e i.succ)
      (fun i j hij => Fin.succ_inj.mp (he_inj i.succ j.succ hij))
      (fun j hgj => by
        by_cases hj : j = e 0
        · simp [g', hj] at hgj
        · simp [g', hj] at hgj
          obtain ⟨i, rfl⟩ := he_surj j hgj
          cases i using Fin.cases with
          | zero => exact False.elim (hj rfl)
          | succ k => exact ⟨k, rfl⟩)
      (fun i => by
        have hne : e i.succ ≠ e 0 := fun heq => Fin.succ_ne_zero i (he_inj i.succ 0 heq)
        simp [g', hne, he_eq i.succ])

lemma matMulVec_zero {r c : Nat} (M : F2Mat r c) : matMulVec M (vecZero c) = vecZero r := by
  funext i
  simp only [matMulVec, vecZero, Bool.and_false]
  exact foldXor_false c

lemma matMulVec_add {r c : Nat} (M : F2Mat r c) (u v : F2Vec c) :
    matMulVec M (vecAdd u v) = vecAdd (matMulVec M u) (matMulVec M v) := by
  funext i
  simp only [matMulVec, vecAdd]
  have h : (fun j => M i j && xor (u j) (v j)) =
      (fun j => xor (M i j && u j) (M i j && v j)) := by
    funext j; exact and_xor_left' _ _ _
  rw [h, foldXor_xor]

lemma matMulVec_comp_entry {r m c : Nat} (A : F2Mat r m) (B : F2Mat m c) (v : F2Vec c) (i : Fin r) :
    matMulVec A (matMulVec B v) i =
      foldXor (fun k => foldXor (fun j => A i j && B j k) && v k) := by
  simp only [matMulVec]
  calc foldXor (fun j => A i j && foldXor (fun k => B j k && v k))
      = foldXor (fun j => foldXor (fun k => A i j && (B j k && v k))) :=
        foldXor_congr (fun j => (foldXor_and_left _ _).symm)
    _ = foldXor (fun k => foldXor (fun j => A i j && (B j k && v k))) := foldXor_comm _
    _ = foldXor (fun k => foldXor (fun j => (A i j && B j k) && v k)) :=
        foldXor_congr (fun k => foldXor_congr (fun j => (Bool.and_assoc _ _ _).symm))
    _ = foldXor (fun k => foldXor (fun j => A i j && B j k) && v k) :=
        foldXor_congr (fun k => foldXor_and_right _ _)

lemma isBoundary_zero (K : FinSimpComplex) (d : Nat) : IsBoundary K d (vecZero (dimC K d)) :=
  ⟨vecZero (dimC K (d + 1)), matMulVec_zero _⟩

lemma isBoundary_add {K : FinSimpComplex} {d : Nat} {u v : F2Vec (dimC K d)}
    (hu : IsBoundary K d u) (hv : IsBoundary K d v) : IsBoundary K d (vecAdd u v) := by
  obtain ⟨wu, hwu⟩ := hu
  obtain ⟨wv, hwv⟩ := hv
  exact ⟨vecAdd wu wv, by rw [matMulVec_add, hwu, hwv]⟩

lemma isBoundary_symm {K : FinSimpComplex} {d : Nat} {u v : F2Vec (dimC K d)}
    (h : IsBoundary K d (vecAdd u v)) : IsBoundary K d (vecAdd v u) := by
  rwa [vecAdd_comm]

/-! ### Part B: Strictly sorted lists, `isSublist`, `erase`, and `∂² = 0` -/

lemma isStrictlySorted_tail {n : Nat} {a : Fin n} {t : List (Fin n)}
    (h : IsStrictlySorted (a :: t)) : IsStrictlySorted t := by
  cases t with
  | nil => trivial
  | cons b bs => exact h.2

lemma isStrictlySorted_lt_of_mem {n : Nat} {a x : Fin n} {t : List (Fin n)}
    (h : IsStrictlySorted (a :: t)) (hx : x ∈ t) : a.val < x.val := by
  induction t generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 hmem)

lemma isStrictlySorted_nodup {n : Nat} {s : List (Fin n)} (h : IsStrictlySorted s) : s.Nodup := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha => Nat.lt_irrefl a.val (isStrictlySorted_lt_of_mem h ha),
      ih (isStrictlySorted_tail h)⟩

lemma mem_of_isSublist {n : Nat} {s t : List (Fin n)} (hsub : isSublist s t = true)
    {x : Fin n} (hx : x ∈ s) : x ∈ t := by
  induction t generalizing s with
  | nil =>
    cases s with
    | nil => cases hx
    | cons _ _ => simp [isSublist] at hsub
  | cons b bs ih =>
    cases s with
    | nil => cases hx
    | cons a as =>
      simp only [isSublist] at hsub
      cases hab : (a == b)
      · rw [hab] at hsub
        simp only [Bool.false_eq_true, ↓reduceIte] at hsub
        exact List.mem_cons_of_mem b (ih hsub hx)
      · rw [hab] at hsub
        simp only [↓reduceIte] at hsub
        have heq : a = b := eq_of_beq hab
        subst heq
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih hsub hx')

lemma isSublist_of_subset {n : Nat} {s t : List (Fin n)}
    (hs : IsStrictlySorted s) (ht : IsStrictlySorted t) (hsub : ∀ x ∈ s, x ∈ t) :
    isSublist s t = true := by
  induction t generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons a as => cases hsub a List.mem_cons_self
  | cons b bs ih =>
    cases s with
    | nil => rfl
    | cons a as =>
      simp only [isSublist]
      have ha : a ∈ b :: bs := hsub a List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl | habs
      · simp only [beq_self_eq_true, ↓reduceIte]
        apply ih (isStrictlySorted_tail hs) (isStrictlySorted_tail ht)
        intro x hx
        have hlt : a.val < x.val := isStrictlySorted_lt_of_mem hs hx
        rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hxbs
        · exact False.elim (Nat.lt_irrefl _ hlt)
        · exact hxbs
      · have hba : b.val < a.val := isStrictlySorted_lt_of_mem ht habs
        have hne : (a == b) = false := by
          cases h : (a == b)
          · rfl
          · have : a = b := eq_of_beq h
            subst this; exact False.elim (Nat.lt_irrefl a.val hba)
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih hs (isStrictlySorted_tail ht)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxas
        · exact habs
        · have hax : a.val < x.val := isStrictlySorted_lt_of_mem hs hxas
          have hbx : b.val < x.val := Nat.lt_trans hba hax
          rcases List.mem_cons.mp (hsub x hx) with rfl | hxbs
          · exact False.elim (Nat.lt_irrefl _ hbx)
          · exact hxbs

lemma isSublist_iff_subset {n : Nat} {s t : List (Fin n)}
    (hs : IsStrictlySorted s) (ht : IsStrictlySorted t) :
    isSublist s t = true ↔ ∀ x ∈ s, x ∈ t :=
  ⟨fun h _ hx => mem_of_isSublist h hx, isSublist_of_subset hs ht⟩

lemma sorted_eq_of_mem_iff {n : Nat} {s t : List (Fin n)}
    (hs : IsStrictlySorted s) (ht : IsStrictlySorted t)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b bs => cases (h b).mpr List.mem_cons_self
  | cons a as ih =>
    cases t with
    | nil => cases (h a).mp List.mem_cons_self
    | cons b bs =>
      have ha : a ∈ b :: bs := (h a).mp List.mem_cons_self
      have hb : b ∈ a :: as := (h b).mpr List.mem_cons_self
      have hab : a = b := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact False.elim (Nat.lt_asymm (isStrictlySorted_lt_of_mem ht ha')
              (isStrictlySorted_lt_of_mem hs hb'))
      subst hab
      congr 1
      apply ih (isStrictlySorted_tail hs) (isStrictlySorted_tail ht)
      intro x
      constructor
      · intro hx
        have hlt : a.val < x.val := isStrictlySorted_lt_of_mem hs hx
        rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact False.elim (Nat.lt_irrefl _ hlt)
        · exact hx'
      · intro hx
        have hlt : a.val < x.val := isStrictlySorted_lt_of_mem ht hx
        rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact False.elim (Nat.lt_irrefl _ hlt)
        · exact hx'

lemma isStrictlySorted_erase {n : Nat} {s : List (Fin n)} (hs : IsStrictlySorted s) (z : Fin n) :
    IsStrictlySorted (s.erase z) := by
  induction s with
  | nil => trivial
  | cons a t ih =>
    by_cases h : a = z
    · subst h; rw [List.erase_cons_head]; exact isStrictlySorted_tail hs
    · have hne : (a == z) = false := beq_false_of_ne h
      rw [List.erase_cons_tail (by simpa using hne)]
      cases ht : t.erase z with
      | nil => trivial
      | cons b bs =>
        have hbt : b ∈ t := List.mem_of_mem_erase (by rw [ht]; exact List.mem_cons_self)
        exact ⟨isStrictlySorted_lt_of_mem hs hbt, by rw [← ht]; exact ih (isStrictlySorted_tail hs)⟩

lemma mem_erase_of_nodup' {α : Type} [DecidableEq α] {s : List α} (hs : s.Nodup)
    (z x : α) : x ∈ s.erase z ↔ x ∈ s ∧ x ≠ z := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have hnd := List.nodup_cons.mp hs
    by_cases h : a = z
    · subst h
      rw [List.erase_cons_head]
      constructor
      · intro hx; exact ⟨List.mem_cons_of_mem a hx, fun heq => hnd.1 (heq ▸ hx)⟩
      · rintro ⟨hx, hne⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact False.elim (hne rfl)
        · exact hx'
    · rw [List.erase_cons_tail (by simp [h])]
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨List.mem_cons_self, h⟩
        · have ⟨h1, h2⟩ := (ih hnd.2).mp hx'
          exact ⟨List.mem_cons_of_mem a h1, h2⟩
      · rintro ⟨hx, hne⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a ((ih hnd.2).mpr ⟨hx', hne⟩)

lemma mem_erase_iff_of_sorted {n : Nat} {s : List (Fin n)} (hs : IsStrictlySorted s)
    (z x : Fin n) : x ∈ s.erase z ↔ x ∈ s ∧ x ≠ z :=
  mem_erase_of_nodup' (isStrictlySorted_nodup hs) z x

lemma erase_inj_of_sorted {n : Nat} {s : List (Fin n)} (hs : IsStrictlySorted s)
    {x y : Fin n} (hx : x ∈ s) (hy : y ∈ s) (heq : s.erase x = s.erase y) : x = y := by
  apply Classical.byContradiction
  intro hne
  have h1 : x ∈ s.erase y := (mem_erase_iff_of_sorted hs y x).mpr ⟨hx, hne⟩
  rw [← heq] at h1
  exact ((mem_erase_iff_of_sorted hs x x).mp h1).2 rfl

lemma exists_not_mem_of_length_lt {α : Type} [DecidableEq α] :
    ∀ {s t : List α}, s.Nodup → t.Nodup → s.length < t.length → ∃ z ∈ t, z ∉ s
  | _, [], _, _, h => by cases h
  | s, b :: bs, hs, ht, h => by
    have ht' := List.nodup_cons.mp ht
    by_cases hb : b ∈ s
    · have hlen : (s.erase b).length < bs.length := by
        rw [List.length_erase_of_mem hb]
        simp only [List.length_cons] at h
        have hpos : 0 < s.length := List.length_pos_of_mem hb
        omega
      obtain ⟨z, hzbs, hzs⟩ := exists_not_mem_of_length_lt (hs.erase b) ht'.2 hlen
      have hzb : z ≠ b := fun heq => ht'.1 (heq ▸ hzbs)
      refine ⟨z, List.mem_cons_of_mem b hzbs, fun hzs' => hzs ?_⟩
      exact (mem_erase_of_nodup' hs b z).mpr ⟨hzs', hzb⟩
    · exact ⟨b, List.mem_cons_self, hb⟩

lemma subset_of_nodup_length_eq {α : Type} [DecidableEq α]
    {s t : List α} (hs : s.Nodup) (ht : t.Nodup) (hsub : ∀ x ∈ s, x ∈ t)
    (hlen : s.length = t.length) : ∀ x ∈ t, x ∈ s := by
  induction t generalizing s with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    have ht' := List.nodup_cons.mp ht
    have hsb : b ∈ s := by
      apply Classical.byContradiction
      intro hb
      have hlen2 : bs.length < s.length := by simp at hlen; omega
      obtain ⟨z, hzs, hzbs⟩ := exists_not_mem_of_length_lt ht'.2 hs hlen2
      rcases List.mem_cons.mp (hsub z hzs) with rfl | hz'
      · exact hb hzs
      · exact hzbs hz'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxbs
    · exact hsb
    · have hsub' : ∀ y ∈ s.erase b, y ∈ bs := by
        intro y hy
        have ⟨hys, hyb⟩ := (mem_erase_of_nodup' hs b y).mp hy
        rcases List.mem_cons.mp (hsub y hys) with rfl | hybs
        · exact False.elim (hyb rfl)
        · exact hybs
      have hlen' : (s.erase b).length = bs.length := by
        rw [List.length_erase_of_mem hsb]; simp at hlen; omega
      exact List.mem_of_mem_erase (ih (hs.erase b) ht'.2 hsub' hlen' x hxbs)

lemma isSublist_sorted_length_eq_iff {n : Nat} {s t : List (Fin n)}
    (hs : IsStrictlySorted s) (ht : IsStrictlySorted t) (hlen : s.length = t.length) :
    isSublist s t = true ↔ s = t := by
  constructor
  · intro hsub
    have h1 := (isSublist_iff_subset hs ht).mp hsub
    have h2 := subset_of_nodup_length_eq (isStrictlySorted_nodup hs) (isStrictlySorted_nodup ht) h1 hlen
    exact sorted_eq_of_mem_iff hs ht (fun x => ⟨h1 x, h2 x⟩)
  · rintro rfl; exact isSublist_of_subset hs hs (fun _ hx => hx)

lemma isSublist_succ_iff_erase {n : Nat} {s t : List (Fin n)}
    (hs : IsStrictlySorted s) (ht : IsStrictlySorted t)
    (hlen : t.length = s.length + 1) :
    isSublist s t = true ↔ ∃ z ∈ t, s = t.erase z := by
  constructor
  · intro hsub
    have hss := (isSublist_iff_subset hs ht).mp hsub
    obtain ⟨z, hzt, hzs⟩ := exists_not_mem_of_length_lt
      (isStrictlySorted_nodup hs) (isStrictlySorted_nodup ht) (by omega)
    refine ⟨z, hzt, sorted_eq_of_mem_iff hs (isStrictlySorted_erase ht z) (fun x => ?_)⟩
    constructor
    · intro hx
      exact (mem_erase_iff_of_sorted ht z x).mpr ⟨hss x hx, fun heq => hzs (heq ▸ hx)⟩
    · intro hx
      have hsub' : ∀ y ∈ s, y ∈ t.erase z := fun y hy =>
        (mem_erase_iff_of_sorted ht z y).mpr ⟨hss y hy, fun heq => hzs (heq ▸ hy)⟩
      have hlen' : s.length = (t.erase z).length := by
        rw [List.length_erase_of_mem hzt]; omega
      exact subset_of_nodup_length_eq (isStrictlySorted_nodup hs)
        (isStrictlySorted_nodup (isStrictlySorted_erase ht z)) hsub' hlen' x hx
  · rintro ⟨z, _, rfl⟩
    exact isSublist_of_subset hs ht (fun x hx => List.mem_of_mem_erase hx)

lemma isSublist_refl {n : Nat} {s : List (Fin n)} : isSublist s s = true := by
  induction s with
  | nil => rfl
  | cons a as ih => simp [isSublist, ih]

lemma isSublist_trans {n : Nat} {r s t : List (Fin n)}
    (hr : IsStrictlySorted r) (ht : IsStrictlySorted t)
    (h1 : isSublist r s = true) (h2 : isSublist s t = true) : isSublist r t = true :=
  isSublist_of_subset hr ht (fun _ hx => mem_of_isSublist h2 (mem_of_isSublist h1 hx))

lemma simplicesOfDim_nodup (K : FinSimpComplex) (d : Nat) : (simplicesOfDim K d).Nodup :=
  K.nodup.filter _

lemma simplicesOfDim_mem_iff (K : FinSimpComplex) (d : Nat) (s : List (Fin K.n)) :
    s ∈ simplicesOfDim K d ↔ s ∈ K.simplices ∧ s.length = d + 1 := by
  simp [simplicesOfDim]

lemma get_mem_simplicesOfDim (K : FinSimpComplex) (d : Nat) (i : Fin (dimC K d)) :
    (simplicesOfDim K d).get i ∈ K.simplices ∧ ((simplicesOfDim K d).get i).length = d + 1 :=
  (simplicesOfDim_mem_iff K d _).mp (List.get_mem _ i)

lemma get_sorted_simplicesOfDim (K : FinSimpComplex) (d : Nat) (i : Fin (dimC K d)) :
    IsStrictlySorted ((simplicesOfDim K d).get i) :=
  (K.nonempty_sorted _ (get_mem_simplicesOfDim K d i).1).2

lemma get_inj_of_nodup {α : Type} {l : List α} (hl : l.Nodup) {i j : Fin l.length}
    (h : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact i.elim0
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hl
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        change a = as.get k at h
        exact False.elim (hnd.1 (h ▸ List.get_mem as k))
    | succ m =>
      cases j using Fin.cases with
      | zero =>
        change as.get m = a at h
        exact False.elim (hnd.1 (h.symm ▸ List.get_mem as m))
      | succ k =>
        change as.get m = as.get k at h
        exact congrArg Fin.succ (ih hnd.2 h)

lemma exists_get_of_mem {α : Type} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ i : Fin l.length, l.get i = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨⟨i, hi⟩, rfl⟩

lemma bdryMat_sq_entry (K : FinSimpComplex) (d : Nat)
    (i : Fin (dimC K d)) (k : Fin (dimC K (d + 2))) :
    foldXor (fun j : Fin (dimC K (d + 1)) => bdryMat K d i j && bdryMat K (d + 1) j k) = false := by
  let s := (simplicesOfDim K d).get i
  let t := (simplicesOfDim K (d + 2)).get k
  have hs := get_sorted_simplicesOfDim K d i
  have ht := get_sorted_simplicesOfDim K (d + 2) k
  have hslen : s.length = d + 1 := (get_mem_simplicesOfDim K d i).2
  have htlen : t.length = d + 3 := (get_mem_simplicesOfDim K (d + 2) k).2
  have htm : t ∈ K.simplices := (get_mem_simplicesOfDim K (d + 2) k).1
  by_cases hst : isSublist s t = true
  · have hss : ∀ x ∈ s, x ∈ t := fun x hx => mem_of_isSublist hst hx
    obtain ⟨x, hxt, hxs⟩ := exists_not_mem_of_length_lt
      (isStrictlySorted_nodup hs) (isStrictlySorted_nodup ht) (by omega : s.length < t.length)
    have ht1_len : (t.erase x).length = d + 2 := by
      have := List.length_erase_of_mem hxt; change (t.erase x).length = t.length - 1 at this; omega
    have hss1 : ∀ a ∈ s, a ∈ t.erase x := fun a ha =>
      (mem_erase_iff_of_sorted ht x a).mpr ⟨hss a ha, fun heq => hxs (heq ▸ ha)⟩
    obtain ⟨y, hyt1, hys⟩ := exists_not_mem_of_length_lt
      (isStrictlySorted_nodup hs) (isStrictlySorted_nodup (isStrictlySorted_erase ht x))
      (by omega : s.length < (t.erase x).length)
    have ⟨hyt, hyx⟩ := (mem_erase_iff_of_sorted ht x y).mp hyt1
    have hty_len : (t.erase y).length = d + 2 := by
      have := List.length_erase_of_mem hyt; change (t.erase y).length = t.length - 1 at this; omega
    have htx_ne : t.erase x ≠ [] := by
      intro h; have := congrArg List.length h; rw [ht1_len] at this; cases this
    have hty_ne : t.erase y ≠ [] := by
      intro h; have := congrArg List.length h; rw [hty_len] at this; cases this
    have htx_mem : t.erase x ∈ simplicesOfDim K (d + 1) := by
      rw [simplicesOfDim_mem_iff]
      exact ⟨K.downward_closed t htm _ htx_ne
        (isSublist_of_subset (isStrictlySorted_erase ht x) ht (fun a ha => List.mem_of_mem_erase ha)),
        ht1_len⟩
    have hty_mem : t.erase y ∈ simplicesOfDim K (d + 1) := by
      rw [simplicesOfDim_mem_iff]
      exact ⟨K.downward_closed t htm _ hty_ne
        (isSublist_of_subset (isStrictlySorted_erase ht y) ht (fun a ha => List.mem_of_mem_erase ha)),
        hty_len⟩
    obtain ⟨j₁, hj₁⟩ := exists_get_of_mem htx_mem
    obtain ⟨j₂, hj₂⟩ := exists_get_of_mem hty_mem
    have hjne : j₁ ≠ j₂ := by
      intro heq
      have : t.erase x = t.erase y := by rw [← hj₁, ← hj₂, heq]
      exact hyx (erase_inj_of_sorted ht hxt hyt this).symm
    have hpair : foldXor (fun j : Fin (dimC K (d + 1)) => bdryMat K d i j && bdryMat K (d + 1) j k) =
        xor (bdryMat K d i j₁ && bdryMat K (d + 1) j₁ k) (bdryMat K d i j₂ && bdryMat K (d + 1) j₂ k) := by
      refine foldXor_pair _ j₁ j₂ hjne (fun j hj1 hj2 => ?_)
      simp only [bdryMat]
      cases h1 : isSublist s ((simplicesOfDim K (d + 1)).get j)
      · rfl
      · cases h2 : isSublist ((simplicesOfDim K (d + 1)).get j) t
        · rfl
        · have hjlen : ((simplicesOfDim K (d + 1)).get j).length = d + 2 :=
            (get_mem_simplicesOfDim K (d + 1) j).2
          have hjs := get_sorted_simplicesOfDim K (d + 1) j
          obtain ⟨z, hzt, hjeq⟩ := (isSublist_succ_iff_erase hjs ht (by
            change t.length = ((simplicesOfDim K (d + 1)).get j).length + 1; omega)).mp h2
          have hzs : z ∉ s := by
            intro hzm
            have := mem_of_isSublist h1 hzm
            rw [hjeq] at this
            exact ((mem_erase_iff_of_sorted ht z z).mp this).2 rfl
          have hzeq : z = x ∨ z = y := by
            apply Classical.byContradiction
            intro hnot
            have hzx : z ≠ x := fun h => hnot (Or.inl h)
            have hzy : z ≠ y := fun h => hnot (Or.inr h)
            have hs_sub : ∀ a ∈ s, a ∈ (t.erase x).erase y := fun a ha =>
              (mem_erase_iff_of_sorted (isStrictlySorted_erase ht x) y a).mpr
                ⟨hss1 a ha, fun heq => hys (heq ▸ ha)⟩
            have hlen_eq : s.length = ((t.erase x).erase y).length := by
              have h3 := List.length_erase_of_mem hyt1
              change ((t.erase x).erase y).length = (t.erase x).length - 1 at h3
              omega
            have hz_in : z ∈ (t.erase x).erase y :=
              (mem_erase_iff_of_sorted (isStrictlySorted_erase ht x) y z).mpr
                ⟨(mem_erase_iff_of_sorted ht x z).mpr ⟨hzt, hzx⟩, hzy⟩
            exact hzs (subset_of_nodup_length_eq (isStrictlySorted_nodup hs)
              (isStrictlySorted_nodup (isStrictlySorted_erase (isStrictlySorted_erase ht x) y))
              hs_sub hlen_eq z hz_in)
          rcases hzeq with rfl | rfl
          · exact False.elim (hj1 (get_inj_of_nodup (simplicesOfDim_nodup K (d + 1)) (hjeq.trans hj₁.symm)))
          · exact False.elim (hj2 (get_inj_of_nodup (simplicesOfDim_nodup K (d + 1)) (hjeq.trans hj₂.symm)))
    rw [hpair]
    have h1a : bdryMat K d i j₁ = true := by
      simp only [bdryMat, hj₁]
      exact isSublist_of_subset hs (isStrictlySorted_erase ht x) hss1
    have h1b : bdryMat K (d + 1) j₁ k = true := by
      simp only [bdryMat, hj₁]
      exact isSublist_of_subset (isStrictlySorted_erase ht x) ht (fun a ha => List.mem_of_mem_erase ha)
    have h2a : bdryMat K d i j₂ = true := by
      simp only [bdryMat, hj₂]
      refine isSublist_of_subset hs (isStrictlySorted_erase ht y) (fun a ha => ?_)
      exact (mem_erase_iff_of_sorted ht y a).mpr ⟨hss a ha, fun heq => hys (heq ▸ ha)⟩
    have h2b : bdryMat K (d + 1) j₂ k = true := by
      simp only [bdryMat, hj₂]
      exact isSublist_of_subset (isStrictlySorted_erase ht y) ht (fun a ha => List.mem_of_mem_erase ha)
    rw [h1a, h1b, h2a, h2b]
    rfl
  · refine foldXor_eq_false_of_all_false _ (fun j => ?_)
    simp only [bdryMat]
    cases h1 : isSublist s ((simplicesOfDim K (d + 1)).get j)
    · rfl
    · cases h2 : isSublist ((simplicesOfDim K (d + 1)).get j) t
      · rfl
      · exact False.elim (hst (isSublist_trans hs ht h1 h2))

lemma bdryMat_sq_zero (K : FinSimpComplex) (d : Nat) (v : F2Vec (dimC K (d + 2))) :
    matMulVec (bdryMat K d) (matMulVec (bdryMat K (d + 1)) v) = vecZero (dimC K d) := by
  funext i
  rw [matMulVec_comp_entry]
  simp only [vecZero]
  refine foldXor_eq_false_of_all_false _ (fun k => ?_)
  rw [bdryMat_sq_entry]
  rfl

/-! ### Part C: Homology equivalence helpers -/

lemma homologous_refl (K : FinSimpComplex) (d : Nat) (u : Cycle K d) : Homologous K d u u := by
  simp only [Homologous, vecAdd_self]
  exact isBoundary_zero K d

lemma homologous_symm (K : FinSimpComplex) (d : Nat) {u v : Cycle K d}
    (h : Homologous K d u v) : Homologous K d v u :=
  isBoundary_symm h

lemma homologous_trans (K : FinSimpComplex) (d : Nat) {u v w : Cycle K d}
    (h1 : Homologous K d u v) (h2 : Homologous K d v w) : Homologous K d u w := by
  have heq : vecAdd u.1 w.1 = vecAdd (vecAdd u.1 v.1) (vecAdd v.1 w.1) := by
    funext i; simp only [vecAdd]; cases u.1 i <;> cases v.1 i <;> cases w.1 i <;> rfl
  simp only [Homologous, heq]
  exact isBoundary_add h1 h2

lemma quot_eq_iff_homologous (K : FinSimpComplex) (d : Nat) (u v : Cycle K d) :
    Quot.mk (Homologous K d) u = Quot.mk (Homologous K d) v ↔ Homologous K d u v := by
  constructor
  · intro heq
    let P : Homology K d → Prop :=
      Quot.lift (fun x => Homologous K d u x)
        (fun x y hxy => propext ⟨fun hx => homologous_trans K d hx hxy,
          fun hy => homologous_trans K d hy (homologous_symm K d hxy)⟩)
    have : P (Quot.mk (Homologous K d) v) := by rw [← heq]; exact homologous_refl K d u
    exact this
  · exact Quot.sound

def f2HomologyEquiv_refl (K : FinSimpComplex) (d : Nat) : F2HomologyEquiv K K d where
  toFun := id
  invFun := id
  map_zero := rfl
  map_add := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def f2HomologyEquiv_symm {K₁ K₂ : FinSimpComplex} {d : Nat} (e : F2HomologyEquiv K₁ K₂ d) :
    F2HomologyEquiv K₂ K₁ d where
  toFun := e.invFun
  invFun := e.toFun
  map_zero := by
    have := e.left_inv (homZero K₁ d)
    rwa [e.map_zero] at this
  map_add := fun x y => by
    have h1 : e.toFun (e.invFun (homAdd K₂ d x y)) = homAdd K₂ d x y := e.right_inv _
    have h2 : e.toFun (homAdd K₁ d (e.invFun x) (e.invFun y)) = homAdd K₂ d x y := by
      rw [e.map_add, e.right_inv, e.right_inv]
    have h3 := congrArg e.invFun (h1.trans h2.symm)
    rwa [e.left_inv, e.left_inv] at h3
  left_inv := e.right_inv
  right_inv := e.left_inv

def f2HomologyEquiv_trans {K₁ K₂ K₃ : FinSimpComplex} {d : Nat}
    (e1 : F2HomologyEquiv K₁ K₂ d) (e2 : F2HomologyEquiv K₂ K₃ d) :
    F2HomologyEquiv K₁ K₃ d where
  toFun := fun x => e2.toFun (e1.toFun x)
  invFun := fun z => e1.invFun (e2.invFun z)
  map_zero := by rw [e1.map_zero, e2.map_zero]
  map_add := fun x y => by rw [e1.map_add, e2.map_add]
  left_inv := fun x => by rw [e2.left_inv, e1.left_inv]
  right_inv := fun z => by rw [e1.right_inv, e2.right_inv]

lemma f2HomologyEquiv_of_bij {K₁ K₂ : FinSimpComplex} {d : Nat}
    (f : Homology K₁ d → Homology K₂ d)
    (h0 : f (homZero K₁ d) = homZero K₂ d)
    (hadd : ∀ x y, f (homAdd K₁ d x y) = homAdd K₂ d (f x) (f y))
    (hinj : ∀ x y, f x = f y → x = y)
    (hsurj : ∀ y, ∃ x, f x = y) :
    Nonempty (F2HomologyEquiv K₁ K₂ d) := by
  let g : Homology K₂ d → Homology K₁ d := fun y => Classical.choose (hsurj y)
  have hg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
  exact ⟨{
    toFun := f
    invFun := g
    map_zero := h0
    map_add := hadd
    left_inv := fun x => hinj (g (f x)) x (hg (f x))
    right_inv := hg
  }⟩

/-! ### Part D: `getBySimplex`, exact splitting, and Part (2) (LES characterization) -/

def getBySimplex {n : Nat} (l : List (List (Fin n))) (v : F2Vec l.length) (s : List (Fin n)) : Bool :=
  foldXor (fun i => if l.get i == s then v i else false)

lemma getBySimplex_get {n : Nat} {l : List (List (Fin n))} (hl : l.Nodup)
    (v : F2Vec l.length) (i : Fin l.length) :
    getBySimplex l v (l.get i) = v i := by
  simp only [getBySimplex]
  rw [foldXor_single (fun j => if l.get j == l.get i then v j else false) i (fun j hj => by
    have hne : l.get j ≠ l.get i := fun heq => hj (get_inj_of_nodup hl heq)
    rw [if_neg (fun heq => hne (eq_of_beq heq))])]
  simp

lemma getBySimplex_not_mem {n : Nat} {l : List (List (Fin n))} (v : F2Vec l.length)
    {s : List (Fin n)} (hs : s ∉ l) :
    getBySimplex l v s = false := by
  simp only [getBySimplex]
  refine foldXor_eq_false_of_all_false _ (fun i => ?_)
  have hne : l.get i ≠ s := fun heq => hs (heq ▸ List.get_mem l i)
  rw [if_neg (fun heq => hne (eq_of_beq heq))]

lemma getBySimplex_not_mem_rel {K₁ K₂ : FinSimpComplex} {ι : SubcomplexInclusion K₁ K₂} {d : Nat}
    (w : F2Vec (relDimC ι d)) {s : List (Fin K₂.n)} (hs : s ∉ relSimplicesOfDim ι d) :
    getBySimplex (relSimplicesOfDim ι d) w s = false :=
  getBySimplex_not_mem w hs

lemma getBySimplex_get_dim {K : FinSimpComplex} {d : Nat}
    (v : F2Vec (dimC K d)) (i : Fin (dimC K d)) :
    getBySimplex (simplicesOfDim K d) v ((simplicesOfDim K d).get i) = v i :=
  getBySimplex_get (simplicesOfDim_nodup K d) v i

lemma exists_get_dim {K : FinSimpComplex} {d : Nat} {s : List (Fin K.n)}
    (hs : s ∈ simplicesOfDim K d) : ∃ i : Fin (dimC K d), (simplicesOfDim K d).get i = s :=
  exists_get_of_mem hs

lemma getBySimplex_zero {n : Nat} (l : List (List (Fin n))) (s : List (Fin n)) :
    getBySimplex l (vecZero l.length) s = false := by
  simp only [getBySimplex, vecZero]
  refine foldXor_eq_false_of_all_false _ (fun i => by split <;> rfl)

lemma getBySimplex_add {n : Nat} (l : List (List (Fin n))) (u v : F2Vec l.length) (s : List (Fin n)) :
    getBySimplex l (vecAdd u v) s = xor (getBySimplex l u s) (getBySimplex l v s) := by
  simp only [getBySimplex, vecAdd]
  have h : (fun i => if l.get i == s then xor (u i) (v i) else false) =
      (fun i => xor (if l.get i == s then u i else false) (if l.get i == s then v i else false)) := by
    funext i; split <;> rfl
  rw [h, foldXor_xor]

lemma map_cast_inj {n₁ n₂ : Nat} (hn : n₁ = n₂) {s₁ s₂ : List (Fin n₁)}
    (h : s₁.map (Fin.cast hn) = s₂.map (Fin.cast hn)) : s₁ = s₂ := by
  subst hn; simpa using h

lemma map_cast_isSublist {n₁ n₂ : Nat} (hn : n₁ = n₂) (s t : List (Fin n₁)) :
    isSublist (s.map (Fin.cast hn)) (t.map (Fin.cast hn)) = isSublist s t := by
  subst hn; simp

lemma inclChainMap_zero {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat) :
    inclChainMap ι d (vecZero (dimC K₁ d)) = vecZero (dimC K₂ d) := by
  funext j
  simp only [inclChainMap, vecZero]
  refine foldXor_eq_false_of_all_false _ (fun i => by split <;> rfl)

lemma inclChainMap_add {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (u v : F2Vec (dimC K₁ d)) :
    inclChainMap ι d (vecAdd u v) = vecAdd (inclChainMap ι d u) (inclChainMap ι d v) := by
  funext j
  simp only [inclChainMap, vecAdd]
  have h : (fun i => if ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j
        then xor (u i) (v i) else false) =
      (fun i => xor
        (if ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j then u i else false)
        (if ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j then v i else false)) := by
    funext i; split <;> rfl
  rw [h, foldXor_xor]

lemma relSimplicesOfDim_nodup {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat) :
    (relSimplicesOfDim ι d).Nodup :=
  (simplicesOfDim_nodup K₂ d).filter _

lemma getBySimplex_get_rel {K₁ K₂ : FinSimpComplex} {ι : SubcomplexInclusion K₁ K₂} {d : Nat}
    (w : F2Vec (relDimC ι d)) (r : Fin (relDimC ι d)) :
    getBySimplex (relSimplicesOfDim ι d) w ((relSimplicesOfDim ι d).get r) = w r :=
  getBySimplex_get (relSimplicesOfDim_nodup ι d) w r

lemma exists_get_rel {K₁ K₂ : FinSimpComplex} {ι : SubcomplexInclusion K₁ K₂} {d : Nat}
    {s : List (Fin K₂.n)} (hs : s ∈ relSimplicesOfDim ι d) :
    ∃ r : Fin (relDimC ι d), (relSimplicesOfDim ι d).get r = s :=
  exists_get_of_mem hs

lemma subcomplex_downward_closed {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂)
    {s : List (Fin K₁.n)} (hs : s ∈ K₁.simplices) {t : List (Fin K₂.n)}
    (htne : t ≠ []) (hsub : isSublist t (s.map (Fin.cast ι.hn)) = true) :
    ∃ t' ∈ K₁.simplices, t'.map (Fin.cast ι.hn) = t := by
  have hmap_gen : ∀ u : List (Fin K₂.n), (u.map (Fin.cast ι.hn.symm)).map (Fin.cast ι.hn) = u := by
    intro u
    induction u with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, ih]
      congr 1
  have hmap : (t.map (Fin.cast ι.hn.symm)).map (Fin.cast ι.hn) = t := hmap_gen t
  have ht'ne : t.map (Fin.cast ι.hn.symm) ≠ [] := fun h => htne (by rw [← hmap, h]; rfl)
  have hsub' : isSublist (t.map (Fin.cast ι.hn.symm)) s = true := by
    rw [← map_cast_isSublist ι.hn (t.map (Fin.cast ι.hn.symm)) s, hmap]; exact hsub
  exact ⟨t.map (Fin.cast ι.hn.symm), K₁.downward_closed s hs _ ht'ne hsub', hmap⟩

lemma relSimplicesOfDim_mem_iff {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂)
    (d : Nat) (s : List (Fin K₂.n)) :
    s ∈ relSimplicesOfDim ι d ↔
      s ∈ simplicesOfDim K₂ d ∧ ∀ t ∈ K₁.simplices, t.map (Fin.cast ι.hn) ≠ s := by
  simp [relSimplicesOfDim, List.mem_filter, List.any_eq_true]

lemma mem_simplicesOfDim_split {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂)
    (d : Nat) {s : List (Fin K₂.n)} (hs : s ∈ simplicesOfDim K₂ d) :
    (∃ t ∈ simplicesOfDim K₁ d, t.map (Fin.cast ι.hn) = s) ∨ s ∈ relSimplicesOfDim ι d := by
  by_cases h : ∃ t ∈ K₁.simplices, t.map (Fin.cast ι.hn) = s
  · left
    obtain ⟨t, ht, rfl⟩ := h
    have hlen : t.length = d + 1 := by
      have := (simplicesOfDim_mem_iff K₂ d _).mp hs
      simpa using this.2
    exact ⟨t, (simplicesOfDim_mem_iff K₁ d t).mpr ⟨ht, hlen⟩, rfl⟩
  · right
    rw [relSimplicesOfDim_mem_iff]
    exact ⟨hs, fun t ht heq => h ⟨t, ht, heq⟩⟩

lemma rel_not_incl {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂)
    (d : Nat) {s : List (Fin K₂.n)} (hs : s ∈ relSimplicesOfDim ι d)
    {t : List (Fin K₁.n)} (ht : t ∈ K₁.simplices) : t.map (Fin.cast ι.hn) ≠ s :=
  ((relSimplicesOfDim_mem_iff ι d s).mp hs).2 t ht

def retrChainMap {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₂ d)) : F2Vec (dimC K₁ d) :=
  fun i => getBySimplex (simplicesOfDim K₂ d) v (((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn))

def projChainMap {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₂ d)) : F2Vec (relDimC ι d) :=
  fun r => getBySimplex (simplicesOfDim K₂ d) v ((relSimplicesOfDim ι d).get r)

def liftChainMap {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (w : F2Vec (relDimC ι d)) : F2Vec (dimC K₂ d) :=
  fun j => getBySimplex (relSimplicesOfDim ι d) w ((simplicesOfDim K₂ d).get j)

lemma inclChainMap_at_map {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) (i : Fin (dimC K₁ d)) (j : Fin (dimC K₂ d))
    (hj : (simplicesOfDim K₂ d).get j = ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn)) :
    inclChainMap ι d v j = v i := by
  dsimp only [inclChainMap]
  rw [foldXor_single (fun i' =>
      if ((simplicesOfDim K₁ d).get i').map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j
      then v i' else false) i (fun i' hi' => by
    have hne : ((simplicesOfDim K₁ d).get i').map (Fin.cast ι.hn) ≠ (simplicesOfDim K₂ d).get j := by
      rw [hj]
      intro heq
      exact hi' (get_inj_of_nodup (simplicesOfDim_nodup K₁ d) (map_cast_inj ι.hn heq))
    rw [if_neg (fun heq => hne (eq_of_beq heq))])]
  simp [hj]

lemma inclChainMap_at_rel {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) (j : Fin (dimC K₂ d))
    (hj : (simplicesOfDim K₂ d).get j ∈ relSimplicesOfDim ι d) :
    inclChainMap ι d v j = false := by
  dsimp only [inclChainMap]
  refine foldXor_eq_false_of_all_false _ (fun i => ?_)
  have hne := rel_not_incl ι d hj (get_mem_simplicesOfDim K₁ d i).1
  rw [if_neg (fun heq => hne (eq_of_beq heq))]

lemma retr_incl {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) : retrChainMap ι d (inclChainMap ι d v) = v := by
  funext i
  have hm := get_mem_simplicesOfDim K₁ d i
  have hm2 : ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) ∈ simplicesOfDim K₂ d := by
    rw [simplicesOfDim_mem_iff]
    exact ⟨ι.subset _ hm.1, by simpa using hm.2⟩
  obtain ⟨j, hj⟩ := exists_get_dim hm2
  simp only [retrChainMap, ← hj]
  rw [getBySimplex_get_dim]
  exact inclChainMap_at_map ι d v i j hj

lemma proj_lift {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (w : F2Vec (relDimC ι d)) : projChainMap ι d (liftChainMap ι d w) = w := by
  funext r
  have hr : (relSimplicesOfDim ι d).get r ∈ simplicesOfDim K₂ d :=
    ((relSimplicesOfDim_mem_iff ι d _).mp (List.get_mem _ r)).1
  obtain ⟨j, hj⟩ := exists_get_dim hr
  simp only [projChainMap, ← hj]
  rw [getBySimplex_get_dim]
  simp only [liftChainMap, hj]
  exact getBySimplex_get_rel w r

lemma proj_incl {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) : projChainMap ι d (inclChainMap ι d v) = vecZero (relDimC ι d) := by
  funext r
  have hrm := List.get_mem (relSimplicesOfDim ι d) r
  have hr := ((relSimplicesOfDim_mem_iff ι d _).mp hrm).1
  obtain ⟨j, hj⟩ := exists_get_dim hr
  simp only [projChainMap, vecZero, ← hj]
  rw [getBySimplex_get_dim]
  exact inclChainMap_at_rel ι d v j (hj.symm ▸ hrm)

lemma split_id {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₂ d)) :
    vecAdd (inclChainMap ι d (retrChainMap ι d v)) (liftChainMap ι d (projChainMap ι d v)) = v := by
  funext j
  simp only [vecAdd]
  rcases mem_simplicesOfDim_split ι d (List.get_mem (simplicesOfDim K₂ d) j) with
    ⟨t, ht, hteq⟩ | hrel
  · obtain ⟨i, hi⟩ := exists_get_dim ht
    rw [inclChainMap_at_map ι d _ i j (by rw [hi, hteq])]
    simp only [retrChainMap, hi, hteq]
    rw [getBySimplex_get_dim]
    have hnot : (simplicesOfDim K₂ d).get j ∉ relSimplicesOfDim ι d := fun hm =>
      rel_not_incl ι d hm ((simplicesOfDim_mem_iff K₁ d t).mp ht).1 hteq
    simp only [liftChainMap]
    rw [getBySimplex_not_mem_rel _ hnot, xor_false_right]
  · rw [inclChainMap_at_rel ι d _ j hrel, xor_false_left]
    obtain ⟨r, hr⟩ := exists_get_rel hrel
    simp only [liftChainMap, ← hr]
    rw [getBySimplex_get_rel]
    simp only [projChainMap, hr]
    exact getBySimplex_get_dim v j

lemma eq_incl_retr_of_proj_zero {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    {v : F2Vec (dimC K₂ d)} (hp : projChainMap ι d v = vecZero (relDimC ι d)) :
    v = inclChainMap ι d (retrChainMap ι d v) := by
  have h := split_id ι d v
  rw [hp] at h
  have hl : liftChainMap ι d (vecZero (relDimC ι d)) = vecZero (dimC K₂ d) := by
    funext j; exact getBySimplex_zero _ _
  rw [hl, vecAdd_zero_right] at h
  exact h.symm

lemma proj_zero {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat) :
    projChainMap ι d (vecZero (dimC K₂ d)) = vecZero (relDimC ι d) := by
  funext r; exact getBySimplex_zero _ _

lemma proj_add {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (u v : F2Vec (dimC K₂ d)) :
    projChainMap ι d (vecAdd u v) = vecAdd (projChainMap ι d u) (projChainMap ι d v) := by
  funext r; exact getBySimplex_add _ _ _ _

lemma incl_bdry {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ (d + 1))) :
    matMulVec (bdryMat K₂ d) (inclChainMap ι (d + 1) v) =
      inclChainMap ι d (matMulVec (bdryMat K₁ d) v) := by
  funext j
  rcases mem_simplicesOfDim_split ι d (List.get_mem (simplicesOfDim K₂ d) j) with
    ⟨t, ht, hteq⟩ | hrel
  · obtain ⟨i₀, hi₀⟩ := exists_get_dim ht
    rw [inclChainMap_at_map ι d _ i₀ j (by rw [hi₀, hteq])]
    simp only [matMulVec]
    symm
    have hmem_e : ∀ i' : Fin (dimC K₁ (d + 1)),
        ((simplicesOfDim K₁ (d + 1)).get i').map (Fin.cast ι.hn) ∈ simplicesOfDim K₂ (d + 1) :=
      fun i' => (simplicesOfDim_mem_iff K₂ (d + 1) _).mpr ⟨ι.subset _ (get_mem_simplicesOfDim K₁ (d + 1) i').1,
        by simpa using (get_mem_simplicesOfDim K₁ (d + 1) i').2⟩
    let e : Fin (dimC K₁ (d + 1)) → Fin (dimC K₂ (d + 1)) := fun i' =>
      Classical.choose (exists_get_dim (hmem_e i'))
    have he_spec : ∀ i', (simplicesOfDim K₂ (d + 1)).get (e i') =
        ((simplicesOfDim K₁ (d + 1)).get i').map (Fin.cast ι.hn) :=
      fun i' => Classical.choose_spec (exists_get_dim (hmem_e i'))
    exact foldXor_eq_of_bij _ _ e
      (fun a b hab => by
        have : ((simplicesOfDim K₁ (d + 1)).get a).map (Fin.cast ι.hn) =
            ((simplicesOfDim K₁ (d + 1)).get b).map (Fin.cast ι.hn) := by
          rw [← he_spec a, ← he_spec b, hab]
        exact get_inj_of_nodup (simplicesOfDim_nodup K₁ (d + 1)) (map_cast_inj ι.hn this))
      (fun j' hj' => by
        have hincl : inclChainMap ι (d + 1) v j' = true := (Bool.and_eq_true _ _).mp hj' |>.2
        rcases mem_simplicesOfDim_split ι (d + 1) (List.get_mem (simplicesOfDim K₂ (d + 1)) j') with
          ⟨s, hs, hseq⟩ | hrel'
        · obtain ⟨i', hi'⟩ := exists_get_dim hs
          refine ⟨i', get_inj_of_nodup (simplicesOfDim_nodup K₂ (d + 1)) ?_⟩
          rw [he_spec i', hi', hseq]
        · rw [inclChainMap_at_rel ι (d + 1) v j' hrel'] at hincl; cases hincl)
      (fun i' => by
        rw [inclChainMap_at_map ι (d + 1) v i' (e i') (he_spec i')]
        congr 1
        simp only [bdryMat, he_spec i', ← hteq, ← hi₀, map_cast_isSublist])
  · rw [inclChainMap_at_rel ι d _ j hrel]
    simp only [matMulVec]
    refine foldXor_eq_false_of_all_false _ (fun j' => ?_)
    rcases mem_simplicesOfDim_split ι (d + 1) (List.get_mem (simplicesOfDim K₂ (d + 1)) j') with
      ⟨s, hs, hseq⟩ | hrel'
    · have hsub_false : bdryMat K₂ d j j' = false := by
        simp only [bdryMat, ← hseq]
        cases hsub : isSublist ((simplicesOfDim K₂ d).get j) (s.map (Fin.cast ι.hn))
        · rfl
        · obtain ⟨t', ht', ht'eq⟩ := subcomplex_downward_closed ι
            ((simplicesOfDim_mem_iff K₁ (d + 1) s).mp hs).1
            (K₂.nonempty_sorted _ (get_mem_simplicesOfDim K₂ d j).1).1 hsub
          exact False.elim (rel_not_incl ι d hrel ht' ht'eq)
      rw [hsub_false]; rfl
    · rw [inclChainMap_at_rel ι (d + 1) v j' hrel', Bool.and_false]

lemma proj_bdry {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₂ (d + 1))) :
    projChainMap ι d (matMulVec (bdryMat K₂ d) v) =
      matMulVec (relBdryMat ι d) (projChainMap ι (d + 1) v) := by
  funext r
  have hrm := List.get_mem (relSimplicesOfDim ι d) r
  have hr2 := ((relSimplicesOfDim_mem_iff ι d _).mp hrm).1
  obtain ⟨j₀, hj₀⟩ := exists_get_dim hr2
  simp only [projChainMap, ← hj₀]
  rw [getBySimplex_get_dim]
  simp only [matMulVec]
  symm
  have hmem_e : ∀ r' : Fin (relDimC ι (d + 1)),
      (relSimplicesOfDim ι (d + 1)).get r' ∈ simplicesOfDim K₂ (d + 1) :=
    fun r' => ((relSimplicesOfDim_mem_iff ι (d + 1) _).mp (List.get_mem (relSimplicesOfDim ι (d + 1)) r')).1
  let e : Fin (relDimC ι (d + 1)) → Fin (dimC K₂ (d + 1)) := fun r' =>
    Classical.choose (exists_get_dim (hmem_e r'))
  have he_spec : ∀ r', (simplicesOfDim K₂ (d + 1)).get (e r') =
      (relSimplicesOfDim ι (d + 1)).get r' :=
    fun r' => Classical.choose_spec (exists_get_dim (hmem_e r'))
  exact foldXor_eq_of_bij _ _ e
    (fun a b hab => get_inj_of_nodup (relSimplicesOfDim_nodup ι (d + 1)) (by
      rw [← he_spec a, ← he_spec b, hab]))
    (fun j' hj' => by
      have hsub : bdryMat K₂ d j₀ j' = true := (Bool.and_eq_true _ _).mp hj' |>.1
      rcases mem_simplicesOfDim_split ι (d + 1) (List.get_mem (simplicesOfDim K₂ (d + 1)) j') with
        ⟨s, hs, hseq⟩ | hrel'
      · simp only [bdryMat, ← hseq, hj₀] at hsub
        obtain ⟨t', ht', ht'eq⟩ := subcomplex_downward_closed ι
          ((simplicesOfDim_mem_iff K₁ (d + 1) s).mp hs).1
          (K₂.nonempty_sorted _ (get_mem_simplicesOfDim K₂ d j₀).1 |> fun h => hj₀ ▸ h.1) hsub
        exact False.elim (rel_not_incl ι d hrm ht' ht'eq)
      · obtain ⟨r', hr'⟩ := exists_get_rel hrel'
        refine ⟨r', get_inj_of_nodup (simplicesOfDim_nodup K₂ (d + 1)) ?_⟩
        rw [he_spec r', hr'])
    (fun r' => by
      simp only [relBdryMat, bdryMat, projChainMap, he_spec r', hj₀]
      congr 1
      rw [← he_spec r']
      exact getBySimplex_get_dim v (e r'))

lemma incl_inj {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    {u v : F2Vec (dimC K₁ d)} (h : inclChainMap ι d u = inclChainMap ι d v) : u = v := by
  have := congrArg (retrChainMap ι d) h
  rwa [retr_incl, retr_incl] at this

lemma incl_isCycle {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (z : Cycle K₁ d) : IsCycle K₂ d (inclChainMap ι d z.1) := by
  cases d with
  | zero => trivial
  | succ k =>
    change matMulVec (bdryMat K₂ k) (inclChainMap ι (k + 1) z.1) = vecZero (dimC K₂ k)
    rw [incl_bdry, z.2, inclChainMap_zero]

lemma les_char (K₁ K₂ : FinSimpComplex) (ι : SubcomplexInclusion K₁ K₂) :
    (∀ d : Nat, InclInducesHomologyIso ι d) ↔ (∀ d : Nat, RelAcyclic ι d) := by
  constructor
  · intro hiso d r hr
    let c := liftChainMap ι d r
    have hpc : projChainMap ι d c = r := proj_lift ι d r
    cases d with
    | zero =>
      obtain ⟨z₁, w, hw⟩ := (hiso 0).2.2 ⟨c, trivial⟩
      refine ⟨projChainMap ι 1 w, ?_⟩
      rw [← proj_bdry, hw, proj_add, proj_incl, vecAdd_zero_right, hpc]
    | succ k =>
      have hpdc : projChainMap ι k (matMulVec (bdryMat K₂ k) c) = vecZero (relDimC ι k) := by
        rw [proj_bdry, hpc]; exact hr
      let u := retrChainMap ι k (matMulVec (bdryMat K₂ k) c)
      have hu_eq : matMulVec (bdryMat K₂ k) c = inclChainMap ι k u :=
        eq_incl_retr_of_proj_zero ι k hpdc
      have hu_cyc : IsCycle K₁ k u := by
        cases k with
        | zero => trivial
        | succ k' =>
          have h1 : inclChainMap ι k' (matMulVec (bdryMat K₁ k') u) = vecZero (dimC K₂ k') := by
            rw [← incl_bdry, ← hu_eq, bdryMat_sq_zero]
          exact incl_inj ι k' (by rwa [inclChainMap_zero])
      have hu_bdy2 : IsBoundary K₂ k (inclChainMap ι k u) := ⟨c, hu_eq⟩
      obtain ⟨x, hx⟩ := (hiso k).2.1 ⟨u, hu_cyc⟩ hu_bdy2
      let z₂ := vecAdd c (inclChainMap ι (k + 1) x)
      have hz₂_cyc : IsCycle K₂ (k + 1) z₂ := by
        change matMulVec (bdryMat K₂ k) (vecAdd c (inclChainMap ι (k + 1) x)) = vecZero (dimC K₂ k)
        rw [matMulVec_add, hu_eq, incl_bdry, hx, vecAdd_self]
      obtain ⟨z₁, w, hw⟩ := (hiso (k + 1)).2.2 ⟨z₂, hz₂_cyc⟩
      refine ⟨projChainMap ι (k + 2) w, ?_⟩
      rw [← proj_bdry, hw, proj_add, proj_add, proj_incl, proj_incl,
        vecAdd_zero_right, vecAdd_zero_right, hpc]
  · intro hacyc d
    refine ⟨incl_isCycle ι d, ?_, ?_⟩
    · intro z ⟨w, hw⟩
      have hpw : IsRelCycle ι (d + 1) (projChainMap ι (d + 1) w) := by
        change matMulVec (relBdryMat ι d) (projChainMap ι (d + 1) w) = vecZero (relDimC ι d)
        rw [← proj_bdry, hw, proj_incl]
      obtain ⟨r, hr⟩ := hacyc (d + 1) _ hpw
      let w' := vecAdd w (matMulVec (bdryMat K₂ (d + 1)) (liftChainMap ι (d + 2) r))
      have hpw' : projChainMap ι (d + 1) w' = vecZero (relDimC ι (d + 1)) := by
        rw [proj_add, proj_bdry, proj_lift, hr, vecAdd_self]
      have hw'_eq := eq_incl_retr_of_proj_zero ι (d + 1) hpw'
      refine ⟨retrChainMap ι (d + 1) w', incl_inj ι d ?_⟩
      rw [← incl_bdry, ← hw'_eq, matMulVec_add, bdryMat_sq_zero, vecAdd_zero_right, hw]
    · intro z₂
      have hpz : IsRelCycle ι d (projChainMap ι d z₂.1) := by
        cases d with
        | zero => trivial
        | succ k =>
          change matMulVec (relBdryMat ι k) (projChainMap ι (k + 1) z₂.1) = vecZero (relDimC ι k)
          rw [← proj_bdry, z₂.2, proj_zero]
      obtain ⟨r, hr⟩ := hacyc d _ hpz
      let z' := vecAdd z₂.1 (matMulVec (bdryMat K₂ d) (liftChainMap ι (d + 1) r))
      have hpz' : projChainMap ι d z' = vecZero (relDimC ι d) := by
        rw [proj_add, proj_bdry, proj_lift, hr, vecAdd_self]
      have hz'_eq := eq_incl_retr_of_proj_zero ι d hpz'
      have hz₁_cyc : IsCycle K₁ d (retrChainMap ι d z') := by
        cases d with
        | zero => trivial
        | succ k =>
          apply incl_inj ι k
          rw [← incl_bdry, ← hz'_eq, inclChainMap_zero, matMulVec_add, bdryMat_sq_zero,
            vecAdd_zero_right, z₂.2]
      refine ⟨⟨retrChainMap ι d z', hz₁_cyc⟩, liftChainMap ι (d + 1) r, ?_⟩
      rw [← hz'_eq]
      change matMulVec (bdryMat K₂ d) (liftChainMap ι (d + 1) r) =
        vecAdd z₂.1 (vecAdd z₂.1 (matMulVec (bdryMat K₂ d) (liftChainMap ι (d + 1) r)))
      rw [vecAdd_cancel_left]

lemma f2HomologyEquiv_of_inclIso {K₁ K₂ : FinSimpComplex} {ι : SubcomplexInclusion K₁ K₂} {d : Nat}
    (h : InclInducesHomologyIso ι d) : Nonempty (F2HomologyEquiv K₁ K₂ d) := by
  obtain ⟨hcyc, hinj, hsurj⟩ := h
  let f : Homology K₁ d → Homology K₂ d :=
    Quot.lift
      (fun z => Quot.mk (Homologous K₂ d) ⟨inclChainMap ι d z.1, hcyc z⟩)
      (by
        intro u v ⟨w, hw⟩
        apply Quot.sound
        refine ⟨inclChainMap ι (d + 1) w, ?_⟩
        change matMulVec (bdryMat K₂ d) (inclChainMap ι (d + 1) w) =
          vecAdd (inclChainMap ι d u.1) (inclChainMap ι d v.1)
        rw [incl_bdry, hw, inclChainMap_add])
  refine f2HomologyEquiv_of_bij f ?_ ?_ ?_ ?_
  · exact (quot_eq_iff_homologous K₂ d _ _).mpr (by
      change IsBoundary K₂ d (vecAdd (inclChainMap ι d (vecZero _)) (vecZero _))
      rw [inclChainMap_zero, vecAdd_self]
      exact isBoundary_zero K₂ d)
  · intro x y
    refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v => ?_))
    exact (quot_eq_iff_homologous K₂ d _ _).mpr (by
      change IsBoundary K₂ d (vecAdd (inclChainMap ι d (vecAdd u.1 v.1))
        (vecAdd (inclChainMap ι d u.1) (inclChainMap ι d v.1)))
      rw [inclChainMap_add, vecAdd_self]
      exact isBoundary_zero K₂ d)
  · intro x y hxy
    refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v huv => ?_)) hxy
    apply Quot.sound
    have h1 : IsBoundary K₂ d (vecAdd (inclChainMap ι d u.1) (inclChainMap ι d v.1)) :=
      (quot_eq_iff_homologous K₂ d _ _).mp huv
    rw [← inclChainMap_add] at h1
    exact hinj (cycleAdd K₁ d u v) h1
  · intro y
    refine Quot.inductionOn y (fun z₂ => ?_)
    obtain ⟨z₁, hz₁⟩ := hsurj z₂
    refine ⟨Quot.mk (Homologous K₁ d) z₁, ?_⟩
    exact (quot_eq_iff_homologous K₂ d _ _).mpr (isBoundary_symm hz₁)

/-! ### Part E: Complex isomorphism induced homology equiv -/

structure ComplexIso (K₁ K₂ : FinSimpComplex) where
  fwd : List (Fin K₁.n) → List (Fin K₂.n)
  bwd : List (Fin K₂.n) → List (Fin K₁.n)
  fwd_mem : ∀ s ∈ K₁.simplices, fwd s ∈ K₂.simplices
  bwd_mem : ∀ t ∈ K₂.simplices, bwd t ∈ K₁.simplices
  left_inv : ∀ s ∈ K₁.simplices, bwd (fwd s) = s
  right_inv : ∀ t ∈ K₂.simplices, fwd (bwd t) = t
  fwd_len : ∀ s ∈ K₁.simplices, (fwd s).length = s.length
  fwd_sub : ∀ s ∈ K₁.simplices, ∀ t ∈ K₁.simplices, isSublist (fwd s) (fwd t) = isSublist s t

def isoChainMap {K₁ K₂ : FinSimpComplex} (e : ComplexIso K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) : F2Vec (dimC K₂ d) :=
  fun j => getBySimplex (simplicesOfDim K₁ d) v (e.bwd ((simplicesOfDim K₂ d).get j))

lemma isoChainMap_at {K₁ K₂ : FinSimpComplex} (e : ComplexIso K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) (i : Fin (dimC K₁ d)) (j : Fin (dimC K₂ d))
    (h : (simplicesOfDim K₂ d).get j = e.fwd ((simplicesOfDim K₁ d).get i)) :
    isoChainMap e d v j = v i := by
  have hm := (get_mem_simplicesOfDim K₁ d i).1
  simp only [isoChainMap, h, e.left_inv _ hm]
  exact getBySimplex_get (simplicesOfDim_nodup K₁ d) v i

def iso_symm {K₁ K₂ : FinSimpComplex} (e : ComplexIso K₁ K₂) : ComplexIso K₂ K₁ where
  fwd := e.bwd
  bwd := e.fwd
  fwd_mem := e.bwd_mem
  bwd_mem := e.fwd_mem
  left_inv := e.right_inv
  right_inv := e.left_inv
  fwd_len := fun t ht => by
    have := e.fwd_len (e.bwd t) (e.bwd_mem t ht)
    rw [e.right_inv t ht] at this
    exact this.symm
  fwd_sub := fun s hs t ht => by
    have := e.fwd_sub (e.bwd s) (e.bwd_mem s hs) (e.bwd t) (e.bwd_mem t ht)
    rw [e.right_inv s hs, e.right_inv t ht] at this
    exact this.symm

lemma isoChainMap_zero {K₁ K₂ : FinSimpComplex} (e : ComplexIso K₁ K₂) (d : Nat) :
    isoChainMap e d (vecZero (dimC K₁ d)) = vecZero (dimC K₂ d) := by
  funext j; exact getBySimplex_zero _ _

lemma isoChainMap_add {K₁ K₂ : FinSimpComplex} (e : ComplexIso K₁ K₂) (d : Nat)
    (u v : F2Vec (dimC K₁ d)) :
    isoChainMap e d (vecAdd u v) = vecAdd (isoChainMap e d u) (isoChainMap e d v) := by
  funext j; exact getBySimplex_add _ _ _ _

lemma isoChainMap_comp {K₁ K₂ : FinSimpComplex} (e : ComplexIso K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) :
    isoChainMap (iso_symm e) d (isoChainMap e d v) = v := by
  funext i
  have hm := get_mem_simplicesOfDim K₁ d i
  have hm2 : e.fwd ((simplicesOfDim K₁ d).get i) ∈ simplicesOfDim K₂ d :=
    (simplicesOfDim_mem_iff K₂ d _).mpr ⟨e.fwd_mem _ hm.1, by rw [e.fwd_len _ hm.1, hm.2]⟩
  obtain ⟨j, hj⟩ := exists_get_dim hm2
  simp only [isoChainMap, iso_symm]
  rw [← hj, getBySimplex_get_dim]
  exact isoChainMap_at e d v i j hj

lemma isoChainMap_bdry {K₁ K₂ : FinSimpComplex} (e : ComplexIso K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ (d + 1))) :
    matMulVec (bdryMat K₂ d) (isoChainMap e (d + 1) v) =
      isoChainMap e d (matMulVec (bdryMat K₁ d) v) := by
  have bwd_len : ∀ t ∈ K₂.simplices, (e.bwd t).length = t.length :=
    fun t ht => (iso_symm e).fwd_len t ht
  funext j
  have hm := get_mem_simplicesOfDim K₂ d j
  have hm1 : e.bwd ((simplicesOfDim K₂ d).get j) ∈ simplicesOfDim K₁ d :=
    (simplicesOfDim_mem_iff K₁ d _).mpr ⟨e.bwd_mem _ hm.1, by rw [bwd_len _ hm.1, hm.2]⟩
  obtain ⟨i₀, hi₀⟩ := exists_get_dim hm1
  have hj_eq : (simplicesOfDim K₂ d).get j = e.fwd ((simplicesOfDim K₁ d).get i₀) := by
    rw [hi₀, e.right_inv _ hm.1]
  rw [isoChainMap_at e d _ i₀ j hj_eq]
  simp only [matMulVec]
  symm
  have hmem_f : ∀ i' : Fin (dimC K₁ (d + 1)),
      e.fwd ((simplicesOfDim K₁ (d + 1)).get i') ∈ simplicesOfDim K₂ (d + 1) :=
    fun i' => (simplicesOfDim_mem_iff K₂ (d + 1) _).mpr
      ⟨e.fwd_mem _ (get_mem_simplicesOfDim K₁ (d + 1) i').1,
        by rw [e.fwd_len _ (get_mem_simplicesOfDim K₁ (d + 1) i').1,
          (get_mem_simplicesOfDim K₁ (d + 1) i').2]⟩
  let fidx : Fin (dimC K₁ (d + 1)) → Fin (dimC K₂ (d + 1)) := fun i' =>
    Classical.choose (exists_get_dim (hmem_f i'))
  have hf_spec : ∀ i', (simplicesOfDim K₂ (d + 1)).get (fidx i') =
      e.fwd ((simplicesOfDim K₁ (d + 1)).get i') :=
    fun i' => Classical.choose_spec (exists_get_dim (hmem_f i'))
  exact foldXor_eq_of_bij _ _ fidx
    (fun a b hab => get_inj_of_nodup (simplicesOfDim_nodup K₁ (d + 1)) (by
      have ha := (get_mem_simplicesOfDim K₁ (d + 1) a).1
      have hb := (get_mem_simplicesOfDim K₁ (d + 1) b).1
      have := congrArg e.bwd ((hf_spec a).symm.trans (by rw [hab, hf_spec b]))
      rwa [e.left_inv _ ha, e.left_inv _ hb] at this))
    (fun j' _ => by
      have hm' := get_mem_simplicesOfDim K₂ (d + 1) j'
      have hm1' : e.bwd ((simplicesOfDim K₂ (d + 1)).get j') ∈ simplicesOfDim K₁ (d + 1) :=
        (simplicesOfDim_mem_iff K₁ (d + 1) _).mpr
          ⟨e.bwd_mem _ hm'.1, by rw [bwd_len _ hm'.1, hm'.2]⟩
      obtain ⟨i', hi'⟩ := exists_get_of_mem hm1'
      refine ⟨i', get_inj_of_nodup (simplicesOfDim_nodup K₂ (d + 1)) ?_⟩
      rw [hf_spec i', hi', e.right_inv _ hm'.1])
    (fun i' => by
      rw [isoChainMap_at e (d + 1) v i' (fidx i') (hf_spec i')]
      congr 1
      simp only [bdryMat, hf_spec i', hj_eq]
      exact (e.fwd_sub _ (get_mem_simplicesOfDim K₁ d i₀).1 _ (get_mem_simplicesOfDim K₁ (d + 1) i').1).symm)

lemma f2HomologyEquiv_of_iso {K₁ K₂ : FinSimpComplex} (e : ComplexIso K₁ K₂) (d : Nat) :
    Nonempty (F2HomologyEquiv K₁ K₂ d) := by
  have hcyc : ∀ (A B : FinSimpComplex) (e' : ComplexIso A B) (z : Cycle A d),
      IsCycle B d (isoChainMap e' d z.1) := by
    intro A B e' z
    cases d with
    | zero => trivial
    | succ k =>
      change matMulVec (bdryMat B k) (isoChainMap e' (k + 1) z.1) = vecZero (dimC B k)
      rw [isoChainMap_bdry, z.2, isoChainMap_zero]
  let f : Homology K₁ d → Homology K₂ d :=
    Quot.lift (fun z => Quot.mk (Homologous K₂ d) ⟨isoChainMap e d z.1, hcyc K₁ K₂ e z⟩)
      (by
        intro u v ⟨w, hw⟩
        apply Quot.sound
        refine ⟨isoChainMap e (d + 1) w, ?_⟩
        change matMulVec (bdryMat K₂ d) (isoChainMap e (d + 1) w) =
          vecAdd (isoChainMap e d u.1) (isoChainMap e d v.1)
        rw [isoChainMap_bdry, hw, isoChainMap_add])
  refine f2HomologyEquiv_of_bij f ?_ ?_ ?_ ?_
  · exact (quot_eq_iff_homologous K₂ d _ _).mpr (by
      change IsBoundary K₂ d (vecAdd (isoChainMap e d (vecZero _)) (vecZero _))
      rw [isoChainMap_zero, vecAdd_self]
      exact isBoundary_zero K₂ d)
  · intro x y
    refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v => ?_))
    exact (quot_eq_iff_homologous K₂ d _ _).mpr (by
      change IsBoundary K₂ d (vecAdd (isoChainMap e d (vecAdd u.1 v.1))
        (vecAdd (isoChainMap e d u.1) (isoChainMap e d v.1)))
      rw [isoChainMap_add, vecAdd_self]
      exact isBoundary_zero K₂ d)
  · intro x y hxy
    refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v huv => ?_)) hxy
    apply Quot.sound
    obtain ⟨w, hw⟩ := (quot_eq_iff_homologous K₂ d _ _).mp huv
    refine ⟨isoChainMap (iso_symm e) (d + 1) w, ?_⟩
    change matMulVec (bdryMat K₁ d) (isoChainMap (iso_symm e) (d + 1) w) = vecAdd u.1 v.1
    rw [isoChainMap_bdry, hw, isoChainMap_add, isoChainMap_comp, isoChainMap_comp]
  · intro y
    refine Quot.inductionOn y (fun z => ?_)
    refine ⟨Quot.mk (Homologous K₁ d) ⟨isoChainMap (iso_symm e) d z.1, hcyc K₂ K₁ (iso_symm e) z⟩, ?_⟩
    exact (quot_eq_iff_homologous K₂ d _ _).mpr (by
      change IsBoundary K₂ d (vecAdd (isoChainMap e d (isoChainMap (iso_symm e) d z.1)) z.1)
      have := isoChainMap_comp (iso_symm e) d z.1
      rw [show iso_symm (iso_symm e) = e from rfl] at this
      rw [this, vecAdd_self]
      exact isBoundary_zero K₂ d)

lemma iso_isF2Acyclic_iff {K₁ K₂ : FinSimpComplex} (e : ComplexIso K₁ K₂) :
    IsF2Acyclic K₁ ↔ IsF2Acyclic K₂ := by
  constructor
  · intro h d
    obtain ⟨e1⟩ := f2HomologyEquiv_of_iso (iso_symm e) d
    obtain ⟨e2⟩ := h d
    exact ⟨f2HomologyEquiv_trans e1 e2⟩
  · intro h d
    obtain ⟨e1⟩ := f2HomologyEquiv_of_iso e d
    obtain ⟨e2⟩ := h d
    exact ⟨f2HomologyEquiv_trans e1 e2⟩

/-! ### Part F: Augmentation, `delta0`, and acyclicity -/

def aug (K : FinSimpComplex) (v : F2Vec (dimC K 0)) : Bool := foldXor v

lemma aug_add (K : FinSimpComplex) (u v : F2Vec (dimC K 0)) :
    aug K (vecAdd u v) = xor (aug K u) (aug K v) :=
  foldXor_xor u v

lemma aug_bdry (K : FinSimpComplex) (w : F2Vec (dimC K 1)) :
    aug K (matMulVec (bdryMat K 0) w) = false := by
  change foldXor (fun i => foldXor (fun j => bdryMat K 0 i j && w j)) = false
  rw [foldXor_comm]
  refine foldXor_eq_false_of_all_false _ (fun j => ?_)
  rw [foldXor_and_right]
  have he := (get_mem_simplicesOfDim K 1 j).2
  have hes := get_sorted_simplicesOfDim K 1 j
  match h : (simplicesOfDim K 1).get j with
  | [a, b] =>
    have hlt : a.val < b.val := by rw [h] at hes; exact hes.1
    have hmem := (get_mem_simplicesOfDim K 1 j).1
    rw [h] at hmem
    have ha_mem : [a] ∈ simplicesOfDim K 0 :=
      (simplicesOfDim_mem_iff K 0 [a]).mpr
        ⟨K.downward_closed [a, b] hmem [a] (by simp) (by simp [isSublist]), rfl⟩
    have hb_mem : [b] ∈ simplicesOfDim K 0 :=
      (simplicesOfDim_mem_iff K 0 [b]).mpr
        ⟨K.downward_closed [a, b] hmem [b] (by simp) (by simp [isSublist]), rfl⟩
    obtain ⟨i₁, hi₁⟩ := exists_get_of_mem ha_mem
    obtain ⟨i₂, hi₂⟩ := exists_get_of_mem hb_mem
    have hne : i₁ ≠ i₂ := by
      intro heq
      have : [a] = [b] := by rw [← hi₁, ← hi₂, heq]
      exact Nat.ne_of_lt hlt (congrArg Fin.val (List.cons.inj this).1)
    have hp : foldXor (fun i => bdryMat K 0 i j) = xor (bdryMat K 0 i₁ j) (bdryMat K 0 i₂ j) := by
      refine foldXor_pair _ i₁ i₂ hne (fun i h1 h2 => ?_)
      simp only [bdryMat, h]
      cases hs : isSublist ((simplicesOfDim K 0).get i) [a, b]
      · rfl
      · have hlen0 := (get_mem_simplicesOfDim K 0 i).2
        match hg : (simplicesOfDim K 0).get i with
        | [c] =>
          rw [hg] at hs
          have hc := mem_of_isSublist hs List.mem_cons_self
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact False.elim (h1 (get_inj_of_nodup (simplicesOfDim_nodup K 0) (hg.trans hi₁.symm)))
          · rcases List.mem_cons.mp hc' with rfl | hc''
            · exact False.elim (h2 (get_inj_of_nodup (simplicesOfDim_nodup K 0) (hg.trans hi₂.symm)))
            · cases hc''
        | [] =>
          have : ([] : List (Fin K.n)).length = 1 := by rw [← hg]; exact hlen0
          cases this
        | a :: b :: t =>
          have : (a :: b :: t : List (Fin K.n)).length = 1 := by rw [← hg]; exact hlen0
          simp at this
    rw [hp]
    simp only [bdryMat, hi₁, hi₂, h]
    have hsub_a : isSublist [a] [a, b] = true := by simp [isSublist]
    have hsub_b : isSublist [b] [a, b] = true := by
      have hba : (b == a) = false := by
        cases h0 : (b == a)
        · rfl
        · exact False.elim (Nat.ne_of_lt hlt (congrArg Fin.val (eq_of_beq h0)).symm)
      simp [isSublist, hba]
    rw [hsub_a, hsub_b]; rfl
  | [] => rw [h] at he; cases he
  | [_] => rw [h] at he; cases he
  | _ :: _ :: _ :: _ => rw [h] at he; cases he

lemma delta0_dimC_succ (d : Nat) : dimC delta0 (d + 1) = 0 := by
  simp [dimC, simplicesOfDim, delta0]

lemma f2HomologyEquiv_delta0_of_aug {K : FinSimpComplex}
    (hsurj : ∃ v : F2Vec (dimC K 0), aug K v = true)
    (h0 : ∀ v : F2Vec (dimC K 0), aug K v = false → IsBoundary K 0 v)
    (hd : ∀ d : Nat, ∀ z : Cycle K (d + 1), IsBoundary K (d + 1) z.1) :
    IsF2Acyclic K := by
  intro d
  cases d with
  | zero =>
    let f : Homology K 0 → Homology delta0 0 :=
      Quot.lift (fun z => Quot.mk (Homologous delta0 0) ⟨fun _ => aug K z.1, trivial⟩)
        (by
          intro u v ⟨w, hw⟩
          apply Quot.sound
          refine ⟨vecZero (dimC delta0 1), ?_⟩
          funext i
          simp only [matMulVec, vecZero, vecAdd]
          rw [foldXor_eq_false_of_all_false _ (fun j => by simp)]
          have : aug K (vecAdd u.1 v.1) = false := by rw [← hw]; exact aug_bdry K w
          rw [aug_add] at this
          exact this.symm)
    refine f2HomologyEquiv_of_bij f ?_ ?_ ?_ ?_
    · exact (quot_eq_iff_homologous delta0 0 _ _).mpr (by
        refine ⟨vecZero _, ?_⟩
        funext i
        change foldXor _ = xor (foldXor (vecZero (dimC K 0))) false
        rw [show foldXor (vecZero (dimC K 0)) = false from foldXor_false _, xor_false_right]
        exact foldXor_eq_false_of_all_false _ (fun _ => by simp [vecZero]))
    · intro x y
      refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v => ?_))
      exact (quot_eq_iff_homologous delta0 0 _ _).mpr (by
        refine ⟨vecZero _, ?_⟩
        funext i
        change foldXor _ = xor (aug K (vecAdd u.1 v.1)) (xor (aug K u.1) (aug K v.1))
        rw [aug_add, xor_self_false]
        exact foldXor_eq_false_of_all_false _ (fun _ => by simp [vecZero]))
    · intro x y hxy
      refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v huv => ?_)) hxy
      apply Quot.sound
      obtain ⟨w, hw⟩ := (quot_eq_iff_homologous delta0 0 _ _).mp huv
      have h0eq : aug K (vecAdd u.1 v.1) = false := by
        rw [aug_add]
        have hi := congrFun hw ⟨0, Nat.zero_lt_one⟩
        have hfalse : matMulVec (bdryMat delta0 0) w ⟨0, Nat.zero_lt_one⟩ = false := by
          simp only [matMulVec]
          exact foldXor_eq_false_of_all_false _ (fun j => Fin.elim0 (delta0_dimC_succ 0 ▸ j))
        rw [hfalse] at hi
        exact hi.symm
      exact h0 _ h0eq
    · intro y
      refine Quot.inductionOn y (fun z => ?_)
      obtain ⟨v1, hv1⟩ := hsurj
      by_cases hz : z.1 ⟨0, Nat.zero_lt_one⟩ = true
      · refine ⟨Quot.mk (Homologous K 0) ⟨v1, trivial⟩, ?_⟩
        exact (quot_eq_iff_homologous delta0 0 _ _).mpr (by
          refine ⟨vecZero _, ?_⟩
          funext i
          have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
          subst this
          change foldXor _ = xor (aug K v1) (z.1 ⟨0, Nat.zero_lt_one⟩)
          rw [hv1, hz, xor_self_false]
          exact foldXor_eq_false_of_all_false _ (fun _ => by simp [vecZero]))
      · have hzf : z.1 ⟨0, Nat.zero_lt_one⟩ = false := by cases h : z.1 ⟨0, Nat.zero_lt_one⟩ <;> simp_all
        refine ⟨Quot.mk (Homologous K 0) (cycleZero K 0), ?_⟩
        exact (quot_eq_iff_homologous delta0 0 _ _).mpr (by
          refine ⟨vecZero _, ?_⟩
          funext i
          have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
          subst this
          change foldXor _ = xor (aug K (vecZero (dimC K 0))) (z.1 ⟨0, Nat.zero_lt_one⟩)
          rw [hzf]; simp [aug, vecZero, foldXor_false]
          exact foldXor_eq_false_of_all_false _ (fun _ => by simp [vecZero]))
  | succ k =>
    let f : Homology K (k + 1) → Homology delta0 (k + 1) := fun _ => homZero delta0 (k + 1)
    have hall0 : ∀ y : Homology delta0 (k + 1), y = homZero delta0 (k + 1) := by
      intro y
      refine Quot.inductionOn y (fun z => ?_)
      exact (quot_eq_iff_homologous delta0 (k + 1) _ _).mpr (by
        refine ⟨vecZero _, ?_⟩
        funext i; exact Fin.elim0 (delta0_dimC_succ k ▸ i))
    refine f2HomologyEquiv_of_bij f rfl
      (fun _ _ => (hall0 _).symm)
      (fun x y _ => by
        refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v => ?_))
        exact (quot_eq_iff_homologous K (k + 1) u v).mpr (isBoundary_add (hd k u) (hd k v)))
      (fun y => ⟨homZero K (k + 1), (hall0 y).symm⟩)

lemma aug_iff_boundary_of_acyclic {K : FinSimpComplex} (hK : IsF2Acyclic K) :
    (∃ v : F2Vec (dimC K 0), aug K v = true) ∧
    (∀ v : F2Vec (dimC K 0), aug K v = false → IsBoundary K 0 v) ∧
    (∀ d : Nat, ∀ z : Cycle K (d + 1), IsBoundary K (d + 1) z.1) := by
  have hneq : ∃ v : F2Vec (dimC K 0), ¬ IsBoundary K 0 v := by
    obtain ⟨e⟩ := hK 0
    apply Classical.byContradiction
    intro hall
    have hzero : ∀ x : Homology K 0, x = homZero K 0 := by
      intro x
      refine Quot.inductionOn x (fun z => ?_)
      apply (quot_eq_iff_homologous K 0 z (cycleZero K 0)).mpr
      simp only [Homologous, cycleZero, vecAdd_zero_right]
      exact Classical.byContradiction (fun hn => hall ⟨z.1, hn⟩)
    let one : Homology delta0 0 := Quot.mk (Homologous delta0 0) ⟨fun _ => true, trivial⟩
    have h1 : e.toFun (e.invFun one) = one := e.right_inv one
    rw [hzero (e.invFun one), e.map_zero] at h1
    obtain ⟨w, hw⟩ := (quot_eq_iff_homologous delta0 0 _ _).mp h1
    have h0 := congrFun hw ⟨0, Nat.zero_lt_one⟩
    have hfalse : matMulVec (bdryMat delta0 0) w ⟨0, Nat.zero_lt_one⟩ = false := by
      simp only [matMulVec]
      exact foldXor_eq_false_of_all_false _ (fun j => Fin.elim0 (delta0_dimC_succ 0 ▸ j))
    rw [hfalse] at h0
    simp [vecAdd, cycleZero, vecZero] at h0
  have hsurj : ∃ v : F2Vec (dimC K 0), aug K v = true := by
    apply Classical.byContradiction
    intro hno
    have h0 : ∀ v : F2Vec (dimC K 0), aug K v = false := fun v => by
      cases hv : aug K v
      · rfl
      · exact False.elim (hno ⟨v, hv⟩)
    obtain ⟨v0, hv0⟩ := hneq
    have hdim0 : dimC K 0 = 0 := by
      apply Classical.byContradiction
      intro hpos
      have hj : 0 < dimC K 0 := Nat.pos_of_ne_zero hpos
      let e0 : F2Vec (dimC K 0) := fun i => i == ⟨0, hj⟩
      have he0 : aug K e0 = true := by
        simp only [aug]
        rw [foldXor_single e0 ⟨0, hj⟩ (fun i hi => by simp [e0, hi])]
        simp [e0]
      rw [h0 e0] at he0; cases he0
    exact hv0 (by
      have : v0 = vecZero (dimC K 0) := funext (fun i => Fin.elim0 (hdim0 ▸ i))
      rw [this]; exact isBoundary_zero K 0)
  have h0bdy : ∀ v : F2Vec (dimC K 0), aug K v = false → IsBoundary K 0 v := by
    obtain ⟨e⟩ := hK 0
    have htwo : ∀ y : Homology delta0 0, y = homZero delta0 0 ∨
        y = Quot.mk (Homologous delta0 0) ⟨fun _ => true, trivial⟩ := by
      intro y
      refine Quot.inductionOn y (fun z => ?_)
      cases h : z.1 ⟨0, Nat.zero_lt_one⟩
      · left
        exact (quot_eq_iff_homologous delta0 0 _ _).mpr (by
          refine ⟨vecZero _, ?_⟩
          funext i
          have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
          subst this
          simp [matMulVec, vecAdd, cycleZero, vecZero, h]
          exact foldXor_eq_false_of_all_false _ (fun j => Fin.elim0 (delta0_dimC_succ 0 ▸ j)))
      · right
        exact (quot_eq_iff_homologous delta0 0 _ _).mpr (by
          refine ⟨vecZero _, ?_⟩
          funext i
          have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
          subst this
          simp [matMulVec, vecAdd, vecZero, h]
          exact foldXor_eq_false_of_all_false _ (fun j => Fin.elim0 (delta0_dimC_succ 0 ▸ j)))
    have huniq : ∀ u v : F2Vec (dimC K 0), ¬ IsBoundary K 0 u → ¬ IsBoundary K 0 v →
        IsBoundary K 0 (vecAdd u v) := by
      intro u v hu hv
      let qu : Homology K 0 := Quot.mk (Homologous K 0) ⟨u, trivial⟩
      let qv : Homology K 0 := Quot.mk (Homologous K 0) ⟨v, trivial⟩
      have heu : e.toFun qu ≠ homZero delta0 0 := by
        intro h
        rw [← e.map_zero] at h
        have h' := congrArg e.invFun h
        rw [e.left_inv qu, e.left_inv (homZero K 0)] at h'
        have := (quot_eq_iff_homologous K 0 _ _).mp h'
        simp only [Homologous, cycleZero, vecAdd_zero_right] at this
        exact hu this
      have hev : e.toFun qv ≠ homZero delta0 0 := by
        intro h
        rw [← e.map_zero] at h
        have h' := congrArg e.invFun h
        rw [e.left_inv qv, e.left_inv (homZero K 0)] at h'
        have := (quot_eq_iff_homologous K 0 _ _).mp h'
        simp only [Homologous, cycleZero, vecAdd_zero_right] at this
        exact hv this
      have h1 := (htwo (e.toFun qu)).resolve_left heu
      have h2 := (htwo (e.toFun qv)).resolve_left hev
      have h' := congrArg e.invFun (h1.trans h2.symm)
      rw [e.left_inv qu, e.left_inv qv] at h'
      exact (quot_eq_iff_homologous K 0 _ _).mp h'
    obtain ⟨u0, hu0⟩ := hneq
    have hau0 : aug K u0 = true := by
      apply Classical.byContradiction
      intro hnot
      have hf : aug K u0 = false := by cases h : aug K u0 <;> simp_all
      obtain ⟨va, hva⟩ := hsurj
      have hv1_nb : ¬ IsBoundary K 0 va := by
        intro ⟨w, hw⟩; rw [← hw, aug_bdry] at hva; cases hva
      have hadd_b := huniq u0 va hu0 hv1_nb
      obtain ⟨w, hw⟩ := hadd_b
      have haug := congrArg (aug K) hw
      rw [aug_bdry, aug_add, hf, hva] at haug
      cases haug
    intro v hv
    apply Classical.byContradiction
    intro hnb
    have hadd_b := huniq v u0 hnb hu0
    obtain ⟨w, hw⟩ := hadd_b
    have haug := congrArg (aug K) hw
    rw [aug_bdry, aug_add, hv, hau0] at haug
    cases haug
  have hdbdy : ∀ d : Nat, ∀ z : Cycle K (d + 1), IsBoundary K (d + 1) z.1 := by
    intro d z
    obtain ⟨e⟩ := hK (d + 1)
    let qz : Homology K (d + 1) := Quot.mk (Homologous K (d + 1)) z
    have h0 : e.toFun qz = homZero delta0 (d + 1) := by
      generalize e.toFun qz = y
      refine Quot.inductionOn y (fun z' => ?_)
      exact (quot_eq_iff_homologous delta0 (d + 1) z' (cycleZero delta0 (d + 1))).mpr
        ⟨vecZero _, funext (fun i => Fin.elim0 (delta0_dimC_succ d ▸ i))⟩
    rw [← e.map_zero] at h0
    have h' := congrArg e.invFun h0
    rw [e.left_inv qz, e.left_inv (homZero K (d + 1))] at h'
    have := (quot_eq_iff_homologous K (d + 1) _ _).mp h'
    simpa [Homologous, cycleZero, vecAdd_zero_right] using this
  exact ⟨hsurj, h0bdy, hdbdy⟩

/-! ### Part G: Cone complex acyclicity and Part (4) -/

def coneApex (K : FinSimpComplex) : Fin (K.n + 1) := ⟨K.n, Nat.lt_succ_self K.n⟩

lemma apex_not_mem_map_castSucc (K : FinSimpComplex) (s : List (Fin K.n)) :
    coneApex K ∉ s.map Fin.castSucc := by
  intro h
  induction s with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with h1 | h2
    · exact Nat.ne_of_lt a.isLt (congrArg Fin.val h1).symm
    · exact ih h2

lemma map_castSucc_inj' {n : Nat} {s₁ s₂ : List (Fin n)}
    (h : s₁.map Fin.castSucc = s₂.map Fin.castSucc) : s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases s₂ with
    | nil => simp at h
    | cons b bs =>
      have ⟨h1, h2⟩ := List.cons.inj h
      exact congrArg₂ List.cons (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) h1)) (ih h2)

lemma cone_simplex_cases (K : FinSimpComplex) {s : List (Fin (K.n + 1))}
    (hs : s ∈ (coneComplex K).simplices) :
    (∃ t ∈ K.simplices, s = t.map Fin.castSucc) ∨
    s = [coneApex K] ∨
    (∃ t ∈ K.simplices, s = t.map Fin.castSucc ++ [coneApex K]) := by
  have hs' : s ∈ K.simplices.map (fun t => t.map Fin.castSucc) ++ [[coneApex K]] ++
      K.simplices.map (fun t => t.map Fin.castSucc ++ [coneApex K]) := hs
  rw [List.mem_append, List.mem_append] at hs'
  rcases hs' with (h1 | h2) | h3
  · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩
    exact Or.inl ⟨t, ht, rfl⟩
  · simp only [List.mem_singleton] at h2
    exact Or.inr (Or.inl h2)
  · rcases List.mem_map.mp h3 with ⟨t, ht, rfl⟩
    exact Or.inr (Or.inr ⟨t, ht, rfl⟩)

lemma cone_mem_base (K : FinSimpComplex) {t : List (Fin K.n)} (ht : t ∈ K.simplices) :
    t.map Fin.castSucc ∈ (coneComplex K).simplices := by
  change _ ∈ _ ++ _ ++ _
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))

lemma cone_mem_apex (K : FinSimpComplex) : [coneApex K] ∈ (coneComplex K).simplices := by
  change _ ∈ _ ++ _ ++ _
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

lemma cone_mem_join (K : FinSimpComplex) {t : List (Fin K.n)} (ht : t ∈ K.simplices) :
    t.map Fin.castSucc ++ [coneApex K] ∈ (coneComplex K).simplices := by
  change _ ∈ _ ++ _ ++ _
  exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

lemma cone_isSublist_base_join (K : FinSimpComplex) (t₁ t₂ : List (Fin K.n)) :
    isSublist (t₁.map Fin.castSucc) (t₂.map Fin.castSucc ++ [coneApex K]) =
      isSublist (t₁.map Fin.castSucc) (t₂.map Fin.castSucc) := by
  induction t₁ generalizing t₂ with
  | nil => simp [isSublist]
  | cons a as ih =>
    induction t₂ with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.map_cons, isSublist]
      have hne : (a.castSucc == coneApex K) = false := by
        cases h : (a.castSucc == coneApex K)
        · rfl
        · exact False.elim (Nat.ne_of_lt a.isLt (congrArg Fin.val (eq_of_beq h)))
      rw [hne]; rfl
    | cons b bs ih2 =>
      simp only [List.map_cons, List.cons_append, isSublist]
      cases hab : (a.castSucc == b.castSucc)
      · exact ih2
      · exact ih bs

lemma cone_isSublist_join_join (K : FinSimpComplex) (t₁ t₂ : List (Fin K.n)) :
    isSublist (t₁.map Fin.castSucc ++ [coneApex K]) (t₂.map Fin.castSucc ++ [coneApex K]) =
      isSublist (t₁.map Fin.castSucc) (t₂.map Fin.castSucc) := by
  induction t₁ generalizing t₂ with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    induction t₂ with
    | nil => simp [isSublist]
    | cons b bs ih2 =>
      simp only [List.map_cons, List.cons_append, isSublist]
      have hne : (coneApex K == b.castSucc) = false := by
        cases h : (coneApex K == b.castSucc)
        · rfl
        · exact False.elim (Nat.ne_of_lt b.isLt (congrArg Fin.val (eq_of_beq h)).symm)
      rw [hne]; exact ih2.trans (by simp [isSublist])
  | cons a as ih =>
    induction t₂ with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, isSublist]
      have hne : (a.castSucc == coneApex K) = false := by
        cases h : (a.castSucc == coneApex K)
        · rfl
        · exact False.elim (Nat.ne_of_lt a.isLt (congrArg Fin.val (eq_of_beq h)))
      rw [hne]; rfl
    | cons b bs ih2 =>
      simp only [List.map_cons, List.cons_append, isSublist]
      cases hab : (a.castSucc == b.castSucc)
      · exact ih2
      · exact ih bs

lemma cone_isSublist_join_base (K : FinSimpComplex) (t₁ t₂ : List (Fin K.n)) :
    isSublist (t₁.map Fin.castSucc ++ [coneApex K]) (t₂.map Fin.castSucc) = false := by
  cases h : isSublist (t₁.map Fin.castSucc ++ [coneApex K]) (t₂.map Fin.castSucc)
  · rfl
  · exact False.elim (apex_not_mem_map_castSucc K t₂
      (mem_of_isSublist h (List.mem_append_right _ List.mem_cons_self)))

lemma cone_isSublist_apex_base (K : FinSimpComplex) (t : List (Fin K.n)) :
    isSublist [coneApex K] (t.map Fin.castSucc) = false := by
  cases h : isSublist [coneApex K] (t.map Fin.castSucc)
  · rfl
  · exact False.elim (apex_not_mem_map_castSucc K t (mem_of_isSublist h List.mem_cons_self))

lemma cone_isSublist_apex_join (K : FinSimpComplex) (t : List (Fin K.n)) :
    isSublist [coneApex K] (t.map Fin.castSucc ++ [coneApex K]) = true := by
  have := cone_isSublist_join_join K [] t
  simp only [List.map_nil, List.nil_append, isSublist] at this
  exact this

def coneH (K : FinSimpComplex) (d : Nat) (v : F2Vec (dimC (coneComplex K) d)) :
    F2Vec (dimC (coneComplex K) (d + 1)) :=
  fun j =>
    let s := (simplicesOfDim (coneComplex K) (d + 1)).get j
    if s.contains (coneApex K)
    then getBySimplex (simplicesOfDim (coneComplex K) d) v (s.erase (coneApex K))
    else false

lemma erase_apex_append (K : FinSimpComplex) (t : List (Fin K.n)) :
    (t.map Fin.castSucc ++ [coneApex K]).erase (coneApex K) = t.map Fin.castSucc := by
  rw [List.erase_append_right _ (apex_not_mem_map_castSucc K t)]
  simp

lemma cone_contains_base (K : FinSimpComplex) (u : List (Fin K.n)) :
    (u.map Fin.castSucc).contains (coneApex K) = false := by
  cases h : (u.map Fin.castSucc).contains (coneApex K)
  · rfl
  · exact False.elim (apex_not_mem_map_castSucc K u (List.contains_iff_mem.mp h))

lemma cone_contains_join (K : FinSimpComplex) (u : List (Fin K.n)) :
    (u.map Fin.castSucc ++ [coneApex K]).contains (coneApex K) = true :=
  List.contains_iff_mem.mpr (List.mem_append_right _ List.mem_cons_self)

lemma cone_sorted_of_join (K : FinSimpComplex) {u : List (Fin K.n)}
    (hs : IsStrictlySorted (u.map Fin.castSucc ++ [coneApex K])) :
    IsStrictlySorted (u.map Fin.castSucc) := by
  have her := isStrictlySorted_erase hs (coneApex K)
  rwa [erase_apex_append K u] at her

lemma coneH_at_base (K : FinSimpComplex) (d : Nat) (v : F2Vec (dimC (coneComplex K) d))
    (j : Fin (dimC (coneComplex K) (d + 1))) {t : List (Fin K.n)}
    (hj : (simplicesOfDim (coneComplex K) (d + 1)).get j = t.map Fin.castSucc) :
    coneH K d v j = false := by
  dsimp only [coneH]
  rw [hj]
  have hn : (t.map Fin.castSucc).contains (coneApex K) = false := by
    cases h : (t.map Fin.castSucc).contains (coneApex K)
    · rfl
    · exact False.elim (apex_not_mem_map_castSucc K t (List.contains_iff_mem.mp h))
  change (if (t.map Fin.castSucc).contains (coneApex K) = true then _ else false) = false
  rw [hn]; rfl

lemma coneH_at_join (K : FinSimpComplex) (d : Nat) (v : F2Vec (dimC (coneComplex K) d))
    (j : Fin (dimC (coneComplex K) (d + 1))) {t : List (Fin K.n)}
    (hj : (simplicesOfDim (coneComplex K) (d + 1)).get j = t.map Fin.castSucc ++ [coneApex K])
    (i : Fin (dimC (coneComplex K) d))
    (hi : (simplicesOfDim (coneComplex K) d).get i = t.map Fin.castSucc) :
    coneH K d v j = v i := by
  dsimp only [coneH]
  rw [hj]
  have hc : (t.map Fin.castSucc ++ [coneApex K]).contains (coneApex K) = true :=
    List.contains_iff_mem.mpr (List.mem_append_right _ List.mem_cons_self)
  change (if (t.map Fin.castSucc ++ [coneApex K]).contains (coneApex K) = true
    then getBySimplex (simplicesOfDim (coneComplex K) d) v
      ((t.map Fin.castSucc ++ [coneApex K]).erase (coneApex K))
    else false) = v i
  rw [hc, if_pos rfl, erase_apex_append, ← hi]
  exact getBySimplex_get_dim v i

lemma foldXor_eq_of_partial_bij {m n : Nat} (f : Fin m → Bool) (g : Fin n → Bool)
    (R : Fin m → Fin n → Prop)
    (huniqL : ∀ i j₁ j₂, R i j₁ → R i j₂ → j₁ = j₂)
    (huniqR : ∀ i₁ i₂ j, R i₁ j → R i₂ j → i₁ = i₂)
    (hL : ∀ i, f i = true → ∃ j, R i j)
    (hR : ∀ j, g j = true → ∃ i, R i j)
    (heq : ∀ i j, R i j → f i = g j) :
    foldXor f = foldXor g := by
  classical
  induction m generalizing n with
  | zero =>
    simp only [foldXor]
    symm
    refine foldXor_eq_false_of_all_false g (fun j => ?_)
    cases hgj : g j with
    | false => rfl
    | true => obtain ⟨i, _⟩ := hR j hgj; exact i.elim0
  | succ m ih =>
    simp only [foldXor]
    by_cases h0 : ∃ j₀, R 0 j₀
    · obtain ⟨j₀, hj₀⟩ := h0
      let g' : Fin n → Bool := fun j => if j = j₀ then false else g j
      have hsplit : ∀ j, g j = xor (if j = j₀ then f 0 else false) (g' j) := by
        intro j
        by_cases hj : j = j₀
        · subst hj; simp [g', heq 0 j hj₀]
        · simp [g', hj]
      rw [foldXor_congr hsplit, foldXor_xor]
      rw [foldXor_single (fun j => if j = j₀ then f 0 else false) j₀ (fun j hj => by simp [hj])]
      simp only [↓reduceIte]
      congr 1
      exact ih (fun i => f i.succ) g' (fun i j => R i.succ j)
        (fun i j₁ j₂ h1 h2 => huniqL i.succ j₁ j₂ h1 h2)
        (fun i₁ i₂ j h1 h2 => Fin.succ_inj.mp (huniqR i₁.succ i₂.succ j h1 h2))
        (fun i hi => hL i.succ hi)
        (fun j hgj => by
          by_cases hj : j = j₀
          · simp [g', hj] at hgj
          · simp [g', hj] at hgj
            obtain ⟨i, hi⟩ := hR j hgj
            cases i using Fin.cases with
            | zero => exact False.elim (hj (huniqL 0 j j₀ hi hj₀))
            | succ k => exact ⟨k, hi⟩)
        (fun i j hij => by
          have hj : j ≠ j₀ := fun heqj => Fin.succ_ne_zero i (huniqR i.succ 0 j₀ (heqj ▸ hij) hj₀)
          simp only [g', hj, ↓reduceIte]
          exact heq i.succ j hij)
    · have hf0 : f ⟨0, Nat.zero_lt_succ _⟩ = false := by
        cases h : f 0
        · exact h
        · exact False.elim (h0 (hL 0 h))
      rw [hf0, xor_false_left]
      exact ih (fun i => f i.succ) g (fun i j => R i.succ j)
        (fun i j₁ j₂ h1 h2 => huniqL i.succ j₁ j₂ h1 h2)
        (fun i₁ i₂ j h1 h2 => Fin.succ_inj.mp (huniqR i₁.succ i₂.succ j h1 h2))
        (fun i hi => hL i.succ hi)
        (fun j hgj => by
          obtain ⟨i, hi⟩ := hR j hgj
          cases i using Fin.cases with
          | zero => exact False.elim (h0 ⟨j, hi⟩)
          | succ k => exact ⟨k, hi⟩)
        (fun i j hij => heq i.succ j hij)

lemma cone_join_sum_eq_base_sum_ok (K : FinSimpComplex) (d : Nat)
    (v : F2Vec (dimC (coneComplex K) (d + 1))) (t : List (Fin K.n)) :
    foldXor (fun k : Fin (dimC (coneComplex K) (d + 2)) =>
      isSublist (t.map Fin.castSucc) ((simplicesOfDim (coneComplex K) (d + 2)).get k) &&
      coneH K (d + 1) v k) =
    foldXor (fun m : Fin (dimC (coneComplex K) (d + 1)) =>
      if ((simplicesOfDim (coneComplex K) (d + 1)).get m).contains (coneApex K)
      then false
      else isSublist (t.map Fin.castSucc) ((simplicesOfDim (coneComplex K) (d + 1)).get m) && v m) := by
  let R : Fin (dimC (coneComplex K) (d + 2)) → Fin (dimC (coneComplex K) (d + 1)) → Prop :=
    fun k m => ∃ u ∈ K.simplices,
      (simplicesOfDim (coneComplex K) (d + 2)).get k = u.map Fin.castSucc ++ [coneApex K] ∧
      (simplicesOfDim (coneComplex K) (d + 1)).get m = u.map Fin.castSucc
  refine foldXor_eq_of_partial_bij _ _ R ?_ ?_ ?_ ?_ ?_
  · rintro k m₁ m₂ ⟨u₁, _, hk1, hm1⟩ ⟨u₂, _, hk2, hm2⟩
    have heq := map_castSucc_inj' (List.append_inj_left' (hk1.symm.trans hk2) rfl)
    exact get_inj_of_nodup (simplicesOfDim_nodup (coneComplex K) (d + 1)) (by rw [hm1, hm2, heq])
  · rintro k₁ k₂ m ⟨u₁, _, hk1, hm1⟩ ⟨u₂, _, hk2, hm2⟩
    have heq := map_castSucc_inj' (hm1.symm.trans hm2)
    exact get_inj_of_nodup (simplicesOfDim_nodup (coneComplex K) (d + 2)) (by rw [hk1, hk2, heq])
  · intro k hk
    have hch : coneH K (d + 1) v k = true := (Bool.and_eq_true _ _).mp hk |>.2
    have hkm := get_mem_simplicesOfDim (coneComplex K) (d + 2) k
    rcases cone_simplex_cases K hkm.1 with ⟨u, _, hueq⟩ | hapex | ⟨u, hu, hueq⟩
    · rw [coneH_at_base K (d + 1) v k hueq] at hch; cases hch
    · rw [hapex] at hkm; cases hkm.2
    · have hmem : u.map Fin.castSucc ∈ simplicesOfDim (coneComplex K) (d + 1) :=
        (simplicesOfDim_mem_iff _ _ _).mpr ⟨cone_mem_base K hu, by
          have h1 := hkm.2; rw [hueq] at h1
          change (u.map Fin.castSucc ++ [coneApex K]).length = d + 3 at h1
          change (u.map Fin.castSucc).length = d + 2
          simp only [List.length_append, List.length_map, List.length_singleton] at h1 ⊢
          omega⟩
      obtain ⟨m, hm⟩ := exists_get_dim hmem
      exact ⟨m, u, hu, hueq, hm⟩
  · intro m hm
    have hmm := get_mem_simplicesOfDim (coneComplex K) (d + 1) m
    rcases cone_simplex_cases K hmm.1 with ⟨u, hu, hueq⟩ | hapex | ⟨u, _, hueq⟩
    · have hmem : u.map Fin.castSucc ++ [coneApex K] ∈ simplicesOfDim (coneComplex K) (d + 2) :=
        (simplicesOfDim_mem_iff _ _ _).mpr ⟨cone_mem_join K hu, by
          have h1 := hmm.2; rw [hueq] at h1
          change (u.map Fin.castSucc).length = d + 2 at h1
          change (u.map Fin.castSucc ++ [coneApex K]).length = d + 3
          simp only [List.length_append, List.length_map, List.length_singleton] at h1 ⊢
          omega⟩
      obtain ⟨k, hk⟩ := exists_get_dim hmem
      exact ⟨k, u, hu, hk, hueq⟩
    · rw [hapex] at hmm; cases hmm.2
    · rw [hueq] at hm
      have hbad : (if (u.map Fin.castSucc ++ [coneApex K]).contains (coneApex K) = true
        then false else isSublist (t.map Fin.castSucc) (u.map Fin.castSucc ++ [coneApex K]) && v m) = false := by
        exact if_pos (cone_contains_join K u)
      exact False.elim (Bool.false_ne_true (hbad.symm.trans hm))
  · rintro k m ⟨u, _, hk, hm⟩
    rw [coneH_at_join K (d + 1) v k hk m hm, hk, hm]
    dsimp only [coneComplex]
    rw [cone_isSublist_base_join]
    have hif : (if (u.map Fin.castSucc).contains (coneApex K) = true
      then false else isSublist (t.map Fin.castSucc) (u.map Fin.castSucc) && v m) =
      (isSublist (t.map Fin.castSucc) (u.map Fin.castSucc) && v m) :=
      if_neg (fun h => Bool.false_ne_true ((cone_contains_base K u).symm.trans h))
    exact hif.symm

lemma coneH_homotopy_succ (K : FinSimpComplex) (d : Nat) (v : F2Vec (dimC (coneComplex K) (d + 1))) :
    vecAdd (matMulVec (bdryMat (coneComplex K) (d + 1)) (coneH K (d + 1) v))
      (coneH K d (matMulVec (bdryMat (coneComplex K) d) v)) = v := by
  funext j
  simp only [vecAdd]
  have hjm := get_mem_simplicesOfDim (coneComplex K) (d + 1) j
  rcases cone_simplex_cases K hjm.1 with ⟨t, ht, hteq⟩ | hapex | ⟨t, ht, hteq⟩
  · -- Case 1: j is a base simplex t.map Fin.castSucc
    rw [coneH_at_base K d _ j hteq, xor_false_right]
    have hjoin_mem : t.map Fin.castSucc ++ [coneApex K] ∈ simplicesOfDim (coneComplex K) (d + 2) :=
      (simplicesOfDim_mem_iff _ _ _).mpr ⟨cone_mem_join K ht, by
        have h1 := hjm.2; rw [hteq] at h1
        change (t.map Fin.castSucc).length = d + 2 at h1
        change (t.map Fin.castSucc ++ [coneApex K]).length = d + 3
        simp only [List.length_append, List.length_map, List.length_singleton] at h1 ⊢
        omega⟩
    obtain ⟨k₀, hk₀⟩ := exists_get_dim hjoin_mem
    simp only [matMulVec]
    rw [foldXor_single (fun k => bdryMat (coneComplex K) (d + 1) j k && coneH K (d + 1) v k) k₀ (fun k hk => by
      have hkm := get_mem_simplicesOfDim (coneComplex K) (d + 2) k
      rcases cone_simplex_cases K hkm.1 with ⟨u, _, hueq⟩ | hapex | ⟨u, _, hueq⟩
      · rw [coneH_at_base K (d + 1) v k hueq, Bool.and_false]
      · rw [hapex] at hkm; cases hkm.2
      · dsimp only [bdryMat]
        rw [hteq, hueq]
        dsimp only [coneComplex]
        rw [cone_isSublist_base_join]
        cases hsub : isSublist (t.map Fin.castSucc) (u.map Fin.castSucc)
        · rfl
        · have hlen : (t.map Fin.castSucc).length = (u.map Fin.castSucc).length := by
            have h1 := hjm.2; rw [hteq] at h1
            have h2 := hkm.2; rw [hueq] at h2
            change (t.map Fin.castSucc).length = d + 2 at h1
            change (u.map Fin.castSucc ++ [coneApex K]).length = d + 3 at h2
            simp only [List.length_append, List.length_map, List.length_singleton] at h1 h2 ⊢
            omega
          have hst1 : IsStrictlySorted (t.map Fin.castSucc) := by
            have hs := get_sorted_simplicesOfDim (coneComplex K) (d + 1) j
            rwa [hteq] at hs
          have hst2 : IsStrictlySorted (u.map Fin.castSucc) := by
            have hs := get_sorted_simplicesOfDim (coneComplex K) (d + 2) k
            rw [hueq] at hs; exact cone_sorted_of_join K hs
          have heq := (isSublist_sorted_length_eq_iff hst1 hst2 hlen).mp hsub
          exact False.elim (hk (get_inj_of_nodup (simplicesOfDim_nodup (coneComplex K) (d + 2))
            (by rw [hueq, hk₀, heq]))))]
    dsimp only [bdryMat]
    rw [hteq, hk₀]
    dsimp only [coneComplex]
    rw [cone_isSublist_base_join, isSublist_refl, Bool.true_and]
    exact coneH_at_join K (d + 1) v k₀ hk₀ j hteq
  · rw [hapex] at hjm; cases hjm.2
  · -- Case 3: j is a join simplex t.map Fin.castSucc ++ [coneApex K]
    have hbase_mem : t.map Fin.castSucc ∈ simplicesOfDim (coneComplex K) d :=
      (simplicesOfDim_mem_iff _ _ _).mpr ⟨cone_mem_base K ht, by
        have h1 := hjm.2; rw [hteq] at h1
        change (t.map Fin.castSucc ++ [coneApex K]).length = d + 2 at h1
        change (t.map Fin.castSucc).length = d + 1
        simp only [List.length_append, List.length_map, List.length_singleton] at h1 ⊢
        omega⟩
    obtain ⟨i₀, hi₀⟩ := exists_get_dim hbase_mem
    rw [coneH_at_join K d _ j hteq i₀ hi₀]
    have hfirst : matMulVec (bdryMat (coneComplex K) (d + 1)) (coneH K (d + 1) v) j =
        foldXor (fun k : Fin (dimC (coneComplex K) (d + 2)) =>
          isSublist (t.map Fin.castSucc) ((simplicesOfDim (coneComplex K) (d + 2)).get k) &&
          coneH K (d + 1) v k) := by
      simp only [matMulVec]
      refine foldXor_congr (fun k => ?_)
      have hkm := get_mem_simplicesOfDim (coneComplex K) (d + 2) k
      rcases cone_simplex_cases K hkm.1 with ⟨u, _, hueq⟩ | hapex | ⟨u, _, hueq⟩
      · rw [coneH_at_base K (d + 1) v k hueq, Bool.and_false, Bool.and_false]
      · rw [hapex] at hkm; cases hkm.2
      · dsimp only [bdryMat]
        rw [hteq, hueq]
        dsimp only [coneComplex]
        rw [cone_isSublist_join_join, cone_isSublist_base_join]
    rw [hfirst, cone_join_sum_eq_base_sum_ok K d v t]
    have hsecond : matMulVec (bdryMat (coneComplex K) d) v i₀ =
        xor (foldXor (fun m : Fin (dimC (coneComplex K) (d + 1)) =>
          if ((simplicesOfDim (coneComplex K) (d + 1)).get m).contains (coneApex K)
          then false
          else isSublist (t.map Fin.castSucc) ((simplicesOfDim (coneComplex K) (d + 1)).get m) && v m))
        (v j) := by
      simp only [matMulVec]
      have hsplit : ∀ m : Fin (dimC (coneComplex K) (d + 1)),
          (bdryMat (coneComplex K) d i₀ m && v m) =
          xor
            (if ((simplicesOfDim (coneComplex K) (d + 1)).get m).contains (coneApex K) = true
             then false
             else isSublist (t.map Fin.castSucc) ((simplicesOfDim (coneComplex K) (d + 1)).get m) && v m)
            (if ((simplicesOfDim (coneComplex K) (d + 1)).get m).contains (coneApex K) = true
             then isSublist (t.map Fin.castSucc) ((simplicesOfDim (coneComplex K) (d + 1)).get m) && v m
             else false) := by
        intro m
        dsimp only [bdryMat]
        rw [hi₀]
        by_cases hc : ((simplicesOfDim (coneComplex K) (d + 1)).get m).contains (coneApex K) = true
        · simp [hc]; rfl
        · simp [hc]; rfl
      rw [foldXor_congr hsplit, foldXor_xor]
      congr 1
      rw [foldXor_single (fun m : Fin (dimC (coneComplex K) (d + 1)) =>
        if ((simplicesOfDim (coneComplex K) (d + 1)).get m).contains (coneApex K)
        then isSublist (t.map Fin.castSucc) ((simplicesOfDim (coneComplex K) (d + 1)).get m) && v m
        else false) j (fun m hm => by
        have hmm := get_mem_simplicesOfDim (coneComplex K) (d + 1) m
        rcases cone_simplex_cases K hmm.1 with ⟨u, _, hueq⟩ | hapex | ⟨u, _, hueq⟩
        · rw [hueq]
          exact if_neg (fun h => Bool.false_ne_true ((cone_contains_base K u).symm.trans h))
        · rw [hapex] at hmm; cases hmm.2
        · rw [hueq]
          have hif : (if (u.map Fin.castSucc ++ [coneApex K]).contains (coneApex K) = true
            then isSublist (t.map Fin.castSucc) (u.map Fin.castSucc ++ [coneApex K]) && v m
            else false) =
            (isSublist (t.map Fin.castSucc) (u.map Fin.castSucc ++ [coneApex K]) && v m) :=
            if_pos (cone_contains_join K u)
          refine hif.trans ?_
          rw [cone_isSublist_base_join]
          cases hsub : isSublist (t.map Fin.castSucc) (u.map Fin.castSucc)
          · rfl
          · have hlen : (t.map Fin.castSucc).length = (u.map Fin.castSucc).length := by
              have h1 := hjm.2; rw [hteq] at h1
              have h2 := hmm.2; rw [hueq] at h2
              change (t.map Fin.castSucc ++ [coneApex K]).length = d + 2 at h1
              change (u.map Fin.castSucc ++ [coneApex K]).length = d + 2 at h2
              simp only [List.length_append, List.length_map, List.length_singleton] at h1 h2 ⊢
              omega
            have hst1 : IsStrictlySorted (t.map Fin.castSucc) := by
              have hs := get_sorted_simplicesOfDim (coneComplex K) d i₀
              rwa [hi₀] at hs
            have hst2 : IsStrictlySorted (u.map Fin.castSucc) := by
              have hs := get_sorted_simplicesOfDim (coneComplex K) (d + 1) m
              rw [hueq] at hs; exact cone_sorted_of_join K hs
            have heq := (isSublist_sorted_length_eq_iff hst1 hst2 hlen).mp hsub
            exact False.elim (hm (get_inj_of_nodup (simplicesOfDim_nodup (coneComplex K) (d + 1))
              (by rw [hueq, hteq, heq]))))]
      rw [hteq]
      have hif : (if (t.map Fin.castSucc ++ [coneApex K]).contains (coneApex K) = true
        then isSublist (t.map Fin.castSucc) (t.map Fin.castSucc ++ [coneApex K]) && v j
        else false) =
        (isSublist (t.map Fin.castSucc) (t.map Fin.castSucc ++ [coneApex K]) && v j) :=
        if_pos (cone_contains_join K t)
      refine hif.trans ?_
      rw [cone_isSublist_base_join, isSublist_refl, Bool.true_and]
    rw [hsecond, ← xor_assoc', xor_self_false, xor_false_left]

lemma coneH_homotopy_zero_aug (K : FinSimpComplex) (v : F2Vec (dimC (coneComplex K) 0))
    (haug : aug (coneComplex K) v = false) :
    IsBoundary (coneComplex K) 0 v := by
  refine ⟨coneH K 0 v, ?_⟩
  funext i
  have him := get_mem_simplicesOfDim (coneComplex K) 0 i
  rcases cone_simplex_cases K him.1 with ⟨t, ht, hteq⟩ | hapex | ⟨t, ht, hteq⟩
  · -- Base vertex t = [a]
    have hjoin_mem : t.map Fin.castSucc ++ [coneApex K] ∈ simplicesOfDim (coneComplex K) 1 :=
      (simplicesOfDim_mem_iff _ _ _).mpr ⟨cone_mem_join K ht, by
        have h1 := him.2; rw [hteq] at h1
        change (t.map Fin.castSucc).length = 1 at h1
        change (t.map Fin.castSucc ++ [coneApex K]).length = 2
        rw [List.length_append, h1]; rfl⟩
    obtain ⟨k₀, hk₀⟩ := exists_get_dim hjoin_mem
    simp only [matMulVec]
    rw [foldXor_single (fun k => bdryMat (coneComplex K) 0 i k && coneH K 0 v k) k₀ (fun k hk => by
      have hkm := get_mem_simplicesOfDim (coneComplex K) 1 k
      rcases cone_simplex_cases K hkm.1 with ⟨u, _, hueq⟩ | hapex2 | ⟨u, _, hueq⟩
      · rw [coneH_at_base K 0 v k hueq, Bool.and_false]
      · rw [hapex2] at hkm; cases hkm.2
      · dsimp only [bdryMat]
        rw [hteq, hueq]
        dsimp only [coneComplex]
        rw [cone_isSublist_base_join]
        cases hsub : isSublist (t.map Fin.castSucc) (u.map Fin.castSucc)
        · rfl
        · have hlen : (t.map Fin.castSucc).length = (u.map Fin.castSucc).length := by
            have h1 := him.2; rw [hteq] at h1
            have h2 := hkm.2; rw [hueq] at h2
            change (t.map Fin.castSucc).length = 1 at h1
            change (u.map Fin.castSucc ++ [coneApex K]).length = 2 at h2
            simp only [List.length_append, List.length_map, List.length_singleton] at h1 h2 ⊢
            omega
          have hst1 : IsStrictlySorted (t.map Fin.castSucc) := by
            have hs := get_sorted_simplicesOfDim (coneComplex K) 0 i
            rwa [hteq] at hs
          have hst2 : IsStrictlySorted (u.map Fin.castSucc) := by
            have hs := get_sorted_simplicesOfDim (coneComplex K) 1 k
            rw [hueq] at hs; exact cone_sorted_of_join K hs
          have heq := (isSublist_sorted_length_eq_iff hst1 hst2 hlen).mp hsub
          exact False.elim (hk (get_inj_of_nodup (simplicesOfDim_nodup (coneComplex K) 1)
            (by rw [hueq, hk₀, heq]))))]
    dsimp only [bdryMat]
    rw [hteq, hk₀]
    dsimp only [coneComplex]
    rw [cone_isSublist_base_join, isSublist_refl, Bool.true_and]
    exact coneH_at_join K 0 v k₀ hk₀ i hteq
  · -- Apex vertex [coneApex K]
    have hbij : matMulVec (bdryMat (coneComplex K) 0) (coneH K 0 v) i =
        foldXor (fun m : Fin (dimC (coneComplex K) 0) => if m = i then false else v m) := by
      simp only [matMulVec]
      let R : Fin (dimC (coneComplex K) 1) → Fin (dimC (coneComplex K) 0) → Prop :=
        fun k m => ∃ u ∈ K.simplices,
          (simplicesOfDim (coneComplex K) 1).get k = u.map Fin.castSucc ++ [coneApex K] ∧
          (simplicesOfDim (coneComplex K) 0).get m = u.map Fin.castSucc
      refine foldXor_eq_of_partial_bij _ _ R ?_ ?_ ?_ ?_ ?_
      · rintro k m₁ m₂ ⟨u₁, _, hk1, hm1⟩ ⟨u₂, _, hk2, hm2⟩
        have heq := map_castSucc_inj' (List.append_inj_left' (hk1.symm.trans hk2) rfl)
        exact get_inj_of_nodup (simplicesOfDim_nodup (coneComplex K) 0) (by rw [hm1, hm2, heq])
      · rintro k₁ k₂ m ⟨u₁, _, hk1, hm1⟩ ⟨u₂, _, hk2, hm2⟩
        have heq := map_castSucc_inj' (hm1.symm.trans hm2)
        exact get_inj_of_nodup (simplicesOfDim_nodup (coneComplex K) 1) (by rw [hk1, hk2, heq])
      · intro k hk
        have hch : coneH K 0 v k = true := (Bool.and_eq_true _ _).mp hk |>.2
        have hkm := get_mem_simplicesOfDim (coneComplex K) 1 k
        rcases cone_simplex_cases K hkm.1 with ⟨u, _, hueq⟩ | hapex2 | ⟨u, hu, hueq⟩
        · rw [coneH_at_base K 0 v k hueq] at hch; cases hch
        · rw [hapex2] at hkm; cases hkm.2
        · have hmem : u.map Fin.castSucc ∈ simplicesOfDim (coneComplex K) 0 :=
            (simplicesOfDim_mem_iff _ _ _).mpr ⟨cone_mem_base K hu, by
              have h1 := hkm.2; rw [hueq] at h1
              change (u.map Fin.castSucc ++ [coneApex K]).length = 2 at h1
              change (u.map Fin.castSucc).length = 1
              simp only [List.length_append, List.length_map, List.length_singleton] at h1 ⊢
              omega⟩
          obtain ⟨m, hm⟩ := exists_get_of_mem hmem
          exact ⟨m, u, hu, hueq, hm⟩
      · intro m hm
        have hne : m ≠ i := by intro heq; simp [heq] at hm
        have hmm := get_mem_simplicesOfDim (coneComplex K) 0 m
        rcases cone_simplex_cases K hmm.1 with ⟨u, hu, hueq⟩ | hapex2 | ⟨u, hu, hueq⟩
        · have hmem : u.map Fin.castSucc ++ [coneApex K] ∈ simplicesOfDim (coneComplex K) 1 :=
            (simplicesOfDim_mem_iff _ _ _).mpr ⟨cone_mem_join K hu, by
              have h1 := hmm.2; rw [hueq] at h1
              change (u.map Fin.castSucc).length = 1 at h1
              change (u.map Fin.castSucc ++ [coneApex K]).length = 2
              simp only [List.length_append, List.length_map, List.length_singleton] at h1 ⊢
              omega⟩
          obtain ⟨k, hk⟩ := exists_get_dim hmem
          exact ⟨k, u, hu, hk, hueq⟩
        · exact False.elim (hne (get_inj_of_nodup (simplicesOfDim_nodup (coneComplex K) 0)
            (hapex2.trans hapex.symm)))
        · have h1 := hmm.2; rw [hueq] at h1
          change (u.map Fin.castSucc ++ [coneApex K]).length = 1 at h1
          simp only [List.length_append, List.length_map, List.length_singleton] at h1
          have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact False.elim ((K.nonempty_sorted u hu).1 hu0)
      · rintro k m ⟨u, _, hk, hm⟩
        have hne : m ≠ i := by
          intro heq
          have hbad : u.map Fin.castSucc = [coneApex K] := by
            have := hm.symm.trans (by rw [heq, hapex] : (simplicesOfDim (coneComplex K) 0).get m = [coneApex K])
            exact this
          exact apex_not_mem_map_castSucc K u (by rw [hbad]; exact List.mem_cons_self)
        rw [coneH_at_join K 0 v k hk m hm]
        dsimp only [bdryMat]
        rw [hapex, hk]
        dsimp only [coneComplex]
        rw [cone_isSublist_apex_join, Bool.true_and]
        exact (if_neg (fun h => hne (by exact h))).symm
    rw [hbij]
    have hsplit : ∀ m : Fin (dimC (coneComplex K) 0),
        v m = xor (if m = i then v i else false) (if m = i then false else v m) := by
      intro m; by_cases hm : m = i <;> simp [hm]
    have hsum := foldXor_congr hsplit
    rw [foldXor_xor, foldXor_single (fun m => if m = i then v i else false) i
      (fun m hm => by simp [hm])] at hsum
    simp only [↓reduceIte] at hsum
    change foldXor v = false at haug
    rw [haug] at hsum
    cases hvi : v i <;> cases hrest : foldXor (fun m => if m = i then false else v m)
    · rfl
    · rw [hvi, hrest] at hsum; cases hsum
    · rw [hvi, hrest] at hsum; cases hsum
    · rfl
  · have h1 := him.2; rw [hteq] at h1
    change (t.map Fin.castSucc ++ [coneApex K]).length = 1 at h1
    simp only [List.length_append, List.length_map, List.length_singleton] at h1
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact False.elim ((K.nonempty_sorted t ht).1 ht0)

lemma coneH_zero (K : FinSimpComplex) (d : Nat) :
    coneH K d (vecZero (dimC (coneComplex K) d)) = vecZero (dimC (coneComplex K) (d + 1)) := by
  funext j
  dsimp only [coneH, vecZero]
  split
  · exact getBySimplex_zero _ _
  · rfl

lemma coneComplex_acyclic (K : FinSimpComplex) : IsF2Acyclic (coneComplex K) := by
  refine f2HomologyEquiv_delta0_of_aug ?_ (coneH_homotopy_zero_aug K) ?_
  · have hapex_mem : [coneApex K] ∈ simplicesOfDim (coneComplex K) 0 :=
      (simplicesOfDim_mem_iff _ _ _).mpr ⟨cone_mem_apex K, rfl⟩
    obtain ⟨i₀, _⟩ := exists_get_dim hapex_mem
    refine ⟨fun i => i == i₀, ?_⟩
    change foldXor (fun i => i == i₀) = true
    rw [foldXor_single (fun i => i == i₀) i₀ (fun i hi => by
      exact beq_false_of_ne hi)]
    exact beq_self_eq_true i₀
  · intro d z
    refine ⟨coneH K (d + 1) z.1, ?_⟩
    have h := coneH_homotopy_succ K d z.1
    have hz2 : matMulVec (bdryMat (coneComplex K) d) z.1 = vecZero _ := z.2
    rw [hz2, coneH_zero, vecAdd_zero_right] at h
    exact h

-- Helper: preimage isomorphisms for `coneProj K`
def uncastSucc {n : Nat} (s : List (Fin (n + 1))) : List (Fin n) :=
  s.filterMap (fun v => if h : v.val < n then some ⟨v.val, h⟩ else none)

lemma uncastSucc_map {n : Nat} (t : List (Fin n)) :
    uncastSucc (t.map Fin.castSucc) = t := by
  induction t with
  | nil => rfl
  | cons a as ih =>
    simp only [uncastSucc, List.map_cons, List.filterMap_cons]
    have ha : (a.castSucc).val < n := a.isLt
    rw [dif_pos ha]
    exact congrArg₂ List.cons rfl ih

lemma isSublist_map_castSucc_eq {n : Nat} (s t : List (Fin n)) :
    isSublist (s.map Fin.castSucc) (t.map Fin.castSucc) = isSublist s t := by
  induction s generalizing t with
  | nil => simp [isSublist]
  | cons a as ih =>
    induction t with
    | nil => simp [isSublist]
    | cons b bs ih2 =>
      simp only [List.map_cons, isSublist]
      have hbeq : (a.castSucc == b.castSucc) = (a == b) := by
        cases h1 : (a.castSucc == b.castSucc) <;> cases h2 : (a == b)
        · rfl
        · have : a = b := eq_of_beq h2; subst this; simp at h1
        · have : a = b := Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) (eq_of_beq h1))
          subst this; simp at h2
        · rfl
      rw [hbeq]
      cases (a == b)
      · exact ih2
      · exact ih bs

def coneProj_pre0_iso (K : FinSimpComplex) :
    ComplexIso K (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩]) where
  fwd := fun t => t.map Fin.castSucc
  bwd := uncastSucc
  fwd_mem := fun t ht =>
    List.mem_filter.mpr ⟨cone_mem_base K ht, List.all_eq_true.mpr (fun v hv => by
      rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
      simp [coneProj, w.isLt])⟩
  bwd_mem := fun s hs => by
    have hs' := List.mem_filter.mp hs
    rcases cone_simplex_cases K hs'.1 with ⟨t, ht, rfl⟩ | hapex | ⟨t, _, rfl⟩
    · rwa [uncastSucc_map]
    · have hall := List.all_eq_true.mp hs'.2 (coneApex K) (by rw [hapex]; exact List.mem_cons_self)
      simp [coneProj, coneApex] at hall
    · have hall := List.all_eq_true.mp hs'.2 (coneApex K) (List.mem_append_right _ List.mem_cons_self)
      simp [coneProj, coneApex] at hall
  left_inv := fun t _ => uncastSucc_map t
  right_inv := fun s hs => by
    have hs' := List.mem_filter.mp hs
    rcases cone_simplex_cases K hs'.1 with ⟨t, _, rfl⟩ | hapex | ⟨t, _, rfl⟩
    · exact congrArg (List.map Fin.castSucc) (uncastSucc_map t)
    · have hall := List.all_eq_true.mp hs'.2 (coneApex K) (by rw [hapex]; exact List.mem_cons_self)
      simp [coneProj, coneApex] at hall
    · have hall := List.all_eq_true.mp hs'.2 (coneApex K) (List.mem_append_right _ List.mem_cons_self)
      simp [coneProj, coneApex] at hall
  fwd_len := fun _ _ => List.length_map _
  fwd_sub := fun s _ t _ => isSublist_map_castSucc_eq s t

def coneProj_pre1_iso (K : FinSimpComplex) :
    ComplexIso delta0 (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨1, by decide⟩]) where
  fwd := fun _ => [coneApex K]
  bwd := fun _ => [⟨0, Nat.zero_lt_one⟩]
  fwd_mem := fun _ _ =>
    List.mem_filter.mpr ⟨cone_mem_apex K,
      List.all_eq_true.mpr (fun v hv => by
        rw [List.mem_singleton.mp hv]
        simp only [coneProj, coneApex, Nat.lt_irrefl, ↓reduceIte]
        exact List.contains_iff_mem.mpr (List.mem_singleton.mpr rfl))⟩
  bwd_mem := fun _ _ =>
    show ([⟨0, Nat.zero_lt_one⟩] : List (Fin delta0.n)) ∈ delta0.simplices from
      List.mem_singleton.mpr rfl
  left_inv := fun s hs => by
    change s ∈ [[⟨0, Nat.zero_lt_one⟩]] at hs
    exact (List.mem_singleton.mp hs).symm
  right_inv := fun s hs => by
    have hs' := List.mem_filter.mp hs
    rcases cone_simplex_cases K hs'.1 with ⟨t, ht, rfl⟩ | hapex | ⟨t, ht, rfl⟩
    · cases t with
      | nil => exact False.elim ((K.nonempty_sorted [] ht).1 rfl)
      | cons a as =>
        have hall := List.all_eq_true.mp hs'.2 a.castSucc List.mem_cons_self
        simp [coneProj, a.isLt] at hall
    · exact hapex.symm
    · cases t with
      | nil => exact False.elim ((K.nonempty_sorted [] ht).1 rfl)
      | cons a as =>
        have hall := List.all_eq_true.mp hs'.2 a.castSucc List.mem_cons_self
        simp [coneProj, a.isLt] at hall
  fwd_len := fun s hs => by
    change s ∈ [[⟨0, Nat.zero_lt_one⟩]] at hs
    rw [List.mem_singleton.mp hs]; rfl
  fwd_sub := fun s hs t ht => by
    change s ∈ [[⟨0, Nat.zero_lt_one⟩]] at hs
    change t ∈ [[⟨0, Nat.zero_lt_one⟩]] at ht
    rw [List.mem_singleton.mp hs, List.mem_singleton.mp ht]
    dsimp only [isSublist]
    exact if_pos (beq_self_eq_true (coneApex K))

def coneProj_pre01_iso (K : FinSimpComplex) :
    ComplexIso (coneComplex K)
      (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩, ⟨1, by decide⟩]) where
  fwd := id
  bwd := id
  fwd_mem := fun s hs =>
    List.mem_filter.mpr ⟨hs, List.all_eq_true.mpr (fun v _ => by
      simp only [coneProj]
      split <;> simp)⟩
  bwd_mem := fun s hs => (List.mem_filter.mp hs).1
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  fwd_len := fun _ _ => rfl
  fwd_sub := fun _ _ _ _ => rfl

lemma preimageInclusion_self_iso (E B : FinSimpComplex) (p : SimpMap E B)
    {σ : List (Fin B.n)} (hface : isSublist σ σ = true) (d : Nat) :
    InclInducesHomologyIso (preimageInclusion E B p hface) d := by
  let ι := preimageInclusion E B p hface
  have hid : ∀ v : F2Vec (dimC (preimageSubcomplex E B p σ) d), inclChainMap ι d v = v := by
    intro v; funext j
    exact inclChainMap_at_map ι d v j j (by
      have hmap : ∀ l : List (Fin (preimageSubcomplex E B p σ).n), l.map (Fin.cast ι.hn) = l := by
        intro l; induction l with | nil => rfl | cons a as ih => simp [ih]
      exact (hmap _).symm)
  refine ⟨fun z => by rw [hid]; exact z.2,
    fun z h => by rwa [hid] at h,
    fun z₂ => ⟨z₂, by rw [hid, vecAdd_self]; exact isBoundary_zero _ _⟩⟩

lemma incl_aug_preserved {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂)
    (v : F2Vec (dimC K₁ 0)) : aug K₂ (inclChainMap ι 0 v) = aug K₁ v := by
  change foldXor (fun j => foldXor (fun i =>
    if ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ 0).get j
    then v i else false)) = foldXor v
  rw [foldXor_comm]
  refine foldXor_congr (fun i => ?_)
  have hm := get_mem_simplicesOfDim K₁ 0 i
  have hm2 : ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) ∈ simplicesOfDim K₂ 0 :=
    (simplicesOfDim_mem_iff K₂ 0 _).mpr ⟨ι.subset _ hm.1, by simpa using hm.2⟩
  obtain ⟨j₀, hj₀⟩ := exists_get_dim hm2
  rw [foldXor_single (fun j =>
      if ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ 0).get j
      then v i else false) j₀ (fun j hj => by
    have hne : ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) ≠ (simplicesOfDim K₂ 0).get j :=
      fun heq => hj (get_inj_of_nodup (simplicesOfDim_nodup K₂ 0) (heq.symm.trans hj₀.symm))
    rw [if_neg (fun heq => hne (eq_of_beq heq))])]
  simp [hj₀]

lemma incl_iso_of_acyclic {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂)
    (h1 : IsF2Acyclic K₁) (h2 : IsF2Acyclic K₂) (d : Nat) :
    InclInducesHomologyIso ι d := by
  obtain ⟨h1s, h10, h1d⟩ := aug_iff_boundary_of_acyclic h1
  obtain ⟨_, h20, h2d⟩ := aug_iff_boundary_of_acyclic h2
  refine ⟨incl_isCycle ι d, ?_, ?_⟩
  · intro z hz
    cases d with
    | zero =>
      obtain ⟨w, hw⟩ := hz
      have haug : aug K₁ z.1 = false := by
        rw [← incl_aug_preserved ι z.1, ← hw, aug_bdry]
      exact h10 z.1 haug
    | succ k => exact h1d k z
  · intro z₂
    cases d with
    | zero =>
      cases haug : aug K₂ z₂.1
      · refine ⟨cycleZero K₁ 0, ?_⟩
        change IsBoundary K₂ 0 (vecAdd z₂.1 (inclChainMap ι 0 (vecZero _)))
        rw [inclChainMap_zero, vecAdd_zero_right]
        exact h20 z₂.1 haug
      · obtain ⟨v1, hv1⟩ := h1s
        refine ⟨⟨v1, trivial⟩, h20 _ ?_⟩
        rw [aug_add, incl_aug_preserved, haug, hv1, xor_self_false]
    | succ k =>
      refine ⟨cycleZero K₁ (k + 1), ?_⟩
      change IsBoundary K₂ (k + 1) (vecAdd z₂.1 (inclChainMap ι (k + 1) (vecZero _)))
      rw [inclChainMap_zero, vecAdd_zero_right]
      exact h2d k z₂

lemma cone_reduction (K : FinSimpComplex) :
    IsF2Acyclic (coneComplex K) ∧
    (IsHomologyQuasifib (coneComplex K) delta1 (coneProj K) delta0 ↔ IsF2Acyclic K) := by
  have hcone : IsF2Acyclic (coneComplex K) := coneComplex_acyclic K
  refine ⟨hcone, ?_, ?_⟩
  · intro ⟨ha, _⟩
    have h0mem : [⟨0, by decide⟩] ∈ delta1.simplices := List.mem_cons_self
    have hp0 : IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩]) :=
      ha [⟨0, by decide⟩] h0mem
    exact (iso_isF2Acyclic_iff (coneProj_pre0_iso K)).mpr hp0
  · intro hK
    have hp0 : IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩]) :=
      (iso_isF2Acyclic_iff (coneProj_pre0_iso K)).mp hK
    have hdelta0_ac : IsF2Acyclic delta0 := fun d => ⟨f2HomologyEquiv_refl delta0 d⟩
    have hp1 : IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨1, by decide⟩]) :=
      (iso_isF2Acyclic_iff (coneProj_pre1_iso K)).mp hdelta0_ac
    have hp01 : IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
      (iso_isF2Acyclic_iff (coneProj_pre01_iso K)).mp hcone
    have hall : ∀ σ ∈ delta1.simplices,
        IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) σ) := by
      intro σ hσ
      change σ ∈ [[⟨0, by decide⟩], [⟨1, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩]] at hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · exact hp0
      · exact hp1
      · exact hp01
    refine ⟨fun σ hσ d => hall σ hσ d, fun σ hσ τ hτ hface d => ?_⟩
    exact incl_iso_of_acyclic (preimageInclusion (coneComplex K) delta1 (coneProj K) hface)
      (hall σ hσ) (hall τ hτ) d

/-! ### Part H: Concrete complexes, Part (3), and Part (5) -/

lemma delta1_acyclic : IsF2Acyclic delta1 := by
  have foldXor1 : ∀ f : Fin 1 → Bool, foldXor f = f ⟨0, Nat.zero_lt_one⟩ := fun f => by
    simp [foldXor]
  have foldXor2 : ∀ f : Fin 2 → Bool, foldXor f = xor (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := fun f => by
    simp [foldXor]
  refine f2HomologyEquiv_delta0_of_aug ?_ ?_ ?_
  · refine ⟨fun i => i == ⟨0, by decide⟩, ?_⟩
    decide +kernel
  · intro v hv
    refine ⟨fun _ => v ⟨0, by decide⟩, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ =>
      change foldXor (fun j : Fin 1 => bdryMat delta1 0 ⟨0, by decide⟩ j && v ⟨0, by decide⟩) = v ⟨0, by decide⟩
      rw [foldXor1]
      change (true && v ⟨0, by decide⟩) = v ⟨0, by decide⟩
      exact Bool.true_and _
    | ⟨1, _⟩ =>
      have haug : xor (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) = false :=
        (foldXor2 v).symm.trans hv
      have hveq : v ⟨0, by decide⟩ = v ⟨1, by decide⟩ := by
        cases h0 : v ⟨0, by decide⟩ <;> cases h1 : v ⟨1, by decide⟩ <;> simp_all
      change foldXor (fun j : Fin 1 => bdryMat delta1 0 ⟨1, by decide⟩ j && v ⟨0, by decide⟩) = v ⟨1, by decide⟩
      rw [foldXor1]
      change (true && v ⟨0, by decide⟩) = v ⟨1, by decide⟩
      rw [Bool.true_and, hveq]
  · intro d z
    cases d with
    | zero =>
      refine ⟨vecZero _, ?_⟩
      funext j
      have hj : j = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      subst hj
      have hcyc := congrFun z.2 ⟨0, by decide⟩
      change foldXor (fun k : Fin 1 => bdryMat delta1 0 ⟨0, by decide⟩ k && z.1 k) = false at hcyc
      rw [foldXor1] at hcyc
      change (true && z.1 ⟨0, by decide⟩) = false at hcyc
      rw [Bool.true_and] at hcyc
      have hzero : matMulVec (bdryMat delta1 1) (vecZero (dimC delta1 2)) ⟨0, by decide⟩ = false := by
        rw [matMulVec_zero]; rfl
      rw [hzero, hcyc]
    | succ k =>
      refine ⟨vecZero _, ?_⟩
      funext j
      have hzero : dimC delta1 (k + 2) = 0 := by simp [dimC, simplicesOfDim, delta1]
      exact Fin.elim0 (hzero ▸ j)

lemma not_equiv_empty_of_pos {K₁ K₂ : FinSimpComplex}
    (h1 : 0 < dimC K₁ 0) (h1e : dimC K₁ 1 = 0) (h2 : dimC K₂ 0 = 0) :
    ¬ Nonempty (F2HomologyEquiv K₁ K₂ 0) := by
  rintro ⟨e⟩
  have hall : ∀ y : Homology K₂ 0, y = homZero K₂ 0 := by
    intro y
    refine Quot.inductionOn y (fun z => (quot_eq_iff_homologous K₂ 0 z _).mpr (by
      refine ⟨vecZero _, ?_⟩; funext i; exact Fin.elim0 (h2 ▸ i)))
  let qone : Homology K₁ 0 := Quot.mk (Homologous K₁ 0) ⟨fun i => i == ⟨0, h1⟩, trivial⟩
  have h0 := hall (e.toFun qone)
  rw [← e.map_zero] at h0
  have h' := congrArg e.invFun h0
  rw [e.left_inv qone, e.left_inv (homZero K₁ 0)] at h'
  obtain ⟨w, hw⟩ := (quot_eq_iff_homologous K₁ 0 _ _).mp h'
  have hi := congrFun hw ⟨0, h1⟩
  have hfalse : matMulVec (bdryMat K₁ 0) w ⟨0, h1⟩ = false := by
    simp only [matMulVec]
    exact foldXor_eq_false_of_all_false _ (fun j => Fin.elim0 (h1e ▸ j))
  rw [hfalse] at hi
  simp [vecAdd, cycleZero, vecZero] at hi

lemma not_equiv_one_two {K₁ K₂ : FinSimpComplex}
    (h1 : dimC K₁ 0 = 1) (h1e : dimC K₁ 1 = 0)
    (h2 : dimC K₂ 0 = 2) (h2e : dimC K₂ 1 = 0) :
    ¬ Nonempty (F2HomologyEquiv K₁ K₂ 0) := by
  rintro ⟨e⟩
  let a : Homology K₂ 0 := Quot.mk (Homologous K₂ 0) ⟨fun i => i == ⟨0, by omega⟩, trivial⟩
  let b : Homology K₂ 0 := Quot.mk (Homologous K₂ 0) ⟨fun i => i == ⟨1, by omega⟩, trivial⟩
  let c : Homology K₂ 0 := homZero K₂ 0
  have hne : ∀ u v : Cycle K₂ 0,
      Quot.mk (Homologous K₂ 0) u = Quot.mk (Homologous K₂ 0) v → u.1 = v.1 := by
    intro u v heq
    obtain ⟨w, hw⟩ := (quot_eq_iff_homologous K₂ 0 u v).mp heq
    funext i
    have hi := congrFun hw i
    have hfalse : matMulVec (bdryMat K₂ 0) w i = false := by
      simp only [matMulVec]
      exact foldXor_eq_false_of_all_false _ (fun j => Fin.elim0 (h2e ▸ j))
    rw [hfalse] at hi
    cases hu : u.1 i <;> cases hv : v.1 i <;> simp_all [vecAdd]
  have hab : a ≠ b := by
    intro h; have := congrFun (hne _ _ h) ⟨0, by omega⟩; simp at this
  have hac : a ≠ c := by
    intro h; have := congrFun (hne _ _ h) ⟨0, by omega⟩; simp [cycleZero, vecZero] at this
  have hbc : b ≠ c := by
    intro h; have := congrFun (hne _ _ h) ⟨1, by omega⟩; simp [cycleZero, vecZero] at this
  have htwo : ∀ x : Homology K₁ 0, x = homZero K₁ 0 ∨
      x = Quot.mk (Homologous K₁ 0) ⟨fun _ => true, trivial⟩ := by
    intro x
    refine Quot.inductionOn x (fun z => ?_)
    cases h : z.1 ⟨0, by omega⟩
    · left
      exact (quot_eq_iff_homologous K₁ 0 _ _).mpr ⟨vecZero _, funext (fun i => by
        have : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
        subst this; simp [matMulVec, vecAdd, cycleZero, vecZero, h]
        exact foldXor_eq_false_of_all_false _ (fun j => Fin.elim0 (h1e ▸ j)))⟩
    · right
      exact (quot_eq_iff_homologous K₁ 0 _ _).mpr ⟨vecZero _, funext (fun i => by
        have : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
        subst this; simp [matMulVec, vecAdd, vecZero, h]
        exact foldXor_eq_false_of_all_false _ (fun j => Fin.elim0 (h1e ▸ j)))⟩
  have hinv_inj : ∀ x y : Homology K₂ 0, e.invFun x = e.invFun y → x = y := by
    intro x y h; have := congrArg e.toFun h; rwa [e.right_inv, e.right_inv] at this
  rcases htwo (e.invFun a) with ha | ha <;>
  rcases htwo (e.invFun b) with hb | hb <;>
  rcases htwo (e.invFun c) with hc | hc
  · exact hab (hinv_inj a b (ha.trans hb.symm))
  · exact hab (hinv_inj a b (ha.trans hb.symm))
  · exact hac (hinv_inj a c (ha.trans hc.symm))
  · exact hbc (hinv_inj b c (hb.trans hc.symm))
  · exact hbc (hinv_inj b c (hb.trans hc.symm))
  · exact hac (hinv_inj a c (ha.trans hc.symm))
  · exact hab (hinv_inj a b (ha.trans hb.symm))
  · exact hab (hinv_inj a b (ha.trans hb.symm))

lemma disconnected_witness :
    ∃ (E B : FinSimpComplex) (p : SimpMap E B),
      (∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, ∀ (hface : isSublist σ τ = true), ∀ d : Nat,
        InclInducesHomologyIso (preimageInclusion E B p hface) d) ∧
      ∀ F : FinSimpComplex, ¬ IsHomologyQuasifib E B p F := by
  let p : SimpMap delta0 twoPts := {
    toFun := fun _ => ⟨0, by decide⟩
    map_simplex := fun s hs => by
      change s ∈ [[⟨0, Nat.zero_lt_one⟩]] at hs
      rw [List.mem_singleton.mp hs]
      change imageSimplex (fun _ => (⟨0, by decide⟩ : Fin 2)) [⟨0, Nat.zero_lt_one⟩] ∈
        [[(⟨0, by decide⟩ : Fin 2)], [⟨1, by decide⟩]]
      exact List.mem_cons_self
  }
  refine ⟨delta0, twoPts, p, ?_, ?_⟩
  · intro σ hσ τ hτ hface d
    change σ ∈ [[(⟨0, by decide⟩ : Fin 2)], [⟨1, by decide⟩]] at hσ
    change τ ∈ [[(⟨0, by decide⟩ : Fin 2)], [⟨1, by decide⟩]] at hτ
    rcases List.mem_cons.mp hσ with rfl | hσ' <;> rcases List.mem_cons.mp hτ with rfl | hτ'
    · exact preimageInclusion_self_iso delta0 twoPts p hface d
    · rw [List.mem_singleton.mp hτ'] at hface; cases hface
    · rw [List.mem_singleton.mp hσ'] at hface; cases hface
    · have heq : σ = [⟨1, by decide⟩] := List.mem_singleton.mp hσ'
      have heq2 : τ = [⟨1, by decide⟩] := List.mem_singleton.mp hτ'
      subst heq; subst heq2
      exact preimageInclusion_self_iso delta0 twoPts p hface d
  · intro F ⟨ha, _⟩
    obtain ⟨e0⟩ := ha [⟨0, by decide⟩] List.mem_cons_self 0
    obtain ⟨e1⟩ := ha [⟨1, by decide⟩] (List.mem_cons_of_mem _ List.mem_cons_self) 0
    have e01 : F2HomologyEquiv
        (preimageSubcomplex delta0 twoPts p [⟨0, by decide⟩])
        (preimageSubcomplex delta0 twoPts p [⟨1, by decide⟩]) 0 :=
      f2HomologyEquiv_trans e0 (f2HomologyEquiv_symm e1)
    exact not_equiv_empty_of_pos (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨e01⟩

lemma connected_redundant (E B : FinSimpComplex) (p : SimpMap E B)
    (hne : B.simplices ≠ []) (hconn : IsConnected B)
    (hb : ∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, ∀ (hface : isSublist σ τ = true), ∀ d : Nat,
      InclInducesHomologyIso (preimageInclusion E B p hface) d) :
    ∃ F : FinSimpComplex, IsHomologyQuasifib E B p F := by
  cases hBs : B.simplices with
  | nil => exact False.elim (hne hBs)
  | cons σ₀ rest =>
    have hσ₀ : σ₀ ∈ B.simplices := by rw [hBs]; exact List.mem_cons_self
    refine ⟨preimageSubcomplex E B p σ₀, ?_, hb⟩
    intro σ hσ d
    have hzig : ∀ {x y : List (Fin B.n)}, FaceConn B x y →
        Nonempty (F2HomologyEquiv (preimageSubcomplex E B p x) (preimageSubcomplex E B p y) d) := by
      intro x y hxy
      induction hxy with
      | refl _ _ => exact ⟨f2HomologyEquiv_refl _ d⟩
      | up h1 h2 hsub _ ih =>
        obtain ⟨e1⟩ := f2HomologyEquiv_of_inclIso (hb _ h1 _ h2 hsub d)
        obtain ⟨e2⟩ := ih
        exact ⟨f2HomologyEquiv_trans e1 e2⟩
      | down h1 h2 hsub _ ih =>
        obtain ⟨e1⟩ := f2HomologyEquiv_of_inclIso (hb _ h2 _ h1 hsub d)
        obtain ⟨e2⟩ := ih
        exact ⟨f2HomologyEquiv_trans (f2HomologyEquiv_symm e1) e2⟩
    exact hzig (hconn σ hσ σ₀ hσ₀)

lemma preimage_delta0_simplices (p : SimpMap delta0 delta1) (σ : List (Fin delta1.n)) :
    (preimageSubcomplex delta0 delta1 p σ).simplices =
      if σ.contains (p.toFun ⟨0, Nat.zero_lt_one⟩) then [[⟨0, Nat.zero_lt_one⟩]] else [] := by
  change ([[⟨0, Nat.zero_lt_one⟩]].filter (fun τ => τ.all (fun v => σ.contains (p.toFun v)))) = _
  simp only [List.filter_cons, List.filter_nil, List.all_cons, List.all_nil, Bool.and_true]
  cases σ.contains (p.toFun ⟨0, Nat.zero_lt_one⟩) <;> rfl

lemma preimage_twoPts_simplices (p : SimpMap twoPts delta1) (σ : List (Fin delta1.n)) :
    (preimageSubcomplex twoPts delta1 p σ).simplices =
      (if σ.contains (p.toFun ⟨0, by decide⟩) then [[⟨0, show 0 < 2 by decide⟩]] else []) ++
      (if σ.contains (p.toFun ⟨1, by decide⟩) then [[⟨1, show 1 < 2 by decide⟩]] else []) := by
  change ([[⟨0, by decide⟩], [⟨1, by decide⟩]].filter
    (fun τ => τ.all (fun v => σ.contains (p.toFun v)))) = _
  simp only [List.filter_cons, List.filter_nil, List.all_cons, List.all_nil, Bool.and_true]
  cases σ.contains (p.toFun ⟨0, by decide⟩) <;>
  cases σ.contains (p.toFun ⟨1, by decide⟩) <;> rfl

lemma not_hqf_delta0_delta1 : ¬ HasHomologyQuasifib delta0 delta1 := by
  rintro ⟨p, F, ha, _⟩
  obtain ⟨e0⟩ := ha [⟨0, by decide⟩] List.mem_cons_self 0
  obtain ⟨e1⟩ := ha [⟨1, by decide⟩] (List.mem_cons_of_mem _ List.mem_cons_self) 0
  have e01 := f2HomologyEquiv_trans e0 (f2HomologyEquiv_symm e1)
  have e10 := f2HomologyEquiv_symm e01
  have hval : (p.toFun ⟨0, Nat.zero_lt_one⟩).val = 0 ∨ (p.toFun ⟨0, Nat.zero_lt_one⟩).val = 1 := by
    have := (p.toFun ⟨0, Nat.zero_lt_one⟩).isLt; change _ < 2 at this; omega
  rcases hval with h | h
  · have hp : p.toFun ⟨0, Nat.zero_lt_one⟩ = ⟨0, by decide⟩ := Fin.ext h
    have hs0 := preimage_delta0_simplices p [⟨0, by decide⟩]
    have hs1 := preimage_delta0_simplices p [⟨1, by decide⟩]
    rw [hp] at hs0 hs1
    simp only [show ([⟨0, by decide⟩] : List (Fin delta1.n)).contains ⟨0, by decide⟩ = true from by decide,
      ↓reduceIte] at hs0
    simp only [show ([⟨1, by decide⟩] : List (Fin delta1.n)).contains ⟨0, by decide⟩ = false from by decide,
      Bool.false_eq_true, ↓reduceIte] at hs1
    exact not_equiv_empty_of_pos
      (by simp [dimC, simplicesOfDim, hs0])
      (by simp [dimC, simplicesOfDim, hs0])
      (by simp [dimC, simplicesOfDim, hs1]) ⟨e01⟩
  · have hp : p.toFun ⟨0, Nat.zero_lt_one⟩ = ⟨1, by decide⟩ := Fin.ext h
    have hs0 := preimage_delta0_simplices p [⟨0, by decide⟩]
    have hs1 := preimage_delta0_simplices p [⟨1, by decide⟩]
    rw [hp] at hs0 hs1
    simp only [show ([⟨0, by decide⟩] : List (Fin delta1.n)).contains ⟨1, by decide⟩ = false from by decide,
      Bool.false_eq_true, ↓reduceIte] at hs0
    simp only [show ([⟨1, by decide⟩] : List (Fin delta1.n)).contains ⟨1, by decide⟩ = true from by decide,
      ↓reduceIte] at hs1
    exact not_equiv_empty_of_pos
      (by simp [dimC, simplicesOfDim, hs1])
      (by simp [dimC, simplicesOfDim, hs1])
      (by simp [dimC, simplicesOfDim, hs0]) ⟨e10⟩

lemma not_hqf_twoPts_delta1 : ¬ HasHomologyQuasifib twoPts delta1 := by
  rintro ⟨p, F, ha, _⟩
  obtain ⟨e0⟩ := ha [⟨0, by decide⟩] List.mem_cons_self 0
  obtain ⟨e1⟩ := ha [⟨1, by decide⟩] (List.mem_cons_of_mem _ List.mem_cons_self) 0
  obtain ⟨e01⟩ := ha [⟨0, by decide⟩, ⟨1, by decide⟩] (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) 0
  have hv0 : (p.toFun ⟨0, by decide⟩).val = 0 ∨ (p.toFun ⟨0, by decide⟩).val = 1 := by
    have := (p.toFun ⟨0, by decide⟩).isLt; change _ < 2 at this; omega
  have hv1 : (p.toFun ⟨1, by decide⟩).val = 0 ∨ (p.toFun ⟨1, by decide⟩).val = 1 := by
    have := (p.toFun ⟨1, by decide⟩).isLt; change _ < 2 at this; omega
  have hc00 : ([⟨0, by decide⟩] : List (Fin delta1.n)).contains ⟨0, by decide⟩ = true := by decide
  have hc10 : ([⟨1, by decide⟩] : List (Fin delta1.n)).contains ⟨0, by decide⟩ = false := by decide
  have hc01 : ([⟨0, by decide⟩] : List (Fin delta1.n)).contains ⟨1, by decide⟩ = false := by decide
  have hc11 : ([⟨1, by decide⟩] : List (Fin delta1.n)).contains ⟨1, by decide⟩ = true := by decide
  have hc010 : ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin delta1.n)).contains ⟨0, by decide⟩ = true := by decide
  have hc011 : ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin delta1.n)).contains ⟨1, by decide⟩ = true := by decide
  rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1
  · have hp0 : p.toFun ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext h0
    have hp1 : p.toFun ⟨1, by decide⟩ = ⟨0, by decide⟩ := Fin.ext h1
    have hs0 := preimage_twoPts_simplices p [⟨0, by decide⟩]
    have hs1 := preimage_twoPts_simplices p [⟨1, by decide⟩]
    rw [hp0, hp1, hc00] at hs0; rw [hp0, hp1, hc10] at hs1
    exact not_equiv_empty_of_pos
      (by simp [dimC, simplicesOfDim, hs0])
      (by simp [dimC, simplicesOfDim, hs0])
      (by simp [dimC, simplicesOfDim, hs1])
      ⟨f2HomologyEquiv_trans e0 (f2HomologyEquiv_symm e1)⟩
  · have hp0 : p.toFun ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext h0
    have hp1 : p.toFun ⟨1, by decide⟩ = ⟨1, by decide⟩ := Fin.ext h1
    have hs0 := preimage_twoPts_simplices p [⟨0, by decide⟩]
    have hs01 := preimage_twoPts_simplices p [⟨0, by decide⟩, ⟨1, by decide⟩]
    rw [hp0, hp1, hc00, hc01] at hs0; rw [hp0, hp1, hc010, hc011] at hs01
    exact not_equiv_one_two
      (by simp [dimC, simplicesOfDim, hs0])
      (by simp [dimC, simplicesOfDim, hs0])
      (by simp [dimC, simplicesOfDim, hs01])
      (by simp [dimC, simplicesOfDim, hs01])
      ⟨f2HomologyEquiv_trans e0 (f2HomologyEquiv_symm e01)⟩
  · have hp0 : p.toFun ⟨0, by decide⟩ = ⟨1, by decide⟩ := Fin.ext h0
    have hp1 : p.toFun ⟨1, by decide⟩ = ⟨0, by decide⟩ := Fin.ext h1
    have hs0 := preimage_twoPts_simplices p [⟨0, by decide⟩]
    have hs01 := preimage_twoPts_simplices p [⟨0, by decide⟩, ⟨1, by decide⟩]
    rw [hp0, hp1, hc00, hc01] at hs0; rw [hp0, hp1, hc010, hc011] at hs01
    exact not_equiv_one_two
      (by simp [dimC, simplicesOfDim, hs0])
      (by simp [dimC, simplicesOfDim, hs0])
      (by simp [dimC, simplicesOfDim, hs01])
      (by simp [dimC, simplicesOfDim, hs01])
      ⟨f2HomologyEquiv_trans e0 (f2HomologyEquiv_symm e01)⟩
  · have hp0 : p.toFun ⟨0, by decide⟩ = ⟨1, by decide⟩ := Fin.ext h0
    have hp1 : p.toFun ⟨1, by decide⟩ = ⟨1, by decide⟩ := Fin.ext h1
    have hs0 := preimage_twoPts_simplices p [⟨0, by decide⟩]
    have hs1 := preimage_twoPts_simplices p [⟨1, by decide⟩]
    rw [hp0, hp1, hc01] at hs0; rw [hp0, hp1, hc11] at hs1
    exact not_equiv_empty_of_pos
      (by simp [dimC, simplicesOfDim, hs1])
      (by simp [dimC, simplicesOfDim, hs1])
      (by simp [dimC, simplicesOfDim, hs0])
      ⟨f2HomologyEquiv_trans e1 (f2HomologyEquiv_symm e0)⟩

end OMA.P_mo_180171

theorem OMA.solution : type_of% @OMA.S_mo_180171.main := by
  refine ⟨?_, OMA.P_mo_180171.les_char, OMA.P_mo_180171.connected_redundant,
    OMA.P_mo_180171.disconnected_witness, OMA.P_mo_180171.cone_reduction, ?_, ?_,
    OMA.P_mo_180171.not_hqf_delta0_delta1, OMA.P_mo_180171.not_hqf_twoPts_delta1⟩
  · classical
    refine ⟨fun E B => decide (HasHomologyQuasifib E B), fun E B => decide_eq_true_iff⟩
  · refine ⟨coneProj delta0, delta0,
      (OMA.P_mo_180171.cone_reduction delta0).2.mpr (fun d => ⟨OMA.P_mo_180171.f2HomologyEquiv_refl delta0 d⟩)⟩
  · refine ⟨coneProj delta1, delta0,
      (OMA.P_mo_180171.cone_reduction delta1).2.mpr OMA.P_mo_180171.delta1_acyclic⟩
