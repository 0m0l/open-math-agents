import OMAStatements.S_mo_104833
import Mathlib
-- Credit: @pankajarm

namespace OMA.P104833
open OMA.S_mo_104833

instance decPath (k : ℕ) : DecidableRel (pathGraph k).adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

instance decCycle (k : ℕ) : DecidableRel (cycleGraph k).adj := fun i j =>
  inferInstanceAs (Decidable (k ≥ 3 ∧
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k))))

instance decAnti (k : ℕ) : DecidableRel (antiholeGraph k).adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ (cycleGraph k).adj i j))

lemma path_adj (k : ℕ) (i j : Fin k) :
    (pathGraph k).adj i j ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := Iff.rfl

lemma cycle_adj (k : ℕ) (i j : Fin k) :
    (cycleGraph k).adj i j ↔ (k ≥ 3 ∧
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k))) := Iff.rfl

lemma anti_adj (k : ℕ) (i j : Fin k) :
    (antiholeGraph k).adj i j ↔ (i.val ≠ j.val ∧ ¬ (k ≥ 3 ∧
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k)))) := by
  change (i ≠ j ∧ _) ↔ _
  rw [Ne, Fin.ext_iff]; rfl

/-! ### a verified backtracking search for induced copies -/

section search
variable {n m : ℕ} (G : SimpleGraph n) (H : SimpleGraph m) [DecidableRel G.adj]
  [DecidableRel H.adj]

def hadj (i j : ℕ) : Bool :=
  if h : i < m ∧ j < m then decide (H.adj ⟨i, h.1⟩ ⟨j, h.2⟩) else false

def srch : ℕ → (ℕ → Fin n) → Bool
  | 0, _ => true
  | r + 1, g => (List.finRange n).any fun v =>
      ((List.range (m - (r + 1))).all fun i =>
        (g i != v) && (decide (G.adj v (g i)) == hadj H (m - (r + 1)) i)) &&
      srch r (fun i => if i = m - (r + 1) then v else g i)

lemma srch_sound (f : Fin m → Fin n) (hf : ∀ i j, f i = f j → i = j)
    (hadjf : ∀ i j, G.adj (f i) (f j) ↔ H.adj i j) :
    ∀ r, r ≤ m → ∀ g : ℕ → Fin n, (∀ i (h : i < m - r), g i = f ⟨i, by omega⟩) →
      srch G H r g = true := by
  intro r
  induction r with
  | zero => intro _ _ _; rfl
  | succ r ih =>
    intro hr g hg
    simp only [srch, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      List.mem_finRange, true_and]
    refine ⟨f ⟨m - (r + 1), by omega⟩, ?_, ?_⟩
    · intro i hi
      rw [hg i hi]
      simp only [bne_iff_ne, ne_eq, beq_iff_eq, hadj]
      refine ⟨fun h => absurd (congrArg Fin.val (hf _ _ h)) (by simp; omega), ?_⟩
      rw [dif_pos ⟨by omega, by omega⟩]
      exact decide_eq_decide.2 (hadjf _ _)
    · apply ih (by omega)
      intro i hi
      split_ifs with h
      · subst h; rfl
      · exact hg i (by omega)

def srchAll : Bool := if h : 0 < n then srch G H m (fun _ => ⟨0, h⟩) else decide (m = 0)

lemma not_induced_of_srch (h : srchAll G H = false) : ¬ HasInduced G H := by
  rintro ⟨f, hf, hadjf⟩
  unfold srchAll at h
  split_ifs at h with hn
  · rw [srch_sound G H f hf hadjf m le_rfl _ (fun i hi => by omega)] at h
    exact Bool.noConfusion h
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm] at h
    · exact absurd (f ⟨0, hm⟩).isLt (by omega)

end search

/-! ### generalities -/

lemma ind_refl {n : ℕ} (G : SimpleGraph n) : HasInduced G G :=
  ⟨id, fun _ _ h => h, fun _ _ => Iff.rfl⟩

lemma ind_trans {n m k : ℕ} {G : SimpleGraph n} {H : SimpleGraph m} {K : SimpleGraph k}
    (h1 : HasInduced G H) (h2 : HasInduced H K) : HasInduced G K := by
  obtain ⟨f, hf, hfa⟩ := h1
  obtain ⟨g, hg, hga⟩ := h2
  exact ⟨f ∘ g, fun i j h => hg _ _ (hf _ _ h), fun i j => (hfa _ _).trans (hga _ _)⟩

lemma ind_card {n m : ℕ} {G : SimpleGraph n} {H : SimpleGraph m} (h : HasInduced G H) :
    m ≤ n := by
  obtain ⟨f, hf, _⟩ := h
  simpa using Fintype.card_le_of_injective f (fun i j h => hf i j h)

lemma ind_card' {n m : ℕ} {G : SimpleGraph n} {H : SimpleGraph m} (hmn : n < m) :
    ¬ HasInduced G H := fun h => absurd (ind_card h) (by omega)

def Char {n : ℕ} (G : SimpleGraph n) : Prop :=
  ¬ HasInduced G (pathGraph 6) ∧ ¬ HasInduced G (cycleGraph 5) ∧
    (∀ k, k ≥ 6 → ¬ HasInduced G (antiholeGraph k))

/-! ### explicit embeddings -/

lemma P6_in_C (k : ℕ) (hk : 7 ≤ k) : HasInduced (cycleGraph k) (pathGraph 6) := by
  refine ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h), ?_⟩
  intro i j
  rw [cycle_adj, path_adj]
  have := i.isLt; have := j.isLt
  constructor <;> intro h <;> simp only at h ⊢ <;> omega

lemma C5_in_A5 : HasInduced (antiholeGraph 5) (cycleGraph 5) :=
  ⟨![0, 2, 4, 1, 3], by decide, by decide⟩

lemma P4_in_P6 : HasInduced (pathGraph 6) (pathGraph 4) :=
  ⟨![0, 1, 2, 3], by decide, by decide⟩

lemma P4_in_C5 : HasInduced (cycleGraph 5) (pathGraph 4) :=
  ⟨![0, 1, 2, 3], by decide, by decide⟩

lemma P4_in_A (k : ℕ) (hk : 6 ≤ k) : HasInduced (antiholeGraph k) (pathGraph 4) := by
  refine ⟨fun i => ⟨(![1, 3, 0, 2] : Fin 4 → ℕ) i, by fin_cases i <;> simp <;> omega⟩,
    ?_, ?_⟩
  · intro i j h
    have := congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    rw [anti_adj, path_adj]
    fin_cases i <;> fin_cases j <;> simp <;> omega

lemma C4_in_A (k : ℕ) (hk : 6 ≤ k) : HasInduced (antiholeGraph k) (cycleGraph 4) := by
  refine ⟨fun i => ⟨(![0, 3, 1, 4] : Fin 4 → ℕ) i, by fin_cases i <;> simp <;> omega⟩,
    ?_, ?_⟩
  · intro i j h
    have := congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    rw [anti_adj, cycle_adj]
    fin_cases i <;> fin_cases j <;> simp <;> omega

lemma t1 : ¬ HasInduced (cycleGraph 6) (pathGraph 6) := not_induced_of_srch _ _ (by decide)
lemma t2 : ¬ HasInduced (antiholeGraph 8) (cycleGraph 7) := not_induced_of_srch _ _ (by decide)
lemma t3 : ¬ HasInduced (antiholeGraph 8) (antiholeGraph 7) := not_induced_of_srch _ _ (by decide)
lemma t4 : ¬ HasInduced (antiholeGraph 8) (antiholeGraph 6) := not_induced_of_srch _ _ (by decide)
lemma t5 : ¬ HasInduced (cycleGraph 6) (cycleGraph 5) := not_induced_of_srch _ _ (by decide)
lemma t6 : ¬ HasInduced (cycleGraph 6) (antiholeGraph 6) := not_induced_of_srch _ _ (by decide)
lemma t7 : ¬ HasInduced (pathGraph 6) (cycleGraph 5) := not_induced_of_srch _ _ (by decide)
lemma t8 : ¬ HasInduced (pathGraph 6) (antiholeGraph 5) := not_induced_of_srch _ _ (by decide)
lemma t9 : ¬ HasInduced (pathGraph 6) (antiholeGraph 6) := not_induced_of_srch _ _ (by decide)
lemma t10 : ¬ HasInduced (antiholeGraph 6) (cycleGraph 5) := not_induced_of_srch _ _ (by decide)
lemma t11 : ¬ HasInduced (antiholeGraph 6) (antiholeGraph 5) := not_induced_of_srch _ _ (by decide)
lemma t12 : ¬ HasInduced (antiholeGraph 6) (pathGraph 6) := not_induced_of_srch _ _ (by decide)
lemma t13 : ¬ HasInduced (antiholeGraph 8) (cycleGraph 5) := not_induced_of_srch _ _ (by decide)
lemma t14 : ¬ HasInduced (antiholeGraph 8) (antiholeGraph 5) := not_induced_of_srch _ _ (by decide)
lemma t15 : ¬ HasInduced (antiholeGraph 8) (pathGraph 6) := not_induced_of_srch _ _ (by decide)

/-! ### the characterization -/

lemma mo_iff {n : ℕ} (G : SimpleGraph n) : IsMO104833 G ↔ Char G := by
  constructor
  · rintro ⟨hB, h6, hE, hP⟩
    refine ⟨hP, (hB 5 (by norm_num) (by norm_num)).1, fun k hk => ?_⟩
    rcases Nat.even_or_odd k with he | ho
    · by_cases h : k = 6
      · subst h; exact h6
      · have := Nat.even_iff.1 he
        exact (hE k (by omega) this).2
    · exact (hB k (by omega) (Nat.odd_iff.1 ho)).2
  · rintro ⟨hP, hC, hA⟩
    refine ⟨fun k hk hodd => ⟨fun h => ?_, fun h => ?_⟩, hA 6 le_rfl,
      fun k hk _ => ⟨fun h => hP (ind_trans h (P6_in_C k (by omega))), hA k (by omega)⟩, hP⟩
    · by_cases h5 : k = 5
      · subst h5; exact hC h
      · exact hP (ind_trans h (P6_in_C k (by omega)))
    · by_cases h5 : k = 5
      · subst h5; exact hC (ind_trans h C5_in_A5)
      · exact hA k (by omega) h

lemma char_her {n m : ℕ} {G : SimpleGraph n} {H : SimpleGraph m} (hG : Char G)
    (h : HasInduced G H) : Char H :=
  ⟨fun h' => hG.1 (ind_trans h h'), fun h' => hG.2.1 (ind_trans h h'),
    fun k hk h' => hG.2.2 k hk (ind_trans h h')⟩

def Conn {m : ℕ} (K : SimpleGraph m) : Prop :=
  ∀ s : Fin m → Prop, (∀ i j, K.adj i j → s i → s j) → ∀ i j, s i → s j

lemma conn_of_chain {m : ℕ} (K : SimpleGraph m)
    (h : ∀ t (ht : t + 1 < m), K.adj ⟨t, by omega⟩ ⟨t + 1, ht⟩) : Conn K := by
  intro s hs i j hi
  have hm : 0 < m := by have := i.isLt; omega
  have key : ∀ t (ht : t < m), (s ⟨0, hm⟩ ↔ s ⟨t, ht⟩) := by
    intro t
    induction t with
    | zero => intro _; exact Iff.rfl
    | succ t ih =>
      intro ht
      have := ih (by omega)
      constructor
      · intro h0; exact hs _ _ (h t ht) (this.1 h0)
      · intro h1; exact this.2 (hs _ _ (K.symm _ _ (h t ht)) h1)
  exact (key j.val j.isLt).1 ((key i.val i.isLt).2 hi)

lemma conn_P6 : Conn (pathGraph 6) := conn_of_chain _ (fun t ht => by rw [path_adj]; simp)
lemma conn_C5 : Conn (cycleGraph 5) := conn_of_chain _ (fun t ht => by rw [cycle_adj]; simp)

lemma conn_A (k : ℕ) (hk : 6 ≤ k) : Conn (antiholeGraph k) := by
  intro s hs
  have A : ∀ a b (ha : a < k) (hb : b < k), a ≠ b →
      ¬ (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = k) ∨ (b = 0 ∧ a + 1 = k)) →
      (s ⟨a, ha⟩ ↔ s ⟨b, hb⟩) := by
    intro a b ha hb hab hn
    constructor
    · exact hs ⟨a, ha⟩ ⟨b, hb⟩ (by rw [anti_adj]; simp only; omega)
    · exact hs ⟨b, hb⟩ ⟨a, ha⟩ (by rw [anti_adj]; simp only; omega)
  have key : ∀ i : Fin k, (s ⟨0, by omega⟩ ↔ s i) := by
    rintro ⟨t, ht⟩
    by_cases h0 : t = 0
    · subst h0; exact Iff.rfl
    by_cases h1 : t = 1
    · exact (A 0 3 (by omega) (by omega) (by omega) (by omega)).trans
        (A 3 t (by omega) ht (by omega) (by omega))
    by_cases h2 : t + 1 = k
    · exact (A 0 2 (by omega) (by omega) (by omega) (by omega)).trans
        (A 2 t (by omega) ht (by omega) (by omega))
    exact A 0 t (by omega) ht (by omega) (by omega)
  intro i j hi
  exact (key j).1 ((key i).2 hi)

lemma du_split {n m k : ℕ} (G : SimpleGraph n) (H : SimpleGraph m) (K : SimpleGraph k)
    (hK : Conn K) (h : HasInduced (disjointUnion G H) K) : HasInduced G K ∨ HasInduced H K := by
  obtain ⟨f, hf, hfa⟩ := h
  have side : ∀ i j, K.adj i j → ((f i).val < n → (f j).val < n) := by
    intro i j hij hi
    rcases (hfa i j).2 hij with ⟨_, hv, _⟩ | ⟨hu, _, _⟩
    · exact hv
    · omega
  have side2 : ∀ i j, K.adj i j → (n ≤ (f i).val → n ≤ (f j).val) := by
    intro i j hij hi
    rcases (hfa i j).2 hij with ⟨hu, _, _⟩ | ⟨_, hv, _⟩
    · omega
    · exact hv
  rcases Nat.eq_zero_or_pos k with hk | hk
  · left; subst hk; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  by_cases h0 : (f ⟨0, hk⟩).val < n
  · left
    have hall : ∀ i, (f i).val < n := fun i => hK (fun i => (f i).val < n) side _ i h0
    refine ⟨fun i => ⟨(f i).val, hall i⟩,
      fun i j h => hf _ _ (Fin.ext (by simpa using congrArg Fin.val h)), fun i j => ?_⟩
    rw [← hfa i j]
    constructor
    · intro hg; exact Or.inl ⟨hall i, hall j, hg⟩
    · rintro (⟨_, _, hg⟩ | ⟨hu, _, _⟩)
      · exact hg
      · exact absurd (hall i) (by omega)
  · right
    have hall : ∀ i, n ≤ (f i).val := fun i =>
      hK (fun i => n ≤ (f i).val) side2 ⟨0, hk⟩ i (by omega)
    refine ⟨fun i => ⟨(f i).val - n, by have := (f i).isLt; omega⟩,
      fun i j h => hf _ _ (Fin.ext (by
        have := congrArg Fin.val h; simp at this; have := hall i; have := hall j; omega)),
      fun i j => ?_⟩
    rw [← hfa i j]
    constructor
    · intro hh; exact Or.inr ⟨hall i, hall j, hh⟩
    · rintro (⟨hu, _, _⟩ | ⟨_, _, hh⟩)
      · exact absurd hu (by have := hall i; omega)
      · exact hh

lemma char_du {n m : ℕ} {G : SimpleGraph n} {H : SimpleGraph m} (hG : Char G) (hH : Char H) :
    Char (disjointUnion G H) := by
  refine ⟨fun h => ?_, fun h => ?_, fun k hk h => ?_⟩
  · rcases du_split G H _ conn_P6 h with h' | h'
    · exact hG.1 h'
    · exact hH.1 h'
  · rcases du_split G H _ conn_C5 h with h' | h'
    · exact hG.2.1 h'
    · exact hH.2.1 h'
  · rcases du_split G H _ (conn_A k hk) h with h' | h'
    · exact hG.2.2 k hk h'
    · exact hH.2.2 k hk h'

lemma au_split {n k : ℕ} (G : SimpleGraph n) (K : SimpleGraph k)
    (hK : ∀ i, ∃ j, j ≠ i ∧ ¬ K.adj i j) (h : HasInduced (addUniversal G) K) :
    HasInduced G K := by
  obtain ⟨f, hf, hfa⟩ := h
  have hall : ∀ i, (f i).val < n := by
    intro i
    by_contra hc
    have hi : (f i).val = n := by have := (f i).isLt; omega
    obtain ⟨j, hji, hnadj⟩ := hK i
    have hj : (f j).val < n := by
      have := (f j).isLt
      have : (f j).val ≠ n := fun e => hji (hf _ _ (Fin.ext (by omega)))
      omega
    exact hnadj ((hfa i j).1 (Or.inr (Or.inl ⟨hi, hj⟩)))
  refine ⟨fun i => ⟨(f i).val, hall i⟩,
    fun i j h => hf _ _ (Fin.ext (by simpa using congrArg Fin.val h)), fun i j => ?_⟩
  rw [← hfa i j]
  constructor
  · intro hg; exact Or.inl ⟨hall i, hall j, hg⟩
  · rintro (⟨_, _, hg⟩ | ⟨hu, _⟩ | ⟨hv, _⟩)
    · exact hg
    · exact absurd (hall i) (by omega)
    · exact absurd (hall j) (by omega)

lemma nodom_A (k : ℕ) (hk : 6 ≤ k) : ∀ i : Fin k, ∃ j, j ≠ i ∧ ¬ (antiholeGraph k).adj i j := by
  intro i
  refine ⟨⟨if i.val + 1 < k then i.val + 1 else 0, by split_ifs <;> omega⟩, ?_, ?_⟩
  · intro h; have := congrArg Fin.val h; simp only at this; split_ifs at this <;> omega
  · rw [anti_adj]; simp only; split_ifs <;> omega

lemma char_au {n : ℕ} {G : SimpleGraph n} (hG : Char G) : Char (addUniversal G) :=
  ⟨fun h => hG.1 (au_split G _ (by decide) h), fun h => hG.2.1 (au_split G _ (by decide) h),
    fun k hk h => hG.2.2 k hk (au_split G _ (nodom_A k hk) h)⟩

lemma fr_noP4 (m : ℕ) : ¬ HasInduced (friendshipGraph m) (pathGraph 4) := by
  rintro ⟨f, hf, hfa⟩
  have nodom : ∀ i : Fin 4, ∃ j, j ≠ i ∧ ¬ (pathGraph 4).adj i j := by decide
  have hall : ∀ i, (f i).val < 2 * m := by
    intro i; by_contra hc
    have hi : (f i).val = 2 * m := by have := (f i).isLt; omega
    obtain ⟨j, hji, hn⟩ := nodom i
    have hj : (f j).val < 2 * m := by
      have := (f j).isLt
      have : (f j).val ≠ 2 * m := fun e => hji (hf _ _ (Fin.ext (by omega)))
      omega
    exact hn ((hfa i j).1 (Or.inl ⟨hi, hj⟩))
  have h01 := (hfa 0 1).2 (by decide)
  have h12 := (hfa 1 2).2 (by decide)
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
  have : (f 0).val = (f 2).val := by
    simp only [friendshipGraph] at h01 h12
    omega
  exact absurd (hf 0 2 (Fin.ext this)) (by decide)

lemma cograph {n : ℕ} (G : SimpleGraph n) (h : ¬ HasInduced G (pathGraph 4)) : Char G :=
  ⟨fun h' => h (ind_trans h' P4_in_P6), fun h' => h (ind_trans h' P4_in_C5),
    fun k hk h' => h (ind_trans h' (P4_in_A k hk))⟩

lemma split_her {n m : ℕ} (G : SimpleGraph n) (H : SimpleGraph m) (hs : IsSplit G)
    (h : HasInduced G H) : IsSplit H := by
  obtain ⟨c, h1, h2⟩ := hs
  obtain ⟨f, hf, hfa⟩ := h
  exact ⟨fun i => c (f i), fun u v huv hu hv => (hfa u v).1 (h1 _ _ (fun e => huv (hf _ _ e)) hu hv),
    fun u v hu hv hadj => h2 _ _ hu hv ((hfa u v).2 hadj)⟩

lemma notsplit_bool {m : ℕ} (H : SimpleGraph m)
    (hb : ∀ c : Fin m → Bool, ¬ ((∀ u v, u ≠ v → c u = true → c v = true → H.adj u v) ∧
      (∀ u v, c u = false → c v = false → ¬ H.adj u v))) : ¬ IsSplit H := by
  rintro ⟨c, h1, h2⟩
  classical
  apply hb (fun i => decide (c i))
  exact ⟨fun u v huv hu hv => h1 u v huv (by simpa using hu) (by simpa using hv),
    fun u v hu hv => h2 u v (by simpa using hu) (by simpa using hv)⟩

lemma ns_P6 : ¬ IsSplit (pathGraph 6) := notsplit_bool _ (by decide)
lemma ns_C5 : ¬ IsSplit (cycleGraph 5) := notsplit_bool _ (by decide)
lemma ns_C4 : ¬ IsSplit (cycleGraph 4) := notsplit_bool _ (by decide)

lemma split_char {n : ℕ} (G : SimpleGraph n) (hs : IsSplit G) : Char G :=
  ⟨fun h => ns_P6 (split_her _ _ hs h), fun h => ns_C5 (split_her _ _ hs h),
    fun k hk h => ns_C4 (split_her _ _ hs (ind_trans h (C4_in_A k hk)))⟩

end OMA.P104833

open OMA.S_mo_104833 OMA.P104833

theorem OMA.solution : type_of% @OMA.S_mo_104833.main := by
  refine ⟨fun G => mo_iff G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m G H hG hH; rw [mo_iff] at hG ⊢; exact char_her hG hH
  · intro n m G H hG hH; rw [mo_iff] at hG hH ⊢; exact char_du hG hH
  · intro n G hG; rw [mo_iff] at hG ⊢; exact char_au hG
  · intro m; rw [mo_iff]; exact cograph _ (fr_noP4 m)
  · intro n G h; rw [mo_iff]; exact cograph G h
  · intro n G h; rw [mo_iff]; exact split_char G h
  · refine ⟨?_, ?_⟩
    · rw [mo_iff]
      exact ⟨ind_card' (by norm_num), ind_card' (by norm_num), fun k hk => ind_card' (by omega)⟩
    · rw [mo_iff]
      refine ⟨t1, t5, fun k hk => ?_⟩
      by_cases h6 : k = 6
      · subst h6; exact t6
      · exact ind_card' (by omega)
  · refine ⟨⟨?_, ?_, fun h => h.2.2.2 (ind_refl _)⟩, ⟨ind_card' (by norm_num),
      fun k hk => ind_card' (by omega),
      fun h => (h.1 5 (by norm_num) (by norm_num)).1 (ind_refl _)⟩,
      ⟨?_, t12, fun h => h.2.1 (ind_refl _)⟩, ⟨?_, t15, t4,
        fun h => (h.2.2.1 8 le_rfl rfl).2 (ind_refl _)⟩⟩
    · intro k hk hodd
      by_cases h5 : k = 5
      · subst h5; exact ⟨t7, t8⟩
      · exact ⟨ind_card' (by omega), ind_card' (by omega)⟩
    · intro k hk
      by_cases h5 : k = 5
      · subst h5; exact t8
      by_cases h6 : k = 6
      · subst h6; exact t9
      exact ind_card' (by omega)
    · intro k hk hodd
      by_cases h5 : k = 5
      · subst h5; exact ⟨t10, t11⟩
      · exact ⟨ind_card' (by omega), ind_card' (by omega)⟩
    · intro k hk hodd
      by_cases h5 : k = 5
      · subst h5; exact ⟨t13, t14⟩
      by_cases h7 : k = 7
      · subst h7; exact ⟨t2, t3⟩
      exact ⟨ind_card' (by omega), ind_card' (by omega)⟩
