import OMAStatements.S_mo_59545
import Mathlib
namespace OMA_H_O
open OMA.S_mo_59545

theorem cut {p q A B : List ℕ} {c : ℕ} (h : p ++ c :: q = A ++ B) :
    (∃ q1, A = p ++ c :: q1 ∧ q = q1 ++ B) ∨ (∃ p2, p = A ++ p2 ∧ B = p2 ++ c :: q) := by
  induction A generalizing p with
  | nil => right; exact ⟨p, by simp, by simpa using h.symm⟩
  | cons a A ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      left; exact ⟨A, by simp [h.1], h.2⟩
    | cons e p =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨q1, h1, h2⟩ | ⟨p2, h1, h2⟩
      · left; exact ⟨q1, by simp [h.1, h1], h2⟩
      · right; exact ⟨p2, by simp [h.1, h1], h2⟩

def Srt (w : List ℕ) : Prop := w.Pairwise (· < ·)

def Sh (P1 : List ℕ) (c : ℕ) (P2 : List ℕ) (b : ℕ) : Prop :=
  Srt (P1 ++ c :: P2) ∧ (∀ a ∈ P1, a < b) ∧ b ≤ c

theorem srt_lt {p q : List ℕ} {b c : ℕ} (h : Srt (p ++ b :: q)) (hc : c ∈ p) : c < b := by
  unfold Srt at h
  rw [List.pairwise_append] at h
  exact h.2.2 c hc b (by simp)

theorem nsrt {P1 P2 q : List ℕ} {b c : ℕ} (h : Sh P1 c P2 b) :
    ¬ Srt (P1 ++ c :: (P2 ++ b :: q)) := by
  intro h1
  have h2 : Srt ((P1 ++ c :: P2) ++ b :: q) := by simpa using h1
  have := srt_lt h2 (c := c) (by simp)
  have := h.2.2
  omega

theorem uniq {P1 P2 q P1' P2' q' : List ℕ} {b c b' c' : ℕ}
    (e : P1 ++ c :: (P2 ++ b :: q) = P1' ++ c' :: (P2' ++ b' :: q'))
    (h : Sh P1 c P2 b) (h' : Sh P1' c' P2' b') :
    P1 = P1' ∧ c = c' ∧ P2 = P2' ∧ b = b' ∧ q = q' := by
  have e1 : (P1' ++ c' :: P2') ++ b' :: q' = (P1 ++ c :: P2) ++ b :: q := by simpa using e.symm
  have key : (P1' ++ c' :: P2') = (P1 ++ c :: P2) ∧ b = b' ∧ q = q' := by
    rcases cut e1 with ⟨q1, h1, h2⟩ | ⟨p2, h1, h2⟩
    · exfalso
      have h3 := h.1
      rw [h1] at h3
      have := srt_lt h3 (c := c') (by simp)
      have := h'.2.2
      omega
    · cases p2 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2
        exact ⟨by simpa using h1, h2.1, h2.2⟩
      | cons z p3 =>
        exfalso
        simp only [List.cons_append, List.cons.injEq] at h2
        have h3 := h'.1
        rw [h1, ← h2.1] at h3
        have := srt_lt h3 (c := c) (by simp)
        have := h.2.2
        omega
  obtain ⟨k1, k2, k3⟩ := key
  subst k2 k3
  rcases cut k1.symm with ⟨q1, h1, h2⟩ | ⟨p2, h1, h2⟩
  · exfalso
    have := h'.2.1 c (by rw [h1]; simp)
    have := h.2.2
    omega
  · cases p2 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact ⟨by simpa using h1, h2.1.symm, h2.2.symm, rfl, rfl⟩
    | cons z p3 =>
      exfalso
      simp only [List.cons_append, List.cons.injEq] at h2
      have := h.2.1 c' (by rw [h1, h2.1]; simp)
      have := h'.2.2
      omega

theorem splitS (v : List ℕ) (a : ℕ) (h : Srt v) :
    ∃ P Q, v = P ++ Q ∧ (∀ x ∈ P, x < a) ∧ (∀ x ∈ Q, a ≤ x) := by
  induction v with
  | nil => exact ⟨[], [], by simp⟩
  | cons z v ih =>
    have h' := List.pairwise_cons.1 h
    by_cases hz : z < a
    · obtain ⟨P, Q, h1, h2, h3⟩ := ih h'.2
      refine ⟨z :: P, Q, by simp [h1], ?_, h3⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hz
      · exact h2 x hx
    · refine ⟨[], z :: v, by simp, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h'.1 x hx
        omega

theorem parse (w : List ℕ) : Srt w ∨ ∃ P1 c P2 b q, w = P1 ++ c :: (P2 ++ b :: q) ∧ Sh P1 c P2 b := by
  induction w using List.reverseRecOn with
  | nil => left; exact List.Pairwise.nil
  | append_singleton v a ih =>
    rcases ih with h | ⟨P1, c, P2, b, q, h1, h2⟩
    · obtain ⟨P, Q, h1, h2, h3⟩ := splitS v a h
      cases Q with
      | nil =>
        left
        simp only [List.append_nil] at h1
        subst h1
        unfold Srt
        rw [List.pairwise_append]
        exact ⟨h, by simp, by simpa using h2⟩
      | cons c Q =>
        right
        exact ⟨P, c, Q, a, [], by simp [h1], by rw [← h1]; exact h, h2, h3 c (by simp)⟩
    · right
      exact ⟨P1, c, P2, b, q ++ [a], by simp [h1], h2⟩

theorem er_comm (w : List ℕ) (i j : ℕ) (h : i < j) :
    (w.eraseIdx j).eraseIdx i = (w.eraseIdx i).eraseIdx (j-1) := by
  induction w generalizing i j with
  | nil => simp
  | cons a w ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j-1, by omega⟩
    cases i with
    | zero => simp
    | succ i =>
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j-1, by omega⟩
      have := ih i (j+1) (by omega)
      simpa using this

theorem er_l {p : List ℕ} {i : ℕ} (h : i < p.length) (t : List ℕ) :
    (p ++ t).eraseIdx i = p.eraseIdx i ++ t := List.eraseIdx_append_of_lt_length h t

theorem er_m (p : List ℕ) (c : ℕ) (t : List ℕ) : (p ++ c :: t).eraseIdx p.length = p ++ t := by
  rw [List.eraseIdx_append_of_length_le (le_refl _)]; simp

theorem er_r {p : List ℕ} {i : ℕ} (h : p.length < i) (c : ℕ) (t : List ℕ) :
    (p ++ c :: t).eraseIdx i = p ++ c :: t.eraseIdx (i - p.length - 1) := by
  rw [List.eraseIdx_append_of_length_le (by omega)]
  obtain ⟨j, hj⟩ : ∃ j, i - p.length = j + 1 := ⟨i - p.length - 1, by omega⟩
  rw [hj]; simp

theorem len_er {w : List ℕ} {i : ℕ} (h : i < w.length) : (w.eraseIdx i).length = w.length - 1 :=
  List.length_eraseIdx_of_lt h

theorem fillFace {P1 Q q : List ℕ} {b i : ℕ} (h : Sh P1 b Q b) (hi : i ≠ P1.length) :
    (∃ P' Q' q', (P1 ++ b :: (Q ++ b :: q)).eraseIdx i = P' ++ b :: (Q' ++ b :: q') ∧ Sh P' b Q' b)
    ∨ (P1 ++ b :: (Q ++ b :: q)).eraseIdx i = P1 ++ b :: (Q ++ q) := by
  rcases lt_or_gt_of_ne hi with h1 | h1
  · left
    refine ⟨P1.eraseIdx i, Q, q, er_l h1 _, ?_, ?_, le_refl _⟩
    · exact List.Pairwise.sublist (List.Sublist.append (List.eraseIdx_sublist _ _) (List.Sublist.refl _)) h.1
    · intro a ha
      exact h.2.1 a (List.mem_of_mem_eraseIdx ha)
  · rw [er_r h1]
    generalize i - P1.length - 1 = j
    rcases lt_trichotomy j Q.length with h2 | h2 | h2
    · left
      refine ⟨P1, Q.eraseIdx j, q, by rw [er_l h2], ?_, h.2.1, le_refl _⟩
      exact List.Pairwise.sublist (List.Sublist.append (List.Sublist.refl _)
        (List.Sublist.cons_cons _ (List.eraseIdx_sublist _ _))) h.1
    · right; subst h2; rw [er_m]
    · left; exact ⟨P1, Q, q.eraseIdx (j - Q.length - 1), by rw [er_r h2], h⟩

variable {A : Type} (X : Ops A)

open Classical in
noncomputable def T (u : List ℕ) : ℕ → A → A
  | 0, y => y
  | m+1, y => T u m (if m ∈ u then y else X.d m y)

open Classical in
noncomputable def cn (u : List ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => cn u m + (if m ∈ u then 1 else 0)

theorem cn_flt (u : List ℕ) (m : ℕ) : cn u m = ((List.range m).filter (fun a => decide (a ∈ u))).length := by
  induction m with
  | zero => simp [cn]
  | succ m ih =>
    rw [cn, ih, List.range_succ, List.filter_append, List.length_append]
    by_cases h : m ∈ u <;> simp [h]

theorem flt {p u : List ℕ} {c : ℕ} (hp : Srt p) (h1 : ∀ a ∈ p, a < c) (h2 : ∀ a < c, (a ∈ u ↔ a ∈ p)) :
    (List.range c).filter (fun a => decide (a ∈ u)) = p := by
  have hs : Srt ((List.range c).filter (fun a => decide (a ∈ u))) :=
    List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
  refine List.Perm.eq_of_pairwise (le := (· < ·)) ?_ hs hp ?_
  · intro a b _ _ h h'
    exact absurd h' (by have : a < b := h; simp; omega)
  · rw [List.perm_ext_iff_of_nodup (hs.imp (fun h => ne_of_lt h)) (hp.imp (fun h => ne_of_lt h))]
    intro a
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨h, h'⟩; exact (h2 a h).1 h'
    · intro h; exact ⟨h1 a h, (h2 a (h1 a h)).2 h⟩

variable {X}

theorem T_congr {u u' : List ℕ} {m : ℕ} (h : ∀ a < m, (a ∈ u ↔ a ∈ u')) (y : A) : T X u m y = T X u' m y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    have e := h m (by omega)
    simp only [T, e]
    exact ih (fun a ha => h a (by omega)) _

theorem T_cell (hL : Laws X) {u : List ℕ} {m N : ℕ} {y : A} (hy : X.cell N y) (hm : m ≤ N) :
    X.cell (N - m + cn u m) (T X u m y) := by
  induction m generalizing N y with
  | zero => simpa [T, cn] using hy
  | succ m ih =>
    by_cases h : m ∈ u
    · simp only [T, cn, h, if_true]
      have := ih hy (by omega)
      rwa [show N - (m+1) + (cn u m + 1) = N - m + cn u m by omega]
    · simp only [T, cn, h, if_false]
      have := ih (hL.face hy m (by omega)) (by omega)
      rwa [show N - (m+1) + (cn u m + 0) = N - 1 - m + cn u m by omega]

theorem T_A (hL : Laws X) {u : List ℕ} {m N i : ℕ} {y : A} (hy : X.cell N y) (hm : m + i < N) :
    X.d (cn u m + i) (T X u m y) = T X u m (X.d (m+i) y) := by
  induction m generalizing N y i with
  | zero => simp [T, cn]
  | succ m ih =>
    by_cases h : m ∈ u
    · simp only [T, cn, h, if_true]
      have := ih (i := i+1) hy (by omega)
      rw [show cn u m + 1 + i = cn u m + (i+1) by omega, this, show m + 1 + i = m + (i+1) by omega]
    · simp only [T, cn, h, if_false]
      have := ih (i := i) (hL.face hy m (by omega)) (by omega)
      rw [show cn u m + 0 + i = cn u m + i by omega, this,
        hL.dd hy m (m+1+i) (by omega) (by omega), show m + 1 + i - 1 = m + i by omega]

theorem T_B (hL : Laws X) {u u' : List ℕ} {c m N : ℕ} {y : A} (hy : X.cell N y) (hm : m ≤ N) (hc : c < m)
    (hcu : c ∈ u) (h' : ∀ a, a ∈ u' ↔ (a ∈ u ∧ a ≠ c)) :
    X.d (cn u c) (T X u m y) = T X u' m y := by
  induction m generalizing N y with
  | zero => omega
  | succ m ih =>
    by_cases hcm : c = m
    · subst hcm
      have h1 : c ∉ u' := by rw [h']; simp
      simp only [T, hcu, h1, if_true, if_false]
      have := T_A hL (u := u) (m := c) (i := 0) hy (by omega)
      simp only [Nat.add_zero] at this
      rw [this]
      apply T_congr
      intro a ha
      rw [h']
      constructor
      · intro h; exact ⟨h, by omega⟩
      · intro h; exact h.1
    · have h1 : m ∈ u' ↔ m ∈ u := by
        rw [h']
        constructor
        · intro h; exact h.1
        · intro h; exact ⟨h, by omega⟩
      by_cases h : m ∈ u
      · simp only [T, h1, h, if_true]
        exact ih hy (by omega) (by omega)
      · simp only [T, h1, h, if_false]
        exact ih (hL.face hy m (by omega)) (by omega) (by omega)

theorem T_id {u : List ℕ} {m : ℕ} {y : A} (h : ∀ a < m, a ∈ u) : T X u m y = y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [T, h m (by omega), if_true]
    exact ih (fun a ha => h a (by omega))

variable (X)
inductive Val (k : ℕ) (x : A) : List ℕ → A → Prop
  | srt (w) : Srt w → Val k x w (T X w k x)
  | deg (w P1 b q y) : w = P1 ++ b :: ([] ++ b :: q) → Sh P1 b [] b → Val k x (P1 ++ b :: q) y →
      Val k x w (X.s P1.length y)
  | fill (w P1 b c P2 q y) : w = P1 ++ b :: ((c :: P2) ++ b :: q) → Sh P1 b (c :: P2) b →
      X.cell w.length y → X.thin y →
      (∀ i, i < w.length → i ≠ P1.length → Val k x (w.eraseIdx i) (X.d i y)) → Val k x w y
  | miss (w P1 c P2 b q y) : w = P1 ++ c :: (P2 ++ b :: q) → Sh P1 c P2 b → b < c →
      Val k x (P1 ++ b :: ((c :: P2) ++ b :: q)) y → Val k x w (X.d P1.length y)

def GG (k : ℕ) (x : A) (w : List ℕ) (y : A) : Prop :=
  Val X k x w y ∧ X.cell w.length y ∧ (¬ w.Nodup → X.thin y) ∧
    ∀ i, i < w.length → Val X k x (w.eraseIdx i) (X.d i y)
def Good (k : ℕ) (x : A) (w : List ℕ) : Prop := ∃ y, GG X k x w y
variable {X}

theorem huniq (hL : Laws X) {k r : ℕ} (hk : 2 ≤ k) (hr : r < k) {a b : A} (ha : X.cell k a) (hb : X.cell k b)
    (ta : X.thin a) (tb : X.thin b) (h : ∀ i, i < k → i ≠ r → X.d i a = X.d i b) : a = b := by
  refine (hL.horn k hk r hr (fun i => X.d i b) (fun i hi _ => hL.face hb i hi) ?_).unique
    ⟨ha, ta, h⟩ ⟨hb, tb, fun _ _ _ => rfl⟩
  intro i j hij hj _ _
  exact hL.dd hb i j hij hj

theorem det (hL : Laws X) {k : ℕ} {x : A} {w : List ℕ} {y : A} (h : Val X k x w y) :
    ∀ z, Val X k x w z → y = z := by
  induction h with
  | srt w hs =>
    intro z hz
    cases hz with
    | srt => rfl
    | deg _ P1 b q y e h => subst e; exact absurd hs (nsrt h)
    | fill _ P1 b c P2 q y e h => subst e; exact absurd hs (nsrt h)
    | miss _ P1 c P2 b q y e h => subst e; exact absurd hs (nsrt h)
  | deg w P1 b q y e h hv ih =>
    intro z hz
    cases hz with
    | srt _ hs => subst e; exact absurd hs (nsrt h)
    | deg _ P1' b' q' y' e' h' hv' =>
      obtain ⟨rfl, rfl, _, _, rfl⟩ := uniq (e.symm.trans e') h h'
      rw [ih _ hv']
    | fill _ P1' b' c' P2' q' y' e' h' =>
      have := (uniq (e.symm.trans e') h h').2.2.1
      simp at this
    | miss _ P1' c' P2' b' q' y' e' h' hlt =>
      have := uniq (e.symm.trans e') h h'
      omega
  | fill w P1 b c P2 q y e h hc ht hv ih =>
    intro z hz
    cases hz with
    | srt _ hs => subst e; exact absurd hs (nsrt h)
    | deg _ P1' b' q' y' e' h' hv' =>
      have := (uniq (e.symm.trans e') h h').2.2.1
      simp at this
    | fill _ P1' b' c' P2' q' y' e' h' hc' ht' hv' =>
      obtain ⟨rfl, _⟩ := uniq (e.symm.trans e') h h'
      have hl : w.length = P1.length + P2.length + q.length + 3 := by rw [e]; simp; omega
      exact huniq hL (by omega) (r := P1.length) (by omega) hc hc' ht ht'
        (fun i hi hr => ih i hi hr _ (hv' i hi hr))
    | miss _ P1' c' P2' b' q' y' e' h' hlt =>
      have := uniq (e.symm.trans e') h h'
      omega
  | miss w P1 c P2 b q y e h hlt hv ih =>
    intro z hz
    cases hz with
    | srt _ hs => subst e; exact absurd hs (nsrt h)
    | deg _ P1' b' q' y' e' h' hv' =>
      have := uniq (e.symm.trans e') h h'
      omega
    | fill _ P1' b' c' P2' q' y' e' h' =>
      have := uniq (e.symm.trans e') h h'
      omega
    | miss _ P1' c' P2' b' q' y' e' h' hlt' hv' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := uniq (e.symm.trans e') h h'
      rw [ih _ hv']

theorem good_srt (hL : Laws X) {k : ℕ} {x : A} (hx : X.cell k x) {w : List ℕ} (hw : ∀ a ∈ w, a < k)
    (hs : Srt w) : Good X k x w := by
  refine ⟨T X w k x, Val.srt w hs, ?_, ?_, ?_⟩
  · have := T_cell hL (u := w) hx (le_refl k)
    rwa [cn_flt, flt hs hw (fun a _ => Iff.rfl), Nat.sub_self, Nat.zero_add] at this
  · intro h; exact absurd (hs.imp (fun h => ne_of_lt h)) h
  · intro i hi
    obtain ⟨p, c, q, e, hp⟩ : ∃ p c q, w = p ++ c :: q ∧ p.length = i :=
      ⟨w.take i, w[i], w.drop (i+1), by simp, by simp; omega⟩
    subst hp
    subst e
    rw [er_m]
    have hs' : Srt (p ++ q) :=
      List.Pairwise.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)) hs
    have hpp := List.pairwise_append.1 hs
    have hcq := (List.pairwise_cons.1 hpp.2.1).1
    have hpc : ∀ a ∈ p, a < c := fun a ha => srt_lt hs ha
    have hcn : cn (p ++ c :: q) c = p.length := by
      rw [cn_flt, flt hpp.1 hpc]
      intro a ha
      constructor
      · intro h
        rcases List.mem_append.1 h with h | h
        · exact h
        · rcases List.mem_cons.1 h with h | h
          · omega
          · have := hcq a h
            omega
      · intro h; exact List.mem_append_left _ h
    have hB := T_B hL (u := p ++ c :: q) (u' := p ++ q) (c := c) hx (le_refl k) (hw c (by simp)) (by simp) (by
      intro a
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl h, ne_of_lt (hpc a h)⟩
        · exact ⟨Or.inr (Or.inr h), ne_of_gt (hcq a h)⟩
      · rintro ⟨h | h | h, h'⟩
        · exact Or.inl h
        · exact absurd h h'
        · exact Or.inr h)
    rw [hcn] at hB
    rw [hB]
    exact Val.srt _ hs'

theorem good_deg (hL : Laws X) {k : ℕ} {x : A} {P1 q : List ℕ} {b : ℕ} (h : Sh P1 b [] b)
    (hg : Good X k x (P1 ++ b :: q)) : Good X k x (P1 ++ b :: ([] ++ b :: q)) := by
  obtain ⟨y, hv, hc, ht, hf⟩ := hg
  have hl : (P1 ++ b :: q).length = P1.length + q.length + 1 := by simp; omega
  have hl' : (P1 ++ b :: ([] ++ b :: q)).length = (P1 ++ b :: q).length + 1 := by simp; omega
  have hd := hL.degen hc P1.length (by omega)
  refine ⟨X.s P1.length y, Val.deg _ P1 b q y rfl h hv, by rw [hl']; exact hd.1, fun _ => hd.2, ?_⟩
  intro i hi
  have hds := hL.ds hc P1.length (by omega)
  rcases lt_trichotomy i P1.length with h1 | h1 | h1
  · rw [hL.dsL hc i P1.length h1 (by omega), er_l h1, ← len_er h1]
    refine Val.deg _ (P1.eraseIdx i) b q _ rfl ⟨?_, ?_, le_refl _⟩ ?_
    · exact List.Pairwise.sublist (List.Sublist.append (List.eraseIdx_sublist _ _) (List.Sublist.refl _)) h.1
    · intro a ha
      exact h.2.1 a (List.mem_of_mem_eraseIdx ha)
    · have := hf i (by omega)
      rwa [er_l h1] at this
  · subst h1; rw [er_m, hds.1]; exact hv
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
    rcases eq_or_lt_of_le (show P1.length ≤ j by omega) with h2 | h2
    · subst h2; rw [hds.2, er_r h1]; simpa using hv
    · rw [hL.dsR hc j P1.length h2 (by omega), er_r h1]
      have := hf j (by omega)
      rw [er_r h2] at this
      refine Val.deg _ P1 b (q.eraseIdx (j - P1.length - 1)) _ ?_ h this
      obtain ⟨t, rfl⟩ : ∃ t, j = P1.length + 1 + t := ⟨j - P1.length - 1, by omega⟩
      rw [show P1.length + 1 + t + 1 - P1.length - 1 = t + 1 by omega,
        show P1.length + 1 + t - P1.length - 1 = t by omega]
      simp

theorem nd {P1 Q q : List ℕ} {b : ℕ} : ¬ (P1 ++ b :: (Q ++ b :: q)).Nodup := by
  intro h
  have := (List.nodup_append.1 h).2.1
  simp at this

theorem sh_miss {P1 P2 : List ℕ} {b c : ℕ} (h : Sh P1 b (c :: P2) b) : Sh P1 c P2 b ∧ b < c := by
  have h1 : Srt (b :: c :: P2) := (List.pairwise_append.1 h.1).2.1
  have h2 : b < c := (List.pairwise_cons.1 h1).1 c (by simp)
  refine ⟨⟨?_, h.2.1, h2.le⟩, h2⟩
  exact List.Pairwise.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)) h.1

theorem miss_sh {P1 P2 : List ℕ} {b c : ℕ} (h : Sh P1 c P2 b) (h2 : b < c) : Sh P1 b (c :: P2) b := by
  obtain ⟨h1, h3, h4⟩ := h
  refine ⟨?_, h3, le_refl _⟩
  unfold Srt at *
  rw [List.pairwise_append, List.pairwise_cons] at *
  refine ⟨h1.1, ⟨?_, List.pairwise_cons.2 h1.2.1⟩, ?_⟩
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h2
    · exact h2.trans (h1.2.1.1 a ha)
  · intro a ha d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h3 a ha
    · exact h1.2.2 a ha d hd

theorem good_fill (hL : Laws X) {k : ℕ} {x : A} {P1 P2 q : List ℕ} {b c : ℕ} (h : Sh P1 b (c :: P2) b)
    (hg : ∀ i, i < (P1 ++ b :: ((c :: P2) ++ b :: q)).length → i ≠ P1.length →
      Good X k x ((P1 ++ b :: ((c :: P2) ++ b :: q)).eraseIdx i)) :
    Good X k x (P1 ++ b :: ((c :: P2) ++ b :: q)) := by
  have hnd : ¬ (P1 ++ b :: ((c :: P2) ++ b :: q)).Nodup := nd
  have hr : (P1 ++ b :: ((c :: P2) ++ b :: q)).eraseIdx P1.length = P1 ++ c :: (P2 ++ b :: q) := by
    rw [er_m]; simp
  have hl : (P1 ++ b :: ((c :: P2) ++ b :: q)).length = P1.length + P2.length + q.length + 3 := by
    simp; omega
  generalize hw : P1 ++ b :: ((c :: P2) ++ b :: q) = w at *
  haveI : Nonempty A := ⟨x⟩
  choose! f hf using hg
  obtain ⟨y, ⟨hc, ht, hy⟩, _⟩ := hL.horn w.length (by omega) P1.length (by omega) f
    (fun i hi hn => by have := (hf i hi hn).2.1; rwa [len_er hi] at this)
    (by
      intro i j hij hj hi' hj'
      have h1 := (hf j hj hj').2.2.2 i (by rw [len_er hj]; omega)
      have h2 := (hf i (by omega) hi').2.2.2 (j-1) (by rw [len_er (by omega)]; omega)
      rw [er_comm w i j hij] at h1
      exact det hL h1 _ h2)
  have hv : Val X k x w y := Val.fill w P1 b c P2 q y hw.symm h hc ht
    (fun i hi hn => by rw [hy i hi hn]; exact (hf i hi hn).1)
  refine ⟨y, hv, hc, fun _ => ht, ?_⟩
  intro i hi
  by_cases hn : i = P1.length
  · subst hn
    rw [hr]
    exact Val.miss _ P1 c P2 b q y rfl (sh_miss h).1 (sh_miss h).2 (by rw [hw]; exact hv)
  · rw [hy i hi hn]; exact (hf i hi hn).1

theorem good_miss (hL : Laws X) {k : ℕ} {x : A} {P1 P2 q : List ℕ} {b c : ℕ} (h : Sh P1 b (c :: P2) b)
    (hg : ∀ i, i < (P1 ++ b :: ((c :: P2) ++ b :: q)).length → i ≠ P1.length →
      Good X k x ((P1 ++ b :: ((c :: P2) ++ b :: q)).eraseIdx i)) :
    Good X k x (P1 ++ c :: (P2 ++ b :: q)) := by
  obtain ⟨y, hv, hc, ht, hf⟩ := good_fill hL h hg
  have hnd : ¬ (P1 ++ b :: ((c :: P2) ++ b :: q)).Nodup := nd
  have hr : (P1 ++ b :: ((c :: P2) ++ b :: q)).eraseIdx P1.length = P1 ++ c :: (P2 ++ b :: q) := by
    rw [er_m]; simp
  have hl : (P1 ++ b :: ((c :: P2) ++ b :: q)).length = P1.length + P2.length + q.length + 3 := by
    simp; omega
  have hthin : ¬ (P1 ++ c :: (P2 ++ b :: q)).Nodup →
      ∀ i, i ≠ P1.length → ¬ ((P1 ++ b :: ((c :: P2) ++ b :: q)).eraseIdx i).Nodup := by
    intro hn i hi
    rcases fillFace (q := q) h hi with ⟨P', Q', q', e, _⟩ | e
    · rw [e]; exact nd
    · rw [e]
      intro h3
      apply hn
      refine (List.Perm.nodup_iff ?_).1 h3
      refine List.Perm.append_left P1 ?_
      have : (b :: ((c :: P2) ++ q)).Perm ((c :: P2) ++ b :: q) := List.perm_middle.symm
      simpa using this
  generalize hw : P1 ++ b :: ((c :: P2) ++ b :: q) = w at *
  have hlr := len_er (w := w) (i := P1.length) (by omega)
  have hface : ∀ i, i < w.length → i ≠ P1.length → GG X k x (w.eraseIdx i) (X.d i y) := by
    intro i hi hn
    obtain ⟨z, hz⟩ := hg i hi hn
    rw [det hL (hf i hi) _ hz.1]; exact hz
  have hv' := hf P1.length (by omega)
  rw [← hr]
  refine ⟨X.d P1.length y, hv', ?_, ?_, ?_⟩
  · rw [hlr]; exact hL.face hc _ (by omega)
  · intro hn
    refine hL.close hc (by omega) (ht hnd) _ (by omega) ?_
    intro i hi hne
    exact (hface i hi hne).2.2.1 (hthin (by rwa [hr] at hn) i hne)
  · intro i hi
    rw [hlr] at hi
    by_cases h1 : i < P1.length
    · rw [hL.dd hc i _ h1 (by omega), er_comm _ _ _ h1]
      exact (hface i (by omega) (by omega)).2.2.2 _ (by rw [len_er (by omega)]; omega)
    · have h2 := er_comm w P1.length (i+1) (by omega)
      have h3 := hL.dd hc P1.length (i+1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h2 h3
      rw [← h2, ← h3]
      exact (hface (i+1) (by omega) (by omega)).2.2.2 _ (by rw [len_er (by omega)]; omega)

theorem allGood (hL : Laws X) {k : ℕ} {x : A} (hx : X.cell k x) :
    ∀ L, ∀ w : List ℕ, w.length = L → (∀ a ∈ w, a < k) → Good X k x w := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L IH =>
  have hB : ∀ P1 b Q q, (P1 ++ b :: (Q ++ b :: q)).length = L → (∀ a ∈ (P1 ++ b :: (Q ++ b :: q)), a < k) →
      Sh P1 b Q b → Good X k x (P1 ++ b :: (Q ++ b :: q)) := by
    intro P1 b Q q hl hw h
    cases Q with
    | nil =>
      apply good_deg hL h
      refine IH _ ?_ _ rfl ?_
      · rw [← hl]; simp
      · intro a ha
        apply hw
        simp at ha ⊢
        tauto
    | cons c P2 =>
      apply good_fill hL h
      intro i hi _
      refine IH _ ?_ _ rfl ?_
      · rw [len_er hi]; omega
      · intro a ha; exact hw a (List.mem_of_mem_eraseIdx ha)
  have hC : ∀ t, ∀ w : List ℕ, w.length = L → (∀ a ∈ w, a < k) →
      (∀ P1 c P2 b q, w = P1 ++ c :: (P2 ++ b :: q) → Sh P1 c P2 b → b < c → q.length < t) → Good X k x w := by
    intro t
    induction t with
    | zero =>
      intro w hl hw hm
      rcases parse w with h | ⟨P1, c, P2, b, q, e, h⟩
      · exact good_srt hL hx hw h
      · rcases eq_or_lt_of_le h.2.2 with h1 | h1
        · subst h1 e; exact hB _ _ _ _ hl hw h
        · exact absurd (hm _ _ _ _ _ e h h1) (by omega)
    | succ t ih =>
      intro w hl hw hm
      rcases parse w with h | ⟨P1, c, P2, b, q, e, h⟩
      · exact good_srt hL hx hw h
      · rcases eq_or_lt_of_le h.2.2 with h1 | h1
        · subst h1 e; exact hB _ _ _ _ hl hw h
        · have hq := hm _ _ _ _ _ e h h1
          subst e
          have hs := miss_sh h h1
          apply good_miss hL hs
          intro i hi hn
          have hl2 : ((P1 ++ b :: ((c :: P2) ++ b :: q)).eraseIdx i).length = L := by
            rw [len_er hi, ← hl]; simp
          have hw2 : ∀ a ∈ (P1 ++ b :: ((c :: P2) ++ b :: q)).eraseIdx i, a < k := by
            intro a ha
            apply hw
            have := List.mem_of_mem_eraseIdx ha
            simp at this ⊢
            tauto
          rcases fillFace (q := q) hs hn with ⟨P', Q', q', e, h'⟩ | e
          · rw [e] at hl2 hw2 ⊢
            exact hB _ _ _ _ hl2 hw2 h'
          · rw [e] at hl2 hw2 ⊢
            apply ih _ hl2 hw2
            intro R1 c' R2 b' q' e' h' _
            have e2 : (R1 ++ c' :: R2) ++ b' :: q' = (P1 ++ b :: (c :: P2)) ++ q := by
              simpa using e'.symm
            rcases cut e2 with ⟨q1, h3, _⟩ | ⟨p2, _, h4⟩
            · exfalso
              have h5 := hs.1
              rw [h3] at h5
              have := srt_lt h5 (c := c') (by simp)
              have := h'.2.2
              omega
            · have := congrArg List.length h4
              simp at this
              omega
  intro w hl hw
  refine hC (L+1) w hl hw ?_
  intro P1 c P2 b q e _ _
  rw [e] at hl
  simp at hl
  omega

theorem getGG (hL : Laws X) {k : ℕ} {x : A} (hx : X.cell k x) {w : List ℕ} {y : A} (hw : ∀ a ∈ w, a < k)
    (h : Val X k x w y) : GG X k x w y := by
  obtain ⟨z, hz⟩ := allGood hL hx _ w rfl hw
  rw [det hL h _ hz.1]; exact hz

theorem degen_law (hL : Laws X) {k : ℕ} {x : A} (hx : X.cell k x) : ∀ N, ∀ p q : List ℕ, ∀ a y z,
    (p ++ a :: q).length = N → (∀ e ∈ p ++ a :: q, e < k) → Val X k x (p ++ a :: q) y →
    Val X k x (p ++ a :: a :: q) z → z = X.s p.length y := by
  intro N
  induction N with
  | zero => intro p q a y z h; simp at h
  | succ N ih =>
    intro p q a y z hl hw hy hz
    have hw' : ∀ e ∈ p ++ a :: a :: q, e < k := by
      intro e he; apply hw; simp at he ⊢; tauto
    obtain ⟨_, yc, _, yf⟩ := getGG hL hx hw hy
    obtain ⟨_, zc, zt, zf⟩ := getGG hL hx hw' hz
    have hl1 : (p ++ a :: q).length = p.length + q.length + 1 := by simp +arith
    have hl2 : (p ++ a :: a :: q).length = (p ++ a :: q).length + 1 := by simp +arith
    have hd := hL.degen yc p.length (by omega)
    have hds := hL.ds yc p.length (by omega)
    rw [hl2] at zc
    refine huniq hL (by omega) (r := p.length) (by omega) zc hd.1 (zt (nd (Q := []))) hd.2 ?_
    intro i hi hn
    have hzi := zf i (by omega)
    rcases lt_or_gt_of_ne hn with h1 | h1
    · rw [hL.dsL yc i p.length h1 (by omega), ← len_er h1]
      have hyi := yf i (by omega)
      rw [er_l h1] at hzi hyi
      have hb : ∀ e ∈ p.eraseIdx i ++ a :: q, e < k := by
        intro e he
        rw [← er_l h1] at he
        exact hw e (List.mem_of_mem_eraseIdx he)
      refine ih _ _ _ _ _ ?_ hb hyi hzi
      rw [← er_l h1, len_er (by omega)]; omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
      rcases eq_or_lt_of_le (show p.length ≤ j by omega) with h2 | h2
      · subst h2
        rw [hds.2]
        rw [er_r h1] at hzi
        exact det hL hzi _ (by simpa using hy)
      · rw [hL.dsR yc j p.length h2 (by omega)]
        have hyi := yf j (by omega)
        have hb : ∀ e ∈ (p ++ a :: q).eraseIdx j, e < k :=
          fun e he => hw e (List.mem_of_mem_eraseIdx he)
        have hle := len_er (w := p ++ a :: q) (i := j) (by omega)
        rw [er_r h2] at hyi hb hle
        rw [er_r h1] at hzi
        refine ih _ _ _ _ _ (by omega) hb hyi ?_
        obtain ⟨t, rfl⟩ : ∃ t, j = p.length + 1 + t := ⟨j - p.length - 1, by omega⟩
        rw [show p.length + 1 + t + 1 - p.length - 1 = t + 1 by omega] at hzi
        rw [show p.length + 1 + t - p.length - 1 = t by omega]
        simpa using hzi

theorem er_map (g : ℕ → ℕ) (w : List ℕ) (i : ℕ) : (w.map g).eraseIdx i = (w.eraseIdx i).map g :=
  List.eraseIdx_map g w i

theorem T_val (hL : Laws X) {k : ℕ} {x : A} (hx : X.cell k x) (g : ℕ → ℕ) (u : List ℕ) :
    ∀ m rest y, (∀ a ∈ (List.range m ++ rest).map g, a < k) → Val X k x ((List.range m ++ rest).map g) y →
    Val X k x (((List.range m).filter (fun a => decide (a ∈ u)) ++ rest).map g) (T X u m y) := by
  intro m
  induction m with
  | zero => intro rest y _ h; simpa [T] using h
  | succ m ih =>
    intro rest y hb h
    have e : List.range (m+1) ++ rest = List.range m ++ m :: rest := by simp [List.range_succ]
    rw [e] at hb h
    by_cases hm : m ∈ u
    · have := ih _ _ hb h
      simp only [T, hm, if_true]
      rw [List.range_succ, List.filter_append]
      simpa [hm] using this
    · simp only [T, hm, if_false]
      have h1 := (getGG hL hx hb h).2.2.2 m (by simp)
      have e2 : (List.range m ++ m :: rest).eraseIdx m = List.range m ++ rest := by
        have := er_m (List.range m) m rest
        rwa [List.length_range] at this
      rw [er_map, e2] at h1
      have hb1 : ∀ a ∈ (List.range m ++ rest).map g, a < k := by
        intro a ha
        apply hb
        rw [← e2, ← er_map] at ha
        exact List.mem_of_mem_eraseIdx ha
      have := ih _ _ hb1 h1
      rw [List.range_succ, List.filter_append]
      simpa [hm] using this

theorem natur (hL : Laws X) {k m : ℕ} {x y : A} (hx : X.cell k x) (g : ℕ → ℕ)
    (hg : ∀ i < m, g i < k) (hy : Val X k x ((List.range m).map g) y) {u : List ℕ} {z : A}
    (h : Val X m y u z) : (∀ a ∈ u, a < m) → Val X k x (u.map g) z := by
  have hb : ∀ u : List ℕ, (∀ a ∈ u, a < m) → ∀ a ∈ u.map g, a < k := by
    intro u hu a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hg b (hu b hb)
  induction h with
  | srt w hs =>
    intro hw
    have := T_val hL hx g w m [] y (by simpa using hg) (by simpa using hy)
    rwa [flt hs hw (fun a _ => Iff.rfl), List.append_nil] at this
  | deg w P1 b q y' e h hv ih =>
    intro hw
    subst e
    have hw1 : ∀ a ∈ P1 ++ b :: q, a < m := by
      intro a ha; apply hw; simp at ha ⊢; tauto
    have h1 := ih hw1
    obtain ⟨z, hz⟩ := allGood hL hx _ _ rfl (hb _ hw)
    have h2 := hz.1
    have hb1 := hb _ hw1
    simp only [List.nil_append, List.map_append, List.map_cons] at h1 h2 hb1 ⊢
    have := degen_law hL hx _ _ _ _ _ _ rfl hb1 h1 h2
    rw [List.length_map] at this
    rw [← this]; exact h2
  | fill w P1 b c P2 q y' e h hc ht hv ih =>
    intro hw
    obtain ⟨z, hz, zc, zt, zf⟩ := allGood hL hx _ _ rfl (hb _ hw)
    have hl : w.length = P1.length + P2.length + q.length + 3 := by rw [e]; simp; omega
    have hn : ¬ (w.map g).Nodup := by
      rw [e]
      simp only [List.map_append, List.map_cons]
      exact nd (Q := g c :: P2.map g)
    rw [List.length_map] at zc zf
    have : y' = z := by
      refine huniq hL (by omega) (r := P1.length) (by omega) hc zc ht (zt hn) ?_
      intro i hi hne
      have h1 := ih i hi hne (fun a ha => hw a (List.mem_of_mem_eraseIdx ha))
      have h2 := zf i hi
      rw [er_map] at h2
      exact det hL h1 _ h2
    rw [this]; exact hz
  | miss w P1 c P2 b q y' e h hlt hv ih =>
    intro hw
    subst e
    have hw1 : ∀ a ∈ P1 ++ b :: ((c :: P2) ++ b :: q), a < m := by
      intro a ha; apply hw; simp at ha ⊢; tauto
    have h1 := (getGG hL hx (hb _ hw1) (ih hw1)).2.2.2 P1.length (by simp)
    rw [er_map, er_m] at h1
    simpa using h1

theorem map_idx {l : List ℕ} (hl : l.Nodup) : l.map (fun a => l.idxOf a) = List.range l.length := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [hl.idxOf_getElem]

theorem fin (hL : Laws X) : ∃ R, Extension X R := by
  classical
  let R : List ℕ → A → List ℕ → A := fun l x w =>
    if h : ∃ y, Val X l.length x (w.map (fun a => l.idxOf a)) y then h.choose else x
  have hb : ∀ l w : List ℕ, w ⊆ l → ∀ a ∈ w.map (fun a => l.idxOf a), a < l.length := by
    intro l w hw a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact List.idxOf_lt_length_of_mem (hw hb)
  have hR : ∀ l x, X.cell l.length x → ∀ w, w ⊆ l →
      GG X l.length x (w.map (fun a => l.idxOf a)) (R l x w) := by
    intro l x hx w hw
    obtain ⟨y, hy⟩ := allGood hL hx _ _ rfl (hb l w hw)
    have h : ∃ y, Val X l.length x (w.map (fun a => l.idxOf a)) y := ⟨y, hy.1⟩
    have : R l x w = h.choose := by simp only [R]; rw [dif_pos h]
    rw [this]
    exact getGG hL hx (hb l w hw) h.choose_spec
  refine ⟨R, ?_⟩
  intro l hl x hx
  refine ⟨?_, ?_⟩
  · have h1 := (hR l x hx l (List.Subset.refl _)).1
    rw [map_idx hl] at h1
    have h2 := Val.srt (X := X) (k := l.length) (x := x) (List.range l.length) List.pairwise_lt_range
    rw [T_id (fun a ha => List.mem_range.2 ha)] at h2
    exact det hL h1 _ h2
  · intro w hw
    obtain ⟨g1, g2, g3, g4⟩ := hR l x hx w hw
    rw [List.length_map] at g2 g4
    refine ⟨g2, ?_, ?_, ?_⟩
    · intro i hi
      have h1 := g4 i hi
      rw [er_map] at h1
      exact det hL (hR l x hx _ (fun a ha => hw (List.mem_of_mem_eraseIdx ha))).1 _ h1
    · intro p q a e
      subst e
      have hw2 : p ++ a :: a :: q ⊆ l := by
        intro e he; apply hw; simp at he ⊢; tauto
      have h1 := (hR l x hx _ hw2).1
      have hb1 := hb l _ hw
      simp only [List.map_append, List.map_cons] at h1 g1 hb1
      have := degen_law hL hx _ _ _ _ _ _ rfl hb1 g1 h1
      rwa [List.length_map] at this
    · intro m hm f e v hv
      have hlen : m.length = w.length := by rw [← e]; simp
      have hy : X.cell m.length (R l x w) := by rw [hlen]; exact g2
      have h1 := (hR m _ hy v hv).1
      have hvf : v.map f ⊆ l := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        apply hw
        rw [← e]
        exact List.mem_map_of_mem (hv hb)
      have h2 := (hR l x hx _ hvf).1
      let g : ℕ → ℕ := fun i => if h : i < m.length then l.idxOf (f m[i]) else 0
      have hg : ∀ i < m.length, g i < l.length := by
        intro i hi
        simp only [g, dif_pos hi]
        apply List.idxOf_lt_length_of_mem
        apply hw
        rw [← e]
        exact List.mem_map_of_mem (List.getElem_mem hi)
      have hgw : (List.range m.length).map g = w.map (fun a => l.idxOf a) := by
        rw [← e]
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          have : i < m.length := by simpa using h1
          simp [g, this]
      have h3 := natur hL hx g hg (by rw [hgw]; exact g1) h1 (hb m v hv)
      have hgv : (v.map (fun a => m.idxOf a)).map g = (v.map f).map (fun a => l.idxOf a) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro a ha
        have h5 : m.idxOf a < m.length := List.idxOf_lt_length_of_mem (hv ha)
        simp only [Function.comp, g, dif_pos h5, List.getElem_idxOf h5]
      rw [hgv] at h3
      exact det hL h3 _ h2
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_59545.main := by
  intro n A X h
  exact OMA_H_O.fin h.toLaws
