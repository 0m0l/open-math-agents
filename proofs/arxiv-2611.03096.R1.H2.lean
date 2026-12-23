import OMAReductions.R_arxiv_2611_03096_R1

-- Adapted from the Apache-2.0 open batch PR #187120 by pmaster.

/-!
# Step `arxiv-2611.03096.R1.H2`: Blanc's unused-segment bound for simple even sweep words

Source: J. Blanc, The best polynomial bounds for the number of triangles in a simple
arrangement of n pseudo-lines (arXiv:0801.2845, Geombinatorics 21 (2011)), Proposition 2.3
and Corollary 2.4.

Statement proved: in a simple complete sweep word on an even number `n ≥ 6` of wires, at least
`n / 2` bounded segments are a side of no triangle.

Outline of the proof (all in terms of the sweep word, `ord n w t` is the wire order just
before crossing `t`):

1. `Below`, `below_persist`, `below_before`, `cross_exists`: two wires cross exactly once;
   before that crossing the wire with the smaller label is in the lower slot, afterwards in
   the higher slot.
2. `upper_parity`: fix a wire `ℓ` and suppose that at each crossing of `ℓ` the piece of the
   other wire just above `ℓ` is bounded and is a side of a triangle. Follow `ℓ` through the
   word. The face just above `ℓ` is then a triangle exactly when `ℓ` has made an odd number of
   crossings, because a segment is a side of at most one triangle (`no_double_of_width_two`
   from the reduction file). After all `n - 1` crossings the face above `ℓ` is unbounded, so
   `n - 1` is even. `lower_parity` is the same statement for the pieces just below `ℓ`.
3. `one_side`: the unbounded pieces next to `ℓ` are all above `ℓ` or all below `ℓ` (`n ≥ 3`).
   A wire whose unbounded piece is above `ℓ` meets every other wire below `ℓ`, and a wire
   whose unbounded piece is below `ℓ` meets every other wire above `ℓ`; two such wires could
   not meet each other.
4. `wire_good` (Proposition 2.3): for even `n`, every wire `ℓ` has a bounded segment of another
   wire that is a side of no triangle and has an endpoint on `ℓ`.
5. `count_bound`, `h2_main` (Corollary 2.4): such a segment has two endpoints, so it serves at
   most two wires. Hence there are at least `n / 2` of them.
-/

namespace BlancH2

open OMA.S_arxiv_2611_03096 OMA.R_arxiv_2611_03096_R1

/-! ### Wire orders -/

/-- Wire order just before crossing number `t`. -/
def ord (n : ℕ) (w : List Crossing) (t : ℕ) : List ℕ :=
  (w.take t).foldl reverseBlock (List.range n)

/-- Crossing `j` covers slot `i`. -/
def Cov (w : List Crossing) (i : ℕ) (j : Fin w.length) : Prop :=
  (w.get j).startSlot ≤ i ∧ i < (w.get j).startSlot + (w.get j).width

/-- The transposition of the slots `s` and `s + 1`. -/
def tau (s p : ℕ) : ℕ := if p = s then s + 1 else if p = s + 1 then s else p

lemma tau_lt {s p n : ℕ} (hs : s + 2 ≤ n) (hp : p < n) : tau s p < n := by
  unfold tau; split_ifs <;> omega

lemma tau_tau (s p : ℕ) : tau s (tau s p) = p := by
  unfold tau; split_ifs <;> omega

lemma ord_perm (n : ℕ) (w : List Crossing) (t : ℕ) : (ord n w t).Perm (List.range n) :=
  foldl_reverseBlock_perm n _

lemma ord_length (n : ℕ) (w : List Crossing) (t : ℕ) : (ord n w t).length = n :=
  foldl_reverseBlock_length n _

lemma ord_getD (n : ℕ) (w : List Crossing) (t : ℕ) {i : ℕ} (hi : i < n) :
    (ord n w t).getD i 0 = (ord n w t)[i]'(by rw [ord_length]; exact hi) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ord_length]; exact hi)]
  rfl

lemma ord_inj (n : ℕ) (w : List Crossing) (t : ℕ) {p q : ℕ} (hp : p < n) (hq : q < n)
    (h : (ord n w t).getD p 0 = (ord n w t).getD q 0) : p = q := by
  have hnd : (ord n w t).Nodup := (ord_perm n w t).nodup_iff.mpr List.nodup_range
  rw [ord_getD n w t hp, ord_getD n w t hq] at h
  exact hnd.getElem_inj_iff.mp h

lemma ord_surj (n : ℕ) (w : List Crossing) (t : ℕ) {x : ℕ} (hx : x < n) :
    ∃ p, p < n ∧ (ord n w t).getD p 0 = x := by
  have hmem : x ∈ ord n w t := (ord_perm n w t).mem_iff.mpr (List.mem_range.mpr hx)
  obtain ⟨p, hp, hpx⟩ := List.mem_iff_getElem.mp hmem
  have hp' : p < n := by rw [ord_length] at hp; exact hp
  exact ⟨p, hp', by rw [ord_getD n w t hp']; exact hpx⟩

lemma ord_lt (n : ℕ) (w : List Crossing) (t : ℕ) {p : ℕ} (hp : p < n) :
    (ord n w t).getD p 0 < n := by
  have hmem : (ord n w t).getD p 0 ∈ ord n w t := by
    rw [ord_getD n w t hp]; exact List.getElem_mem _
  exact List.mem_range.mp ((ord_perm n w t).mem_iff.mp hmem)

lemma ord_zero (n : ℕ) (w : List Crossing) {i : ℕ} (hi : i < n) : (ord n w 0).getD i 0 = i := by
  unfold ord
  rw [List.take_zero, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  rfl

lemma ord_final {n : ℕ} {w : List Crossing} (hC : Complete n w) {i : ℕ} (hi : i < n) :
    (ord n w w.length).getD i 0 = n - 1 - i := by
  unfold ord
  rw [List.take_length, hC.2, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by rw [List.length_range]; exact hi)]
  simp only [List.length_range, List.getElem?_range (by omega : n - 1 - i < n), Option.getD_some]

lemma slot_le {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t : Fin w.length) :
    (w.get t).startSlot + 2 ≤ n := by
  have hk := hC.1 t
  dsimp only at hk
  have h2 := hk.2.1
  rw [hs t] at h2
  exact h2

lemma ord_succ_lo {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t : Fin w.length) :
    (ord n w (t.val + 1)).getD (w.get t).startSlot 0 =
      (ord n w t.val).getD ((w.get t).startSlot + 1) 0 :=
  (ord_after_width_two hC t rfl (hs t)).1

lemma ord_succ_hi {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t : Fin w.length) :
    (ord n w (t.val + 1)).getD ((w.get t).startSlot + 1) 0 =
      (ord n w t.val).getD (w.get t).startSlot 0 :=
  (ord_after_width_two hC t rfl (hs t)).2

lemma ord_const {n : ℕ} {w : List Crossing} (hC : Complete n w) {i a b : ℕ} (hi : i < n)
    (hab : a ≤ b) (hb : b ≤ w.length)
    (hno : ∀ k : Fin w.length, a ≤ k.val → k.val < b → ¬ Cov w i k) :
    (ord n w b).getD i 0 = (ord n w a).getD i 0 :=
  foldl_getD_eq_of_no_inB hC hi hab hb hno

lemma ord_succ_other {n : ℕ} {w : List Crossing} (hC : Complete n w) (t : Fin w.length)
    {i : ℕ} (hi : i < n) (hno : ¬ Cov w i t) :
    (ord n w (t.val + 1)).getD i 0 = (ord n w t.val).getD i 0 := by
  refine ord_const hC hi (Nat.le_succ _) t.isLt (fun k h1 h2 hk => hno ?_)
  have hkt : k = t := Fin.ext (by omega)
  rw [← hkt]; exact hk

lemma ord_succ {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t : Fin w.length) {p : ℕ} (hp : p < n) :
    (ord n w (t.val + 1)).getD p 0 = (ord n w t.val).getD (tau (w.get t).startSlot p) 0 := by
  unfold tau
  split_ifs with h1 h2
  · rw [h1]; exact ord_succ_lo hC hs t
  · rw [h2]; exact ord_succ_hi hC hs t
  · exact ord_succ_other hC t hp (by unfold Cov; rw [hs t]; omega)

lemma ord_cross_lt {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t : Fin w.length) :
    (ord n w t.val).getD (w.get t).startSlot 0 <
      (ord n w t.val).getD ((w.get t).startSlot + 1) 0 :=
  ord_before_closes hC t (by unfold ClosesFace; rw [hs t]; omega)

/-! ### Relative position of two wires -/

/-- Wire `a` is in a lower slot than wire `b` just before crossing `t`. -/
def Below (n : ℕ) (w : List Crossing) (t a b : ℕ) : Prop :=
  ∃ p q, p < q ∧ q < n ∧ (ord n w t).getD p 0 = a ∧ (ord n w t).getD q 0 = b

lemma below_asymm {n : ℕ} {w : List Crossing} {t a b : ℕ}
    (h1 : Below n w t a b) (h2 : Below n w t b a) : False := by
  obtain ⟨p, q, hpq, hq, hpa, hqb⟩ := h1
  obtain ⟨p', q', hpq', hq', hpb, hqa⟩ := h2
  have e1 : p = q' := ord_inj n w t (by omega) hq' (by rw [hpa, hqa])
  have e2 : q = p' := ord_inj n w t hq (by omega) (by rw [hqb, hpb])
  omega

lemma below_total {n : ℕ} {w : List Crossing} (t : ℕ) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : Below n w t a b ∨ Below n w t b a := by
  obtain ⟨p, hp, hpa⟩ := ord_surj n w t ha
  obtain ⟨q, hq, hqb⟩ := ord_surj n w t hb
  rcases lt_trichotomy p q with h | h | h
  · exact Or.inl ⟨p, q, h, hq, hpa, hqb⟩
  · exact absurd (by rw [← hpa, ← hqb, h]) hab
  · exact Or.inr ⟨q, p, h, hp, hqb, hpa⟩

lemma below_succ {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t : Fin w.length) {a b : ℕ}
    (h : Below n w (t.val + 1) a b) :
    Below n w t.val a b ∨
      ((ord n w t.val).getD (w.get t).startSlot 0 = b ∧
        (ord n w t.val).getD ((w.get t).startSlot + 1) 0 = a) := by
  obtain ⟨p, q, hpq, hq, hpa, hqb⟩ := h
  have hsn := slot_le hC hs t
  have hp : p < n := by omega
  rw [ord_succ hC hs t hp] at hpa
  rw [ord_succ hC hs t hq] at hqb
  by_cases hlt : tau (w.get t).startSlot p < tau (w.get t).startSlot q
  · exact Or.inl ⟨_, _, hlt, tau_lt hsn hq, hpa, hqb⟩
  · have hpq2 : p = (w.get t).startSlot ∧ q = (w.get t).startSlot + 1 := by
      unfold tau at hlt; split_ifs at hlt <;> omega
    have e1 : tau (w.get t).startSlot p = (w.get t).startSlot + 1 := by
      unfold tau; rw [if_pos hpq2.1]
    have e2 : tau (w.get t).startSlot q = (w.get t).startSlot := by
      unfold tau; rw [if_neg (by omega), if_pos hpq2.2]
    rw [e1] at hpa
    rw [e2] at hqb
    exact Or.inr ⟨hqb, hpa⟩

lemma below_step {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t : Fin w.length) {a b : ℕ}
    (h : Below n w t.val a b)
    (hne : ¬ ((ord n w t.val).getD (w.get t).startSlot 0 = a ∧
        (ord n w t.val).getD ((w.get t).startSlot + 1) 0 = b)) :
    Below n w (t.val + 1) a b := by
  obtain ⟨p, q, hpq, hq, hpa, hqb⟩ := h
  have hsn := slot_le hC hs t
  have hp : p < n := by omega
  have hp' := ord_succ hC hs t (tau_lt hsn hp)
  have hq' := ord_succ hC hs t (tau_lt hsn hq)
  rw [tau_tau] at hp' hq'
  by_cases hlt : tau (w.get t).startSlot p < tau (w.get t).startSlot q
  · exact ⟨_, _, hlt, tau_lt hsn hq, hp'.trans hpa, hq'.trans hqb⟩
  · have hpq2 : p = (w.get t).startSlot ∧ q = (w.get t).startSlot + 1 := by
      unfold tau at hlt; split_ifs at hlt <;> omega
    exact absurd ⟨by rw [← hpq2.1]; exact hpa, by rw [← hpq2.2]; exact hqb⟩ hne

/-- A pair of wires that has crossed stays crossed. -/
lemma below_persist {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) {a b t : ℕ} (hba : b < a)
    (h : Below n w t a b) {t' : ℕ} (htt' : t ≤ t') (ht' : t' ≤ w.length) :
    Below n w t' a b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
  induction d with
  | zero => exact h
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    refine below_step hC hs ⟨t + d, by omega⟩ hprev (fun hx => ?_)
    have hlt := ord_cross_lt hC hs ⟨t + d, by omega⟩
    rw [hx.1, hx.2] at hlt
    omega

/-- A pair of wires that has not crossed yet had not crossed earlier either. -/
lemma below_before {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) {a b t : ℕ} (hab : a < b)
    (ht : t ≤ w.length) (h : Below n w t a b) {t' : ℕ} (htt' : t' ≤ t) :
    Below n w t' a b := by
  have ha : a < n := by
    obtain ⟨p, q, hpq, hq, hpa, _⟩ := h
    rw [← hpa]; exact ord_lt n w t (by omega)
  have hb : b < n := by
    obtain ⟨p, q, _, hq, _, hqb⟩ := h
    rw [← hqb]; exact ord_lt n w t hq
  rcases below_total (w := w) t' ha hb (by omega) with h1 | h2
  · exact h1
  · exact absurd (below_persist hC hs hab h2 htt' ht) (fun h3 => below_asymm h h3)

/-- Every pair of wires crosses. -/
lemma cross_exists {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) {a b : ℕ} (hab : a < b) (hb : b < n) :
    ∃ k : Fin w.length, (ord n w k.val).getD (w.get k).startSlot 0 = a ∧
      (ord n w k.val).getD ((w.get k).startSlot + 1) 0 = b := by
  have h0 : Below n w 0 a b := ⟨a, b, hab, hb, ord_zero n w (by omega), ord_zero n w hb⟩
  have hN : Below n w w.length b a :=
    ⟨n - 1 - b, n - 1 - a, by omega, by omega,
      by rw [ord_final hC (by omega)]; omega, by rw [ord_final hC (by omega)]; omega⟩
  have key : ∀ t : ℕ, t ≤ w.length → Below n w t b a →
      ∃ k : Fin w.length, (ord n w k.val).getD (w.get k).startSlot 0 = a ∧
        (ord n w k.val).getD ((w.get k).startSlot + 1) 0 = b := by
    intro t
    induction t with
    | zero => intro _ h; exact absurd h (fun h' => below_asymm h0 h')
    | succ t ih =>
      intro ht h
      rcases below_succ hC hs ⟨t, by omega⟩ h with h1 | h1
      · exact ih (by omega) h1
      · exact ⟨⟨t, by omega⟩, h1⟩
  exact key _ (le_refl _) hN

/-! ### Last and first crossings with a property -/

lemma exists_last {N : ℕ} (P : Fin N → Prop) (t : Fin N) (h : ∃ k, k < t ∧ P k) :
    ∃ k, k < t ∧ P k ∧ ∀ j, k < j → j < t → ¬ P j := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin N), ∀ k, k ∈ F ↔ (k < t ∧ P k) :=
    ⟨Finset.univ.filter (fun k => k < t ∧ P k), fun k => by simp⟩
  have hne : F.Nonempty := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, (hF k).mpr hk⟩
  have hm := (hF _).mp (Finset.max'_mem F hne)
  refine ⟨F.max' hne, hm.1, hm.2, fun j hj1 hj2 hPj => ?_⟩
  exact absurd (Finset.le_max' F j ((hF j).mpr ⟨hj2, hPj⟩)) (not_le_of_gt hj1)

lemma exists_first {N : ℕ} (P : Fin N → Prop) (t : Fin N) (h : ∃ k, t < k ∧ P k) :
    ∃ k, t < k ∧ P k ∧ ∀ j, t < j → j < k → ¬ P j := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin N), ∀ k, k ∈ F ↔ (t < k ∧ P k) :=
    ⟨Finset.univ.filter (fun k => t < k ∧ P k), fun k => by simp⟩
  have hne : F.Nonempty := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, (hF k).mpr hk⟩
  have hm := (hF _).mp (Finset.min'_mem F hne)
  refine ⟨F.min' hne, hm.1, hm.2, fun j hj1 hj2 hPj => ?_⟩
  exact absurd (Finset.min'_le F j ((hF j).mpr ⟨hj1, hPj⟩)) (not_le_of_gt hj2)

/-! ### Triangles in a simple word -/

/-- The face of gap `g` that is open just before crossing `t` is a triangle. -/
def TriAt (w : List Crossing) (g t : ℕ) : Prop :=
  ∃ f l : Fin w.length, Triangle w g f l ∧ f.val < t ∧ t ≤ l.val

/-- The face just below slot `σ` that is open just before crossing `t` is a triangle. -/
def TriBelow (w : List Crossing) (σ t : ℕ) : Prop :=
  ∃ p, p + 1 = σ ∧ TriAt w p t

/-- The piece of slot `i` between the crossings `j1` and `j2` is a side of a triangle. -/
def Used (n : ℕ) (w : List Crossing) (i : ℕ) (j1 j2 : Fin w.length) : Prop :=
  ∃ (g : ℕ) (f l : Fin w.length), g < n - 1 ∧ Triangle w g f l ∧ (i = g ∨ i = g + 1) ∧
    f ≤ j1 ∧ j2 ≤ l

lemma triBelow_succ (w : List Crossing) (g t : ℕ) : TriBelow w (g + 1) t ↔ TriAt w g t := by
  constructor
  · rintro ⟨p, hp, h⟩
    have hpg : p = g := by omega
    rw [← hpg]; exact h
  · intro h; exact ⟨g, rfl, h⟩

lemma closes_iff {w : List Crossing} (hs : ∀ j : Fin w.length, (w.get j).width = 2)
    (j : Fin w.length) (g : ℕ) : ClosesFace (w.get j) g ↔ (w.get j).startSlot = g := by
  unfold ClosesFace; rw [hs j]; omega

lemma tri_first {w : List Crossing} (hs : ∀ j : Fin w.length, (w.get j).width = 2)
    {g : ℕ} {f l : Fin w.length} (h : Triangle w g f l) : (w.get f).startSlot = g :=
  (closes_iff hs f g).mp h.2.1

lemma tri_last {w : List Crossing} (hs : ∀ j : Fin w.length, (w.get j).width = 2)
    {g : ℕ} {f l : Fin w.length} (h : Triangle w g f l) : (w.get l).startSlot = g :=
  (closes_iff hs l g).mp h.2.2.1

lemma tri_none {w : List Crossing} (hs : ∀ j : Fin w.length, (w.get j).width = 2)
    {g : ℕ} {f l : Fin w.length} (h : Triangle w g f l) (j : Fin w.length)
    (h1 : f < j) (h2 : j < l) : (w.get j).startSlot ≠ g :=
  fun e => h.2.2.2.1 j h1 h2 ((closes_iff hs j g).mpr e)

lemma triAt_same {w : List Crossing} (hs : ∀ j : Fin w.length, (w.get j).width = 2)
    (t : Fin w.length) {g : ℕ} (hno : (w.get t).startSlot ≠ g) :
    TriAt w g (t.val + 1) ↔ TriAt w g t.val := by
  constructor
  · rintro ⟨f, l, htri, hf, hl⟩
    have hft : f ≠ t := fun e => hno (by rw [← e]; exact tri_first hs htri)
    have hft' : f.val ≠ t.val := fun e => hft (Fin.ext e)
    exact ⟨f, l, htri, by omega, by omega⟩
  · rintro ⟨f, l, htri, hf, hl⟩
    have hlt : l ≠ t := fun e => hno (by rw [← e]; exact tri_last hs htri)
    have hlt' : l.val ≠ t.val := fun e => hlt (Fin.ext e)
    exact ⟨f, l, htri, by omega, by omega⟩

/-! ### The upper side of a wire -/

/-- The wire in slot `s` moves up at crossing `t`. -/
lemma upper_up {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t t' : Fin w.length) (ht' : t' < t)
    (hcov : Cov w ((w.get t).startSlot + 1) t')
    (hlast : ∀ k, t' < k → k < t → ¬ Cov w ((w.get t).startSlot + 1) k)
    (hused : Used n w ((w.get t).startSlot + 1) t' t) :
    TriAt w ((w.get t).startSlot + 1) (t.val + 1) ↔ ¬ TriAt w (w.get t).startSlot t.val := by
  constructor
  · rintro ⟨f2, l2, htri2, hf2, hl2⟩ ⟨f1, l1, htri1, hf1, hl1⟩
    have hsf2 := tri_first hs htri2
    have hsf1 := tri_first hs htri1
    have hbound := slot_le hC hs f2
    have hf2t : f2.val ≠ t.val := fun e => by
      have e' : f2 = t := Fin.ext e
      rw [e'] at hsf2; omega
    have hf1' : f1 ≤ t' := by
      by_contra hlt
      exact hlast f1 (not_le.mp hlt) (Fin.lt_def.mpr hf1) (by unfold Cov; rw [hs f1, hsf1]; omega)
    have hf2' : f2 ≤ t' := by
      by_contra hlt
      exact hlast f2 (not_le.mp hlt) (Fin.lt_def.mpr (by omega))
        (by unfold Cov; rw [hs f2, hsf2]; omega)
    exact no_double_of_width_two hC (s := (w.get t).startSlot + 1) (i := t') (j := t)
      (by omega) (by omega) ht' hcov (by rw [hs t]; omega) (hs t') (hs t)
      (by rw [Nat.add_sub_cancel]; exact htri1) hf1' (Fin.le_def.mpr hl1)
      htri2 hf2' (Fin.le_def.mpr (by omega))
  · intro hnot
    obtain ⟨g, f, l, _, htri, hg, hf, hl⟩ := hused
    have hf' := Fin.le_def.mp hf
    have hl' := Fin.le_def.mp hl
    have ht'' := Fin.lt_def.mp ht'
    rcases hg with hg | hg
    · subst hg
      have hsl := tri_last hs htri
      have hlt : l.val ≠ t.val := fun e => by
        have e' : l = t := Fin.ext e
        rw [e'] at hsl; omega
      exact ⟨f, l, htri, by omega, by omega⟩
    · have hgs : g = (w.get t).startSlot := by omega
      subst hgs
      exact absurd ⟨f, l, htri, by omega, hl'⟩ hnot

/-- The wire in slot `s + 1` moves down at crossing `t`. -/
lemma upper_down {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t t'' : Fin w.length) (ht'' : t < t'')
    (hcov : Cov w ((w.get t).startSlot + 1) t'')
    (hfirst : ∀ k, t < k → k < t'' → ¬ Cov w ((w.get t).startSlot + 1) k)
    (hused : Used n w ((w.get t).startSlot + 1) t t'') :
    TriAt w (w.get t).startSlot (t.val + 1) ↔ ¬ TriAt w ((w.get t).startSlot + 1) t.val := by
  constructor
  · rintro ⟨f1, l1, htri1, hf1, hl1⟩ ⟨f2, l2, htri2, hf2, hl2⟩
    have hsl1 := tri_last hs htri1
    have hsl2 := tri_last hs htri2
    have hbound := slot_le hC hs l2
    have hl2t : l2.val ≠ t.val := fun e => by
      have e' : l2 = t := Fin.ext e
      rw [e'] at hsl2; omega
    have hl1' : t'' ≤ l1 := by
      by_contra hlt
      exact hfirst l1 (Fin.lt_def.mpr (by omega)) (not_le.mp hlt)
        (by unfold Cov; rw [hs l1, hsl1]; omega)
    have hl2' : t'' ≤ l2 := by
      by_contra hlt
      exact hfirst l2 (Fin.lt_def.mpr (by omega)) (not_le.mp hlt)
        (by unfold Cov; rw [hs l2, hsl2]; omega)
    exact no_double_of_width_two hC (s := (w.get t).startSlot + 1) (i := t) (j := t'')
      (by omega) (by omega) ht'' (by rw [hs t]; omega) hcov (hs t) (hs t'')
      (by rw [Nat.add_sub_cancel]; exact htri1) (Fin.le_def.mpr (by omega)) hl1'
      htri2 (Fin.le_def.mpr (by omega)) hl2'
  · intro hnot
    obtain ⟨g, f, l, _, htri, hg, hf, hl⟩ := hused
    have hf' := Fin.le_def.mp hf
    have hl' := Fin.le_def.mp hl
    have ht3 := Fin.lt_def.mp ht''
    rcases hg with hg | hg
    · subst hg
      have hsf := tri_first hs htri
      have hft : f.val ≠ t.val := fun e => by
        have e' : f = t := Fin.ext e
        rw [e'] at hsf; omega
      exact absurd ⟨f, l, htri, by omega, by omega⟩ hnot
    · have hgs : g = (w.get t).startSlot := by omega
      subst hgs
      have hft : f = t := by
        by_contra hne
        exact tri_none hs htri t (lt_of_le_of_ne hf hne) (lt_of_lt_of_le ht'' hl) rfl
      exact ⟨f, l, htri, by rw [hft]; omega, by omega⟩

/-- If every piece just above the wire `ℓ` next to one of its crossings is bounded and is a
side of a triangle, then the number of wires is odd. -/
lemma upper_parity {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (heven : Even n) {ℓ : ℕ} (hℓ : ℓ < n)
    (hup : ∀ t : Fin w.length, (ord n w t.val).getD (w.get t).startSlot 0 = ℓ →
      ∃ t' : Fin w.length, t' < t ∧ Cov w ((w.get t).startSlot + 1) t' ∧
        (∀ k, t' < k → k < t → ¬ Cov w ((w.get t).startSlot + 1) k) ∧
        Used n w ((w.get t).startSlot + 1) t' t)
    (hdown : ∀ t : Fin w.length, (ord n w t.val).getD ((w.get t).startSlot + 1) 0 = ℓ →
      ∃ t'' : Fin w.length, t < t'' ∧ Cov w ((w.get t).startSlot + 1) t'' ∧
        (∀ k, t < k → k < t'' → ¬ Cov w ((w.get t).startSlot + 1) k) ∧
        Used n w ((w.get t).startSlot + 1) t t'') : False := by
  have inv : ∀ t : ℕ, t ≤ w.length → ∀ σ : ℕ, σ < n → (ord n w t).getD σ 0 = ℓ →
      (TriAt w σ t ↔ (σ + ℓ) % 2 = 1) := by
    intro t
    induction t with
    | zero =>
      intro _ σ hσ hσℓ
      rw [ord_zero n w hσ] at hσℓ
      constructor
      · rintro ⟨f, l, _, hf, _⟩; omega
      · intro hodd; omega
    | succ t ih =>
      intro ht σ hσ hσℓ
      have ih' := ih (by omega)
      obtain ⟨tt, htt⟩ : ∃ tt : Fin w.length, tt.val = t := ⟨⟨t, by omega⟩, rfl⟩
      subst htt
      have hsn := slot_le hC hs tt
      rw [ord_succ hC hs tt hσ] at hσℓ
      unfold tau at hσℓ
      split_ifs at hσℓ with h1 h2
      · subst h1
        obtain ⟨t'', h1'', hcov, hfirst, hused⟩ := hdown tt hσℓ
        rw [upper_down hC hs tt t'' h1'' hcov hfirst hused, ih' _ (by omega) hσℓ]
        constructor <;> intro h <;> omega
      · subst h2
        obtain ⟨t', h1', hcov, hlast, hused⟩ := hup tt hσℓ
        rw [upper_up hC hs tt t' h1' hcov hlast hused, ih' _ (by omega) hσℓ]
        constructor <;> intro h <;> omega
      · rw [triAt_same hs tt (fun e => h1 e.symm)]
        exact ih' σ hσ hσℓ
  have hσ : n - 1 - ℓ < n := by omega
  have hfin := inv w.length (le_refl _) (n - 1 - ℓ) hσ (by rw [ord_final hC hσ]; omega)
  obtain ⟨k, hk⟩ := heven
  obtain ⟨f, l, _, _, hl⟩ := hfin.mpr (by omega)
  have := l.isLt
  omega

/-! ### The lower side of a wire -/

/-- The wire in slot `s` moves up at crossing `t`. -/
lemma lower_up {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t t'' : Fin w.length) (ht'' : t < t'')
    (hcov : Cov w (w.get t).startSlot t'')
    (hfirst : ∀ k, t < k → k < t'' → ¬ Cov w (w.get t).startSlot k)
    (hused : Used n w (w.get t).startSlot t t'') :
    TriAt w (w.get t).startSlot (t.val + 1) ↔ ¬ TriBelow w (w.get t).startSlot t.val := by
  have hsn := slot_le hC hs t
  constructor
  · rintro ⟨f1, l1, htri1, hf1, hl1⟩ ⟨p, hp, f2, l2, htri2, hf2, hl2⟩
    have hsl1 := tri_last hs htri1
    have hsl2 := tri_last hs htri2
    have hl2t : l2.val ≠ t.val := fun e => by
      have e' : l2 = t := Fin.ext e
      rw [e'] at hsl2; omega
    have hl1' : t'' ≤ l1 := by
      by_contra hlt
      exact hfirst l1 (Fin.lt_def.mpr (by omega)) (not_le.mp hlt)
        (by unfold Cov; rw [hs l1, hsl1]; omega)
    have hl2' : t'' ≤ l2 := by
      by_contra hlt
      exact hfirst l2 (Fin.lt_def.mpr (by omega)) (not_le.mp hlt)
        (by unfold Cov; rw [hs l2, hsl2]; omega)
    have hp' : (w.get t).startSlot - 1 = p := by omega
    exact no_double_of_width_two hC (s := (w.get t).startSlot) (i := t) (j := t'')
      (by omega) (by omega) ht'' (by rw [hs t]; omega) hcov (hs t) (hs t'')
      (by rw [hp']; exact htri2) (Fin.le_def.mpr (by omega)) hl2'
      htri1 (Fin.le_def.mpr (by omega)) hl1'
  · intro hnot
    obtain ⟨g, f, l, _, htri, hg, hf, hl⟩ := hused
    have hf' := Fin.le_def.mp hf
    have hl' := Fin.le_def.mp hl
    have ht3 := Fin.lt_def.mp ht''
    rcases hg with hg | hg
    · subst hg
      have hft : f = t := by
        by_contra hne
        exact tri_none hs htri t (lt_of_le_of_ne hf hne) (lt_of_lt_of_le ht'' hl) rfl
      exact ⟨f, l, htri, by rw [hft]; omega, by omega⟩
    · have hsf := tri_first hs htri
      have hft : f.val ≠ t.val := fun e => by
        have e' : f = t := Fin.ext e
        rw [e'] at hsf; omega
      exact absurd ⟨g, by omega, f, l, htri, by omega, by omega⟩ hnot

/-- The wire in slot `s + 1` moves down at crossing `t`. -/
lemma lower_down {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (t t' : Fin w.length) (ht' : t' < t)
    (hcov : Cov w (w.get t).startSlot t')
    (hlast : ∀ k, t' < k → k < t → ¬ Cov w (w.get t).startSlot k)
    (hused : Used n w (w.get t).startSlot t' t) :
    TriBelow w (w.get t).startSlot (t.val + 1) ↔ ¬ TriAt w (w.get t).startSlot t.val := by
  have hsn := slot_le hC hs t
  constructor
  · rintro ⟨q, hq, f1, l1, htri1, hf1, hl1⟩ ⟨f2, l2, htri2, hf2, hl2⟩
    have hsf1 := tri_first hs htri1
    have hsf2 := tri_first hs htri2
    have hf1t : f1.val ≠ t.val := fun e => by
      have e' : f1 = t := Fin.ext e
      rw [e'] at hsf1; omega
    have hf1' : f1 ≤ t' := by
      by_contra hlt
      exact hlast f1 (not_le.mp hlt) (Fin.lt_def.mpr (by omega))
        (by unfold Cov; rw [hs f1, hsf1]; omega)
    have hf2' : f2 ≤ t' := by
      by_contra hlt
      exact hlast f2 (not_le.mp hlt) (Fin.lt_def.mpr hf2)
        (by unfold Cov; rw [hs f2, hsf2]; omega)
    have hq' : (w.get t).startSlot - 1 = q := by omega
    exact no_double_of_width_two hC (s := (w.get t).startSlot) (i := t') (j := t)
      (by omega) (by omega) ht' hcov (by rw [hs t]; omega) (hs t') (hs t)
      (by rw [hq']; exact htri1) hf1' (Fin.le_def.mpr (by omega))
      htri2 hf2' (Fin.le_def.mpr hl2)
  · intro hnot
    obtain ⟨g, f, l, _, htri, hg, hf, hl⟩ := hused
    have hf' := Fin.le_def.mp hf
    have hl' := Fin.le_def.mp hl
    have ht3 := Fin.lt_def.mp ht'
    rcases hg with hg | hg
    · subst hg
      exact absurd ⟨f, l, htri, by omega, hl'⟩ hnot
    · have hsl := tri_last hs htri
      have hlt : l.val ≠ t.val := fun e => by
        have e' : l = t := Fin.ext e
        rw [e'] at hsl; omega
      exact ⟨g, by omega, f, l, htri, by omega, by omega⟩

lemma triBelow_same {w : List Crossing} (hs : ∀ j : Fin w.length, (w.get j).width = 2)
    (t : Fin w.length) {σ : ℕ} (hno : (w.get t).startSlot + 1 ≠ σ) :
    TriBelow w σ (t.val + 1) ↔ TriBelow w σ t.val := by
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, (triAt_same hs t (by omega)).mp h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, (triAt_same hs t (by omega)).mpr h⟩

/-- If every piece just below the wire `ℓ` next to one of its crossings is bounded and is a
side of a triangle, then the number of wires is odd. -/
lemma lower_parity {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (heven : Even n) {ℓ : ℕ} (hℓ : ℓ < n)
    (hup : ∀ t : Fin w.length, (ord n w t.val).getD (w.get t).startSlot 0 = ℓ →
      ∃ t'' : Fin w.length, t < t'' ∧ Cov w (w.get t).startSlot t'' ∧
        (∀ k, t < k → k < t'' → ¬ Cov w (w.get t).startSlot k) ∧
        Used n w (w.get t).startSlot t t'')
    (hdown : ∀ t : Fin w.length, (ord n w t.val).getD ((w.get t).startSlot + 1) 0 = ℓ →
      ∃ t' : Fin w.length, t' < t ∧ Cov w (w.get t).startSlot t' ∧
        (∀ k, t' < k → k < t → ¬ Cov w (w.get t).startSlot k) ∧
        Used n w (w.get t).startSlot t' t) : False := by
  have inv : ∀ t : ℕ, t ≤ w.length → ∀ σ : ℕ, σ < n → (ord n w t).getD σ 0 = ℓ →
      (TriBelow w σ t ↔ (σ + ℓ) % 2 = 1) := by
    intro t
    induction t with
    | zero =>
      intro _ σ hσ hσℓ
      rw [ord_zero n w hσ] at hσℓ
      constructor
      · rintro ⟨p, _, f, l, _, hf, _⟩; omega
      · intro hodd; omega
    | succ t ih =>
      intro ht σ hσ hσℓ
      have ih' := ih (by omega)
      obtain ⟨tt, htt⟩ : ∃ tt : Fin w.length, tt.val = t := ⟨⟨t, by omega⟩, rfl⟩
      subst htt
      have hsn := slot_le hC hs tt
      rw [ord_succ hC hs tt hσ] at hσℓ
      unfold tau at hσℓ
      split_ifs at hσℓ with h1 h2
      · subst h1
        obtain ⟨t', h1', hcov, hlast, hused⟩ := hdown tt hσℓ
        have hIH := ih' _ (by omega) hσℓ
        rw [triBelow_succ] at hIH
        rw [lower_down hC hs tt t' h1' hcov hlast hused, hIH]
        constructor <;> intro h <;> omega
      · subst h2
        obtain ⟨t'', h1'', hcov, hfirst, hused⟩ := hup tt hσℓ
        rw [triBelow_succ, lower_up hC hs tt t'' h1'' hcov hfirst hused, ih' _ (by omega) hσℓ]
        constructor <;> intro h <;> omega
      · rw [triBelow_same hs tt (fun e => h2 e.symm)]
        exact ih' σ hσ hσℓ
  have hσ : n - 1 - ℓ < n := by omega
  have hfin := inv w.length (le_refl _) (n - 1 - ℓ) hσ (by rw [ord_final hC hσ]; omega)
  obtain ⟨k, hk⟩ := heven
  obtain ⟨p, _, f, l, _, _, hl⟩ := hfin.mpr (by omega)
  have := l.isLt
  omega

/-! ### Unbounded pieces lie on one side of a wire only -/

/-- Wire `a` is one of the two wires of crossing `k`. -/
def Meets (n : ℕ) (w : List Crossing) (k : Fin w.length) (a : ℕ) : Prop :=
  (ord n w k.val).getD (w.get k).startSlot 0 = a ∨
    (ord n w k.val).getD ((w.get k).startSlot + 1) 0 = a

/-- A piece just above the wire `ℓ`, next to one of its crossings, is unbounded. -/
def UEv (n : ℕ) (w : List Crossing) (ℓ : ℕ) : Prop :=
  ∃ t : Fin w.length,
    ((ord n w t.val).getD (w.get t).startSlot 0 = ℓ ∧
      ∀ k : Fin w.length, k < t → ¬ Cov w ((w.get t).startSlot + 1) k) ∨
    ((ord n w t.val).getD ((w.get t).startSlot + 1) 0 = ℓ ∧
      ∀ k : Fin w.length, t < k → ¬ Cov w ((w.get t).startSlot + 1) k)

/-- A piece just below the wire `ℓ`, next to one of its crossings, is unbounded. -/
def DEv (n : ℕ) (w : List Crossing) (ℓ : ℕ) : Prop :=
  ∃ t : Fin w.length,
    ((ord n w t.val).getD (w.get t).startSlot 0 = ℓ ∧
      ∀ k : Fin w.length, t < k → ¬ Cov w (w.get t).startSlot k) ∨
    ((ord n w t.val).getD ((w.get t).startSlot + 1) 0 = ℓ ∧
      ∀ k : Fin w.length, k < t → ¬ Cov w (w.get t).startSlot k)

lemma meets_cov {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (k : Fin w.length) {a i : ℕ} (hi : i < n)
    (hia : (ord n w k.val).getD i 0 = a) (hm : Meets n w k a) : Cov w i k := by
  have hsn := slot_le hC hs k
  unfold Cov
  rw [hs k]
  rcases hm with h | h
  · have := ord_inj n w k.val hi (by omega) (hia.trans h.symm)
    omega
  · have := ord_inj n w k.val hi (by omega) (hia.trans h.symm)
    omega

lemma meets_three {n : ℕ} {w : List Crossing} (k : Fin w.length) {a b c : ℕ}
    (ha : Meets n w k a) (hb : Meets n w k b) (hc : Meets n w k c) :
    a = b ∨ a = c ∨ b = c := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    first
      | exact Or.inl (ha.symm.trans hb)
      | exact Or.inr (Or.inl (ha.symm.trans hc))
      | exact Or.inr (Or.inr (hb.symm.trans hc))

lemma cross_meets {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : ∃ k : Fin w.length, Meets n w k a ∧ Meets n w k b := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · obtain ⟨k, h1, h2⟩ := cross_exists hC hs h hb
    exact ⟨k, Or.inl h1, Or.inr h2⟩
  · obtain ⟨k, h1, h2⟩ := cross_exists hC hs h ha
    exact ⟨k, Or.inr h2, Or.inl h1⟩

lemma not_between {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (k : Fin w.length) {a b c : ℕ}
    (ha : Meets n w k a) (hb : Meets n w k b)
    (h1 : Below n w k.val a c) (h2 : Below n w k.val c b) : False := by
  have hsn := slot_le hC hs k
  obtain ⟨p, q, hpq, hq, hpa, hqc⟩ := h1
  obtain ⟨p', q', hpq', hq', hpc, hqb⟩ := h2
  have e : q = p' := ord_inj n w k.val hq (by omega) (hqc.trans hpc.symm)
  have hp : p = (w.get k).startSlot ∨ p = (w.get k).startSlot + 1 := by
    rcases ha with h | h
    · exact Or.inl (ord_inj n w k.val (by omega) (by omega) (hpa.trans h.symm))
    · exact Or.inr (ord_inj n w k.val (by omega) (by omega) (hpa.trans h.symm))
  have hq2 : q' = (w.get k).startSlot ∨ q' = (w.get k).startSlot + 1 := by
    rcases hb with h | h
    · exact Or.inl (ord_inj n w k.val hq' (by omega) (hqb.trans h.symm))
    · exact Or.inr (ord_inj n w k.val hq' (by omega) (hqb.trans h.symm))
  omega

/-- The wire whose unbounded piece lies above `ℓ` is below `ℓ` at all of its other crossings. -/
lemma uev_wire {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) {ℓ : ℕ} (h : UEv n w ℓ) :
    ∃ (A : ℕ) (t : Fin w.length), A < n ∧ A ≠ ℓ ∧ Meets n w t A ∧ Meets n w t ℓ ∧
      ∀ k : Fin w.length, k ≠ t → Meets n w k A → Below n w k.val A ℓ := by
  obtain ⟨t, ⟨hℓ, hno⟩ | ⟨hℓ, hno⟩⟩ := h
  · have hsn := slot_le hC hs t
    have hlt := ord_cross_lt hC hs t
    rw [hℓ] at hlt
    refine ⟨(ord n w t.val).getD ((w.get t).startSlot + 1) 0, t, ord_lt n w t.val (by omega),
      by omega, Or.inr rfl, Or.inl hℓ, ?_⟩
    intro k hkt hm
    rcases lt_or_gt_of_ne hkt with hk | hk
    · exfalso
      have hconst := ord_const hC (i := (w.get t).startSlot + 1) (a := k.val) (b := t.val)
        (by omega) (le_of_lt (Fin.lt_def.mp hk)) (le_of_lt t.isLt)
        (fun j _ hj2 => hno j (Fin.lt_def.mpr hj2))
      exact hno k hk (meets_cov hC hs k (by omega) hconst.symm hm)
    · have hb : Below n w (t.val + 1) ((ord n w t.val).getD ((w.get t).startSlot + 1) 0) ℓ :=
        ⟨(w.get t).startSlot, (w.get t).startSlot + 1, by omega, by omega,
          ord_succ_lo hC hs t, (ord_succ_hi hC hs t).trans hℓ⟩
      exact below_persist hC hs hlt hb (Nat.succ_le_of_lt (Fin.lt_def.mp hk)) (le_of_lt k.isLt)
  · have hsn := slot_le hC hs t
    have hlt := ord_cross_lt hC hs t
    rw [hℓ] at hlt
    refine ⟨(ord n w t.val).getD (w.get t).startSlot 0, t, ord_lt n w t.val (by omega),
      by omega, Or.inl rfl, Or.inr hℓ, ?_⟩
    intro k hkt hm
    rcases lt_or_gt_of_ne hkt with hk | hk
    · have hb : Below n w t.val ((ord n w t.val).getD (w.get t).startSlot 0) ℓ :=
        ⟨(w.get t).startSlot, (w.get t).startSlot + 1, by omega, by omega, rfl, hℓ⟩
      exact below_before hC hs hlt (le_of_lt t.isLt) hb (le_of_lt (Fin.lt_def.mp hk))
    · exfalso
      have hconst := ord_const hC (i := (w.get t).startSlot + 1) (a := t.val + 1) (b := k.val)
        (by omega) (Nat.succ_le_of_lt (Fin.lt_def.mp hk)) (le_of_lt k.isLt)
        (fun j hj1 _ => hno j (Fin.lt_def.mpr (by omega)))
      exact hno k hk (meets_cov hC hs k (by omega) (hconst.trans (ord_succ_hi hC hs t)) hm)

/-- The wire whose unbounded piece lies below `ℓ` is above `ℓ` at all of its other crossings. -/
lemma dev_wire {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) {ℓ : ℕ} (h : DEv n w ℓ) :
    ∃ (A : ℕ) (t : Fin w.length), A < n ∧ A ≠ ℓ ∧ Meets n w t A ∧ Meets n w t ℓ ∧
      ∀ k : Fin w.length, k ≠ t → Meets n w k A → Below n w k.val ℓ A := by
  obtain ⟨t, ⟨hℓ, hno⟩ | ⟨hℓ, hno⟩⟩ := h
  · have hsn := slot_le hC hs t
    have hlt := ord_cross_lt hC hs t
    rw [hℓ] at hlt
    refine ⟨(ord n w t.val).getD ((w.get t).startSlot + 1) 0, t, ord_lt n w t.val (by omega),
      by omega, Or.inr rfl, Or.inl hℓ, ?_⟩
    intro k hkt hm
    rcases lt_or_gt_of_ne hkt with hk | hk
    · have hb : Below n w t.val ℓ ((ord n w t.val).getD ((w.get t).startSlot + 1) 0) :=
        ⟨(w.get t).startSlot, (w.get t).startSlot + 1, by omega, by omega, hℓ, rfl⟩
      exact below_before hC hs hlt (le_of_lt t.isLt) hb (le_of_lt (Fin.lt_def.mp hk))
    · exfalso
      have hconst := ord_const hC (i := (w.get t).startSlot) (a := t.val + 1) (b := k.val)
        (by omega) (Nat.succ_le_of_lt (Fin.lt_def.mp hk)) (le_of_lt k.isLt)
        (fun j hj1 _ => hno j (Fin.lt_def.mpr (by omega)))
      exact hno k hk (meets_cov hC hs k (by omega) (hconst.trans (ord_succ_lo hC hs t)) hm)
  · have hsn := slot_le hC hs t
    have hlt := ord_cross_lt hC hs t
    rw [hℓ] at hlt
    refine ⟨(ord n w t.val).getD (w.get t).startSlot 0, t, ord_lt n w t.val (by omega),
      by omega, Or.inl rfl, Or.inr hℓ, ?_⟩
    intro k hkt hm
    rcases lt_or_gt_of_ne hkt with hk | hk
    · exfalso
      have hconst := ord_const hC (i := (w.get t).startSlot) (a := k.val) (b := t.val)
        (by omega) (le_of_lt (Fin.lt_def.mp hk)) (le_of_lt t.isLt)
        (fun j _ hj2 => hno j (Fin.lt_def.mpr hj2))
      exact hno k hk (meets_cov hC hs k (by omega) hconst.symm hm)
    · have hb : Below n w (t.val + 1) ℓ ((ord n w t.val).getD (w.get t).startSlot 0) :=
        ⟨(w.get t).startSlot, (w.get t).startSlot + 1, by omega, by omega,
          (ord_succ_lo hC hs t).trans hℓ, ord_succ_hi hC hs t⟩
      exact below_persist hC hs hlt hb (Nat.succ_le_of_lt (Fin.lt_def.mp hk)) (le_of_lt k.isLt)

/-- With at least three wires, a wire has unbounded neighbouring pieces on one side only. -/
lemma one_side {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (hn : 3 ≤ n) {ℓ : ℕ}
    (hU : UEv n w ℓ) (hD : DEv n w ℓ) : False := by
  obtain ⟨A, t, hA, hAℓ, hmA, hmℓ, hUk⟩ := uev_wire hC hs hU
  obtain ⟨A', t', hA', hAℓ', hmA', hmℓ', hDk⟩ := dev_wire hC hs hD
  by_cases hAA : A = A'
  · subst hAA
    obtain ⟨c, hc, hcℓ, hcA⟩ : ∃ c, c < n ∧ c ≠ ℓ ∧ c ≠ A := by
      by_cases h0 : 0 ≠ ℓ ∧ 0 ≠ A
      · exact ⟨0, by omega, h0.1, h0.2⟩
      · by_cases h1 : 1 ≠ ℓ ∧ 1 ≠ A
        · exact ⟨1, by omega, h1.1, h1.2⟩
        · exact ⟨2, by omega, by omega, by omega⟩
    obtain ⟨k, hkA, hkc⟩ := cross_meets hC hs hA hc (Ne.symm hcA)
    have hkt : k ≠ t := by
      intro e
      rw [e] at hkc
      rcases meets_three t hmA hmℓ hkc with h | h | h
      · exact hAℓ h
      · exact hcA h.symm
      · exact hcℓ h.symm
    have hkt' : k ≠ t' := by
      intro e
      rw [e] at hkc
      rcases meets_three t' hmA' hmℓ' hkc with h | h | h
      · exact hAℓ h
      · exact hcA h.symm
      · exact hcℓ h.symm
    exact below_asymm (hUk k hkt hkA) (hDk k hkt' hkA)
  · obtain ⟨k, hkA, hkA'⟩ := cross_meets hC hs hA hA' hAA
    have hkt : k ≠ t := by
      intro e
      rw [e] at hkA'
      rcases meets_three t hmA hmℓ hkA' with h | h | h
      · exact hAℓ h
      · exact hAA h
      · exact hAℓ' h.symm
    have hkt' : k ≠ t' := by
      intro e
      rw [e] at hkA
      rcases meets_three t' hmA' hmℓ' hkA with h | h | h
      · exact hAℓ' h
      · exact hAA h.symm
      · exact hAℓ h.symm
    exact not_between hC hs k hkA hkA' (hUk k hkt hkA) (hDk k hkt' hkA')

/-! ### Every wire has an unused piece next to it -/

/-- A bounded piece of another wire that is a side of no triangle and that ends at a crossing
with the wire `ℓ`. -/
def Good (n : ℕ) (w : List Crossing) (ℓ : ℕ) : Prop :=
  ∃ (i : ℕ) (j1 j2 : Fin w.length), i < n ∧ j1 < j2 ∧ Cov w i j1 ∧ Cov w i j2 ∧
    (∀ k, j1 < k → k < j2 → ¬ Cov w i k) ∧ ¬ Used n w i j1 j2 ∧
    ((ord n w j1.val).getD i 0 = ℓ ∨ (ord n w (j2.val + 1)).getD i 0 = ℓ)

lemma cov_lo {w : List Crossing} (hs : ∀ j : Fin w.length, (w.get j).width = 2)
    (t : Fin w.length) : Cov w (w.get t).startSlot t := by
  unfold Cov; rw [hs t]; omega

lemma cov_hi {w : List Crossing} (hs : ∀ j : Fin w.length, (w.get j).width = 2)
    (t : Fin w.length) : Cov w ((w.get t).startSlot + 1) t := by
  unfold Cov; rw [hs t]; omega

/-- Blanc's Proposition 2.3 for sweep words. -/
lemma wire_good {n : ℕ} {w : List Crossing} (hC : Complete n w)
    (hs : ∀ j : Fin w.length, (w.get j).width = 2) (heven : Even n) (hn : 3 ≤ n) {ℓ : ℕ}
    (hℓ : ℓ < n) : Good n w ℓ := by
  by_contra hbad
  by_cases hU : UEv n w ℓ
  · have hD : ¬ DEv n w ℓ := fun hD => one_side hC hs hn hU hD
    apply lower_parity hC hs heven hℓ
    · intro t hℓt
      have hsn := slot_le hC hs t
      have hex : ∃ k, t < k ∧ Cov w (w.get t).startSlot k := by
        by_contra hne
        exact hD ⟨t, Or.inl ⟨hℓt, fun k hk hc => hne ⟨k, hk, hc⟩⟩⟩
      obtain ⟨t'', h1, hcov, hfirst⟩ := exists_first _ t hex
      refine ⟨t'', h1, hcov, hfirst, ?_⟩
      by_contra hnu
      exact hbad ⟨(w.get t).startSlot, t, t'', by omega, h1, cov_lo hs t, hcov, hfirst, hnu,
        Or.inl hℓt⟩
    · intro t hℓt
      have hsn := slot_le hC hs t
      have hex : ∃ k, k < t ∧ Cov w (w.get t).startSlot k := by
        by_contra hne
        exact hD ⟨t, Or.inr ⟨hℓt, fun k hk hc => hne ⟨k, hk, hc⟩⟩⟩
      obtain ⟨t', h1, hcov, hlast⟩ := exists_last _ t hex
      refine ⟨t', h1, hcov, hlast, ?_⟩
      by_contra hnu
      exact hbad ⟨(w.get t).startSlot, t', t, by omega, h1, hcov, cov_lo hs t, hlast, hnu,
        Or.inr ((ord_succ_lo hC hs t).trans hℓt)⟩
  · apply upper_parity hC hs heven hℓ
    · intro t hℓt
      have hsn := slot_le hC hs t
      have hex : ∃ k, k < t ∧ Cov w ((w.get t).startSlot + 1) k := by
        by_contra hne
        exact hU ⟨t, Or.inl ⟨hℓt, fun k hk hc => hne ⟨k, hk, hc⟩⟩⟩
      obtain ⟨t', h1, hcov, hlast⟩ := exists_last _ t hex
      refine ⟨t', h1, hcov, hlast, ?_⟩
      by_contra hnu
      exact hbad ⟨(w.get t).startSlot + 1, t', t, by omega, h1, hcov, cov_hi hs t, hlast, hnu,
        Or.inr ((ord_succ_hi hC hs t).trans hℓt)⟩
    · intro t hℓt
      have hsn := slot_le hC hs t
      have hex : ∃ k, t < k ∧ Cov w ((w.get t).startSlot + 1) k := by
        by_contra hne
        exact hU ⟨t, Or.inr ⟨hℓt, fun k hk hc => hne ⟨k, hk, hc⟩⟩⟩
      obtain ⟨t'', h1, hcov, hfirst⟩ := exists_first _ t hex
      refine ⟨t'', h1, hcov, hfirst, ?_⟩
      by_contra hnu
      exact hbad ⟨(w.get t).startSlot + 1, t, t'', by omega, h1, cov_hi hs t, hcov, hfirst, hnu,
        Or.inl hℓt⟩

/-! ### Counting -/

/-- If every wire is one of the two wires met at the ends of some member of a family of
pieces, then the family has at least `n / 2` members. -/
lemma count_bound {n : ℕ} {w : List Crossing}
    (Q : Fin n × Fin w.length × Fin w.length → Prop)
    (hQ : ∀ ℓ : ℕ, ℓ < n → ∃ e : Fin n × Fin w.length × Fin w.length, Q e ∧
      ((ord n w e.2.1.val).getD e.1.val 0 = ℓ ∨
        (ord n w (e.2.2.val + 1)).getD e.1.val 0 = ℓ)) :
    n / 2 ≤ {e | Q e}.ncard := by
  classical
  have hfin : {e | Q e}.Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hsub : Finset.range n ⊆ hfin.toFinset.biUnion
      (fun e => ({(ord n w e.2.1.val).getD e.1.val 0,
        (ord n w (e.2.2.val + 1)).getD e.1.val 0} : Finset ℕ)) := by
    intro ℓ hℓ
    obtain ⟨e, he, hadj⟩ := hQ ℓ (Finset.mem_range.mp hℓ)
    refine Finset.mem_biUnion.mpr ⟨e, hfin.mem_toFinset.mpr he, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hadj with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := hfin.toFinset)
    (t := fun e => ({(ord n w e.2.1.val).getD e.1.val 0,
      (ord n w (e.2.2.val + 1)).getD e.1.val 0} : Finset ℕ))
  have h3 : ∑ e ∈ hfin.toFinset, ({(ord n w e.2.1.val).getD e.1.val 0,
      (ord n w (e.2.2.val + 1)).getD e.1.val 0} : Finset ℕ).card ≤ hfin.toFinset.card • 2 :=
    Finset.sum_le_card_nsmul _ _ _ (fun e _ => Finset.card_le_two)
  rw [Finset.card_range] at h1
  rw [smul_eq_mul] at h3
  omega

/-- Blanc's unused-segment bound (Proposition 2.3 and Corollary 2.4) for simple sweep words. -/
theorem h2_main : H2 := by
  unfold H2
  intro n word hn heven hC hsimple
  refine count_bound _ (fun ℓ hℓ => ?_)
  obtain ⟨i, j1, j2, hi, h12, hc1, hc2, hb, hnu, hadj⟩ :=
    wire_good hC hsimple heven (by omega) hℓ
  exact ⟨(⟨i, hi⟩, j1, j2),
    ⟨h12, hc1.1, hc1.2, hc2.1, hc2.2, hb,
      fun g f l hg htri hx => hnu ⟨g, f, l, hg, htri, hx.1, hx.2.1, hx.2.2⟩⟩, hadj⟩

end BlancH2

theorem OMA.solution : OMA.R_arxiv_2611_03096_R1.H2 := BlancH2.h2_main
