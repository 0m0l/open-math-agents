import OMAStatements.S_mo_268585
import Mathlib

open OMA.S_mo_268585

namespace OMA.P_mo_268585

lemma cnt_congr (b : Nat) (p q : Nat → Bool) (h : ∀ x < b, p x = q x) :
    countBelow b p = countBelow b q := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [countBelow, h b (by omega), ih (fun x hx => h x (by omega))]

lemma cnt_bound (b : Nat) (p : Nat → Bool) : countBelow b p ≤ b := by
  induction b with
  | zero => simp [countBelow]
  | succ b ih => simp only [countBelow]; split <;> omega

lemma cnt_interval (b r t : Nat) (h : r ≤ t) :
    countBelow b (fun x => decide (r ≤ x ∧ x < t)) = min b t - min b r := by
  induction b with
  | zero => simp [countBelow]
  | succ b ih => simp only [countBelow, ih, decide_eq_true_eq]; split <;> omega

lemma prefix_count (b : Nat) (p : Nat → Prop) [DecidablePred p]
    (h : ∀ x y, x ≤ y → y < b → p y → p x) (c : Nat) :
    c < countBelow b (fun x => decide (p x)) ↔ c < b ∧ p c := by
  induction b generalizing c with
  | zero => simp [countBelow]
  | succ b ih =>
    have hi := ih (fun x y hxy hy => h x y hxy (by omega))
    have hb := cnt_bound b (fun x => decide (p x))
    by_cases hp : p b
    · have he : countBelow b (fun x => decide (p x)) = b := by
        by_contra hn
        have hh := (hi (countBelow b (fun x => decide (p x)))).2
          ⟨by omega, h _ b (by omega) (by omega) hp⟩
        omega
      simp only [countBelow, hp, decide_true, if_true, he]
      constructor
      · intro hc; exact ⟨hc, h c b (by omega) (by omega) hp⟩
      · omega
    · simp only [countBelow, hp, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
      rw [hi c]
      by_cases hc : c < b
      · simp [hc, show c < b + 1 by omega]
      · have : c < b + 1 ∧ p c → False := by
          rintro ⟨hc', hpc⟩; have : c = b := by omega
          exact hp (this ▸ hpc)
        exact ⟨fun hh => (hc hh.1).elim, fun hh => (this hh).elim⟩

lemma gm {n lam} (G : GTPattern n lam) (a b r : Nat) (hab : a ≤ b) (hb : b < n) :
    G.val a r ≤ G.val b r := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst a; rfl
    · have ha := ih (by omega) (by omega)
      by_cases hr : r ≤ b
      · exact ha.trans (G.interlace_left b r hb hr)
      · rw [G.zero_outside b r (Or.inr (by omega))] at ha
        omega

lemma threshold {n lam} (G : GTPattern n lam) (r c : Nat) (hr : r < n) (hc : c < lam.part r) :
    ∃ t, r ≤ t ∧ t < n ∧ (∀ k, k < n → (c < G.val k r ↔ t ≤ k)) ∧
      gtToSsytEntry G r c = t + 1 := by
  have hex : ∃ k, k < n ∧ c < G.val k r := ⟨n-1, by omega, by rw [G.top_eq r hr]; exact hc⟩
  let t := Nat.find hex
  have ht : t < n ∧ c < G.val t r := Nat.find_spec hex
  have hrt : r ≤ t := by
    by_contra h; rw [G.zero_outside t r (Or.inr (by omega))] at ht; omega
  have hh (k : Nat) (hk : k < n) : c < G.val k r ↔ t ≤ k :=
    ⟨fun h => Nat.find_min' hex ⟨hk, h⟩, fun h => lt_of_lt_of_le ht.2 (gm G t k r h hk)⟩
  refine ⟨t, hrt, ht.1, hh, ?_⟩
  simp only [gtToSsytEntry, hr, hc, and_self, if_true]
  rw [cnt_congr n _ (fun k => decide (r ≤ k ∧ k < t)) (by intro k hk; simp only [decide_eq_decide]; have := hh k hk; omega), cnt_interval n r t hrt]
  omega

lemma forward_le {n lam} (G : GTPattern n lam) {r c k : Nat} (hr : r < n) (hc : c < lam.part r) (hk : k < n) :
    gtToSsytEntry G r c ≤ k + 1 ↔ c < G.val k r := by
  obtain ⟨t, _, _, h, he⟩ := threshold G r c hr hc
  rw [he, h k hk]; omega

def F {n lam} (G : GTPattern n lam) : SSYT n lam where
  entry := gtToSsytEntry G
  in_range r c hr hc := by obtain ⟨t, _, _, _, he⟩ := threshold G r c hr hc; omega
  zero_outside r c h := by unfold gtToSsytEntry; split <;> omega
  row_weak r c hr hc := by
    obtain ⟨t, _, ht, hh, he⟩ := threshold G r (c+1) hr hc
    rw [he, forward_le G hr (by omega) ht]
    have := (hh t ht).2 (le_refl t); omega
  col_strict r c hr hc := by
    have hc' : c < lam.part r := lt_of_lt_of_le hc (lam.antitone r (r+1) (by omega) hr)
    obtain ⟨t, hrt, ht, hh, he⟩ := threshold G (r+1) c hr hc
    have hv := (hh t ht).2 (le_refl t)
    have hi := G.interlace_right (t-1) r (by omega) (by omega)
    have hte : t - 1 + 1 = t := by omega
    rw [hte] at hi
    have hf := (forward_le G (by omega) hc' (show t-1 < n by omega)).2 (lt_of_lt_of_le hv hi)
    rw [he]; omega

lemma rowmono {n lam} (T : SSYT n lam) (r x y : Nat) (hr : r < n) (hxy : x ≤ y) (hy : y < lam.part r) :
    T.entry r x ≤ T.entry r y := by
  induction y with
  | zero =>
    have : x = 0 := by omega
    subst x
    rfl
  | succ y ih => by_cases h : x = y+1
                 · subst x; rfl
                 · exact (ih (by omega) (by omega)).trans (T.row_weak r y hr hy)

lemma rowbound {n lam} (T : SSYT n lam) (r c : Nat) (hr : r < n) (hc : c < lam.part r) :
    r + 1 ≤ T.entry r c := by
  induction r with
  | zero => exact (T.in_range 0 c hr hc).1
  | succ r ih =>
    have h := ih (by omega) (lt_of_lt_of_le hc (lam.antitone r (r+1) (by omega) hr))
    have := T.col_strict r c hr hc
    omega

lemma rowcount {n lam} (T : SSYT n lam) (r k c : Nat) (hr : r < n) :
    c < countBelow (lam.part r) (fun x => decide (T.entry r x ≤ k+1)) ↔
    c < lam.part r ∧ T.entry r c ≤ k+1 :=
  prefix_count _ _ (fun x y hxy hy hp => (rowmono T r x y hr hxy hy).trans hp) c

lemma inverse_char {n lam} (T : SSYT n lam) {k r c : Nat} (hk : k < n) (hr : r < n) :
    c < ssytToGtVal T k r ↔ c < lam.part r ∧ T.entry r c ≤ k+1 := by
  by_cases h : r ≤ k
  · simpa only [ssytToGtVal, hk, h, and_self, if_true] using rowcount T r k c hr
  · simp only [ssytToGtVal, h, and_false, if_false, Nat.not_lt_zero, false_iff]
    rintro ⟨hc, hval⟩; have := rowbound T r c hr hc; omega

def B {n lam} (T : SSYT n lam) : GTPattern n lam where
  val := ssytToGtVal T
  top_eq r hr := by
    apply Nat.le_antisymm
    · by_contra h; have := (inverse_char T (k := n-1) (r := r) (c := lam.part r) (by omega) hr).1 (by omega); omega
    · by_contra h
      have hc : ssytToGtVal T (n-1) r < lam.part r := by omega
      have hv := (T.in_range r _ hr hc).2
      have := (inverse_char T (k := n-1) (r := r) (c := ssytToGtVal T (n-1) r) (by omega) hr).2 ⟨hc, by omega⟩
      omega
  interlace_left k r hk hr := by
    by_contra h
    have hh := (inverse_char T (k := k) (r := r) (c := ssytToGtVal T (k+1) r) (by omega) (by omega)).1 (by omega)
    have := (inverse_char T (k := k+1) (r := r) (c := ssytToGtVal T (k+1) r) hk (by omega)).2 ⟨hh.1, by omega⟩
    omega
  interlace_right k r hk hr := by
    by_contra h
    have hh := (inverse_char T (k := k+1) (r := r+1) (c := ssytToGtVal T k r) hk (by omega)).1 (by omega)
    have hv := T.col_strict r _ (by omega) hh.1
    have hc := lt_of_lt_of_le hh.1 (lam.antitone r (r+1) (by omega) (by omega))
    have := (inverse_char T (k := k) (r := r) (c := ssytToGtVal T k r) (by omega) (by omega)).2 ⟨hc, by omega⟩
    omega
  zero_outside k r h := by unfold ssytToGtVal; split <;> omega

lemma val_bound {n lam} (G : GTPattern n lam) {k r : Nat} (hk : k < n) (hr : r < n) : G.val k r ≤ lam.part r := by
  rw [← G.top_eq r hr]; exact gm G k (n-1) r (by omega) (by omega)

lemma BF {n lam} (G : GTPattern n lam) : B (F G) = G := by
  have he : (B (F G)).val = G.val := by
    funext k r
    by_cases h : k < n ∧ r ≤ k
    · have hr : r < n := by omega
      apply Nat.le_antisymm
      · by_contra hh
        have hv := (inverse_char (F G) h.1 hr (c := G.val k r)).1 (by simpa [B] using (show G.val k r < (B (F G)).val k r by omega))
        have := (forward_le G hr hv.1 h.1).1 hv.2; omega
      · by_contra hh
        have hc : (B (F G)).val k r < lam.part r := lt_of_lt_of_le (by omega : (B (F G)).val k r < G.val k r) (val_bound G h.1 hr)
        have hv := (forward_le G hr hc h.1).2 (by omega)
        have := (inverse_char (F G) h.1 hr (c := (B (F G)).val k r)).2 ⟨hc, hv⟩
        change (B (F G)).val k r < (B (F G)).val k r at this
        omega
    · have hh : n ≤ k ∨ k < r := by omega
      rw [(B (F G)).zero_outside k r hh, G.zero_outside k r hh]
  generalize B (F G) = X at he ⊢
  cases X; cases G; simp_all

lemma FB {n lam} (T : SSYT n lam) : F (B T) = T := by
  have he : (F (B T)).entry = T.entry := by
    funext r c
    by_cases h : r < n ∧ c < lam.part r
    · have ha := (F (B T)).in_range r c h.1 h.2
      have hb := T.in_range r c h.1 h.2
      have hh (k : Nat) (hk : k < n) : (F (B T)).entry r c ≤ k+1 ↔ T.entry r c ≤ k+1 := by
        change gtToSsytEntry (B T) r c ≤ k+1 ↔ _
        rw [forward_le (B T) h.1 h.2 hk]
        change c < ssytToGtVal T k r ↔ _
        rw [inverse_char T hk h.1]; simp [h.2]
      have h1 := (hh (T.entry r c - 1) (by omega)).2 (by omega)
      have h2 := (hh ((F (B T)).entry r c - 1) (by omega)).1 (by omega)
      omega
    · have hh : n ≤ r ∨ lam.part r ≤ c := by omega
      rw [(F (B T)).zero_outside r c hh, T.zero_outside r c hh]
  generalize F (B T) = X at he ⊢
  cases X; cases T; simp_all

lemma cnt_le {n lam} (G : GTPattern n lam) {k r : Nat} (hk : k < n) (hr : r < n) :
    countBelow (lam.part r) (fun c => decide ((F G).entry r c ≤ k+1)) = G.val k r := by
  rw [cnt_congr _ _ (fun c => decide (0 ≤ c ∧ c < G.val k r)) (by
    intro c hc; simp only [Nat.zero_le, true_and, decide_eq_decide]; exact forward_le G hr hc hk), cnt_interval _ _ _ (Nat.zero_le _)]
  have := val_bound G hk hr
  omega

lemma cnt_split (b i : Nat) (f : Nat → Nat) :
    countBelow b (fun c => decide (f c = i+1)) + countBelow b (fun c => decide (f c ≤ i)) =
      countBelow b (fun c => decide (f c ≤ i+1)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [countBelow, decide_eq_true_eq]
    split <;> split <;> split <;> omega

lemma sum_add_rel (m : Nat) (f g h : Nat → Nat) (he : ∀ r ≤ m, f r + g r = h r) :
    sumNat m f + sumNat m g = sumNat m h := by
  induction m with
  | zero => exact he 0 (by omega)
  | succ m ih =>
    simp only [sumNat]
    have ha := ih (fun r hr => he r (by omega))
    have hb := he (m+1) (by omega)
    omega

lemma sum_trunc {n lam} (G : GTPattern n lam) (k m : Nat) (h : k ≤ m) :
    sumNat m (G.val k) = sumNat k (G.val k) := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ m ih =>
    by_cases he : k = m+1
    · subst k; rfl
    · rw [sumNat, ih (by omega), G.zero_outside k (m+1) (Or.inr (by omega)), Nat.add_zero]

lemma weight {n lam} (G : GTPattern n lam) (i : Nat) (hi : i < n) : ssytWeight (F G) i = gtWeight G i := by
  cases n with
  | zero => omega
  | succ m =>
    let f := fun r => countBelow (lam.part r) (fun c => decide ((F G).entry r c = i+1))
    let g := fun r => countBelow (lam.part r) (fun c => decide ((F G).entry r c ≤ i))
    have he : sumNat m f + sumNat m g = sumNat m (G.val i) := by
      apply sum_add_rel
      intro r hr
      exact (cnt_split (lam.part r) i ((F G).entry r)).trans (cnt_le G hi (by omega))
    rw [sum_trunc G i m (by omega)] at he
    change sumNat m f = gtWeight G i
    unfold gtWeight
    split
    · rename_i h
      have hg : ∀ r ≤ m, g r = 0 := by
        intro r hr
        change countBelow _ _ = 0
        rw [cnt_congr _ _ (fun c => decide (0 ≤ c ∧ c < 0)) (by
          intro c hc
          simp only [decide_eq_decide]
          have := ((F G).in_range r c (by omega) hc).1
          omega), cnt_interval _ _ _ (le_refl 0)]
        omega
      have hz : sumNat m g = 0 := by
        have := sum_add_rel m g g g (by intro r hr; rw [hg r hr])
        omega
      subst i; change sumNat m f = G.val 0 0
      change sumNat m f + sumNat m g = G.val 0 0 at he
      omega
    · rename_i h
      have hg : sumNat m g = sumNat m (G.val (i-1)) := by
        have hh : ∀ r ≤ m, g r = G.val (i-1) r := by
          intro r hr
          have hv := cnt_le G (k := i-1) (r := r) (by omega) (by omega)
          have h' : i-1+1=i := by omega
          rw [h'] at hv
          exact hv
        have haux (b : Nat) (hb : b ≤ m) : sumNat b g = sumNat b (G.val (i-1)) := by
          induction b with
          | zero => exact hh 0 (by omega)
          | succ b ih => simp only [sumNat, ih (by omega), hh (b+1) hb]
        exact haux m (le_refl m)
      rw [hg, sum_trunc G (i-1) m (by omega)] at he
      omega

end OMA.P_mo_268585

open OMA.P_mo_268585

theorem OMA.solution : type_of% @OMA.S_mo_268585.main := by
  constructor
  · intro n hn lam
    exact ⟨F, B, fun _ _ _ => rfl, fun _ _ _ => rfl, BF, FB, weight⟩
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro c h
    have hh := congrArg Weight111Vec.c2 h
    simp [gl2CasimirAction, ssytVec1, Weight111Vec.smul] at hh
