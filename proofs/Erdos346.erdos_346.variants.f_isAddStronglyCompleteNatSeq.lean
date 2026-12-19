import FormalConjectures.ErdosProblems.«346»

open Finset Erdos346

namespace OMA.E346

private def Sums (k t n : ℕ) : Prop := ∃ S ⊆ Ico k t, ∑ i ∈ S, f i = n
private def Tail (k n : ℕ) : Prop := ∃ t, Sums k t n
private def tot (k t : ℕ) : ℕ := ∑ i ∈ Ico k t, f i
private def Near (A : ℕ → Prop) (w x : ℕ) : Prop := ∃ y, A y ∧ y ≤ x ∧ x ≤ y + w

private lemma f_lt {a b : ℕ} (ha : 4 ≤ a) (hab : a < b) : f a < f b := by
  have h := erdos_346.variants.f_strictMono (show a - 4 < b - 4 by omega)
  change f (4 + (a - 4)) < f (4 + (b - 4)) at h
  rwa [show 4 + (a - 4) = a by omega, show 4 + (b - 4) = b by omega] at h

private lemma f_le {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) : f a ≤ f b :=
  (lt_or_eq_of_le hab).elim (fun h => (f_lt ha h).le) (fun h => h ▸ le_rfl)

private lemma large (n : ℕ) (hn : 4 ≤ n) : n - 4 ≤ f n := by
  have g (m : ℕ) : m ≤ f (4 + m) := by
    induction m with
    | zero => omega
    | succ m ih => have := f_lt (a := 4 + m) (b := 4 + (m + 1)) (by omega) (by omega); omega
  simpa [show 4 + (n - 4) = n by omega] using g (n - 4)

private lemma step_bd (m : ℕ) (hm : 1 ≤ m) :
    f (m + 2) ≤ f (m + 1) + f m + 1 ∧ f m + f (m + 1) ≤ f (m + 2) + 1 := by
  have h := erdos_346.variants.f_add_two m hm; split_ifs at h <;> omega

private lemma tot_eq (k t : ℕ) (hk : 1 ≤ k) (ht : k ≤ t) :
    tot k t + f (k + 1) + (if Even t then 1 else 0) = f (t + 1) + (if Even k then 1 else 0) := by
  have hs : tot k t + ∑ i ∈ range k, f i = ∑ i ∈ range t, f i := by
    have hdiff : range t \ range k = Ico k t := by ext i; simp [mem_Ico]; omega
    simpa [tot, hdiff] using sum_sdiff (f := f) (fun i hi => mem_range.2 ((mem_range.1 hi).trans_le ht))
  have h1 := erdos_346.variants.sum_range_f k hk
  have h2 := erdos_346.variants.sum_range_f t (hk.trans ht); omega

private lemma tot_bd (k t : ℕ) (hk : 1 ≤ k) (ht : k ≤ t) :
    f (t + 1) ≤ tot k t + f (k + 1) + 1 ∧ tot k t ≤ f (t + 1) + 1 := by
  have h := tot_eq k t hk ht; split_ifs at h <;> omega

private lemma sums_mono {k k' t t' n : ℕ} (hk : k' ≤ k) (ht : t ≤ t') (h : Sums k t n) : Sums k' t' n := by
  obtain ⟨S, hS, hn⟩ := h
  exact ⟨S, fun i hi => by obtain ⟨a, b⟩ := mem_Ico.1 (hS hi); exact mem_Ico.2 ⟨hk.trans a, b.trans_le ht⟩, hn⟩

private lemma sums_app {k t n : ℕ} (hkt : k ≤ t) (h : Sums k t n) : Sums k (t + 1) (n + f t) := by
  obtain ⟨S, hS, hn⟩ := h
  refine ⟨insert t S, by rw [Nat.Ico_succ_right_eq_insert_Ico hkt]; exact insert_subset_insert t hS, ?_⟩
  rw [sum_insert (fun ht => (mem_Ico.1 (hS ht)).2.false), hn, Nat.add_comm]

private lemma sums_one (k t : ℕ) (hkt : k ≤ t) : Sums k (t + 1) (f t) := by
  simpa using sums_app hkt (⟨∅, empty_subset _, by simp⟩ : Sums k t 0)

private lemma sums_below {k t n : ℕ} (hk : 4 ≤ k) (ht : k ≤ t) (hn : n < f t) (h : Tail k n) : Sums k t n := by
  obtain ⟨u, S, hS, hs⟩ := h
  refine ⟨S, fun i hi => mem_Ico.2 ⟨(mem_Ico.1 (hS hi)).1, ?_⟩, hs⟩
  by_contra! hti
  have hb : f i ≤ n := hs ▸ single_le_sum (fun j _ => Nat.zero_le (f j)) hi
  have := f_le (hk.trans ht) hti; omega

private lemma bounded (k : ℕ) (hk : 4 ≤ k) : ∃ w, ∀ x, Near (Tail k) w x := by
  have tge t (ht : k + 4 + f (k + 1) ≤ t) : f t ≤ tot k t := by
    have h1 := (tot_bd k t (by omega) (by omega)).1
    have h2 := (step_bd (t - 1) (by omega)).2
    have h3 := large (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at h2; omega
  let T := k + 4 + f (k + 1); let w := tot k T
  refine ⟨w, fun x => ?_⟩
  have aux (j : ℕ) : ∀ x ≤ tot k (T + j), Near (Sums k (T + j)) w x := by
    induction j with
    | zero => exact fun y hy => ⟨0, ⟨∅, empty_subset _, by simp⟩, Nat.zero_le _, by simpa [w] using hy⟩
    | succ j ih =>
      intro y hy; let t := T + j
      have hkt : k ≤ t := by dsimp [t, T]; omega
      by_cases hb : y ≤ tot k t
      · obtain ⟨z, hz, h1, h2⟩ := ih y hb; exact ⟨z, sums_mono le_rfl (Nat.le_succ _) hz, h1, h2⟩
      · have hft := tge t (by dsimp [t, T]; omega)
        have hta : tot k (t + 1) = f t + tot k t := by unfold tot; rw [Nat.Ico_succ_right_eq_insert_Ico hkt, sum_insert (by simp)]
        obtain ⟨z, hz, h1, h2⟩ := ih (y - f t) (by change y ≤ tot k (t + 1) at hy; dsimp [t] at hta hy ⊢; omega)
        exact ⟨z + f t, sums_app hkt hz, by omega, by omega⟩
  have hch : x ≤ tot k (T + x) :=
    (show x ≤ T + x - 4 by dsimp [T]; omega).trans ((large (T + x) (by dsimp [T]; omega)).trans (tge (T + x) (by dsimp [T]; omega)))
  obtain ⟨y, hy, h1, h2⟩ := aux x x hch
  exact ⟨y, ⟨_, hy⟩, h1, h2⟩

private lemma expand_at (k t m x : ℕ) (hkt : k + 2 * m ≤ t) (ht : 1 + 2 * m ≤ t) (hx : Sums k (t - 2 * m + 1) x) :
    ∃ y, Tail k y ∧ y + f (t - 2 * m) + (if Even t then 0 else m) = x + f t + (if Even t then m else 0) := by
  have exp (b : ℕ) (hb : 1 ≤ b) (hkb : k ≤ b) (hx' : Sums k (b + 1) x) (m : ℕ) :
      ∃ y, Sums k (b + 2 * m + 1) y ∧ y + f b + (if Even b then 0 else m) = x + f (b + 2 * m) + (if Even b then m else 0) := by
    induction m with
    | zero => exact ⟨x, by simpa using hx', by simp⟩
    | succ m ih =>
      obtain ⟨y, hy, heq⟩ := ih
      have h := erdos_346.variants.f_add_two (b + 2 * m) (by omega)
      simp only [show Even (b + 2 * m) ↔ Even b by simp [Nat.even_add]] at h
      refine ⟨y + f (b + 2 * m + 1), sums_mono le_rfl (by omega) (sums_app (t := b + 2 * m + 1) (by omega) hy), ?_⟩
      rw [show b + 2 * (m + 1) = b + 2 * m + 2 by omega]
      by_cases he : Even b <;> simp only [he, if_true, if_false] at h heq ⊢ <;> omega
  let b := t - 2 * m
  have hbt : b + 2 * m = t := by dsimp [b]; omega
  have hpar : Even b ↔ Even t := by conv_rhs => rw [← hbt]; simp [Nat.even_add]
  obtain ⟨y, hy, heq⟩ := exp b (by dsimp [b]; omega) (by dsimp [b]; omega) hx m
  simp only [hbt, hpar] at heq; exact ⟨y, ⟨_, hy⟩, heq⟩

private lemma near_terms (k r : ℕ) (hk : 4 ≤ k) :
    ∃ N, ∀ t ≥ N, ∀ x, x ≤ f t + r → f t ≤ x + r → Tail k x := by
  let K := 2 * (k + r + 4); have hK : k ≤ K := by dsimp [K]; omega
  have hl := large K (by omega); have hl' := large (K + 1) (by omega)
  have hKr : r ≤ f K := (show r ≤ K - 4 by dsimp [K]; omega).trans hl
  have hKr' : r ≤ f (K + 1) - 1 := by
    have : r + 1 ≤ K + 1 - 4 := by dsimp [K]; omega
    omega
  let D := f (K + 1) - 1; let N := K + 2 + 2 * (D + f K + r)
  refine ⟨N, fun t ht x hx1 hx2 => ?_⟩
  by_cases he : Even t
  · by_cases hp : f t ≤ x
    · let m := x - f t
      obtain ⟨y, hy, heq⟩ := expand_at k t m (f (t - 2 * m)) (by dsimp [m, N] at *; omega) (by dsimp [m, N] at *; omega)
        (sums_one k _ (by dsimp [m, N] at *; omega))
      rw [if_pos he, if_pos he] at heq; rwa [show x = y by dsimp [m] at *; omega]
    · let m := D - (f t - x); let b := t - 2 * m
      have hmt : K + 2 + 2 * m ≤ t := by dsimp [m, N] at *; omega
      have hbe : Even b := by rw [← show b + 2 * m = t by dsimp [b]; omega] at he; simpa [Nat.even_add] using he
      have hodd : ¬ Even (b - 1) := by have h := Nat.even_add_one (n := b - 1); rw [show b - 1 + 1 = b by dsimp [b]; omega] at h; exact h.1 hbe
      have htot := tot_eq K (b - 1) (by omega) (by dsimp [b]; omega)
      rw [if_neg hodd, if_pos (even_two_mul _), show b - 1 + 1 = b by dsimp [b]; omega] at htot
      obtain ⟨y, hy, heq⟩ := expand_at k t m (tot K (b - 1)) (by omega) (by omega) (sums_mono hK (by omega) ⟨Ico K (b - 1), Subset.rfl, rfl⟩)
      rw [if_pos he, if_pos he] at heq; change y + f b = tot K (b - 1) + f t + m at heq
      rwa [show x = y by dsimp [m, D] at *; omega]
  · by_cases hn : x ≤ f t
    · let m := f t - x
      obtain ⟨y, hy, heq⟩ := expand_at k t m (f (t - 2 * m)) (by dsimp [m, N] at *; omega) (by dsimp [m, N] at *; omega)
        (sums_one k _ (by dsimp [m, N] at *; omega))
      rw [if_neg he, if_neg he] at heq; rwa [show x = y by dsimp [m] at *; omega]
    · let m := f K - (x - f t); let b := t - 2 * m
      have hmt : K + 2 + 2 * m ≤ t := by dsimp [m, N] at *; omega
      obtain ⟨y, hy, heq⟩ := expand_at k t m (f K + f b) (by omega) (by omega)
        (sums_app (by omega) (sums_mono le_rfl (by omega) (sums_one k K hK)))
      rw [if_neg he, if_neg he] at heq; change y + f b + m = f K + f b + f t + 0 at heq
      rwa [show x = y by dsimp [m] at *; omega]

private lemma improve (k C w : ℕ) (hk : 4 ≤ k) (h : ∀ n ≥ C, Near (Tail k) (w + 1) n) :
    ∃ C', ∀ n ≥ C', Near (Tail k) w n := by
  let r := C + f (k + 1) + 4
  obtain ⟨N, hN⟩ := near_terms k r hk
  let T := N + k + w + 12
  refine ⟨f (T + 2), fun x hx => ?_⟩
  have hex : ∃ j, x < f (T + 2 + j + 1) := ⟨x + 4, by have := large (T + 2 + (x + 4) + 1) (by omega); omega⟩
  let m := T + 2 + Nat.find hex
  have hm : T + 2 ≤ m := by dsimp [m]; omega
  have hmx' : x < f (m + 1) := Nat.find_spec hex
  have hmx : f m ≤ x := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · simpa [m, h0] using hx
    · have hh := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show T + 2 + (Nat.find hex - 1) + 1 = m by dsimp [m]; omega] at hh; exact Nat.le_of_not_gt hh
  by_cases hl : x ≤ f m + r
  · exact ⟨x, hN m (by dsimp [T] at hm; omega) x hl (by omega), le_rfl, by omega⟩
  by_cases hr : f (m + 1) ≤ x + r
  · exact ⟨x, hN (m + 1) (by dsimp [T] at hm; omega) x (by omega) hr, le_rfl, by omega⟩
  let t := m - 2
  have ht : k ≤ t := by dsimp [t, T] at *; omega
  have htm : t + 2 = m := by dsimp [t, T] at *; omega
  have hg : tot k t + (w + 1) < 2 * f t := by
    have h1 := (tot_bd k t (by omega) ht).2
    have h2 := (step_bd (t - 1) (by omega)).1; have h3 := (step_bd (t - 2) (by dsimp [t, T] at *; omega)).2
    have h4 := large (t - 2) (by dsimp [t, T] at *; omega)
    rw [show t - 1 + 2 = t + 1 by omega, show t - 1 + 1 = t by omega] at h2
    rw [show t - 2 + 1 = t - 1 by omega, show t - 2 + 2 = t by omega] at h3
    dsimp [t, T] at *; omega
  have hsh : ∃ u ≤ f m, f m ≤ u + 1 ∧ ∀ y, Sums k t y → Tail k (y + u) ∧ Tail k (y + u + 1) := by
    have hf := erdos_346.variants.f_add_two t (by omega)
    have sh y (hy : Sums k t y) : Tail k (y + f (t + 2)) ∧ Tail k (y + (f t + f (t + 1))) :=
      ⟨⟨_, sums_app (by omega) (sums_mono le_rfl (by omega) hy)⟩,
        ⟨_, by simpa only [Nat.add_assoc] using sums_app (show k ≤ t + 1 by omega) (sums_app ht hy)⟩⟩
    rw [htm] at hf sh
    by_cases he : Even t
    · simp only [he, if_true, add_zero] at hf
      exact ⟨f m, le_rfl, by omega, fun y hy => ⟨(sh y hy).1, by rw [show y + f m + 1 = y + (f t + f (t + 1)) by omega]; exact (sh y hy).2⟩⟩
    · simp only [he, if_false, add_zero] at hf
      exact ⟨f t + f (t + 1), by omega, by omega, fun y hy => ⟨(sh y hy).2, by rw [show y + (f t + f (t + 1)) + 1 = y + f m by omega]; exact (sh y hy).1⟩⟩
  obtain ⟨u, hu1, hu2, hu⟩ := hsh
  let z := x - u
  have hz : C ≤ z := by dsimp [z, r] at *; omega
  have hz' : z + C ≤ tot k t := by
    have h1 := (tot_bd k t (by omega) ht).1; have h2 := (step_bd (t + 1) (by omega)).1
    rw [show t + 1 + 2 = m + 1 by omega, show t + 1 + 1 = m by omega] at h2; dsimp [z, r] at *; omega
  have hfn : Near (Sums k t) (w + 1) z := by
    by_cases hb : z < f t
    · obtain ⟨y, hy, h1, h2⟩ := h z hz; exact ⟨y, sums_below hk ht (by omega) hy, h1, h2⟩
    · let z' := tot k t - z + (w + 1)
      obtain ⟨y, hy, h1, h2⟩ := h z' (by dsimp [z']; omega)
      have hf := sums_below hk ht (show y < f t by dsimp [z'] at *; omega) hy
      obtain ⟨S, hS, rfl⟩ := hf
      have hle : ∑ i ∈ S, f i ≤ tot k t := sum_le_sum_of_subset hS
      have hrf : Sums k t (tot k t - ∑ i ∈ S, f i) := ⟨Ico k t \ S, sdiff_subset, by have := sum_sdiff (f := f) hS; unfold tot; omega⟩
      exact ⟨tot k t - ∑ i ∈ S, f i, hrf, by dsimp [z'] at *; omega, by dsimp [z'] at *; omega⟩
  obtain ⟨y, hy, h1, h2⟩ := hfn
  have hp := hu y hy
  by_cases hxy : x = y + u
  · exact ⟨y + u, hp.1, by omega, by omega⟩
  · exact ⟨y + u + 1, hp.2, by dsimp [z] at *; omega, by dsimp [z] at *; omega⟩

end OMA.E346

open OMA.E346 in
theorem OMA.solution : type_of% @Erdos346.erdos_346.variants.f_isAddStronglyCompleteNatSeq := fun k => by
  let K := max k 4
  have hK : 4 ≤ K := le_max_right _ _
  obtain ⟨w, hw⟩ := bounded K hK
  have cl w (h : ∃ C, ∀ n ≥ C, Near (Tail K) w n) : ∃ C, ∀ n ≥ C, Tail K n := by
    induction w with
    | zero => obtain ⟨C, hC⟩ := h; exact ⟨C, fun n hn => by obtain ⟨y, hy, h1, h2⟩ := hC n hn; rwa [show n = y by omega]⟩
    | succ w ih => obtain ⟨C, hC⟩ := h; exact ih (improve K C w hK hC)
  obtain ⟨C, hC⟩ := cl w ⟨0, fun n _ => hw n⟩
  refine Filter.eventually_atTop.2 ⟨C, fun x hx => ?_⟩
  obtain ⟨t, S, hS, hs⟩ := hC x hx
  refine ⟨S.image f, fun y hy => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    have : k ≤ i := (le_max_left _ _).trans (mem_Ico.1 (hS hi)).1
    exact ⟨i - k, by change f (k + (i - k)) = f i; rw [show k + (i - k) = i by omega]⟩, ?_⟩
  rw [sum_image fun i hi j hj heq => by
    have hi4 := hK.trans (mem_Ico.1 (hS hi)).1; have hj4 := hK.trans (mem_Ico.1 (hS hj)).1
    rcases lt_trichotomy i j with h | h | h
    · exact ((f_lt hi4 h).ne heq).elim
    · exact h
    · exact ((f_lt hj4 h).ne heq.symm).elim]
  exact hs.symm
