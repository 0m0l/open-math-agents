import FormalConjectures.ErdosProblems.«349»

/-! A finite interval certificate for rounded geometric sequences. -/

open Set Filter

namespace OMA

noncomputable def term (t a : ℝ) (n : ℕ) : ℤ := ⌊t * a ^ n⌋
def stage (f : ℕ → ℤ) (n : ℕ) : Finset ℤ := (Finset.range n).image f

def totals (s : Finset ℤ) : Finset ℤ := s.powerset.image (fun u => ∑ i ∈ u, i)
def covers (s : Finset ℤ) (b w : ℤ) : Prop := Finset.Ico b (b + w) ⊆ totals s

def running (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, f i

lemma exp_grows {t a : ℝ} (ht : 0 < t) (ha : 1 < a) (b : ℝ) : ∃ n : ℕ, b < t * a ^ n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b / t) ha
  exact ⟨n, by simpa [mul_comm t] using (div_lt_iff₀ ht).mp hn⟩

lemma exp_mono {t a : ℝ} (ht : 0 < t) (ha : 1 ≤ a) : Monotone (fun n : ℕ => t * a ^ n) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha h) ht.le

lemma term_mono {t a : ℝ} (ht : 0 < t) (ha : 1 ≤ a) : Monotone (term t a) :=
  fun _ _ h => Int.floor_le_floor (exp_mono ht ha h)

lemma term_nonneg {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (i : ℕ) : 0 ≤ term t a i := by
  exact Int.floor_nonneg.mpr (by positivity)

lemma term_grows {t a : ℝ} (ht : 0 < t) (ha : 1 < a) (b : ℤ) : ∃ n : ℕ, b < term t a n := by
  obtain ⟨n, hn⟩ := exp_grows ht ha ((b : ℝ) + 1)
  refine ⟨n, ?_⟩
  have h := Int.lt_floor_add_one (t * a ^ n)
  have : (b : ℝ) < ((term t a n : ℤ) : ℝ) := by unfold term; linarith
  exact_mod_cast this

lemma mem_totals {s : Finset ℤ} {x : ℤ} : x ∈ totals s ↔ ∃ u : Finset ℤ, u ⊆ s ∧ ∑ i ∈ u, i = x := by
  simp [totals]

lemma good_iff (t a : ℝ) : Erdos349.IsGoodPair t a ↔
    ∃ b : ℤ, ∀ x ≥ b, x ∈ subsetSums (Set.range (term t a)) := by
  rw [Erdos349.IsGoodPair, IsAddComplete, Filter.eventually_atTop]
  rfl

lemma stage_sub {f : ℕ → ℤ} {n : ℕ} : ↑(stage f n) ⊆ Set.range f := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i, rfl⟩

lemma sub_stage {f : ℕ → ℤ} (hf : Monotone f) (hnon : ∀ i, 0 ≤ f i) {u : Finset ℤ} {i : ℕ}
    (hu : ↑u ⊆ Set.range f) (hs : ∑ z ∈ u, z < f i) : u ⊆ stage f i := by
  intro x hx
  obtain ⟨j, rfl⟩ := hu hx
  have hj : f j ≤ ∑ z ∈ u, z := Finset.single_le_sum (f := fun z : ℤ => z) (fun z hz => by
    obtain ⟨l, rfl⟩ := hu hz
    exact hnon l) hx
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_of_not_ge fun H => (not_le_of_gt hs) ((hf H).trans hj)), rfl⟩

-- A block starting at the completeness threshold eventually lies below the next term.
lemma finite_necessity {t a : ℝ} (ht : 0 < t) (ha : 1 < a) (ha2 : a < 2)
    (hg : Erdos349.IsGoodPair t a) : ∃ n : ℕ, ∃ b : ℤ,
      0 ≤ b ∧ (b : ℝ) + 2 ≤ (2 - a) * (t * a ^ n) ∧
      covers (stage (term t a) (n+1)) b (term t a n) := by
  obtain ⟨b₀, hb₀⟩ := (good_iff t a).1 hg
  let b := max 0 b₀
  obtain ⟨n, hn⟩ := exp_grows ht ha (max (((b : ℝ) + 1) / (a - 1)) (((b : ℝ) + 2) / (2 - a)))
  have h₁ := (div_lt_iff₀ (show 0 < a - 1 by linarith)).mp ((le_max_left _ _).trans_lt hn)
  have h₂ := (div_lt_iff₀ (show 0 < 2 - a by linarith)).mp ((le_max_right _ _).trans_lt hn)
  refine ⟨n, b, le_max_left _ _, by simpa [mul_comm (2-a)] using h₂.le, ?_⟩
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
  obtain ⟨u, hu, hs⟩ := hb₀ x ((le_max_right _ _).trans hx₁)
  have hlt : b + term t a n ≤ term t a (n+1) := by
    apply Int.le_floor.mpr
    push_cast
    have h := Int.floor_le (t * a ^ n)
    unfold term
    rw [pow_succ]
    linarith only [h₁, h]
  exact mem_totals.mpr ⟨u, sub_stage (term_mono ht ha.le) (term_nonneg ht (by linarith)) hu (by rw [← hs]; exact hx₂.trans_le hlt), hs.symm⟩

lemma add_term {f : ℕ → ℤ} (hn : ∀ i, 0 ≤ f i) {j : ℕ} {x : ℤ}
    (hx : x ∈ subsetSums (Set.range f)) (h : x < f j) :
    f j + x ∈ subsetSums (Set.range f) := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hnmem : f j ∉ u := fun hm => not_le_of_gt h (Finset.single_le_sum (f := fun z : ℤ => z) (fun z hz => by
    obtain ⟨k, rfl⟩ := hu hz
    exact hn k) hm)
  refine ⟨insert (f j) u, ?_, by rw [Finset.sum_insert hnmem]⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact ⟨j, rfl⟩
  · exact hu hz

-- For a target x, subtract the largest available term not exceeding x - b.
-- The growth bound ensures the remainder is strictly smaller than the term used.
lemma finite_suff_core {f : ℕ → ℤ} (hn : ∀ i, 0 ≤ f i)
    {n : ℕ} {b : ℤ} (hpos : 0 < f n) (hm : Monotone f)
    (hgrow : ∀ x : ℤ, ∃ j, x < f j)
    (hstep : ∀ j ≥ n, b + f (j+1) ≤ 2 * f j)
    (hbase : ∀ x, b ≤ x → x < b + f n → x ∈ subsetSums (Set.range f)) :
    ∀ x ≥ b, x ∈ subsetSums (Set.range f) := by
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x = b + k := ⟨(x-b).toNat, by omega⟩
  subst x
  clear hx
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : (k : ℤ) < f n
    · exact hbase _ (by omega) (by omega)
    have hfind : ∃ d : ℕ, (k : ℤ) < f (n + d) := by
      obtain ⟨j, hj⟩ := hgrow k
      exact ⟨j, hj.trans_le (hm (by omega))⟩
    let d := Nat.find hfind
    have hd : (k : ℤ) < f (n+d) := Nat.find_spec hfind
    have hdpos : 0 < d := by
      by_contra! hh
      have : d = 0 := by omega
      simp [this] at hd
      omega
    let j := n + (d-1)
    have hle : f j ≤ (k : ℤ) := le_of_not_gt (Nat.find_min hfind (show d - 1 < d by omega))
    have hj : j + 1 = n + d := by dsimp [j]; omega
    have hjn : n ≤ j := by dsimp [j]; omega
    have hbound := hstep j hjn
    rw [hj] at hbound
    have hlt : b + (k : ℤ) - f j < f j := by omega
    have hposj : 0 < f j := hpos.trans_le (hm hjn)
    let r := (↑k - f j : ℤ).toNat
    have hr : (r : ℤ) = ↑k - f j := by dsimp [r]; omega
    have hrk : r < k := by omega
    have hrem := ih r hrk
    have hsum := add_term hn (j := j) hrem (by omega)
    convert hsum using 1; omega

lemma finite_suff {t a : ℝ} (ht : 0 < t) (ha : 1 < a) (ha2 : a < 2)
    {n : ℕ} {b : ℤ} (hb : 0 ≤ b) (hslack : (b : ℝ) + 2 ≤ (2 - a) * (t * a ^ n))
    (hc : covers (stage (term t a) (n+1)) b (term t a n)) : Erdos349.IsGoodPair t a := by
  have hpos : 0 < term t a n := by
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have he := mul_pos (sub_pos.mpr ha) (show 0 < t * a ^ n by positivity)
    have hfloor : t * a ^ n < (term t a n : ℝ) + 1 := Int.lt_floor_add_one _
    have : (0 : ℝ) < (term t a n : ℝ) := by linarith only [hb', he, hfloor, hslack]
    exact_mod_cast this
  refine (good_iff t a).2 ⟨b, finite_suff_core (term_nonneg ht (by linarith)) hpos
    (term_mono ht ha.le) (term_grows ht ha) ?_ ?_⟩
  · intro j hj
    have hE := exp_mono ht ha.le hj
    have hs := hslack.trans (mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr ha2.le))
    have h₁ : t * a ^ j < (term t a j : ℝ) + 1 := Int.lt_floor_add_one _
    have h₂ : (term t a (j+1) : ℝ) ≤ t * a ^ (j+1) := Int.floor_le _
    rw [pow_succ] at h₂
    have : (b : ℝ) + (term t a (j+1) : ℝ) ≤ 2 * (term t a j : ℝ) := by linarith only [hs, h₁, h₂]
    exact_mod_cast this
  · intro x hx hx'
    obtain ⟨u, hu, hs⟩ := mem_totals.mp (hc (Finset.mem_Ico.mpr ⟨hx, hx'⟩))
    exact ⟨u, fun _ hz => stage_sub (hu hz), hs.symm⟩

lemma sum_bound {f : ℕ → ℤ} (hn : ∀ i, 0 ≤ f i) {s : Finset ℤ} {m : ℕ}
    (hs : s ⊆ stage f m) : ∑ z ∈ s, z ≤ running f m := by
  have hn' : ∀ z ∈ stage f m, 0 ≤ z := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hn i
  calc
    _ ≤ ∑ z ∈ stage f m, z := Finset.sum_le_sum_of_subset_of_nonneg hs (fun z hz _ => hn' z hz)
    _ ≤ running f m := Finset.sum_image_le_of_nonneg hn'

-- In an at-least-doubling sequence, any gap persists to arbitrarily large indices.
lemma doubling_pattern {f : ℕ → ℤ} (hf : Monotone f) (hn : ∀ i, 0 ≤ f i)
    (hu : ∀ b : ℤ, ∃ n, b < f n) (hd : ∀ n, 2 * f n ≤ f (n+1))
    (hg : ∃ b : ℤ, ∀ x ≥ b, x ∈ subsetSums (Set.range f)) :
    ∃ n : ℕ, ∀ j : ℕ, f (n+j) = 2 ^ j := by
  have hr : ∀ n, running f (n+1) = running f n + f n := fun n => Finset.sum_range_succ _ _
  have hgap : Monotone (fun n => f n - running f n) := monotone_nat_of_le_succ (fun n => by
    simp only [hr]
    have := hd n
    omega)
  obtain ⟨b, hb⟩ := hg
  have hclose : ∀ n, f n ≤ running f n + 1 := by
    intro n
    by_contra! hh
    obtain ⟨j, hj⟩ := hu b
    let m := max n j
    have hm : b < f m := hj.trans_le (hf (le_max_right _ _))
    have hgm : f n - running f n ≤ f m - running f m := hgap (le_max_left _ _)
    obtain ⟨u, hsub, hsum⟩ := hb (f m - 1) (by omega)
    have hs : ∑ z ∈ u, z < f m := by omega
    have := sum_bound hn (sub_stage hf hn hsub hs)
    omega
  let n := Nat.find (hu 0)
  have hp : 0 < f n := Nat.find_spec (hu 0)
  have hz : running f n = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hh := Nat.find_min (hu 0) (Finset.mem_range.mp hi)
    have := hn i
    omega
  refine ⟨n, fun j => ?_⟩
  suffices h : f (n+j) = 2 ^ j ∧ running f (n+j) = f (n+j) - 1 from h.1
  induction j with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    have := hclose n
    omega
  | succ j ih =>
    have h₁ := hclose ((n+j)+1)
    have h₂ := hd (n+j)
    rw [hr, ih.2] at h₁
    change f ((n+j)+1) = 2 ^ (j+1) ∧ running f ((n+j)+1) = f ((n+j)+1) - 1
    rw [hr, ih.2, pow_succ, ← ih.1]
    omega

lemma large_necessity {t a : ℝ} (ht : 0 < t) (ha : 2 ≤ a) (hg : Erdos349.IsGoodPair t a) :
    a = 2 ∧ ∃ k : ℕ, t = 1 / 2 ^ k := by
  have ha' : 1 < a := by linarith
  have hd : ∀ n, 2 * term t a n ≤ term t a (n+1) := by
    intro n
    apply Int.le_floor.mpr
    push_cast
    unfold term
    rw [pow_succ]
    have h := Int.floor_le (t * a ^ n)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ t * a ^ n by positivity)]
  obtain ⟨n, hnpat⟩ := doubling_pattern (term_mono ht ha'.le) (term_nonneg ht (by linarith))
    (term_grows ht ha') hd ((good_iff t a).mp hg)
  have hlow : 1 ≤ t * a ^ n := by
    have hl := Int.floor_le (t * a ^ n)
    change ((term t a n : ℤ) : ℝ) ≤ t * a ^ n at hl
    simpa [show term t a n = 1 by simpa using hnpat 0] using hl
  have hc : t * a ^ (n+1) ≤ 2 := by
    by_contra! hh
    obtain ⟨j, hj⟩ := exp_grows (sub_pos.mpr hh) (by norm_num : (1 : ℝ) < 2) 1
    have h := Int.lt_floor_add_one (t * a ^ (n+(j+1)))
    change t * a ^ (n+(j+1)) < ((term t a (n+(j+1)) : ℤ) : ℝ) + 1 at h
    rw [hnpat, show n+(j+1) = (n+1)+j by omega, pow_add a, pow_succ (2 : ℤ)] at h
    push_cast at h
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ha j)
      (show 0 ≤ t * a ^ (n+1) by positivity)
    linarith only [h, hj, hp]
  rw [pow_succ, ← mul_assoc] at hc
  have heq : a = 2 := by nlinarith only [hc, ha, mul_nonneg (sub_nonneg.mpr hlow) (show 0 ≤ a by linarith)]
  subst a
  have hcoe : t * (2 : ℝ) ^ n = 1 := by linarith
  exact ⟨rfl, n, (eq_div_iff (by positivity)).mpr hcoe⟩

lemma dyadic_suff (k : ℕ) : Erdos349.IsGoodPair (1 / 2 ^ k) 2 := by
  apply (good_iff _ _).2
  let t : ℝ := 1 / 2 ^ k
  let f := term t 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ha : (1 : ℝ) < 2 := by norm_num
  have hf : ∀ j : ℕ, f (k+j) = 2 ^ j := by
    intro j
    have hr : (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (k+j) = (((2 : ℤ) ^ j : ℤ) : ℝ) := by
      rw [pow_add]
      push_cast
      field_simp
    change ⌊(1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (k+j)⌋ = _
    rw [hr, Int.floor_intCast]
  have hk : f k = 1 := by simpa using hf 0
  refine ⟨0, finite_suff_core (f := f) (n := k) (term_nonneg ht (by norm_num)) (by omega)
    (term_mono ht ha.le) (term_grows ht ha) ?_ ?_⟩
  · intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_assoc, hf, hf, pow_succ, zero_add, mul_comm]
  · intro x hx hx'
    have hzero : x = 0 := by omega
    subst x
    exact ⟨∅, by simp, by simp⟩

lemma small_impossible {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (ha1 : a ≤ 1) :
    ¬ Erdos349.IsGoodPair t a := by
  intro hg
  obtain ⟨b, hb⟩ := (good_iff t a).mp hg
  let s := Finset.Icc (0 : ℤ) ⌊t⌋
  let c := ∑ i ∈ s, i
  obtain ⟨u, hu, hs⟩ := hb (max b (c+1)) (le_max_left _ _)
  have hsub : u ⊆ s := by
    intro z hz
    obtain ⟨n, rfl⟩ := hu hz
    refine Finset.mem_Icc.mpr ⟨term_nonneg ht ha n, Int.floor_le_floor ?_⟩
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ha.le ha1 (n := n)) ht.le
  have hle : ∑ i ∈ u, i ≤ c := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => (Finset.mem_Icc.mp hi).1)
  have := le_max_right b (c+1)
  omega

lemma word_test {t a : ℝ} (n : ℕ) (b : ℤ) :
    covers (stage (term t a) (n+1)) b (term t a n) ↔
      ∃ w : Fin (n+1) → ℤ,
        covers (Finset.univ.image w) b (w ⟨n, Nat.lt_succ_self n⟩) ∧
        ∀ i, (w i : ℝ) ≤ t * a ^ (i : ℕ) ∧ t * a ^ (i : ℕ) < (w i : ℝ) + 1 := by
  have himg {w : Fin (n+1) → ℤ} (hw : ∀ i, w i = term t a i) :
      Finset.univ.image w = stage (term t a) (n+1) := by
    ext x
    simp only [stage, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.isLt, (hw i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, hw ⟨i, hi⟩⟩
  constructor
  · intro hc
    refine ⟨fun i => term t a i, ?_, fun i => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
    rwa [himg (fun _ => rfl)]
  · rintro ⟨w, hc, hw⟩
    have hx : ∀ i, w i = term t a i := by
      intro i
      exact (Int.floor_eq_iff.mpr ⟨(hw i).1, by simpa using (hw i).2⟩).symm
    rwa [himg hx, hx] at hc

end OMA

open OMA

-- The interior region is an explicit union of cells indexed by finite integer words.
-- Each word is tested using just its finite table of subset totals.
noncomputable def OMA.answer : Set (ℝ × ℝ) := {p |
  (p.2 = 2 ∧ ∃ k : ℕ, p.1 = 1 / 2 ^ k) ∨
  (0 < p.1 ∧ 1 < p.2 ∧ p.2 < 2 ∧ ∃ n : ℕ, ∃ b : ℤ, ∃ w : Fin (n+1) → ℤ,
    0 ≤ b ∧ OMA.covers (Finset.univ.image w) b (w ⟨n, Nat.lt_succ_self n⟩) ∧
    (b : ℝ) + 2 ≤ (2 - p.2) * (p.1 * p.2 ^ n) ∧
    ∀ i, (w i : ℝ) ≤ p.1 * p.2 ^ (i : ℕ) ∧ p.1 * p.2 ^ (i : ℕ) < (w i : ℝ) + 1)}

theorem OMA.solution : Erdos349.erdos_349.answer = OMA.answer → type_of% @Erdos349.erdos_349 := by
  intro h
  rw [h]
  ext ⟨t, a⟩
  change (0 < t ∧ 0 < a ∧ Erdos349.IsGoodPair t a) ↔ _
  constructor
  · rintro ⟨ht, ha, hg⟩
    by_cases hsmall : a ≤ 1
    · exact (small_impossible ht ha hsmall hg).elim
    by_cases hlarge : 2 ≤ a
    · exact Or.inl (large_necessity ht hlarge hg)
    have ha1 : 1 < a := lt_of_not_ge hsmall
    have ha2 : a < 2 := lt_of_not_ge hlarge
    obtain ⟨n, b, hb, hs, hf⟩ := finite_necessity ht ha1 ha2 hg
    obtain ⟨w, hc, hw⟩ := (word_test n b).mp hf
    exact Or.inr ⟨ht, ha1, ha2, n, b, w, hb, hc, hs, hw⟩
  · change (_ ∨ _) → _
    rintro (⟨rfl, k, rfl⟩ | ⟨ht, ha1, ha2, n, b, w, hb, hc, hs, hw⟩)
    · exact ⟨by positivity, by norm_num, dyadic_suff k⟩
    · exact ⟨ht, by linarith, finite_suff ht ha1 ha2 hb hs ((word_test n b).mpr ⟨w, hc, hw⟩)⟩