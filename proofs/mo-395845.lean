import OMAStatements.S_mo_395845
import Mathlib

-- Credit: @pankajarm
-- Proof follows the classical argument of de la Harpe (after Jolissaint): split convolutions
-- through near-midpoints of thin geodesic triangles, then a three-way Cauchy-Schwarz bound.

open OMA.S_mo_395845

namespace X395845

variable {G : Type*} [Group G]

def Gen (S : Set G) (s : G) : Prop := s ∈ S ∨ s⁻¹ ∈ S

lemma exists_word {S : Set G} (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = g := by
  have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simp [hx], by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w1, h1, p1⟩ := hx
    obtain ⟨w2, h2, p2⟩ := hy
    refine ⟨w1 ++ w2, fun s hs => ?_, by simp [p1, p2]⟩
    rcases List.mem_append.1 hs with h | h
    · exact h1 s h
    · exact h2 s h
  | inv x _ hx =>
    obtain ⟨w, h, p⟩ := hx
    refine ⟨(w.map (·⁻¹)).reverse, fun s hs => ?_, by rw [← p, List.prod_inv_reverse]⟩
    simp only [List.mem_reverse, List.mem_map] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    rcases h a ha with h' | h'
    · right; simpa using h'
    · left; exact h'

lemma wl_le {S : Set G} {w : List G} (hw : ∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) :
    wordLength S w.prod ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw, rfl⟩

lemma wl_spec {S : Set G} (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, w.length = wordLength S g ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = g := by
  obtain ⟨w, hw, hp⟩ := exists_word hS g
  have hne : {n : ℕ | ∃ w : List G, w.length = n ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = g}.Nonempty :=
    ⟨w.length, w, rfl, hw, hp⟩
  exact Nat.sInf_mem hne

lemma wl_mul {S : Set G} (hS : Subgroup.closure S = ⊤) (g h : G) :
    wordLength S (g * h) ≤ wordLength S g + wordLength S h := by
  obtain ⟨w1, l1, h1, p1⟩ := wl_spec hS g
  obtain ⟨w2, l2, h2, p2⟩ := wl_spec hS h
  have := wl_le (S := S) (w := w1 ++ w2) (fun s hs => by
    rcases List.mem_append.1 hs with h | h
    · exact h1 s h
    · exact h2 s h)
  simpa [p1, p2, l1, l2] using this

lemma wl_inv_le {S : Set G} (hS : Subgroup.closure S = ⊤) (g : G) :
    wordLength S g⁻¹ ≤ wordLength S g := by
  obtain ⟨w, l, h, p⟩ := wl_spec hS g
  have := wl_le (S := S) (w := (w.map (·⁻¹)).reverse) (fun s hs => by
    simp only [List.mem_reverse, List.mem_map] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    rcases h a ha with h' | h'
    · right; simpa using h'
    · left; exact h')
  rw [← List.prod_inv_reverse, p] at this
  simpa [l] using this

lemma wl_inv {S : Set G} (hS : Subgroup.closure S = ⊤) (g : G) :
    wordLength S g⁻¹ = wordLength S g :=
  le_antisymm (wl_inv_le hS g) (by simpa using wl_inv_le hS g⁻¹)

lemma wl_one (S : Set G) : wordLength S (1 : G) = 0 := by
  have := wl_le (S := S) (w := []) (by simp)
  simpa using this

lemma wl_gen {S : Set G} {s : G} (hs : s ∈ S) : wordLength S s ≤ 1 := by
  have := wl_le (S := S) (w := [s]) (by simp [hs])
  simpa using this

/-- Prefix of length `t` of a chosen geodesic word for `g`. -/
noncomputable def pre {S : Set G} (hS : Subgroup.closure S = ⊤) (t : ℕ) (g : G) : G :=
  ((wl_spec hS g).choose.take t).prod

lemma pre_spec {S : Set G} (hS : Subgroup.closure S = ⊤) {t : ℕ} {g : G}
    (ht : t ≤ wordLength S g) :
    wordLength S (pre hS t g) = t ∧ wordLength S ((pre hS t g)⁻¹ * g) = wordLength S g - t := by
  obtain ⟨l, h, p⟩ := (wl_spec hS g).choose_spec
  set w := (wl_spec hS g).choose
  have h1 : wordLength S (pre hS t g) ≤ t := by
    have := wl_le (S := S) (w := w.take t) (fun s hs => h s (List.mem_of_mem_take hs))
    simp only [List.length_take] at this
    exact this.trans (min_le_left _ _)
  have hd : (pre hS t g)⁻¹ * g = (w.drop t).prod := by
    have e := List.prod_take_mul_prod_drop w t
    rw [p] at e
    show (w.take t).prod⁻¹ * g = _
    rw [← e, inv_mul_cancel_left]
  have h2 : wordLength S ((pre hS t g)⁻¹ * g) ≤ wordLength S g - t := by
    have := wl_le (S := S) (w := w.drop t) (fun s hs => h s (List.mem_of_mem_drop hs))
    rw [← hd] at this
    simpa [l] using this
  have h3 := wl_mul hS (pre hS t g) ((pre hS t g)⁻¹ * g)
  rw [mul_inv_cancel_left] at h3
  omega


def Hyp (S : Set G) (δ : ℝ) : Prop := ∀ x y z w : G,
    min (gromovProduct S w x z) (gromovProduct S w y z) - δ ≤ gromovProduct S w x y

lemma wd_symm {S : Set G} (hS : Subgroup.closure S = ⊤) (x y : G) :
    wordDist S x y = wordDist S y x := by
  unfold wordDist
  rw [← wl_inv hS (x⁻¹ * y)]; simp

lemma gp_symm {S : Set G} (hS : Subgroup.closure S = ⊤) (w x y : G) :
    gromovProduct S w x y = gromovProduct S w y x := by
  unfold gromovProduct; rw [wd_symm hS x y]; ring

lemma comp {S : Set G} (hS : Subgroup.closure S = ⊤) {δ : ℝ} (hδ : 0 ≤ δ) (hH : Hyp S δ)
    (w a b p q : G) (s1 s2 : ℕ)
    (h1 : wordLength S (w⁻¹ * p) = s1) (h2 : wordLength S (p⁻¹ * a) + s1 = wordLength S (w⁻¹ * a))
    (h3 : wordLength S (w⁻¹ * q) = s2) (h4 : wordLength S (q⁻¹ * b) + s2 = wordLength S (w⁻¹ * b)) :
    (wordLength S (p⁻¹ * q) : ℝ) ≤
      s1 + s2 - 2 * min (min (s1 : ℝ) s2) (gromovProduct S w a b) + 4 * δ := by
  have dpw : wordDist S p w = s1 := by rw [wd_symm hS]; unfold wordDist; rw [h1]
  have dqw : wordDist S q w = s2 := by rw [wd_symm hS]; unfold wordDist; rw [h3]
  have gpa : gromovProduct S w p a = s1 := by
    unfold gromovProduct; rw [dpw]; unfold wordDist
    rw [wd_symm hS] at *
    have e : (wordLength S (a⁻¹ * w) : ℝ) = wordLength S (w⁻¹ * a) := by
      rw [← wl_inv hS]; simp
    rw [e, ← h2]; push_cast; ring
  have gqb : gromovProduct S w q b = s2 := by
    unfold gromovProduct; rw [dqw]; unfold wordDist
    have e : (wordLength S (b⁻¹ * w) : ℝ) = wordLength S (w⁻¹ * b) := by
      rw [← wl_inv hS]; simp
    rw [e, ← h4]; push_cast; ring
  have H1 := hH p b a w
  have H2 := hH p q b w
  rw [gpa, gp_symm hS w b a] at H1
  rw [gqb] at H2
  have gpq : gromovProduct S w p q = (s1 + s2 - wordLength S (p⁻¹ * q)) / 2 := by
    unfold gromovProduct; rw [dpw, dqw]; rfl
  rw [gpq] at H2
  set M := min (min (s1 : ℝ) s2) (gromovProduct S w a b)
  have m1 : M ≤ s1 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : M ≤ s2 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : M ≤ gromovProduct S w a b := min_le_right _ _
  have k1 : M ≤ min (s1 : ℝ) (gromovProduct S w a b) := le_min m1 m3
  have k2 : M - δ ≤ gromovProduct S w p b := by linarith
  have k3 : M - δ ≤ min (gromovProduct S w p b) (s2 : ℝ) := le_min k2 (by linarith)
  linarith


lemma tri {S : Set G} (hS : Subgroup.closure S = ⊤) (g y : G) :
    wordLength S y ≤ wordLength S g + wordLength S (g * y) ∧
    wordLength S (g * y) ≤ wordLength S g + wordLength S y ∧
    wordLength S g ≤ wordLength S (g * y) + wordLength S y := by
  refine ⟨?_, wl_mul hS g y, ?_⟩
  · have := wl_mul hS g⁻¹ (g * y)
    rwa [inv_mul_cancel_left, wl_inv hS] at this
  · have := wl_mul hS (g * y) y⁻¹
    rwa [mul_inv_cancel_right, wl_inv hS] at this

lemma cover {S : Set G} (hS : Subgroup.closure S = ⊤) {δ : ℝ} (hδ : 0 ≤ δ) (hH : Hyp S δ)
    (g y : G) (k l m t : ℕ) (hk : wordLength S g = k) (hl : wordLength S y = l)
    (hm : wordLength S (g * y) = m) (ht : t = (k + m - l) / 2) :
    t ≤ k ∧ k - t ≤ l ∧ t ≤ m ∧
    (wordLength S ((pre hS t g)⁻¹ * pre hS t (g * y)) : ℝ) ≤ 4 * δ ∧
    (wordLength S ((pre hS (k - t) y)⁻¹ * (g⁻¹ * pre hS t (g * y))) : ℝ) ≤ 4 * δ + 2 := by
  obtain ⟨T1, T2, T3⟩ := tri hS g y
  rw [hk, hl, hm] at T1 T2 T3
  have htk : t ≤ k := by omega
  have hrl : k - t ≤ l := by omega
  have htm : t ≤ m := by omega
  have h2t : 2 * t ≤ k + m - l := by omega
  have h2t' : k + m - l ≤ 2 * t + 1 := by omega
  refine ⟨htk, hrl, htm, ?_, ?_⟩
  · have Pg := pre_spec hS (t := t) (g := g) (by omega)
    have Px := pre_spec hS (t := t) (g := g * y) (by omega)
    rw [hk] at Pg; rw [hm] at Px
    have C := comp hS hδ hH 1 g (g * y) (pre hS t g) (pre hS t (g * y)) t t
      (by simpa using Pg.1) (by rw [Pg.2]; simp [hk]; omega)
      (by simpa using Px.1) (by rw [Px.2]; simp [hm]; omega)
    have gp : gromovProduct S 1 g (g * y) = ((k : ℝ) + m - l) / 2 := by
      unfold gromovProduct wordDist
      rw [inv_mul_cancel_left, mul_one, mul_one, wl_inv hS, wl_inv hS, hk, hl, hm]
    rw [gp] at C
    have hge : (t : ℝ) ≤ ((k : ℝ) + m - l) / 2 := by
      have : ((2 * t : ℕ) : ℝ) ≤ ((k + m - l : ℕ) : ℝ) := by exact_mod_cast h2t
      push_cast [show l ≤ k + m by omega] at this
      linarith
    rw [min_self, min_eq_left hge] at C
    linarith
  · have Py := pre_spec hS (t := k - t) (g := y) (by omega)
    have Px := pre_spec hS (t := t) (g := g * y) (by omega)
    rw [hl] at Py; rw [hm] at Px
    set P := pre hS (k - t) y
    set Q := pre hS t (g * y)
    have C := comp hS hδ hH (g * y) g 1 (g * P) Q (l - (k - t)) (m - t)
      (by rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← wl_inv hS]; simp [Py.2])
      (by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, wl_inv hS, Py.1, mul_inv_rev,
            mul_assoc, inv_mul_cancel, mul_one, wl_inv hS, hl]; omega)
      (by rw [← wl_inv hS]; simp [Px.2])
      (by rw [mul_one, wl_inv hS, Px.1, mul_one, wl_inv hS, hm]; omega)
    have gp : gromovProduct S (g * y) g 1 = ((l : ℝ) + m - k) / 2 := by
      unfold gromovProduct wordDist
      rw [inv_mul_cancel_left, inv_one, one_mul, mul_one, wl_inv hS, hl, hm, hk]
    rw [gp, show (g * P)⁻¹ * Q = P⁻¹ * (g⁻¹ * Q) by group] at C
    have e1 : (((l - (k - t) : ℕ)) : ℝ) = (l : ℝ) - k + t := by
      rw [Nat.cast_sub hrl, Nat.cast_sub htk]; ring
    have e2 : (((m - t : ℕ)) : ℝ) = (m : ℝ) - t := by rw [Nat.cast_sub htm]
    rw [e1, e2] at C
    have r1 : 2 * (t : ℝ) ≤ k + m - l := by
      have : ((2 * t : ℕ) : ℝ) ≤ ((k + m - l : ℕ) : ℝ) := by exact_mod_cast h2t
      push_cast [show l ≤ k + m by omega] at this
      linarith
    have r2 : (k : ℝ) + m - l ≤ 2 * t + 1 := by
      have : ((k + m - l : ℕ) : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ) := by exact_mod_cast h2t'
      push_cast [show l ≤ k + m by omega] at this
      linarith
    set A : ℝ := (l : ℝ) - k + t
    set B : ℝ := (m : ℝ) - t
    set gpv : ℝ := ((l : ℝ) + m - k) / 2
    have hA : A ≤ gpv := by simp only [A, gpv]; linarith
    have hB : B ≤ gpv + 1 / 2 := by simp only [B, gpv]; linarith
    have hAB : A ≤ B ∧ B ≤ A + 1 := by simp only [A, B]; constructor <;> linarith
    rcases le_total (min A B) gpv with h | h
    · rw [min_eq_left h] at C
      rw [min_eq_left hAB.1] at C
      linarith
    · rw [min_eq_right h] at C
      have : min A B ≤ A := min_le_left _ _
      linarith

lemma sum_le_of_inj {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (T : Finset κ) (f : ι → ℝ)
    (g : κ → ℝ) (φ : ι → κ) (hg : ∀ j, 0 ≤ g j)
    (hf : ∀ i ∈ s, f i ≠ 0 → φ i ∈ T ∧ f i ≤ g (φ i))
    (hinj : ∀ i ∈ s, ∀ i' ∈ s, f i ≠ 0 → f i' ≠ 0 → φ i = φ i' → i = i') :
    ∑ i ∈ s, f i ≤ ∑ j ∈ T, g j := by
  classical
  set s' := s.filter (fun i => f i ≠ 0)
  have h1 : ∑ i ∈ s, f i = ∑ i ∈ s', f i := by
    rw [Finset.sum_filter_ne_zero]
  have h2 : ∑ i ∈ s', f i ≤ ∑ i ∈ s', g (φ i) :=
    Finset.sum_le_sum fun i hi => (hf i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2).2
  have h3 : ∑ i ∈ s', g (φ i) = ∑ j ∈ s'.image φ, g j := by
    rw [Finset.sum_image]
    intro i hi i' hi' h
    exact hinj i (Finset.mem_filter.1 hi).1 i' (Finset.mem_filter.1 hi').1
      (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hi').2 h
  have h4 : s'.image φ ⊆ T := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact (hf i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2).1
  rw [h1]
  exact h2.trans (h3.le.trans (Finset.sum_le_sum_of_subset_of_nonneg h4 fun j _ _ => hg j))

lemma cs3 {α β γ : Type*} (Q : Finset α) (V : Finset β) (C : Finset γ) (F : α → β → ℝ)
    (X : β → γ → ℝ) (H : α → γ → ℝ) (hH : ∀ a c, 0 ≤ H a c) :
    ∑ a ∈ Q, ∑ b ∈ V, ∑ c ∈ C, F a b * X b c * H a c ≤
      √(∑ a ∈ Q, ∑ b ∈ V, F a b ^ 2) * √(∑ b ∈ V, ∑ c ∈ C, X b c ^ 2) *
        √(∑ a ∈ Q, ∑ c ∈ C, H a c ^ 2) := by
  set u : α → ℝ := fun a => √(∑ b ∈ V, F a b ^ 2)
  set w : γ → ℝ := fun c => √(∑ b ∈ V, X b c ^ 2)
  have e1 : ∑ a ∈ Q, ∑ b ∈ V, ∑ c ∈ C, F a b * X b c * H a c =
      ∑ a ∈ Q, ∑ c ∈ C, (∑ b ∈ V, F a b * X b c) * H a c := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
  have e2 : ∑ a ∈ Q, ∑ c ∈ C, (∑ b ∈ V, F a b * X b c) * H a c ≤
      ∑ a ∈ Q, ∑ c ∈ C, (u a * w c) * H a c := by
    gcongr with a _ c _
    · exact hH a c
    · exact Real.sum_mul_le_sqrt_mul_sqrt V _ _
  have e3 : ∑ a ∈ Q, ∑ c ∈ C, (u a * w c) * H a c =
      ∑ p ∈ Q ×ˢ C, (u p.1 * w p.2) * H p.1 p.2 := by rw [Finset.sum_product]
  have e4 := Real.sum_mul_le_sqrt_mul_sqrt (Q ×ˢ C) (fun p => u p.1 * w p.2) (fun p => H p.1 p.2)
  have e5 : ∑ p ∈ Q ×ˢ C, (u p.1 * w p.2) ^ 2 =
      (∑ a ∈ Q, ∑ b ∈ V, F a b ^ 2) * (∑ b ∈ V, ∑ c ∈ C, X b c ^ 2) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (s := V), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [u, w, mul_pow]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have e6 : ∑ p ∈ Q ×ˢ C, H p.1 p.2 ^ 2 = ∑ a ∈ Q, ∑ c ∈ C, H a c ^ 2 := by
    rw [Finset.sum_product]
  rw [e5, e6, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)] at e4
  rw [e1]
  exact e2.trans (e3.le.trans e4)


section inner
variable [DecidableEq G] {S : Set G} (hS : Subgroup.closure S = ⊤)

def Asg (k t : ℕ) (ε ε' g x : G) : Prop :=
  wordLength S g = k ∧ t = (k + wordLength S x - wordLength S (g⁻¹ * x)) / 2 ∧
    (pre hS t g)⁻¹ * pre hS t x = ε ∧ (pre hS (k - t) (g⁻¹ * x))⁻¹ * (g⁻¹ * pre hS t x) = ε'

open Classical in
lemma inner_bd (F X H : G → ℝ) (hF : ∀ g, 0 ≤ F g) (hX : ∀ g, 0 ≤ X g) (hH : ∀ g, 0 ≤ H g)
    (AF AX AH : Finset G) (hAX : ∀ y, X y ≠ 0 → y ∈ AX) (k t : ℕ) (ε ε' : G) :
    ∑ p ∈ (AF ×ˢ AH).filter (fun p => Asg hS k t ε ε' p.1 p.2), F p.1 * X (p.1⁻¹ * p.2) * H p.2 ≤
      √(∑ g ∈ AF.filter (fun g => wordLength S g = k), F g ^ 2) * √(∑ y ∈ AX, X y ^ 2) *
        √(∑ x ∈ AH, H x ^ 2) := by
  classical
  set P := (AF ×ˢ AH).filter (fun p => Asg hS k t ε ε' p.1 p.2)
  set Q := P.image (fun p => pre hS t p.1)
  set V := P.image (fun p => (pre hS t p.1)⁻¹ * p.1)
  set C := P.image (fun p => (pre hS t p.2)⁻¹ * p.2)
  let F' : G → G → ℝ := fun q v =>
    if pre hS t (q * v) = q ∧ wordLength S (q * v) = k ∧ q * v ∈ AF then F (q * v) else 0
  let X' : G → G → ℝ := fun v c =>
    if pre hS (k - t) (v⁻¹ * ε * c) * ε' = v⁻¹ * ε then X (v⁻¹ * ε * c) else 0
  let H' : G → G → ℝ := fun q c =>
    if pre hS t (q * ε * c) = q * ε ∧ q * ε * c ∈ AH then H (q * ε * c) else 0
  have hF' : ∀ q v, 0 ≤ F' q v := fun q v => by simp only [F']; split_ifs <;> simp [hF]
  have hX' : ∀ v c, 0 ≤ X' v c := fun v c => by simp only [X']; split_ifs <;> simp [hX]
  have hH' : ∀ q c, 0 ≤ H' q c := fun q c => by simp only [H']; split_ifs <;> simp [hH]
  -- step 1: reparametrize
  have step1 : ∑ p ∈ P, F p.1 * X (p.1⁻¹ * p.2) * H p.2 ≤
      ∑ z ∈ Q ×ˢ (V ×ˢ C), F' z.1 z.2.1 * X' z.2.1 z.2.2 * H' z.1 z.2.2 := by
    apply sum_le_of_inj P _ _ (fun z => F' z.1 z.2.1 * X' z.2.1 z.2.2 * H' z.1 z.2.2)
      (fun p => (pre hS t p.1, (pre hS t p.1)⁻¹ * p.1, (pre hS t p.2)⁻¹ * p.2))
      (fun z => mul_nonneg (mul_nonneg (hF' _ _) (hX' _ _)) (hH' _ _))
    · intro p hp _
      have hp' := Finset.mem_filter.1 hp
      obtain ⟨hk, ht, he, he'⟩ := hp'.2
      have hmem := Finset.mem_product.1 hp'.1
      refine ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_product.2
        ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩⟩, le_of_eq ?_⟩
      have e1 : pre hS t p.1 * ((pre hS t p.1)⁻¹ * p.1) = p.1 := mul_inv_cancel_left _ _
      have e2 : pre hS t p.1 * ε * ((pre hS t p.2)⁻¹ * p.2) = p.2 := by
        rw [← he]; group
      have e3 : ((pre hS t p.1)⁻¹ * p.1)⁻¹ * ε * ((pre hS t p.2)⁻¹ * p.2) = p.1⁻¹ * p.2 := by
        rw [← he]; group
      have e4 : pre hS (k - t) (p.1⁻¹ * p.2) * ε' = ((pre hS t p.1)⁻¹ * p.1)⁻¹ * ε := by
        rw [← he', ← he]; group
      have c3 : pre hS t p.2 = pre hS t p.1 * ε := by rw [← he]; group
      have f1 : F' (pre hS t p.1) ((pre hS t p.1)⁻¹ * p.1) = F p.1 := by
        simp only [F']; rw [e1, if_pos ⟨e1 ▸ rfl, hk, hmem.1⟩]
      have f2 : X' ((pre hS t p.1)⁻¹ * p.1) ((pre hS t p.2)⁻¹ * p.2) = X (p.1⁻¹ * p.2) := by
        simp only [X']; rw [e3, if_pos e4]
      have f3 : H' (pre hS t p.1) ((pre hS t p.2)⁻¹ * p.2) = H p.2 := by
        simp only [H']; rw [e2, if_pos ⟨c3, hmem.2⟩]
      show _ = F' (pre hS t p.1) ((pre hS t p.1)⁻¹ * p.1) *
        X' ((pre hS t p.1)⁻¹ * p.1) ((pre hS t p.2)⁻¹ * p.2) *
        H' (pre hS t p.1) ((pre hS t p.2)⁻¹ * p.2)
      rw [f1, f2, f3]
    · intro p hp p' hp' _ _ h
      obtain ⟨-, -, he, -⟩ := (Finset.mem_filter.1 hp).2
      obtain ⟨-, -, he2, -⟩ := (Finset.mem_filter.1 hp').2
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have a1 : p.1 = p'.1 := by
        have := congrArg₂ (· * ·) h1 h2
        simpa using this
      have a2 : pre hS t p.2 = pre hS t p'.2 := by
        have c : pre hS t p.2 = pre hS t p.1 * ε := by rw [← he]; group
        have c' : pre hS t p'.2 = pre hS t p'.1 * ε := by rw [← he2]; group
        rw [c, c', h1]
      have a3 : p.2 = p'.2 := by
        have := congrArg₂ (· * ·) a2 h3
        simpa using this
      exact Prod.ext a1 a3
  -- step 2: three-way Cauchy-Schwarz
  have step2 : ∑ z ∈ Q ×ˢ (V ×ˢ C), F' z.1 z.2.1 * X' z.2.1 z.2.2 * H' z.1 z.2.2 ≤
      √(∑ q ∈ Q, ∑ v ∈ V, F' q v ^ 2) * √(∑ v ∈ V, ∑ c ∈ C, X' v c ^ 2) *
        √(∑ q ∈ Q, ∑ c ∈ C, H' q c ^ 2) := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    exact cs3 Q V C F' X' H' hH'
  -- step 3: each factor
  have b1 : ∑ q ∈ Q, ∑ v ∈ V, F' q v ^ 2 ≤ ∑ g ∈ AF.filter (fun g => wordLength S g = k), F g ^ 2 := by
    rw [← Finset.sum_product (f := fun z => F' z.1 z.2 ^ 2)]
    apply sum_le_of_inj (Q ×ˢ V) _ (fun z => F' z.1 z.2 ^ 2) (fun g => F g ^ 2) (fun z => z.1 * z.2)
      (fun g => sq_nonneg _)
    · intro z _ hz
      simp only [F'] at hz ⊢
      split_ifs at hz ⊢ with hc
      · exact ⟨Finset.mem_filter.2 ⟨hc.2.2, hc.2.1⟩, le_rfl⟩
      · simp at hz
    · intro z _ z' _ hz hz' h
      simp only [F'] at hz hz'
      split_ifs at hz with hc
      · split_ifs at hz' with hc'
        · have a1 : z.1 = z'.1 := by rw [← hc.1, ← hc'.1]; exact congrArg _ h
          have a2 : z.2 = z'.2 := by
            have := h; rw [a1] at this; exact mul_left_cancel this
          exact Prod.ext a1 a2
        · simp at hz'
      · simp at hz
  have b2 : ∑ v ∈ V, ∑ c ∈ C, X' v c ^ 2 ≤ ∑ y ∈ AX, X y ^ 2 := by
    rw [← Finset.sum_product (f := fun z => X' z.1 z.2 ^ 2)]
    apply sum_le_of_inj (V ×ˢ C) _ (fun z => X' z.1 z.2 ^ 2) (fun y => X y ^ 2)
      (fun z => z.1⁻¹ * ε * z.2) (fun g => sq_nonneg _)
    · intro z _ hz
      simp only [X'] at hz ⊢
      split_ifs at hz ⊢ with hc
      · exact ⟨hAX _ (fun h0 => hz (by rw [h0]; simp)), le_rfl⟩
      · simp at hz
    · intro z _ z' _ hz hz' h
      simp only [X'] at hz hz'
      split_ifs at hz with hc
      · split_ifs at hz' with hc'
        · have h' : z.1⁻¹ * ε * z.2 = z'.1⁻¹ * ε * z'.2 := h
          have a1 : z.1⁻¹ * ε = z'.1⁻¹ * ε := by rw [← hc, ← hc', h']
          have a1' : z.1 = z'.1 := by simpa using a1
          have a2 : z.2 = z'.2 := by rw [a1] at h'; exact mul_left_cancel h'
          exact Prod.ext a1' a2
        · simp at hz'
      · simp at hz
  have b3 : ∑ q ∈ Q, ∑ c ∈ C, H' q c ^ 2 ≤ ∑ x ∈ AH, H x ^ 2 := by
    rw [← Finset.sum_product (f := fun z => H' z.1 z.2 ^ 2)]
    apply sum_le_of_inj (Q ×ˢ C) _ (fun z => H' z.1 z.2 ^ 2) (fun x => H x ^ 2)
      (fun z => z.1 * ε * z.2) (fun g => sq_nonneg _)
    · intro z _ hz
      simp only [H'] at hz ⊢
      split_ifs at hz ⊢ with hc
      · exact ⟨hc.2, le_rfl⟩
      · simp at hz
    · intro z _ z' _ hz hz' h
      simp only [H'] at hz hz'
      split_ifs at hz with hc
      · split_ifs at hz' with hc'
        · have h' : z.1 * ε * z.2 = z'.1 * ε * z'.2 := h
          have a1 : z.1 * ε = z'.1 * ε := by rw [← hc.1, ← hc'.1, h']
          have a1' : z.1 = z'.1 := mul_right_cancel a1
          have a2 : z.2 = z'.2 := by rw [a1] at h'; exact mul_left_cancel h'
          exact Prod.ext a1' a2
        · simp at hz'
      · simp at hz
  refine step1.trans (step2.trans ?_)
  gcongr

end inner


section agg
variable [DecidableEq G] {S : Set G}

open Classical in
lemma agg_bd (hS : Subgroup.closure S = ⊤) {δ : ℝ} (hδ : 0 ≤ δ) (hH : Hyp S δ) (B : Finset G)
    (hB : ∀ g : G, (wordLength S g : ℝ) ≤ 4 * δ + 2 → g ∈ B)
    (F X H : G → ℝ) (hF : ∀ g, 0 ≤ F g) (hX : ∀ g, 0 ≤ X g) (hH0 : ∀ g, 0 ≤ H g)
    (AF AX AH : Finset G) (hAX : ∀ y, X y ≠ 0 → y ∈ AX) (K : ℕ)
    (hK : ∀ g ∈ AF, wordLength S g ≤ K) :
    ∑ g ∈ AF, ∑ x ∈ AH, F g * X (g⁻¹ * x) * H x ≤
      (B.card : ℝ) ^ 2 * ∑ k ∈ Finset.range (K + 1), ((k : ℝ) + 1) *
        (√(∑ g ∈ AF.filter (fun g => wordLength S g = k), F g ^ 2) * √(∑ y ∈ AX, X y ^ 2) *
          √(∑ x ∈ AH, H x ^ 2)) := by
  set nX := √(∑ y ∈ AX, X y ^ 2)
  set nH := √(∑ x ∈ AH, H x ^ 2)
  set N : ℕ → ℝ := fun k => √(∑ g ∈ AF.filter (fun g => wordLength S g = k), F g ^ 2)
  let τ : G × G → (ℕ × ℕ) × (G × G) := fun p =>
    ((wordLength S p.1, (wordLength S p.1 + wordLength S p.2 - wordLength S (p.1⁻¹ * p.2)) / 2),
     ((pre hS ((wordLength S p.1 + wordLength S p.2 - wordLength S (p.1⁻¹ * p.2)) / 2) p.1)⁻¹ *
        pre hS ((wordLength S p.1 + wordLength S p.2 - wordLength S (p.1⁻¹ * p.2)) / 2) p.2,
      (pre hS (wordLength S p.1 - (wordLength S p.1 + wordLength S p.2 -
          wordLength S (p.1⁻¹ * p.2)) / 2) (p.1⁻¹ * p.2))⁻¹ *
        (p.1⁻¹ * pre hS ((wordLength S p.1 + wordLength S p.2 -
          wordLength S (p.1⁻¹ * p.2)) / 2) p.2)))
  set I := (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ (B ×ˢ B)
  have hcov : ∀ p ∈ AF ×ˢ AH, τ p ∈ I ∧ (τ p).1.2 ≤ (τ p).1.1 := by
    intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_product.1 hp
    have C := cover hS hδ hH p.1 (p.1⁻¹ * p.2) (wordLength S p.1) (wordLength S (p.1⁻¹ * p.2))
      (wordLength S p.2) ((wordLength S p.1 + wordLength S p.2 - wordLength S (p.1⁻¹ * p.2)) / 2)
      rfl rfl (by rw [mul_inv_cancel_left]) rfl
    simp only [mul_inv_cancel_left] at C
    obtain ⟨c1, -, -, c4, c5⟩ := C
    have hk := hK _ hp1
    simp only [τ]
    refine ⟨Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2
      (show wordLength S p.1 < K + 1 by omega), Finset.mem_range.2
      (show (wordLength S p.1 + wordLength S p.2 - wordLength S (p.1⁻¹ * p.2)) / 2 < K + 1 by
        omega)⟩, Finset.mem_product.2 ⟨hB _ (by linarith), hB _ c5⟩⟩, c1⟩
  have hfib : ∑ g ∈ AF, ∑ x ∈ AH, F g * X (g⁻¹ * x) * H x =
      ∑ i ∈ I, ∑ p ∈ (AF ×ˢ AH).filter (fun p => τ p = i), F p.1 * X (p.1⁻¹ * p.2) * H p.2 := by
    rw [Finset.sum_fiberwise_of_maps_to (fun p hp => (hcov p hp).1), Finset.sum_product]
  have hfilt : ∀ i : (ℕ × ℕ) × (G × G), (AF ×ˢ AH).filter (fun p => τ p = i) =
      (AF ×ˢ AH).filter (fun p => Asg hS i.1.1 i.1.2 i.2.1 i.2.2 p.1 p.2) := by
    intro i
    apply Finset.filter_congr
    intro p _
    obtain ⟨⟨k, t⟩, ⟨ε, ε'⟩⟩ := i
    simp only [τ, Asg, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have hterm : ∀ i ∈ I, ∑ p ∈ (AF ×ˢ AH).filter (fun p => τ p = i),
      F p.1 * X (p.1⁻¹ * p.2) * H p.2 ≤ if i.1.2 ≤ i.1.1 then N i.1.1 * nX * nH else 0 := by
    intro i _
    split_ifs with hti
    · rw [hfilt]; exact inner_bd hS F X H hF hX hH0 AF AX AH hAX _ _ _ _
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have := (hcov p hp1).2
      rw [hp2] at this
      exact absurd this hti
  rw [hfib]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_product, Finset.sum_product]
  have hinner : ∀ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range (K + 1),
      ∑ e ∈ B ×ˢ B, (if (k, t).2 ≤ (k, t).1 then N (k, t).1 * nX * nH else 0) ≤
      (B.card : ℝ) ^ 2 * (((k : ℝ) + 1) * (N k * nX * nH)) := by
    intro k _
    simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    have hc : ((Finset.range (K + 1)).filter (fun t => t ≤ k)).card ≤ k + 1 := by
      calc _ ≤ (Finset.range (k + 1)).card := Finset.card_le_card (fun t ht => by
              simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega)
        _ = k + 1 := Finset.card_range _
    have hN : 0 ≤ N k * nX * nH := by positivity
    have hc' : (((Finset.range (K + 1)).filter (fun t => t ≤ k)).card : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast hc
    push_cast
    rw [show (B.card : ℝ) * B.card = (B.card : ℝ) ^ 2 by ring]
    gcongr
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]

end agg


lemma summ_inv_sq : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  rw [← summable_nat_add_iff 1] at h
  refine h.congr fun k => ?_
  push_cast; rfl

lemma weight_cs {S : Set G} (F : G → ℝ) (AF : Finset G) (K : ℕ)
    (hK : ∀ g ∈ AF, wordLength S g ≤ K) :
    ∑ k ∈ Finset.range (K + 1), ((k : ℝ) + 1) *
        √(∑ g ∈ AF.filter (fun g => wordLength S g = k), F g ^ 2) ≤
      √(∑ g ∈ AF, ((wordLength S g : ℝ) + 1) ^ 4 * F g ^ 2) *
        √(∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) := by
  classical
  have e1 : ∀ k ∈ Finset.range (K + 1), ((k : ℝ) + 1) *
      √(∑ g ∈ AF.filter (fun g => wordLength S g = k), F g ^ 2) =
      (((k : ℝ) + 1) ^ 2 * √(∑ g ∈ AF.filter (fun g => wordLength S g = k), F g ^ 2)) *
        (1 / ((k : ℝ) + 1)) := fun k _ => by
    field_simp
  rw [Finset.sum_congr rfl e1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  gcongr
  · apply le_of_eq
    rw [← Finset.sum_fiberwise_of_maps_to (s := AF) (t := Finset.range (K + 1))
      (g := fun g => wordLength S g) (fun g hg => Finset.mem_range.2 (Nat.lt_succ_of_le (hK g hg)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [(Finset.mem_filter.1 hg).2]; ring
  · calc ∑ k ∈ Finset.range (K + 1), (1 / ((k : ℝ) + 1)) ^ 2
        = ∑ k ∈ Finset.range (K + 1), 1 / ((k : ℝ) + 1) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_; rw [div_pow, one_pow]
      _ ≤ _ := summ_inv_sq.sum_le_tsum _ (fun k _ => by positivity)

/-- Balls of the word metric are finite. -/
lemma ball_finite (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (R : ℕ) :
    ∃ B : Finset G, ∀ g : G, wordLength (S : Set G) g ≤ R → g ∈ B := by
  classical
  let T : Finset G := S ∪ S.image (·⁻¹)
  let Bs : ℕ → Finset G := fun n => Nat.rec {1} (fun _ b => b ∪ (T ×ˢ b).image (fun p => p.1 * p.2)) n
  have hmono : ∀ n, Bs n ⊆ Bs (n + 1) := fun n => Finset.subset_union_left
  have hmono' : ∀ n m, n ≤ m → Bs n ⊆ Bs m := by
    intro n m h
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmono _)
  have key : ∀ w : List G, (∀ s ∈ w, s ∈ (S : Set G) ∨ s⁻¹ ∈ (S : Set G)) →
      w.prod ∈ Bs w.length := by
    intro w
    induction w with
    | nil => intro _; simp [Bs]
    | cons a w ih =>
      intro hw
      have ha := hw a List.mem_cons_self
      have hw' := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
      show a * w.prod ∈ Bs (w.length + 1)
      apply Finset.mem_union_right
      apply Finset.mem_image.2
      refine ⟨(a, w.prod), Finset.mem_product.2 ⟨?_, hw'⟩, rfl⟩
      rcases ha with h | h
      · exact Finset.mem_union_left _ (by simpa using h)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a⁻¹, by simpa using h, inv_inv a⟩)
  refine ⟨Bs R, fun g hg => ?_⟩
  obtain ⟨w, hl, hw, hp⟩ := wl_spec hS g
  have := key w hw
  rw [hp] at this
  exact hmono' _ _ (by rw [hl]; exact hg) this


lemma wl_change (S S0 : Finset G) (hS0 : Subgroup.closure (S0 : Set G) = ⊤)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ c : ℕ, ∀ g, wordLength (S0 : Set G) g ≤ c * wordLength (S : Set G) g := by
  refine ⟨S.sup (fun s => wordLength (S0 : Set G) s), fun g => ?_⟩
  set c := S.sup (fun s => wordLength (S0 : Set G) s)
  have key : ∀ w : List G, (∀ s ∈ w, s ∈ (S : Set G) ∨ s⁻¹ ∈ (S : Set G)) →
      wordLength (S0 : Set G) w.prod ≤ c * w.length := by
    intro w
    induction w with
    | nil => intro _; simp [wl_one]
    | cons a w ih =>
      intro hw
      have ha : wordLength (S0 : Set G) a ≤ c := by
        rcases hw a List.mem_cons_self with h | h
        · exact Finset.le_sup (f := fun s => wordLength (S0 : Set G) s) h
        · rw [← wl_inv hS0]; exact Finset.le_sup (f := fun s => wordLength (S0 : Set G) s) h
      have := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
      have h2 := wl_mul hS0 a w.prod
      simp only [List.prod_cons, List.length_cons]
      nlinarith
  obtain ⟨w, hl, hw, hp⟩ := wl_spec hS g
  have := key w hw
  rwa [hp, hl] at this

lemma hyp_mono {S : Set G} {δ δ' : ℝ} (h : Hyp S δ) (hle : δ ≤ δ') : Hyp S δ' :=
  fun x y z w => le_trans (by linarith) (h x y z w)

theorem rd (G : Type*) [Group G] (hG : IsHyperbolicGroup G) (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    HasRapidDecay G (fun g => (wordLength (S : Set G) g : ℝ)) := by
  classical
  obtain ⟨S0, hS0, δ0, hδ0⟩ := hG
  set δ := max δ0 0
  have hδ : 0 ≤ δ := le_max_right _ _
  have hH : Hyp (S0 : Set G) δ := hyp_mono hδ0 (le_max_left _ _)
  obtain ⟨B, hB0⟩ := ball_finite S0 hS0 ⌈4 * δ + 2⌉₊
  have hB : ∀ g : G, (wordLength (S0 : Set G) g : ℝ) ≤ 4 * δ + 2 → g ∈ B := fun g hg =>
    hB0 g (by have := hg.trans (Nat.le_ceil _); exact_mod_cast this)
  obtain ⟨c, hc⟩ := wl_change S S0 hS0 hS
  set Z := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  refine ⟨(B.card : ℝ) ^ 2 * √Z * (1 + c) ^ 2, 2, fun f ξ => ?_⟩
  set F : G → ℝ := fun g => ‖f.coeff g‖
  set X : G → ℝ := fun g => ‖ξ.coeff g‖
  set H : G → ℝ := fun g => ‖(f * ξ).coeff g‖
  set AF := f.coeff.support
  set AX := ξ.coeff.support
  set AH := (f * ξ).coeff.support
  set K := AF.sup (fun g => wordLength (S0 : Set G) g)
  have hK : ∀ g ∈ AF, wordLength (S0 : Set G) g ≤ K := fun g hg =>
    Finset.le_sup (f := fun g => wordLength (S0 : Set G) g) hg
  have hAX : ∀ y, X y ≠ 0 → y ∈ AX := fun y hy => by
    rw [Finsupp.mem_support_iff]; intro h0; apply hy; simp [X, h0]
  set nX := √(∑ y ∈ AX, X y ^ 2)
  set nH := √(∑ x ∈ AH, H x ^ 2)
  set W := ∑ g ∈ AF, ((wordLength (S0 : Set G) g : ℝ) + 1) ^ 4 * F g ^ 2
  set sob := sobolevNorm (fun g => (wordLength (S : Set G) g : ℝ)) 2 f
  have hHx : ∀ x, H x ≤ ∑ g ∈ AF, F g * X (g⁻¹ * x) := fun x => by
    simp only [H, F, X]
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun g _ => norm_mul _ _
  have step1 : nH ^ 2 ≤ ∑ g ∈ AF, ∑ x ∈ AH, F g * X (g⁻¹ * x) * H x := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul, sq]
    exact mul_le_mul_of_nonneg_right (hHx x) (norm_nonneg _)
  have step2 := agg_bd hS0 hδ hH B hB F X H (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) AF AX AH hAX K hK
  have step3 := weight_cs (S := (S0 : Set G)) F AF K hK
  have hW : √W ≤ (1 + c) ^ 2 * sob := by
    have hsob : sob = √(∑ g ∈ AF, ‖f.coeff g‖ ^ 2 *
        (1 + (wordLength (S : Set G) g : ℝ)) ^ ((2 : ℝ) * 2)) := rfl
    rw [hsob, ← Real.sqrt_sq (show (0 : ℝ) ≤ (1 + c) ^ 2 by positivity), ← Real.sqrt_mul
      (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [show ((2 : ℝ) * 2) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : (wordLength (S0 : Set G) g : ℝ) + 1 ≤ (1 + c) * (1 + wordLength (S : Set G) g) := by
      have := hc g
      have h' : (wordLength (S0 : Set G) g : ℝ) ≤ c * wordLength (S : Set G) g := by
        exact_mod_cast this
      nlinarith [(Nat.cast_nonneg (wordLength (S : Set G) g) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg c : (0 : ℝ) ≤ _)]
    have h2 : ((wordLength (S0 : Set G) g : ℝ) + 1) ^ 4 ≤
        ((1 + c) * (1 + wordLength (S : Set G) g)) ^ 4 := by gcongr
    calc ((wordLength (S0 : Set G) g : ℝ) + 1) ^ 4 * F g ^ 2
        ≤ ((1 + c) * (1 + wordLength (S : Set G) g)) ^ 4 * F g ^ 2 := by gcongr
      _ = ((1 + (c : ℝ)) ^ 2) ^ 2 * (‖f.coeff g‖ ^ 2 * (1 + (wordLength (S : Set G) g : ℝ)) ^ 4) := by
          simp only [F]; ring
  have hsum : ∑ k ∈ Finset.range (K + 1), ((k : ℝ) + 1) *
      (√(∑ g ∈ AF.filter (fun g => wordLength (S0 : Set G) g = k), F g ^ 2) * nX * nH) =
      (∑ k ∈ Finset.range (K + 1), ((k : ℝ) + 1) *
        √(∑ g ∈ AF.filter (fun g => wordLength (S0 : Set G) g = k), F g ^ 2)) * nX * nH := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hnX : 0 ≤ nX := Real.sqrt_nonneg _
  have hnH : 0 ≤ nH := Real.sqrt_nonneg _
  have key_ineq : nH ^ 2 ≤ ((B.card : ℝ) ^ 2 * √Z * (1 + c) ^ 2) * sob * nX * nH := by
    refine step1.trans (step2.trans ?_)
    rw [hsum]
    calc (B.card : ℝ) ^ 2 * ((∑ k ∈ Finset.range (K + 1), ((k : ℝ) + 1) *
          √(∑ g ∈ AF.filter (fun g => wordLength (S0 : Set G) g = k), F g ^ 2)) * nX * nH)
        ≤ (B.card : ℝ) ^ 2 * ((√W * √Z) * nX * nH) := by gcongr
      _ ≤ (B.card : ℝ) ^ 2 * (((1 + c) ^ 2 * sob * √Z) * nX * nH) := by gcongr
      _ = _ := by ring
  show nH ≤ _
  rcases hnH.lt_or_eq with hpos | hzero
  · have : nH * nH ≤ (((B.card : ℝ) ^ 2 * √Z * (1 + c) ^ 2) * sob * nX) * nH := by
      rw [← sq]; linarith
    exact le_of_mul_le_mul_right this hpos
  · rw [← hzero]
    have : 0 ≤ sob := Real.sqrt_nonneg _
    positivity

end X395845

theorem OMA.solution : type_of% @OMA.S_mo_395845.main := by
  intro G _ hG S hS
  exact X395845.rd G hG S hS
