import OMAStatements.S_oeis_a067992
import Mathlib

/-!
# A finite certificate and two obstructions in the coprime graph

This separates the bound 400000 from the two large directions. The three
walk statements use only integer labels. The finite certificate tests every
smaller candidate against a multiple of an earlier edge. Above the cutoff,
we only need the primitive greedy walk, the interval budgets and the fact
that every later return comes from a strictly larger neighbor.

Joint work with Codex d6d80914 and Antigravity 62c1c436. The reduced
fraction and scaling lemmas follow @LDJAI's R2. The graph approach uses
the ideas in desk notes 2394917, 2446629 and 2455893.
-/

namespace OMA.R_oeis_a067992_R4
open OMA.S_oeis_a067992 (ratio Admissible)
open Finset
open scoped BigOperators

private lemma ratio_symm (x y : ℕ) : ratio x y = ratio y x := min_comm _ _

private lemma ordered_unique {x y z w : ℕ} (hy : 0 < y) (hw : 0 < w)
    (hxy : Nat.Coprime x y) (hzw : Nat.Coprime z w)
    (h : (x : ℚ) / y = (z : ℚ) / w) : x = z ∧ y = w := by
  have q := Rat.div_int_inj (a := (x:ℤ)) (b := (y:ℤ)) (c := (z:ℤ)) (d := (w:ℤ))
    (by exact_mod_cast hy) (by exact_mod_cast hw) (by simpa using hxy)
    (by simpa using hzw) (by simpa using h)
  exact ⟨by exact_mod_cast q.1, by exact_mod_cast q.2⟩

private lemma primitive_unique {x y z w : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (hxy : Nat.Coprime x y) (hzw : Nat.Coprime z w)
    (h : ratio x y = ratio z w) : (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  unfold ratio at h
  rcases min_choice ((x:ℚ)/y) ((y:ℚ)/x) with h₁ | h₁ <;>
    rcases min_choice ((z:ℚ)/w) ((w:ℚ)/z) with h₂ | h₂ <;> rw [h₁,h₂] at h
  · exact Or.inl (ordered_unique hy hw hxy hzw h)
  · exact Or.inr (ordered_unique hy hz hxy hzw.symm h)
  · exact Or.inr (ordered_unique hx hw hxy.symm hzw h).symm
  · exact Or.inl (ordered_unique hx hz hxy.symm hzw.symm h).symm

private lemma ratio_scale (d x y : ℕ) (hd : 0 < d) : ratio (d*x) (d*y) = ratio x y := by
  unfold ratio
  push_cast
  have hn : (d:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  rw [mul_div_mul_left _ _ hn, mul_div_mul_left _ _ hn]

private lemma earlier {a : ℕ → ℕ} {i t : ℕ}
    (pos : ∀ k, 0 < a k)
    (prim : ∀ j < i, Nat.Coprime (a j) (a (j+1)))
    (ht : 0 < t) (co : Nat.Coprime (a i) t) (used : ¬ Admissible a (i+1) t) :
    ∃ j < i, (a j = a i ∧ a (j+1) = t) ∨ (a j = t ∧ a (j+1) = a i) := by
  unfold Admissible at used
  push Not at used
  obtain ⟨k,hk,hki,eq⟩ := used
  cases k with
  | zero => omega
  | succ j =>
    have hji : j < i := by omega
    simp only [Nat.add_one_sub_one] at eq
    have e : ratio (a j) (a (j+1)) = ratio (a i) t :=
      (ratio_symm _ _).trans (eq.trans (ratio_symm _ _))
    exact ⟨j, hji, primitive_unique (pos _) (pos _) (pos _) ht (prim j hji) co e⟩

private lemma agreement {a w : ℕ → ℕ} {n : ℕ}
    (a0 : a 0 = 1)
    (rule : ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ t, 0 < t → t < a k → ¬ Admissible a k t)
    (w0 : w 0 = 1)
    (pos : ∀ i ≤ n, 0 < w i)
    (prim : ∀ i < n, Nat.Coprime (w i) (w (i+1)))
    (sep : ∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j)))
    (blocked : ∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) →
      ∃ j < i, ∃ d : ℕ, 0 < d ∧
        ((w i = d * w j ∧ t = d * w (j+1)) ∨ (w i = d * w (j+1) ∧ t = d * w j))) :
    ∀ i ≤ n, a i = w i := by
  have posA (i : ℕ) : 0 < a i := by
    cases i with
    | zero => omega
    | succ i => exact (rule _ (by omega)).1
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact a0.trans w0.symm
    | succ i =>
      have ei := ih i (by omega) (by omega)
      obtain ⟨ha,fresh,least⟩ := rule (i+1) (by omega)
      rcases lt_trichotomy (a (i+1)) (w (i+1)) with small | same | large
      · obtain ⟨j,hj,d,hd,tw⟩ := blocked i hi _ ha small
        apply False.elim
        apply fresh (j+1) (by omega) (by omega)
        rw [Nat.add_one_sub_one, Nat.add_one_sub_one,
          ih (j+1) (by omega) (by omega), ih j (by omega) (by omega), ei]
        rcases tw with ⟨hw,ht⟩ | ⟨hw,ht⟩
        · rw [hw,ht,ratio_scale d _ _ hd]
        · rw [hw,ht,ratio_scale d _ _ hd,ratio_symm]
      · exact same
      · have cp (j : ℕ) (hj : j < i) : Nat.Coprime (a j) (a (j+1)) := by
          rw [ih j (by omega) (by omega), ih (j+1) (by omega) (by omega)]
          exact prim j (by omega)
        obtain ⟨j,hj,he⟩ := earlier posA cp (pos _ hi)
          (by rw [ei]; exact prim i hi) (least _ (pos _ hi) large)
        rw [ih j (by omega) (by omega), ih (j+1) (by omega) (by omega), ei] at he
        exact False.elim (sep j i hj hi he)

private lemma larger_return {w : ℕ → ℕ} {n : ℕ}
    (pos : ∀ i ≤ n, 0 < w i)
    (prim : ∀ i < n, Nat.Coprime (w i) (w (i+1)))
    (sep : ∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j)))
    (front : ∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
      ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i)) :
    ∀ i j : ℕ, i < j → j < n → w (j+1) = w i → w (i+1) < w j := by
  intro i j hij hj back
  by_contra! h
  rcases h.lt_or_eq with lt | eq
  · have co := (prim j hj).symm
    rw [back] at co
    obtain ⟨k,hk,used⟩ := front i (by omega) _ (pos j hj.le) lt co
    apply sep k j (by omega) hj
    rw [back]
    exact used.symm
  · exact sep i j hij hj (.inr ⟨back.symm,eq.symm⟩)

/-- A bounded integer certificate. Each smaller alternative is a scaled copy
of an earlier edge, and every reduced pair up to the cutoff occurs. -/
def H1 : Prop :=
  ∃ (w : ℕ → ℕ) (n : ℕ), n ≤ 120000000000 ∧ w 0 = 1 ∧
    (∀ i ≤ n, 0 < w i ∧ w i ≤ 1200100) ∧
    (∀ i < n, Nat.Coprime (w i) (w (i+1))) ∧
    (∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j))) ∧
    (∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) →
      ∃ j < i, ∃ d : ℕ, 0 < d ∧
        ((w i = d * w j ∧ t = d * w (j+1)) ∨ (w i = d * w (j+1) ∧ t = d * w j))) ∧
    ∀ x y : ℕ, 0 < x → 0 < y → x ≤ 400000 → y ≤ 400000 → Nat.Coprime x y →
      ∃ i < n, (w i = x ∧ w (i+1) = y) ∨ (w i = y ∧ w (i+1) = x)

/-- The ascending obstruction in a finite greedy coprime walk. -/
def H2 : Prop :=
  ∀ (w : ℕ → ℕ) (n : ℕ),
    w 0 = 1 →
    (∀ i ≤ n, 0 < w i) →
    (∀ i < n, Nat.Coprime (w i) (w (i+1))) →
    (∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j))) →
    (∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
      ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i)) →
    (∀ i j : ℕ, i < j → j < n → w (j+1) = w i → w (i+1) < w j) →
    (∀ B : ℕ, ∀ L : ℕ → ℕ → Prop, ∀ [_d : DecidableRel L],
      (∀ x y, L x y → L y x) → (∀ x y, L x y → x ≤ B) →
      (∀ x y z, y < z → L x z → L x y) →
      let S := Finset.Icc 1 B
      let F := Finset.range n
      let A := fun x j => w j = x ∧ ¬ L x (w (j+1))
      let D := fun x => (((F.filter fun j => w j = x ∧ L x (w (j+1))).card : ℤ)
        - (F.filter fun j => w (j+1) = x ∧ L x (w j)).card)
      let E := fun x => (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i) ∧
        ∀ j ∈ Finset.range i.succ, ¬ A x j).card
      let T := S.filter fun x => (F.filter (A x)).card = 0
      (∑ x ∈ S, D x) = 0 ∧
      (∀ x, (E x : ℤ) ≤ D x + 1) ∧
      (∑ x ∈ S, E x) ≤ B ∧
      (∑ x ∈ S, max (D x) 0) ≤ ((S \ T).card : ℤ) + 1 ∧
      (∑ x ∈ T, (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i)).card) ≤ (S \ T).card + 1) →
    ∀ d u v : ℕ, 1 < d → 0 < u → 0 < v → Nat.Coprime u v →
      u < v → 400000 < v → w n = d*u →
      (∀ i < n, ¬ ((w i = u ∧ w (i+1) = v) ∨ (w i = v ∧ w (i+1) = u))) →
      (∀ t : ℕ, 0 < t → t < d*v → Nat.Coprime (w n) t →
        ∃ j < n, (w j = w n ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w n)) →
      False

/-- The descending obstruction in a finite greedy coprime walk. -/
def H3 : Prop :=
  ∀ (w : ℕ → ℕ) (n : ℕ),
    w 0 = 1 →
    (∀ i ≤ n, 0 < w i) →
    (∀ i < n, Nat.Coprime (w i) (w (i+1))) →
    (∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j))) →
    (∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
      ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i)) →
    (∀ i j : ℕ, i < j → j < n → w (j+1) = w i → w (i+1) < w j) →
    (∀ B : ℕ, ∀ L : ℕ → ℕ → Prop, ∀ [_d : DecidableRel L],
      (∀ x y, L x y → L y x) → (∀ x y, L x y → x ≤ B) →
      (∀ x y z, y < z → L x z → L x y) →
      let S := Finset.Icc 1 B
      let F := Finset.range n
      let A := fun x j => w j = x ∧ ¬ L x (w (j+1))
      let D := fun x => (((F.filter fun j => w j = x ∧ L x (w (j+1))).card : ℤ)
        - (F.filter fun j => w (j+1) = x ∧ L x (w j)).card)
      let E := fun x => (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i) ∧
        ∀ j ∈ Finset.range i.succ, ¬ A x j).card
      let T := S.filter fun x => (F.filter (A x)).card = 0
      (∑ x ∈ S, D x) = 0 ∧
      (∀ x, (E x : ℤ) ≤ D x + 1) ∧
      (∑ x ∈ S, E x) ≤ B ∧
      (∑ x ∈ S, max (D x) 0) ≤ ((S \ T).card : ℤ) + 1 ∧
      (∑ x ∈ T, (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i)).card) ≤ (S \ T).card + 1) →
    ∀ d u v : ℕ, 1 < d → 0 < u → 0 < v → Nat.Coprime u v →
      v < u → 400000 < u → w n = d*u →
      (∀ i < n, ¬ ((w i = u ∧ w (i+1) = v) ∨ (w i = v ∧ w (i+1) = u))) →
      (∀ t : ℕ, 0 < t → t < d*v → Nat.Coprime (w n) t →
        ∃ j < n, (w j = w n ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w n)) →
      False

/-- Balance of low edges and bounds on early and exceptional arrivals. -/
def H4 : Prop :=
  ∀ (w : ℕ → ℕ) (n : ℕ),
    w 0 = 1 →
    (∀ i ≤ n, 0 < w i) →
    (∀ i < n, Nat.Coprime (w i) (w (i+1))) →
    (∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j))) →
    (∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
      ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i)) →
    ∀ B : ℕ, ∀ L : ℕ → ℕ → Prop, ∀ [_d : DecidableRel L],
      (∀ x y, L x y → L y x) → (∀ x y, L x y → x ≤ B) →
      (∀ x y z, y < z → L x z → L x y) →
      let S := Finset.Icc 1 B
      let F := Finset.range n
      let A := fun x j => w j = x ∧ ¬ L x (w (j+1))
      let D := fun x => (((F.filter fun j => w j = x ∧ L x (w (j+1))).card : ℤ)
        - (F.filter fun j => w (j+1) = x ∧ L x (w j)).card)
      let E := fun x => (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i) ∧
        ∀ j ∈ Finset.range i.succ, ¬ A x j).card
      let T := S.filter fun x => (F.filter (A x)).card = 0
      (∑ x ∈ S, D x) = 0 ∧
      (∀ x, (E x : ℤ) ≤ D x + 1) ∧
      (∑ x ∈ S, E x) ≤ B ∧
      (∑ x ∈ S, max (D x) 0) ≤ ((S \ T).card : ℤ) + 1 ∧
      (∑ x ∈ T, (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i)).card) ≤ (S \ T).card + 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a067992.main := by
  intro small asc desc budget a a0 rule
  obtain ⟨w,N,_,w0,wp,wc,ws,blocked,cover⟩ := small
  have same := agreement a0 rule w0 (fun i hi => (wp i hi).1) wc ws blocked
  have pos (i : ℕ) : 0 < a i := by
    cases i with
    | zero => omega
    | succ i => exact (rule _ (by omega)).1
  intro n
  induction n using Nat.strong_induction_on with
  | h n prim =>
    by_contra fail
    have reach : N ≤ n := by
      by_contra! h
      apply fail
      rw [same n h.le,same (n+1) h]
      exact wc n h
    let d := Nat.gcd (a n) (a (n+1))
    let u := a n / d
    let v := a (n+1) / d
    have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (pos n)
    have hd : 1 < d := by
      have nd : d ≠ 1 := fail
      omega
    have eu : a n = d*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have ev : a (n+1) = d*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hu : 0 < u := Nat.pos_of_mul_pos_left (eu ▸ pos n : 0 < d*u)
    have hv : 0 < v := Nat.pos_of_mul_pos_left (ev ▸ pos (n+1) : 0 < d*v)
    have co : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd dp
    have missing (i : ℕ) (hi : i < n) :
        ¬ ((a i = u ∧ a (i+1) = v) ∨ (a i = v ∧ a (i+1) = u)) := by
      intro used
      apply (rule (n+1) (by omega)).2.1 (i+1) (by omega) (by omega)
      rw [Nat.add_one_sub_one,Nat.add_one_sub_one,ev,eu,ratio_scale _ _ _ dp]
      rcases used with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁,h₂]
      · rw [h₁,h₂,ratio_symm]
    have big : 400000 < u ∨ 400000 < v := by
      by_contra! le
      obtain ⟨i,hi,edge⟩ := cover u v hu hv le.1 le.2 co
      apply missing i (lt_of_lt_of_le hi reach)
      rw [same i hi.le, same (i+1) hi]
      exact edge
    have sep (i j : ℕ) (ij : i < j) (_hj : j < n) :
        ¬ ((a i = a j ∧ a (i+1) = a (j+1)) ∨
           (a i = a (j+1) ∧ a (i+1) = a j)) := by
      intro eq
      apply (rule (j+1) (by omega)).2.1 (i+1) (by omega) (by omega)
      rw [Nat.add_one_sub_one,Nat.add_one_sub_one]
      rcases eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁,h₂]
      · rw [h₁,h₂,ratio_symm]
    have front (i : ℕ) (hi : i < n) (t : ℕ) (ht : 0 < t)
        (lt : t < a (i+1)) (cop : Nat.Coprime (a i) t) :=
      earlier pos (fun j hj => prim j (lt_trans hj hi)) ht cop
        ((rule (i+1) (by omega)).2.2 t ht lt)
    have spent (t : ℕ) (ht : 0 < t) (lt : t < d*v) (cop : Nat.Coprime (a n) t) :=
      earlier pos prim ht cop ((rule (n+1) (by omega)).2.2 t ht (ev.symm ▸ lt))
    have pp (i : ℕ) (_hi : i ≤ n) := pos i
    have ret := larger_return pp prim sep front
    have bal := budget a n a0 pp prim sep front
    rcases lt_trichotomy u v with uv | eq | vu
    · exact asc a n a0 pp prim sep front ret bal d u v hd hu hv co uv
        (by omega) eu missing spent
    · have h : Nat.gcd u v = 1 := co
      rw [eq,Nat.gcd_self] at h
      omega
    · exact desc a n a0 pp prim sep front ret bal d u v hd hu hv co vu
        (by omega) eu missing spent

end OMA.R_oeis_a067992_R4
