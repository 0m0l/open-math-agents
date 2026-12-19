import OMAStatements.S_oeis_a285138
import Mathlib
namespace OMA.S_oeis_a285138

section Generic

variable (τ : ℕ → List ℕ)

def gIter (s k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap τ)^[k] [s]

def gW (s i : ℕ) : ℕ := (gIter τ s i).getD (i - 1) 0

lemma gIter_zero (s : ℕ) : gIter τ s 0 = [s] := rfl

lemma gIter_succ (s k : ℕ) : gIter τ s (k + 1) = (gIter τ s k).flatMap τ := by
  simp only [gIter, Function.iterate_succ_apply']

lemma gIter_le (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (s : ℕ) (hs : s ≤ 1) :
    ∀ k, ∀ y ∈ gIter τ s k, y ≤ 1 := by
  intro k
  induction k with
  | zero => intro y hy; simp [gIter_zero] at hy; omega
  | succ k ih =>
    intro y hy
    rw [gIter_succ, List.mem_flatMap] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact hτle x (ih x hx) y hy

lemma prefix_flatMap {u v : List ℕ} (h : u <+: v) : u.flatMap τ <+: v.flatMap τ := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.flatMap τ, by simp [List.flatMap_append]⟩

lemma gIter_prefix_succ (s : ℕ) (rest : List ℕ) (h : τ s = s :: rest) :
    ∀ k, gIter τ s k <+: gIter τ s (k + 1) := by
  intro k
  induction k with
  | zero =>
    rw [gIter_succ, gIter_zero]
    simp [h]
  | succ k ih =>
    have e1 : gIter τ s (k + 1 + 1) = (gIter τ s (k + 1)).flatMap τ := gIter_succ τ s (k + 1)
    have e2 : gIter τ s (k + 1) = (gIter τ s k).flatMap τ := gIter_succ τ s k
    have := prefix_flatMap τ ih
    rw [← e2] at this
    rw [e1]
    exact this

lemma gIter_prefix_le (s : ℕ) (rest : List ℕ) (h : τ s = s :: rest) {k K : ℕ} (hk : k ≤ K) :
    gIter τ s k <+: gIter τ s K := by
  induction K, hk using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K hk ih => exact ih.trans (gIter_prefix_succ τ s rest h K)

lemma gIter_head (s : ℕ) (rest : List ℕ) (h : τ s = s :: rest) (k : ℕ) :
    ∃ u, gIter τ s k = s :: u := by
  have := gIter_prefix_le τ s rest h (Nat.zero_le k)
  rw [gIter_zero] at this
  obtain ⟨u, hu⟩ := this
  exact ⟨u, hu.symm⟩

lemma len_flatMap_ge (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length) :
    ∀ w : List ℕ, (∀ x ∈ w, x ≤ 1) → w.length ≤ (w.flatMap τ).length := by
  intro w
  induction w with
  | nil => intro _; simp
  | cons a w ih =>
    intro hw
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := hpos a (hw a (by simp))
    have := ih (fun x hx => hw x (by simp [hx]))
    omega

lemma gIter_len (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length)
    (s : ℕ) (hs : s ≤ 1) (rest : List ℕ) (h : τ s = s :: rest) (h2 : 2 ≤ (τ s).length) :
    ∀ k, k + 1 ≤ (gIter τ s k).length := by
  intro k
  induction k with
  | zero => simp [gIter_zero]
  | succ k ih =>
    obtain ⟨u, hu⟩ := gIter_head τ s rest h k
    have hal := gIter_le τ hτle s hs k
    rw [gIter_succ, hu, List.flatMap_cons, List.length_append]
    have hu' : ∀ x ∈ u, x ≤ 1 := fun x hx => hal x (by rw [hu]; simp [hx])
    have := len_flatMap_ge τ hpos u hu'
    rw [hu, List.length_cons] at ih
    omega

lemma getD_prefix {u v : List ℕ} (h : u <+: v) (n : ℕ) (hn : n < u.length) :
    v.getD n 0 = u.getD n 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

lemma gW_agree (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length)
    (s : ℕ) (hs : s ≤ 1) (rest : List ℕ) (h : τ s = s :: rest) (h2 : 2 ≤ (τ s).length)
    (i K : ℕ) (hiK : i ≤ (gIter τ s K).length) :
    gW τ s i = (gIter τ s K).getD (i - 1) 0 := by
  have hl := gIter_len τ hτle hpos s hs rest h h2
  unfold gW
  rcases le_total i K with hik | hki
  · have hp := gIter_prefix_le τ s rest h hik
    have := hl i
    exact (getD_prefix hp (i - 1) (by omega)).symm
  · have hp := gIter_prefix_le τ s rest h hki
    have := hl K
    exact getD_prefix hp (i - 1) (by omega)

lemma count_eq (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length)
    (s : ℕ) (hs : s ≤ 1) (rest : List ℕ) (h : τ s = s :: rest) (h2 : 2 ≤ (τ s).length)
    (t K : ℕ) :
    ∀ m, m ≤ (gIter τ s K).length →
      Nat.count (fun i => 1 ≤ i ∧ gW τ s i = t) (m + 1) = ((gIter τ s K).take m).count t := by
  intro m
  induction m with
  | zero => intro _; simp [Nat.count_succ]
  | succ m ih =>
    intro hm
    rw [Nat.count_succ, ih (by omega)]
    have hag := gW_agree τ hτle hpos s hs rest h h2 (m + 1) K hm
    simp only [Nat.add_sub_cancel] at hag
    have hlt : m < (gIter τ s K).length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hlt, List.count_append]
    simp only [Option.toList_some]
    have hget : (gIter τ s K).getD m 0 = (gIter τ s K)[m] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hget] at hag
    by_cases hx : (gIter τ s K)[m] = t
    · simp [hag, hx]
    · simp [hag, hx]

end Generic

section Generic2
variable (τ : ℕ → List ℕ)

end Generic2

def tau (x : ℕ) : List ℕ := (sigma x).flatMap sigma

lemma hτle : ∀ x, x ≤ 1 → ∀ y ∈ tau x, y ≤ 1 := by
  intro x hx y hy
  interval_cases x <;> simp [tau, sigma] at hy <;> omega

lemma hpos : ∀ x, x ≤ 1 → 1 ≤ (tau x).length := by
  intro x hx; interval_cases x <;> simp [tau, sigma]

lemma hs : tau 1 = 1 :: (tau 1).tail := by
  simp [tau, sigma]

lemma h2 : 2 ≤ (tau 1).length := by simp [tau, sigma]

lemma itF (k : ℕ) : (fun w : List ℕ => w.flatMap sigma)^[2 * k] = (fun w : List ℕ => w.flatMap tau)^[k] := by
  rw [Function.iterate_mul]
  congr 1
  funext w
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id, List.flatMap_assoc]
  rfl

lemma itapp (k : ℕ) (u v : List ℕ) : (fun w : List ℕ => w.flatMap sigma)^[k] (u ++ v) =
    (fun w : List ℕ => w.flatMap sigma)^[k] u ++ (fun w : List ℕ => w.flatMap sigma)^[k] v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, List.flatMap_append, ih]

lemma hfun : (fun i => 1 ≤ i ∧ A285136 i = 1) = (fun i => 1 ≤ i ∧ gW tau 1 i = 1) := by
  funext i
  have hl := gIter_len tau hτle hpos 1 (by norm_num) _ hs h2 i
  have e : (iter (2 * i + 1)) = gIter tau 1 i ++ (fun w : List ℕ => w.flatMap tau)^[i] [0] := by
    have : iter (2 * i + 1) = (fun w : List ℕ => w.flatMap sigma)^[2 * i] [1] ++ (fun w : List ℕ => w.flatMap sigma)^[2 * i] [0] := by
      unfold iter
      rw [Function.iterate_succ_apply, show [0].flatMap sigma = [1] ++ [0] by simp [sigma]]
      exact itapp _ _ _
    rw [this, itF]; rfl
  simp only [A285136, gW, e]
  rw [getD_prefix (⟨_, rfl⟩ : gIter tau 1 i <+: gIter tau 1 i ++ _) (i - 1) (by omega)]

lemma aval : a 1 = 1 := by
  have hp : gW tau 1 1 = 1 := by
    rw [gW_agree tau hτle hpos 1 (by norm_num) _ hs h2 1 1 (by decide +kernel)]
    decide +kernel
  have hc : Nat.count (fun i => 1 ≤ i ∧ gW tau 1 i = 1) 1 = 0 := by
    rw [count_eq tau hτle hpos 1 (by norm_num) _ hs h2 1 1 0 (by decide +kernel)]
    decide +kernel
  have := Nat.nth_count (p := fun i => 1 ≤ i ∧ gW tau 1 i = 1) (n := 1) ⟨by norm_num, hp⟩
  rw [hc] at this
  unfold a
  rw [hfun]
  exact this

end OMA.S_oeis_a285138

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285138.main) := by
  intro h
  have h1 := h 1 (by norm_num)
  rw [OMA.S_oeis_a285138.aval] at h1
  have hr0 : Real.sqrt (3:ℝ) ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have hl0 : (1732/1000:ℝ) < Real.sqrt (3:ℝ) := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have hh0 : Real.sqrt (3:ℝ) < (1733/1000:ℝ) := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  obtain ⟨h3, h4⟩ := h1
  push_cast at h3 h4
  linarith
