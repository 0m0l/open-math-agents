import OMAStatements.S_mo_362628
import Mathlib

namespace OMA_H_S

def f (n : ℕ) : ℚ := 1 - 1 / (n : ℚ)

def S (s : Multiset ℕ) : ℚ := (s.map f).sum

lemma S_cons (a : ℕ) (s : Multiset ℕ) : S (a ::ₘ s) = f a + S s := by simp [S]
lemma S_zero : S 0 = 0 := by simp [S]

lemma f_ge (a : ℕ) (h : 2 ≤ a) : 1/2 ≤ f a := by
  have : (2:ℚ) ≤ a := by exact_mod_cast h
  have : 1 / (a:ℚ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) this
  unfold f; linarith

lemma f_mono (a b : ℕ) (h : 1 ≤ a) (hb : a ≤ b) : f a ≤ f b := by
  have h1 : (0:ℚ) < a := by exact_mod_cast h
  have : 1 / (b:ℚ) ≤ 1/a := one_div_le_one_div_of_le h1 (by exact_mod_cast hb)
  unfold f; linarith

lemma f_lt (a : ℕ) (h : 2 ≤ a) : f a < 1 := by
  have : (0:ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have : 0 < 1 / (a:ℚ) := by positivity
  unfold f; linarith

lemma S_ge (s : Multiset ℕ) (h : ∀ n ∈ s, 2 ≤ n) : (s.card : ℚ)/2 ≤ S s := by
  induction s using Multiset.induction with
  | empty => simp [S_zero]
  | cons a s ih =>
    have h1 := f_ge a (h a (Multiset.mem_cons_self _ _))
    have h2 := ih (fun n hn => h n (Multiset.mem_cons_of_mem hn))
    rw [S_cons, Multiset.card_cons]; push_cast; linarith

lemma three (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (f a + f b + f c < 2 → (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3 ∧ (c = 3 ∨ c = 4 ∨ c = 5))) ∧
    (f a + f b + f c = 2 → (a = 3 ∧ b = 3 ∧ c = 3) ∨ (a = 2 ∧ b = 4 ∧ c = 4) ∨ (a = 2 ∧ b = 3 ∧ c = 6)) := by
  have f2 : f 2 = 1/2 := by norm_num [f]
  have f3 : f 3 = 2/3 := by norm_num [f]
  have f4 : f 4 = 3/4 := by norm_num [f]
  have f5 : f 5 = 4/5 := by norm_num [f]
  have f6 : f 6 = 5/6 := by norm_num [f]
  have f7 : f 7 = 6/7 := by norm_num [f]
  have inj : ∀ x, 1 ≤ x → ∀ y, 1 ≤ y → f x = f y → x = y := by
    intro x hx y hy h
    have : (1:ℚ)/x = 1/y := by unfold f at h; linarith
    rw [one_div, one_div, inv_inj] at this
    exact_mod_cast this
  have key : a = 2 ∨ a = 3 ∨ 4 ≤ a := by omega
  rcases key with rfl | rfl | h4
  · have key : b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b := by omega
    rcases key with rfl | rfl | rfl | h5
    · have := f_ge c (by omega)
      constructor
      · intro _; left; exact ⟨rfl, rfl⟩
      · intro h; have := f_lt c (by omega); rw [f2] at h; linarith
    · have key : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ 7 ≤ c := by omega
      rcases key with rfl | rfl | rfl | rfl | h7
      · norm_num [f]
      · norm_num [f]
      · norm_num [f]
      · norm_num [f]
      · have := f_mono 7 c (by norm_num) h7
        constructor <;> intro h <;> rw [f2, f3] at * <;> linarith
    · have := f_mono 4 c (by norm_num) hbc
      constructor
      · intro h; rw [f2, f4] at *; linarith
      · intro h
        have : f c = f 4 := by rw [f2, f4] at *; linarith
        have := inj c (by omega) 4 (by norm_num) this
        right; left; exact ⟨rfl, rfl, this⟩
    · have := f_mono 5 b (by norm_num) h5
      have := f_mono 5 c (by norm_num) (by omega)
      constructor <;> intro h <;> rw [f2, f5] at * <;> linarith
  · have := f_mono 3 b (by norm_num) hab
    have := f_mono 3 c (by norm_num) (by omega)
    constructor
    · intro h; rw [f3] at *; linarith
    · intro h
      have hb : f b = f 3 := by rw [f3] at *; linarith
      have hc : f c = f 3 := by rw [f3] at *; linarith
      left; exact ⟨rfl, inj b (by omega) 3 (by norm_num) hb, inj c (by omega) 3 (by norm_num) hc⟩
  · have := f_mono 4 a (by norm_num) h4
    have := f_mono 4 b (by norm_num) (by omega)
    have := f_mono 4 c (by norm_num) (by omega)
    constructor <;> intro h <;> rw [f4] at * <;> linarith

lemma sorted (s : Multiset ℕ) : ∃ l : List ℕ, l.Pairwise (· ≤ ·) ∧ s = (l : Multiset ℕ) :=
  ⟨s.sort (· ≤ ·), Multiset.pairwise_sort _ _, (Multiset.sort_eq _ _).symm⟩

lemma cls (s : Multiset ℕ) (h : ∀ n ∈ s, 2 ≤ n) :
    (S s < 2 → s = 0 ∨ (∃ n, s = {n}) ∨ (∃ m n, s = {m, n}) ∨ (∃ n, s = {2, 2, n}) ∨
        s = {2, 3, 3} ∨ s = {2, 3, 4} ∨ s = {2, 3, 5}) ∧
    (S s = 2 → s = {2, 2, 2, 2} ∨ s = {3, 3, 3} ∨ s = {2, 4, 4} ∨ s = {2, 3, 6}) := by
  have hc := S_ge s h
  obtain ⟨l, hl, rfl⟩ := sorted s
  match l, hl, h, hc with
  | [], _, _, _ => simp [S_zero]
  | [a], _, h, _ =>
    refine ⟨fun _ => Or.inr (Or.inl ⟨a, rfl⟩), fun e => ?_⟩
    have := f_lt a (h a (by simp))
    simp [S] at e; linarith
  | [a, b], _, h, _ =>
    refine ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)), fun e => ?_⟩
    have := f_lt a (h a (by simp))
    have := f_lt b (h b (by simp))
    simp [S] at e; linarith
  | [a, b, c], hl, h, _ =>
    simp at hl
    have t := three a b c (h a (by simp)) hl.1.1 hl.2
    have e : S (([a,b,c] : List ℕ) : Multiset ℕ) = f a + f b + f c := by simp [S, add_assoc]
    rw [e]
    constructor
    · intro x
      rcases t.1 x with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl | rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · intro x
      rcases t.2 x with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  | a :: b :: c :: d :: t, hl, h, hc =>
    have ha := f_ge a (h a (by simp))
    have hb := f_ge b (h b (by simp))
    have hc' := f_ge c (h c (by simp))
    have hd := f_ge d (h d (by simp))
    have ht := S_ge (t : Multiset ℕ) (fun n hn => h n (by simp at hn; simp [hn]))
    have e : S ((a :: b :: c :: d :: t : List ℕ) : Multiset ℕ) = f a + f b + f c + f d + S t := by
      simp [S, add_assoc]
    rw [e]
    have ht0 : (0:ℚ) ≤ S t := le_trans (by positivity) ht
    constructor
    · intro x; linarith
    · intro x
      have h0 : S t = 0 := by linarith
      have : t = [] := by
        rw [h0] at ht
        have : (t.length : ℚ) ≤ 0 := by simp at ht; linarith
        have : t.length = 0 := by exact_mod_cast le_antisymm this (by positivity)
        exact List.length_eq_zero_iff.mp this
      subst this
      have two : ∀ x, 2 ≤ x → f x = 1/2 → x = 2 := by
        intro x hx e
        have : (1:ℚ)/x = 1/2 := by unfold f at e; linarith
        rw [one_div, one_div, inv_inj] at this
        exact_mod_cast this
      have := two a (h a (by simp)) (by linarith)
      have := two b (h b (by simp)) (by linarith)
      have := two c (h c (by simp)) (by linarith)
      have := two d (h d (by simp)) (by linarith)
      subst_vars
      exact Or.inl rfl

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_362628.main := by
  intro g s h
  have e : OMA.S_mo_362628.orbEulerChar g s = 2 - 2 * g - S s := rfl
  rw [e]
  have c := cls s h
  have s0 : (0:ℚ) ≤ S s := le_trans (by positivity) (S_ge s h)
  constructor
  · constructor
    · intro x
      have : g = 0 := by
        by_contra hg
        have : (1:ℚ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
        linarith
      subst this
      exact ⟨rfl, c.1 (by simp at x; linarith)⟩
    · rintro ⟨rfl, x⟩
      rcases x with rfl | ⟨n, rfl⟩ | ⟨m, n, rfl⟩ | ⟨n, rfl⟩ | rfl | rfl | rfl
      · norm_num [S]
      · have := f_lt n (h n (by simp))
        simp [S]; linarith
      · have := f_lt m (h m (by simp))
        have := f_lt n (h n (by simp))
        simp [S]; linarith
      · have := f_lt n (h n (by simp))
        have f2 : f 2 = 1/2 := by norm_num [f]
        simp [S, f2]; linarith
      all_goals norm_num [S, f]
  · constructor
    · intro x
      have : g = 0 ∨ g = 1 := by
        by_contra hg
        have : (2:ℚ) ≤ g := by exact_mod_cast (by omega : 2 ≤ g)
        linarith
      rcases this with rfl | rfl
      · exact Or.inr ⟨rfl, c.2 (by simp at x; linarith)⟩
      · left
        refine ⟨rfl, ?_⟩
        have := S_ge s h
        simp at x
        have : (s.card : ℚ) ≤ 0 := by linarith
        have : s.card = 0 := by exact_mod_cast le_antisymm this (by positivity)
        exact Multiset.card_eq_zero.mp this
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩)
      all_goals norm_num [S, f]
