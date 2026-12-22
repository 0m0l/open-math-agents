import OMAStatements.S_oeis_a343052
import Mathlib.Tactic

-- Problem: A343052: Table read by ascending antidiagonals: T(k, n) is the minimum vertex sum in a perimeter-magic k-gon of order n.
-- Upstream: formal-conjectures statements/oeis-a343052.lean:0 (declaration OMA.S_oeis_a343052.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a343052

lemma two_mul_sum_ge (n : ℕ) : ∀ s : Finset ℕ, s.card = n → (∀ x ∈ s, 1 ≤ x) →
    n * (n + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction n with
  | zero => intro s _ _; simp
  | succ n ih =>
    intro s hc hp
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hm := s.max'_mem hne
    have hsub : s ⊆ Finset.Icc 1 (s.max' hne) := fun x hx =>
      Finset.mem_Icc.mpr ⟨hp x hx, s.le_max' x hx⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc, hc] at hle
    have h1 := ih (s.erase (s.max' hne)) (by rw [Finset.card_erase_of_mem hm, hc]; rfl)
      (fun x hx => hp x (Finset.mem_of_mem_erase hx))
    have h2 := Finset.add_sum_erase s (fun x => x) hm
    have h3 : n + 1 ≤ s.max' hne := by omega
    nlinarith

lemma sum_Icc_two (n : ℕ) : 2 * ∑ x ∈ Finset.Icc 1 n, x = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma magic_sum {k : ℕ} {v m : Fin k → ℕ} (hi : Function.Injective (Sum.elim v m))
    (hr : ∀ x, Sum.elim v m x ∈ Finset.Icc 1 (2 * k)) (S : ℕ)
    (hS : ∀ i, v i + m i + v (finRotate k i) = S) :
    ∑ i, v i + k * (2 * k + 1) = k * S := by
  have himg : Finset.univ.image (Sum.elim v m) = Finset.Icc 1 (2 * k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact hr x
    · rw [Finset.card_image_of_injective _ hi]
      simp; omega
  have h1 : ∑ x, Sum.elim v m x = ∑ y ∈ Finset.Icc 1 (2 * k), y := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => hi h)]
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  have h2 := sum_Icc_two (2 * k)
  have h3 : ∑ i, v (finRotate k i) = ∑ i, v i := Equiv.sum_comp (finRotate k) v
  have h4 : ∑ i, (v i + m i + v (finRotate k i)) = k * S := by
    rw [Finset.sum_congr rfl (fun i _ => hS i)]; simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3] at h4
  nlinarith

lemma lower {k : ℕ} {v m : Fin k → ℕ} (h : IsMagic k v m) : k * (k / 2 + 1) ≤ ∑ i, v i := by
  obtain ⟨hi, hr, S, hS⟩ := h
  have h1 := magic_sum hi hr S hS
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hv : Function.Injective v := fun a b hab => Sum.inl_injective (hi (by simpa using hab))
  have h2 := two_mul_sum_ge k (Finset.univ.image v)
    (by rw [Finset.card_image_of_injective _ hv]; simp)
    (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have := hr (Sum.inl i)
      simp at this; omega)
  rw [Finset.sum_image (fun a _ b _ h => hv h)] at h2
  have h3 : k * (k + 1 + 2 * (2 * k + 1)) ≤ k * (2 * S) := by nlinarith
  have h4 := Nat.le_of_mul_le_mul_left h3 hk
  have h5 : 2 * k + 1 + (k / 2 + 1) ≤ S := by omega
  have h6 := Nat.mul_le_mul_left k h5
  nlinarith

/-- A labelling given by `f` (vertices) and `g` (side sums) on indices. -/
lemma upper (k S : ℕ) (f g : ℕ → ℕ) (hk : 0 < k) (hS : S = 2 * k + 1 + (k / 2 + 1))
    (hf : ∀ i < k, 1 ≤ f i ∧ f i ≤ 2 * k) (hg : ∀ i < k, g i < S ∧ S ≤ g i + 2 * k)
    (hff : ∀ i < k, ∀ j < k, f i = f j → i = j) (hgg : ∀ i < k, ∀ j < k, g i = g j → i = j)
    (hfg : ∀ i < k, ∀ j < k, f i + g j ≠ S)
    (hn : ∀ i, i + 1 < k → g i = f i + f (i + 1)) (hl : g (k - 1) = f (k - 1) + f 0) :
    ∃ v m : Fin k → ℕ, IsMagic k v m ∧ ∑ i, v i = k * (k / 2 + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hi : Function.Injective (Sum.elim (fun i : Fin (n+1) => f i) (fun i : Fin (n+1) => S - g i)) := by
    rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (Fin.ext (hff a a.2 b b.2 h))
    · have := hfg a a.2 b b.2; have := hg b b.2; omega
    · have := hfg b b.2 a a.2; have := hg a a.2; omega
    · have h1 := hg a a.2; have h2 := hg b b.2
      exact congrArg _ (Fin.ext (hgg a a.2 b b.2 (by omega)))
  have hr : ∀ x, Sum.elim (fun i : Fin (n+1) => f i) (fun i : Fin (n+1) => S - g i) x
      ∈ Finset.Icc 1 (2 * (n + 1)) := by
    rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.mem_Icc]
    · exact hf a a.2
    · have := hg a a.2; omega
  have hs : ∀ i : Fin (n+1), f i + (S - g i) + f ((finRotate (n+1) i : Fin (n+1)) : ℕ) = S := by
    intro i
    have h1 := hg i i.2
    have h2 : g i = f i + f ((finRotate (n+1) i : Fin (n+1)) : ℕ) := by
      rw [coe_finRotate]
      split_ifs with h
      · subst h; simpa using hl
      · exact hn i (by have := i.2; have : (i : ℕ) ≠ n := fun e => h (Fin.ext (by simpa using e)); omega)
    omega
  refine ⟨_, _, ⟨hi, hr, S, hs⟩, ?_⟩
  have := magic_sum hi hr S hs
  rw [hS] at this
  have e := mul_add (n + 1) (2 * (n + 1) + 1) ((n + 1) / 2 + 1)
  omega

lemma ex0 (t : ℕ) (ht : 1 ≤ t) :
    ∃ v m : Fin (4 * t) → ℕ, IsMagic (4 * t) v m ∧ ∑ i, v i = 4 * t * (4 * t / 2 + 1) := by
  refine upper _ (10 * t + 2)
    (fun i => if i % 2 = 0 then
        (if i / 2 < t then t + 2 + i / 2 else if i / 2 = t then 6 * t else t + 1 + i / 2)
      else (if i / 2 + 1 < t then 3 * t + 1 + i / 2 else i / 2 + 2 - t))
    (fun i => if i + 2 < 2 * t then 4 * t + 3 + i else if i + 2 = 2 * t then 2 * t + 2
      else if i + 1 = 2 * t then 6 * t + 1 else if i = 2 * t then 6 * t + 2
      else if i + 1 = 4 * t then 2 * t + 3 else i + 3)
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; split_ifs <;> omega
  · intro i hi; split_ifs <;> omega
  · intro i hi j hj h; split_ifs at h <;> omega
  · intro i hi j hj h; split_ifs at h <;> omega
  · intro i hi j hj; split_ifs <;> omega
  · intro i hi; rcases Nat.mod_two_eq_zero_or_one i with h | h <;> split_ifs <;> omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    omega

lemma ex2 (t : ℕ) (ht : 1 ≤ t) :
    ∃ v m : Fin (4 * t + 2) → ℕ, IsMagic (4 * t + 2) v m ∧
      ∑ i, v i = (4 * t + 2) * ((4 * t + 2) / 2 + 1) := by
  refine upper _ (10 * t + 7)
    (fun i => if i % 2 = 0 then (if i / 2 ≤ t then i / 2 + 1 else 2 * t + 2 + i / 2)
      else (if i / 2 < t then 2 * t + 3 + i / 2 else if i / 2 < 2 * t then i / 2 + 2 else 4 * t + 3))
    (fun i => if i = 2 * t then 2 * t + 3 else if i < 4 * t then i + 2 * t + 4
      else if i = 4 * t then 8 * t + 5 else 4 * t + 4)
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; split_ifs <;> omega
  · intro i hi; split_ifs <;> omega
  · intro i hi j hj h; split_ifs at h <;> omega
  · intro i hi j hj h; split_ifs at h <;> omega
  · intro i hi j hj; split_ifs <;> omega
  · intro i hi; split_ifs <;> omega
  · split_ifs <;> omega

lemma ex1 (r : ℕ) (hr : 1 ≤ r) :
    ∃ v m : Fin (2 * r + 1) → ℕ, IsMagic (2 * r + 1) v m ∧
      ∑ i, v i = (2 * r + 1) * ((2 * r + 1) / 2 + 1) := by
  refine upper _ (5 * r + 4)
    (fun i => if i % 2 = 0 then i / 2 + 1 else i / 2 + r + 2)
    (fun i => if i < 2 * r then i + r + 3 else r + 2)
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; split_ifs <;> omega
  · intro i hi; split_ifs <;> omega
  · intro i hi j hj h; split_ifs at h <;> omega
  · intro i hi j hj h; split_ifs at h <;> omega
  · intro i hi j hj; split_ifs <;> omega
  · intro i hi; split_ifs <;> omega
  · split_ifs <;> omega

lemma exists_magic (k : ℕ) (hk : 3 ≤ k) :
    ∃ v m : Fin k → ℕ, IsMagic k v m ∧ ∑ i, v i = k * (k / 2 + 1) := by
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 2 ∨ k % 2 = 1) with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, k = 4 * t := ⟨k / 4, by omega⟩
    exact ex0 t (by omega)
  · obtain ⟨t, rfl⟩ : ∃ t, k = 4 * t + 2 := ⟨k / 4, by omega⟩
    exact ex2 t (by omega)
  · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
    exact ex1 r (by omega)

lemma T3_eq (k : ℕ) (hk : 3 ≤ k) : T3 k = k * (k / 2 + 1) := by
  obtain ⟨v, m, h, hs⟩ := exists_magic k hk
  apply le_antisymm
  · exact Nat.sInf_le ⟨v, m, h, hs⟩
  · obtain ⟨v', m', h', hs'⟩ := Nat.sInf_mem
      (s := {s : ℕ | ∃ v m : Fin k → ℕ, IsMagic k v m ∧ ∑ i, v i = s}) ⟨_, v, m, h, hs⟩
    unfold T3
    rw [← hs']
    exact lower h'

/-- The explicit rows of Rule 54. -/
lemma gen_eq (t : ℕ) (x : ℤ) : gen t x = true ↔
    (-(t : ℤ) ≤ x ∧ x ≤ t ∧ (if t % 2 = 0 then (x + t) % 4 = 0 else (x + t) % 4 ≠ 3)) := by
  induction t generalizing x with
  | zero => simp [gen]; omega
  | succ t ih =>
    have e : gen (t + 1) x = xor (gen t (x - 1) || gen t (x + 1)) (gen t x) := rfl
    have key : gen (t + 1) x = true ↔
        ¬ ((gen t (x - 1) = true ∨ gen t (x + 1) = true) ↔ gen t x = true) := by
      rw [e]
      cases gen t (x - 1) <;> cases gen t (x + 1) <;> cases gen t x <;> simp
    rw [key, ih, ih, ih]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h' : (t + 1) % 2 = 1 := by omega
      simp only [h, h']
      push_cast
      simp
      omega
    · have h' : (t + 1) % 2 = 0 := by omega
      simp only [h, h']
      push_cast
      simp
      omega

lemma row_card (t : ℕ) :
    ((Finset.Icc (-(t : ℤ)) t).filter fun x => gen t x = true).card =
      if t % 2 = 0 then t / 2 + 1 else 3 * (t / 2 + 1) := by
  split_ifs with h
  · have : ((Finset.Icc (-(t : ℤ)) t).filter fun x => gen t x = true) =
        (Finset.range (t / 2 + 1)).image (fun j : ℕ => -(t : ℤ) + 4 * j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, gen_eq, h, if_true, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨_, h1, h2, h3⟩
        exact ⟨((x + t) / 4).toNat, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [this, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    simp only at hab; omega
  · have : ((Finset.Icc (-(t : ℤ)) t).filter fun x => gen t x = true) =
        (Finset.range (3 * (t / 2 + 1))).image (fun j : ℕ => -(t : ℤ) + ((j + j / 3 : ℕ) : ℤ)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, gen_eq, h, if_false, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨_, h1, h2, h3⟩
        exact ⟨(x + t).toNat - (x + t).toNat / 4, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [this, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    simp only at hab; omega

lemma A_eq (n : ℕ) : A265225 n = (n + 1) * ((n + 1) / 2 + 1) := by
  induction n with
  | zero => unfold A265225; rw [Finset.sum_range_one, row_card]; rfl
  | succ n ih =>
    have : A265225 (n + 1) = A265225 n + (if (n + 1) % 2 = 0 then (n + 1) / 2 + 1
        else 3 * ((n + 1) / 2 + 1)) := by
      unfold A265225
      rw [Finset.sum_range_succ, row_card]
    rw [this, ih]
    rcases Nat.even_or_odd' n with ⟨s, rfl | rfl⟩
    · rw [if_neg (by omega), show (2 * s + 1) / 2 = s by omega,
        show (2 * s + 1 + 1) / 2 = s + 1 by omega]
      ring
    · rw [if_pos (by omega), show (2 * s + 1 + 1) / 2 = s + 1 by omega,
        show (2 * s + 1 + 1 + 1) / 2 = s + 1 by omega]
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a343052.main := by
  intro k hk
  rw [T3_eq k hk, A_eq, Nat.sub_add_cancel (by omega)]
