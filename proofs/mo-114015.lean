import OMAStatements.S_mo_114015
import Mathlib
-- Credit: @pankajarm
-- ID: mo-114015
-- UTC: 2026-12-22T20:17:11Z
-- Local statement commit: dd47db77a65d4d2d1896695635c7600c7d580758
-- SHA: ddf62d31253eb7f724a72a98cc0edf1c7c5f250f
-- Model: GPT-6

open Finset OMA.S_mo_114015

theorem OMA.solution : type_of% @OMA.S_mo_114015.main := by
  intro m f x hx
  let W (y : ℕ → ℚ) (s : Finset ℕ) (k : ℕ) :=
    f (y k) / ∏ j ∈ s.erase k, (y k - y j)
  let D (y : ℕ → ℚ) (s : Finset ℕ) := ∑ k ∈ s, W y s k
  have addW (y : ℕ → ℚ) (s : Finset ℕ) (i k : ℕ) (hi : i ∉ s) (hk : i ≠ k) :
      W y (insert i s) k = W y s k / (y k - y i) := by
    unfold W
    rw [erase_insert_of_ne hk, prod_insert (fun h => hi (mem_of_mem_erase h)),
      mul_comm, div_mul_eq_div_div]
  have splitD (y : ℕ → ℚ) (s : Finset ℕ) (i : ℕ) (hi : i ∉ s) :
      D y (insert i s) = W y s i + ∑ k ∈ s, W y s k / (y k - y i) := by
    unfold D
    rw [sum_insert hi]
    congr 1
    · simp [W, hi]
    · exact sum_congr rfl fun k hk => addW y s i k hi (by rintro rfl; contradiction)
  have aux (n i : ℕ) (y : ℕ → ℚ) (e : i + n = m)
      (hy : Set.InjOn y (Icc i m : Finset ℕ)) :
      (List.range' i n).foldr (fun j G => divDiff j G) (fun z => f (z m)) y =
        (-1)^n * D y (Icc i m) := by
    induction n generalizing i y with
    | zero =>
      simp only [Nat.add_zero] at e
      subst i
      simp [D, W]
    | succ n ih =>
      let b := i + 1
      let s := Icc (b+1) m
      have hb : b ∉ s := by simp [s]
      have hi : i ∉ s := by simp [s, b]
      have hib : i ≠ b := by unfold b; omega
      have hbi : b ≤ m := by unfold b; omega
      have h1 : Icc i m = insert i (insert b s) := by
        ext k
        simp only [s, b, mem_Icc, mem_insert]
        omega
      have h2 : Icc b m = insert b s := by
        ext k
        simp only [s, mem_Icc, mem_insert]
        omega
      let z := y ∘ Equiv.swap i b
      have zb : z b = y i := by simp [z]
      have zs (k : ℕ) (hk : k ∈ s) : z k = y k := by
        obtain ⟨hl, _⟩ := mem_Icc.mp hk
        exact congrArg y (Equiv.swap_apply_of_ne_of_ne (by unfold b at *; omega) (by omega))
      have sub (k : ℕ) (hk : k ∈ Icc b m) : k ∈ Icc i m :=
        mem_Icc.mpr ⟨le_trans (Nat.le_succ i) (mem_Icc.mp hk).1, (mem_Icc.mp hk).2⟩
      have hz : Set.InjOn z (Icc b m : Finset ℕ) := by
        have maps (k : ℕ) (hk : k ∈ Icc b m) : Equiv.swap i b k ∈ Icc i m := by
          by_cases h : k = b
          · subst k
            simp [h1]
          · rw [Equiv.swap_apply_of_ne_of_ne _ h]
            · exact sub k hk
            · have := (mem_Icc.mp hk).1
              unfold b at this
              omega
        exact fun a ha c hc h => (Equiv.swap i b).injective (hy (maps a ha) (maps c hc) h)
      have wz (k l : ℕ) (h : z k = y l) (hk : k ∈ s ∧ l = k ∨ k ∉ s ∧ l ∉ s) :
          W z s k = W y s l := by
        have he : s.erase k = s.erase l := by
          rcases hk with ⟨_, rfl⟩ | ⟨hk, hl⟩
          · rfl
          · simp [hk, hl]
        unfold W
        rw [h, he]
        exact congrArg (fun t => f (y l) / t) (prod_congr rfl fun j hj => by
          rw [zs j (mem_of_mem_erase hj)])
      have dz : D z (insert b s) = D y (insert i s) := by
        rw [splitD _ _ _ hb, splitD _ _ _ hi, wz b i zb (.inr ⟨hb, hi⟩), zb]
        congr 1
        exact sum_congr rfl fun k hk => by rw [wz k k (zs k hk) (.inl ⟨hk,rfl⟩), zs k hk]
      have yi : i ∈ Icc i m := mem_Icc.mpr ⟨le_rfl, by omega⟩
      have yb : b ∈ Icc i m := mem_Icc.mpr ⟨Nat.le_succ _, hbi⟩
      have ab := sub_ne_zero.mpr (hy.ne yi yb hib)
      have ba := sub_ne_zero.mpr (hy.ne yb yi hib.symm)
      have hin : i ∉ insert b s := by simp [hib, hi]
      have key : D y (insert b s) - D y (insert i s) =
          -(y i - y b) * D y (insert i (insert b s)) := by
        rw [splitD _ _ _ hin, addW _ _ _ _ hb hib.symm, sum_insert hb,
          splitD _ _ _ hb, splitD _ _ _ hi, mul_add, mul_add,
          show ∀ a b c d : ℚ, a + b - (c + d) = -c + (a + (b-d)) from
            fun a b c d => by ring, ← sum_sub_distrib, mul_sum]
        congr 1
        · field_simp
        congr 1
        · have wb : W y (insert b s) b = W y s b := by simp [W, hb]
          rw [wb]
          field_simp
          ring
        apply sum_congr rfl
        intro k hk
        have bk : b ≠ k := by rintro rfl; contradiction
        have ik : i ≠ k := by rintro rfl; contradiction
        have yk : k ∈ Icc i m := by rw [h1]; simp [hk]
        have kb := sub_ne_zero.mpr (hy.ne yk yb bk.symm)
        have ki := sub_ne_zero.mpr (hy.ne yk yi ik.symm)
        rw [addW _ _ _ _ hb bk]
        field_simp
        ring
      rw [List.range'_succ, List.foldr_cons, divDiff]
      have en : b + n = m := by unfold b; omega
      rw [ih b y en (fun a ha c hc => hy (sub a ha) (sub c hc)), ih b z en hz,
        h2, dz, ← mul_sub, key, h1, pow_succ]
      change _ / (y i - y b) = _
      field_simp
  have hr : Icc 0 m = range (m+1) := by ext; simp
  unfold coxeterOp
  rw [List.range_eq_range', aux m 0 x (by omega) (by rwa [hr]), hr]

