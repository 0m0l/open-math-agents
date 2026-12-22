import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2

-- Credit: @qwe75983

/-!
Reflect in the midpoint of the common sum. In centered coordinates the two
linear and four cubic monomials are odd. Five vanishing conditions suffice
even if the center itself contributes one of the nine ordered pairs.
-/

namespace OMA.P_Green69_green_69_variants_elekes_szabo_R1_H2_R2_H1

open Finset MvPolynomial Green69
open scoped Classical

private abbrev Point := ℝ × ℝ

private noncomputable def pairs (A : Finset Point) (z : Point) :=
  (A ×ˢ A).filter fun p => p.1 + p.2 = z

/-- Remove a reflected pair at a time. If only a diagonal pair remains,
the center is an automatic zero and the last condition can go anywhere. -/
private lemma select_points (z : Point) (k : ℕ) (A : Finset Point)
    (ha : 2 * k ≤ #A) (hp : 2 * k ≤ #(pairs A z) + 1) :
    ∃ S ⊆ A, #S = 2 * k ∧ ∃ T : Finset Point, #T ≤ k ∧
      ∀ x ∈ S, x + x = z ∨ x ∈ T ∨ ∃ y ∈ T, x + y = z := by
  induction k generalizing A with
  | zero => exact ⟨∅, empty_subset _, by simp, ∅, by simp, by simp⟩
  | succ k ih =>
    by_cases h : ∃ p ∈ pairs A z, p.1 ≠ p.2
    · obtain ⟨⟨x,y⟩, hm, hne⟩ := h
      change x ≠ y at hne
      simp only [pairs, mem_filter, mem_product] at hm
      obtain ⟨⟨hx,hy⟩, he⟩ := hm
      let B := (A.erase x).erase y
      have hb : 2 * k ≤ #B := by
        have hy' : y ∈ A.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
        rw [show B = (A.erase x).erase y from rfl,
          card_erase_of_mem hy', card_erase_of_mem hx]
        omega
      have hs : pairs A z ⊆ insert (x,y) (insert (y,x) (pairs B z)) := by
        rintro ⟨a,b⟩ hab
        simp only [pairs, mem_filter, mem_product] at hab
        obtain ⟨⟨ha',hb'⟩, e⟩ := hab
        have eq : a + b = x + y := e.trans he.symm
        simp only [mem_insert, Prod.mk.injEq, pairs, mem_filter, mem_product, B, mem_erase]
        by_cases ax : a = x
        · exact Or.inl ⟨ax, add_left_cancel (ax ▸ eq : x + b = x + y)⟩
        by_cases ay : a = y
        · exact Or.inr (Or.inl ⟨ay, add_left_cancel
            ((ay ▸ eq : y + b = x + y).trans (add_comm x y))⟩)
        have bx : b ≠ x := fun bx => ay (add_right_cancel
          ((bx ▸ eq : a + x = x + y).trans (add_comm x y)))
        have by' : b ≠ y := fun by' => ax (add_right_cancel (by' ▸ eq : a + y = x + y))
        exact Or.inr (Or.inr ⟨⟨⟨ay,ax,ha'⟩,by',bx,hb'⟩,e⟩)
      have hp' : 2 * k ≤ #(pairs B z) + 1 := by
        have h₁ := (card_le_card hs).trans (card_insert_le _ _)
        have h₂ := card_insert_le (y,x) (pairs B z)
        omega
      obtain ⟨S,hS,hc,T,ht,hcover⟩ := ih B hb hp'
      have sub : S ⊆ A := hS.trans ((erase_subset _ _).trans (erase_subset _ _))
      have nx : x ∉ S := fun h => (mem_erase.mp (mem_erase.mp (hS h)).2).1 rfl
      have ny : y ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
      refine ⟨insert x (insert y S), insert_subset hx (insert_subset hy sub), ?_,
        insert x T, (card_insert_le _ _).trans (Nat.succ_le_succ ht), ?_⟩
      · rw [card_insert_of_notMem (by simp [hne, nx]), card_insert_of_notMem ny, hc]
        omega
      intro a ha'
      rcases mem_insert.mp ha' with rfl | h
      · exact Or.inr (Or.inl (mem_insert_self _ _))
      rcases mem_insert.mp h with rfl | h
      · exact Or.inr (Or.inr ⟨x, mem_insert_self _ _, (add_comm _ _).trans he⟩)
      rcases hcover a h with e | m | ⟨b,mb,e⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl (mem_insert_of_mem m))
      · exact Or.inr (Or.inr ⟨b,mem_insert_of_mem mb,e⟩)
    · push Not at h
      have small : #(pairs A z) ≤ 1 := by
        apply card_le_one.mpr
        rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd
        have e : a = b := h _ hab
        have f : c = d := h _ hcd
        subst b d
        have eq : a + a = c + c :=
          (mem_filter.mp hab).2.trans (mem_filter.mp hcd).2.symm
        have ac : a = c := by
          apply Prod.ext
          · have u := congrArg Prod.fst eq
            simp only [Prod.fst_add] at u
            linarith
          · have u := congrArg Prod.snd eq
            simp only [Prod.snd_add] at u
            linarith
        rw [ac]
      obtain ⟨⟨x,y⟩, hxy⟩ := card_pos.mp (show 0 < #(pairs A z) by omega)
      have e : x = y := h _ hxy
      subst y
      simp only [pairs, mem_filter, mem_product] at hxy
      obtain ⟨b,hb,ne⟩ := exists_mem_ne (show 1 < #A by omega) x
      have hk : k = 0 := by omega
      subst k
      refine ⟨{b,x}, insert_subset hb (singleton_subset_iff.mpr hxy.1.1), by simp [ne], {b}, by simp, ?_⟩
      intro a ha'
      simp only [mem_insert, mem_singleton] at ha'
      rcases ha' with rfl | rfl
      · exact Or.inr (Or.inl (mem_singleton_self _))
      · exact Or.inl hxy.2

private noncomputable def value (v : Fin 6 → ℝ) (x y : ℝ) : ℝ :=
  v 0 * x + v 1 * y + v 2 * x ^ 3 + v 3 * (x ^ 2 * y) +
    v 4 * (x * y ^ 2) + v 5 * y ^ 3

private lemma detect {v : Fin 6 → ℝ} (h : ∀ x y, value v x y = 0) : v = 0 := by
  have h₁ := h 1 0
  have h₂ := h 2 0
  have h₃ := h 0 1
  have h₄ := h 0 2
  have h₅ := h 1 1
  have h₆ := h 1 (-1)
  norm_num [value] at h₁ h₂ h₃ h₄ h₅ h₆
  funext i
  fin_cases i
  · change v 0 = 0
    linarith
  · change v 1 = 0
    linarith
  · change v 2 = 0
    linarith
  · change v 3 = 0
    linarith
  · change v 4 = 0
    linarith
  · change v 5 = 0
    linarith

private lemma odd_cubic (T : Finset Point) (ht : #T ≤ 5) (z : Point) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
      (∀ p ∈ T, eval ![p.1, p.2] F = 0) ∧
      ∀ p q : Point, p + q = z → eval ![p.1,p.2] F = -eval ![q.1,q.2] F := by
  let L : (Fin 6 → ℝ) →ₗ[ℝ] (↥T → ℝ) :=
    { toFun := fun v p => value v (p.val.1 - z.1 / 2) (p.val.2 - z.2 / 2)
      map_add' := by intros; funext p; simp only [value, Pi.add_apply]; ring
      map_smul' := by intros; funext p; simp [value]; ring }
  have hk : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using (show #T < 6 by omega)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let x : MvPolynomial (Fin 2) ℝ := X 0 - C (z.1 / 2)
  let y : MvPolynomial (Fin 2) ℝ := X 1 - C (z.2 / 2)
  let F := C (v 0) * x + C (v 1) * y + C (v 2) * x ^ 3 + C (v 3) * (x ^ 2 * y) +
    C (v 4) * (x * y ^ 2) + C (v 5) * y ^ 3
  have ev (a b : ℝ) : eval ![a,b] F = value v (a - z.1 / 2) (b - z.2 / 2) := by
    simp [F,x,y,value]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro hf
    apply hne
    apply detect
    intro a b
    simpa [hf] using (ev (a + z.1 / 2) (b + z.2 / 2)).symm
  · have hx : x.totalDegree ≤ 1 := (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    have hy : y.totalDegree ≤ 1 := (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    unfold F
    repeat' apply (totalDegree_add _ _).trans <;> apply max_le
    all_goals
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
    · omega
    · omega
    · have := totalDegree_pow x 3
      omega
    · have := totalDegree_pow x 2
      apply (totalDegree_mul _ _).trans
      omega
    · have := totalDegree_pow y 2
      apply (totalDegree_mul _ _).trans
      omega
    · have := totalDegree_pow y 3
      omega
  · intro p hp
    rw [ev]
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨p,hp⟩
  · intro p q hpq
    rw [ev, ev]
    have ex : p.1 - z.1 / 2 = -(q.1 - z.1 / 2) := by
      rw [← hpq, Prod.fst_add]
      ring
    have ey : p.2 - z.2 / 2 = -(q.2 - z.2 / 2) := by
      rw [← hpq, Prod.snd_add]
      ring
    rw [ex, ey]
    unfold value
    ring

end OMA.P_Green69_green_69_variants_elekes_szabo_R1_H2_R2_H1

open OMA.P_Green69_green_69_variants_elekes_szabo_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2.H1 := by
  intro A ha z hp
  obtain ⟨S,hs,hc,T,ht,hcover⟩ := select_points z 5 A ha (Nat.succ_le_succ hp)
  obtain ⟨F,hf,hd,htz,ho⟩ := odd_cubic T ht z
  refine ⟨S,hs,hc,F,hf,hd,?_⟩
  intro p h
  rcases hcover p h with e | hT | ⟨q,hq,e⟩
  · linarith [ho p p e]
  · exact htz p hT
  · rw [ho p q e, htz q hq, neg_zero]
