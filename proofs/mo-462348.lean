import OMAStatements.S_mo_462348

open OMA.S_mo_462348

namespace OMA.P_mo_462348

private lemma fin_zero_ne_mk {n k : ℕ} (hk : k < n + 1) (hpos : 0 < k) :
    (0 : Fin (n + 1)) ≠ ⟨k, hk⟩ := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval
  omega

private lemma fin_mk_ne_zero {n k : ℕ} (hk : k < n + 1) (hpos : 0 < k) :
    (⟨k, hk⟩ : Fin (n + 1)) ≠ 0 :=
  Ne.symm (fin_zero_ne_mk hk hpos)

section Part1WeylAndRoots

private lemma ascPrefix_length (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n + 1), (ascPrefix n m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
      simp [ascPrefix, ascPrefix_length n m (by omega)]

private lemma weylWord_length (n : ℕ) : (weylWord n).length = 2 * n + 1 := by
  unfold weylWord
  simp [ascPrefix_length]
  omega

private lemma applyWord_append {n : ℕ} (w1 w2 : List (Fin (n + 1))) (v : Fin (n + 1) → ℤ) :
    applyWord (w1 ++ w2) v = applyWord w1 (applyWord w2 v) := by
  induction w1 with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.cons_append, applyWord, ih]

private lemma simpleRefl_lt {n : ℕ} (k : Fin (n + 1)) (hk : k.val < n)
    (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    simpleRefl k v a =
      if a.val = k.val then v ⟨k.val + 1, by omega⟩
      else if a.val = k.val + 1 then v k
      else v a := by
  unfold simpleRefl
  rw [dif_pos hk]
  by_cases h1 : a = k
  · subst h1; simp
  · have h1' : a.val ≠ k.val := fun h => h1 (Fin.ext h)
    by_cases h2 : a = ⟨k.val + 1, by omega⟩
    · subst h2; simp [h1]
    · have h2' : a.val ≠ k.val + 1 := fun h => h2 (Fin.ext h)
      simp [h1, h1', h2, h2']

private lemma simpleRefl_last {n : ℕ} (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    simpleRefl (Fin.last n) v a = if a = Fin.last n then -v (Fin.last n) else v a := by
  unfold simpleRefl
  have hnot : ¬ ((Fin.last n).val < n) := by simp
  rw [dif_neg hnot]

private lemma applyWord_ascPrefix_rev (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)),
      applyWord (ascPrefix n m (by omega)).reverse v a =
        if h1 : a.val < m then v ⟨a.val + 1, by omega⟩
        else if a.val = m then v 0
        else v a
  | 0, _, v, a => by
      simp only [ascPrefix, List.reverse_nil, applyWord]
      have hlt : ¬ (a.val < 0) := by omega
      rw [dif_neg hlt]
      by_cases h0 : a.val = 0
      · have ha : a = 0 := Fin.ext h0
        subst ha; simp
      · rw [if_neg h0]
  | m + 1, hm, v, a => by
      have haLt := a.isLt
      have hrev : (ascPrefix n (m + 1) (by omega)).reverse =
          ⟨m, by omega⟩ :: (ascPrefix n m (by omega)).reverse := by
        simp [ascPrefix]
      rw [hrev, applyWord, simpleRefl_lt ⟨m, by omega⟩ (by simp; omega)]
      by_cases ham : a.val = m
      · rw [if_pos ham, applyWord_ascPrefix_rev n m (by omega)]
        have hlt : ¬ (m + 1 < m) := by omega
        have heq : m + 1 ≠ m := by omega
        have h1 : a.val < m + 1 := by omega
        rw [dif_neg hlt, if_neg heq, dif_pos h1]
        congr 1; apply Fin.ext; simp; omega
      · rw [if_neg ham]
        by_cases ham1 : a.val = m + 1
        · rw [if_pos ham1, applyWord_ascPrefix_rev n m (by omega)]
          have hlt : ¬ (m < m) := by omega
          have h1 : ¬ (a.val < m + 1) := by omega
          rw [dif_neg hlt, if_pos rfl, dif_neg h1, if_pos ham1]
        · rw [if_neg ham1, applyWord_ascPrefix_rev n m (by omega)]
          by_cases hlt : a.val < m
          · have h1 : a.val < m + 1 := by omega
            rw [dif_pos hlt, dif_pos h1]
          · have h1 : ¬ (a.val < m + 1) := by omega
            rw [dif_neg hlt, if_neg ham, dif_neg h1, if_neg ham1]

private lemma applyWord_ascPrefix (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)),
      applyWord (ascPrefix n m (by omega)) v a =
        if a.val = 0 then v ⟨m, by omega⟩
        else if _ : a.val ≤ m then v ⟨a.val - 1, by omega⟩
        else v a
  | 0, _, v, a => by
      simp only [ascPrefix, applyWord]
      by_cases h0 : a.val = 0
      · have ha : a = 0 := Fin.ext h0
        subst ha; simp
      · have hle : ¬ (a.val ≤ 0) := by omega
        rw [if_neg h0, dif_neg hle]
  | m + 1, hm, v, a => by
      have haLt := a.isLt
      simp only [ascPrefix]
      rw [applyWord_append, applyWord_ascPrefix n m (by omega)]
      simp only [applyWord]
      by_cases h0 : a.val = 0
      · rw [if_pos h0, if_pos h0, simpleRefl_lt ⟨m, by omega⟩ (by simp; omega)]
        simp
      · rw [if_neg h0, if_neg h0]
        by_cases hle : a.val ≤ m
        · have hle1 : a.val ≤ m + 1 := by omega
          rw [dif_pos hle, dif_pos hle1, simpleRefl_lt ⟨m, by omega⟩ (by simp; omega)]
          have hne1 : a.val - 1 ≠ m := by omega
          have hne2 : a.val - 1 ≠ m + 1 := by omega
          simp [hne1, hne2]
        · rw [dif_neg hle]
          by_cases hle1 : a.val ≤ m + 1
          · have ham1 : a.val = m + 1 := by omega
            rw [dif_pos hle1, simpleRefl_lt ⟨m, by omega⟩ (by simp; omega)]
            have hne1 : a.val ≠ m := by omega
            rw [if_neg hne1, if_pos ham1]
            congr 1; apply Fin.ext; simp; omega
          · rw [dif_neg hle1, simpleRefl_lt ⟨m, by omega⟩ (by simp; omega)]
            have hne1 : a.val ≠ m := by omega
            have hne2 : a.val ≠ m + 1 := by omega
            rw [if_neg hne1, if_neg hne2]

private lemma applyWord_weylWord (n : ℕ) (v : Fin (n + 1) → ℤ) :
    applyWord (weylWord n) v 0 = -v 0 ∧
    ∀ a : Fin (n + 1), a ≠ 0 → applyWord (weylWord n) v a = v a := by
  have hact : ∀ a : Fin (n + 1),
      applyWord (weylWord n) v a = if a = 0 then -v 0 else v a := by
    intro a
    have haLt := a.isLt
    unfold weylWord
    rw [applyWord_append, applyWord_append, applyWord_ascPrefix n n (le_refl n)]
    simp only [applyWord]
    by_cases ha : a = 0
    · subst ha
      simp only [Fin.val_zero, ↓reduceIte]
      have hlast : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [hlast, simpleRefl_last, if_pos rfl, applyWord_ascPrefix_rev n n (le_refl n)]
      have hnot : ¬ ((Fin.last n).val < n) := by simp
      rw [dif_neg hnot, if_pos (by simp)]
    · have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
      have hale : a.val ≤ n := Nat.lt_succ_iff.mp haLt
      rw [if_neg ha0, dif_pos hale, if_neg ha, simpleRefl_last]
      have hnelast : (⟨a.val - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      rw [if_neg hnelast, applyWord_ascPrefix_rev n n (le_refl n)]
      have hlt : a.val - 1 < n := by omega
      rw [dif_pos hlt]
      congr 1; apply Fin.ext; simp; omega
  exact ⟨by simpa using hact 0, fun a ha => by simpa [ha] using hact a⟩

private lemma convexRoot_isPosRootB (n : ℕ) (r : Fin (2 * n + 1)) :
    isPosRootB (convexRoot n r) := by
  have hrLt := r.isLt
  unfold convexRoot
  by_cases h1 : r.val < n
  · rw [dif_pos h1]
    right
    refine ⟨0, ⟨r.val + 1, by omega⟩, ?_, Or.inl rfl⟩
    change (0 : Fin (n + 1)).val < r.val + 1; simp
  · rw [dif_neg h1]
    by_cases h2 : r.val = n
    · rw [dif_pos h2]
      left
      exact ⟨0, rfl⟩
    · rw [dif_neg h2]
      right
      refine ⟨0, ⟨2 * n + 1 - r.val, by omega⟩, ?_, Or.inr rfl⟩
      change (0 : Fin (n + 1)).val < 2 * n + 1 - r.val; simp; omega

private lemma applyWord_convexRoot (n : ℕ) (r : Fin (2 * n + 1)) :
    applyWord (weylWord n) (convexRoot n r) = negRoot (convexRoot n ⟨2 * n - r.val, by omega⟩) := by
  have hrLt := r.isLt
  funext a
  have hw := applyWord_weylWord n (convexRoot n r)
  by_cases ha : a = 0
  · subst ha
    rw [hw.1]
    unfold convexRoot negRoot
    by_cases h1 : r.val < n
    · have h1' : ¬ (2 * n - r.val < n) := by omega
      have h2' : ¬ (2 * n - r.val = n) := by omega
      rw [dif_pos h1, dif_neg h1', dif_neg h2']
      have hne1 : (0 : Fin (n + 1)) ≠ ⟨r.val + 1, by omega⟩ := fin_zero_ne_mk (by omega) (by omega)
      have hne2 : (0 : Fin (n + 1)) ≠ ⟨2 * n + 1 - (2 * n - r.val), by omega⟩ :=
        fin_zero_ne_mk (by omega) (by omega)
      simp [rootBasis, hne1, hne2]
    · by_cases h2 : r.val = n
      · have h1' : ¬ (2 * n - r.val < n) := by omega
        have h2' : 2 * n - r.val = n := by omega
        rw [dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2']
      · have h1' : 2 * n - r.val < n := by omega
        rw [dif_neg h1, dif_neg h2, dif_pos h1']
        have hne1 : (0 : Fin (n + 1)) ≠ ⟨2 * n + 1 - r.val, by omega⟩ :=
          fin_zero_ne_mk (by omega) (by omega)
        have hne2 : (0 : Fin (n + 1)) ≠ ⟨2 * n - r.val + 1, by omega⟩ :=
          fin_zero_ne_mk (by omega) (by omega)
        simp [rootBasis, hne1, hne2]
  · rw [hw.2 a ha]
    unfold convexRoot negRoot
    have h0 : rootBasis (0 : Fin (n + 1)) a = 0 := by simp [rootBasis, ha]
    by_cases h1 : r.val < n
    · have h1' : ¬ (2 * n - r.val < n) := by omega
      have h2' : ¬ (2 * n - r.val = n) := by omega
      rw [dif_pos h1, dif_neg h1', dif_neg h2']
      have heq : (⟨2 * n + 1 - (2 * n - r.val), by omega⟩ : Fin (n + 1)) = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq, h0]
      simp
    · by_cases h2 : r.val = n
      · have h1' : ¬ (2 * n - r.val < n) := by omega
        have h2' : 2 * n - r.val = n := by omega
        rw [dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2', h0]
        simp
      · have h1' : 2 * n - r.val < n := by omega
        rw [dif_neg h1, dif_neg h2, dif_pos h1']
        have heq : (⟨2 * n - r.val + 1, by omega⟩ : Fin (n + 1)) = ⟨2 * n + 1 - r.val, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, h0]
        simp

private lemma isPosRootB_first_pos {n : ℕ} {v : Fin (n + 1) → ℤ} (hv : isPosRootB v) :
    ∃ a : Fin (n + 1), v a = 1 ∧ ∀ c : Fin (n + 1), c < a → v c = 0 := by
  rcases hv with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
  · refine ⟨a, by simp [rootBasis], ?_⟩
    intro c hc
    have hne : c ≠ a := Fin.ne_of_lt hc
    simp [rootBasis, hne]
  · refine ⟨a, ?_, ?_⟩
    · have hne : a ≠ b := Fin.ne_of_lt hab
      simp [rootBasis, hne]
    · intro c hc
      have hca : c ≠ a := Fin.ne_of_lt hc
      have hcb : c ≠ b := Fin.ne_of_lt (lt_trans hc hab)
      simp [rootBasis, hca, hcb]
  · refine ⟨a, ?_, ?_⟩
    · have hne : a ≠ b := Fin.ne_of_lt hab
      simp [rootBasis, hne]
    · intro c hc
      have hca : c ≠ a := Fin.ne_of_lt hc
      have hcb : c ≠ b := Fin.ne_of_lt (lt_trans hc hab)
      simp [rootBasis, hca, hcb]

private lemma not_isPosRootB_negRoot {n : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : isPosRootB v) (hneg : isPosRootB (negRoot v)) : False := by
  rcases isPosRootB_first_pos hv with ⟨a, ha1, hal⟩
  rcases isPosRootB_first_pos hneg with ⟨b, hb1, hbl⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h0 := hbl a hab
    unfold negRoot at h0
    rw [ha1] at h0
    omega
  · unfold negRoot at hb1
    rw [ha1] at hb1
    omega
  · have h0 := hal b hba
    unfold negRoot at hb1
    rw [h0] at hb1
    omega

private lemma inversion_set_mem (n : ℕ) (γ : Fin (n + 1) → ℤ)
    (hγ : isPosRootB γ) (hinv : isPosRootB (negRoot (applyWord (weylWord n) γ))) :
    ∃ r : Fin (2 * n + 1), γ = convexRoot n r := by
  have hw := applyWord_weylWord n γ
  have hγ0 : γ 0 ≠ 0 := by
    intro h0
    have hfix : applyWord (weylWord n) γ = γ := by
      funext a
      by_cases ha : a = 0
      · subst ha; rw [hw.1, h0]; rfl
      · exact hw.2 a ha
    rw [hfix] at hinv
    exact not_isPosRootB_negRoot hγ hinv
  rcases hγ with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
  · have ha : a = 0 := by
      by_contra hne
      apply hγ0
      have hne' : (0 : Fin (n + 1)) ≠ a := Ne.symm hne
      simp [rootBasis, hne']
    subst ha
    refine ⟨⟨n, by omega⟩, ?_⟩
    unfold convexRoot
    simp
  · have ha : a = 0 := by
      by_contra hne
      apply hγ0
      have ha' : (0 : Fin (n + 1)) ≠ a := Ne.symm hne
      have hb' : (0 : Fin (n + 1)) ≠ b := Fin.ne_of_lt (lt_trans (Fin.pos_iff_ne_zero.mpr hne) hab)
      simp [rootBasis, ha', hb']
    subst ha
    have hbpos : 0 < b.val := Fin.lt_def.mp hab
    have hbLt := b.isLt
    refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
    unfold convexRoot
    have hlt : b.val - 1 < n := by omega
    rw [dif_pos hlt]
    have hbeq : (⟨b.val - 1 + 1, by omega⟩ : Fin (n + 1)) = b := Fin.ext (by simp; omega)
    rw [hbeq]
  · have ha : a = 0 := by
      by_contra hne
      apply hγ0
      have ha' : (0 : Fin (n + 1)) ≠ a := Ne.symm hne
      have hb' : (0 : Fin (n + 1)) ≠ b := Fin.ne_of_lt (lt_trans (Fin.pos_iff_ne_zero.mpr hne) hab)
      simp [rootBasis, ha', hb']
    subst ha
    have hbpos : 0 < b.val := Fin.lt_def.mp hab
    have hbLt := b.isLt
    refine ⟨⟨2 * n + 1 - b.val, by omega⟩, ?_⟩
    unfold convexRoot
    have h1 : ¬ (2 * n + 1 - b.val < n) := by omega
    have h2 : ¬ (2 * n + 1 - b.val = n) := by omega
    rw [dif_neg h1, dif_neg h2]
    have hbeq : (⟨2 * n + 1 - (2 * n + 1 - b.val), by omega⟩ : Fin (n + 1)) = b :=
      Fin.ext (by simp; omega)
    rw [hbeq]

end Part1WeylAndRoots

section Part2InnerAndSupport

private lemma rootInner_basis {n : ℕ} (a b : Fin (n + 1)) :
    rootInner (rootBasis a) (rootBasis b) = if a = b then 1 else 0 := by
  unfold rootInner
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp [rootBasis]
    · simp [rootBasis, hab]
  · intro c _ hca
    simp [rootBasis, hca]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma rootInner_add_left {n : ℕ} (u1 u2 v : Fin (n + 1) → ℤ) :
    rootInner (fun a => u1 a + u2 a) v = rootInner u1 v + rootInner u2 v := by
  unfold rootInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _; exact add_mul (u1 a) (u2 a) (v a)

private lemma rootInner_sub_left {n : ℕ} (u1 u2 v : Fin (n + 1) → ℤ) :
    rootInner (fun a => u1 a - u2 a) v = rootInner u1 v - rootInner u2 v := by
  unfold rootInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _; exact sub_mul (u1 a) (u2 a) (v a)

private lemma rootInner_add_right {n : ℕ} (u v1 v2 : Fin (n + 1) → ℤ) :
    rootInner u (fun a => v1 a + v2 a) = rootInner u v1 + rootInner u v2 := by
  unfold rootInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _; exact mul_add (u a) (v1 a) (v2 a)

private lemma rootInner_sub_right {n : ℕ} (u v1 v2 : Fin (n + 1) → ℤ) :
    rootInner u (fun a => v1 a - v2 a) = rootInner u v1 - rootInner u v2 := by
  unfold rootInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _; exact mul_sub (u a) (v1 a) (v2 a)

private lemma convexRoot_eval_pos (n : ℕ) (r : Fin (2 * n + 1)) (a : Fin (n + 1)) (ha : a ≠ 0) :
    convexRoot n r a =
      if r.val < n ∧ a.val = r.val + 1 then -1
      else if n < r.val ∧ a.val = 2 * n + 1 - r.val then 1
      else 0 := by
  have hrLt := r.isLt
  unfold convexRoot
  have h0 : rootBasis (0 : Fin (n + 1)) a = 0 := by simp [rootBasis, ha]
  by_cases h1 : r.val < n
  · rw [dif_pos h1, h0]
    have hgt : ¬ (n < r.val) := by omega
    by_cases heq : a.val = r.val + 1
    · have haeq : a = ⟨r.val + 1, by omega⟩ := Fin.ext heq
      simp [h1, haeq, rootBasis]
    · have hane : a ≠ ⟨r.val + 1, by omega⟩ := fun h => heq (congrArg Fin.val h)
      simp [h1, hgt, heq, hane, rootBasis]
  · rw [dif_neg h1]
    by_cases h2 : r.val = n
    · rw [dif_pos h2, h0]
      have hgt : ¬ (n < r.val) := by omega
      simp [h1, hgt]
    · rw [dif_neg h2, h0]
      have hgt : n < r.val := by omega
      by_cases heq : a.val = 2 * n + 1 - r.val
      · have haeq : a = ⟨2 * n + 1 - r.val, by omega⟩ := Fin.ext heq
        simp [h1, hgt, haeq, rootBasis]
      · have hane : a ≠ ⟨2 * n + 1 - r.val, by omega⟩ := fun h => heq (congrArg Fin.val h)
        simp [h1, hgt, heq, hane, rootBasis]

private lemma convexRoot_inner_conj (n : ℕ) (r s : Fin (2 * n + 1))
    (hrs : r < s) (hsum : r.val + s.val = 2 * n) :
    rootInner (convexRoot n r) (convexRoot n s) = 0 ∧
    (fun a => convexRoot n r a + convexRoot n s a) = (fun a => 2 * rootBasis (0 : Fin (n + 1)) a) := by
  have hrLt := r.isLt
  have hsLt := s.isLt
  have hr : r.val < n := by omega
  have hs1 : ¬ (s.val < n) := by omega
  have hs2 : ¬ (s.val = n) := by omega
  have hidx : (⟨2 * n + 1 - s.val, by omega⟩ : Fin (n + 1)) = ⟨r.val + 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  have h0ne : (0 : Fin (n + 1)) ≠ ⟨r.val + 1, by omega⟩ := fin_zero_ne_mk (by omega) (by omega)
  have hne0 : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := fin_mk_ne_zero (by omega) (by omega)
  constructor
  · unfold convexRoot
    rw [dif_pos hr, dif_neg hs1, dif_neg hs2, hidx,
        rootInner_sub_left, rootInner_add_right, rootInner_add_right,
        rootInner_basis, rootInner_basis, rootInner_basis, rootInner_basis]
    simp [h0ne, hne0]
  · funext a
    unfold convexRoot
    rw [dif_pos hr, dif_neg hs1, dif_neg hs2, hidx]
    omega

private lemma convexRoot_inner_nonconj (n : ℕ) (r s : Fin (2 * n + 1))
    (hrs : r < s) (hneq : r.val + s.val ≠ 2 * n) :
    rootInner (convexRoot n r) (convexRoot n s) = 1 := by
  have hrLt := r.isLt
  have hsLt := s.isLt
  unfold convexRoot
  by_cases hr1 : r.val < n
  · rw [dif_pos hr1]
    have h0r : (0 : Fin (n + 1)) ≠ ⟨r.val + 1, by omega⟩ := fin_zero_ne_mk (by omega) (by omega)
    have hr0 : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := fin_mk_ne_zero (by omega) (by omega)
    by_cases hs1 : s.val < n
    · rw [dif_pos hs1]
      have h0s : (0 : Fin (n + 1)) ≠ ⟨s.val + 1, by omega⟩ := fin_zero_ne_mk (by omega) (by omega)
      have hrs_ne : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨s.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [rootInner_sub_left, rootInner_sub_right, rootInner_sub_right,
          rootInner_basis, rootInner_basis, rootInner_basis, rootInner_basis]
      simp [hr0, h0s, hrs_ne]
    · rw [dif_neg hs1]
      by_cases hs2 : s.val = n
      · rw [dif_pos hs2, rootInner_sub_left, rootInner_basis, rootInner_basis]
        simp [hr0]
      · rw [dif_neg hs2]
        have h0s : (0 : Fin (n + 1)) ≠ ⟨2 * n + 1 - s.val, by omega⟩ :=
          fin_zero_ne_mk (by omega) (by omega)
        have hrs_ne : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨2 * n + 1 - s.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [rootInner_sub_left, rootInner_add_right, rootInner_add_right,
            rootInner_basis, rootInner_basis, rootInner_basis, rootInner_basis]
        simp [hr0, h0s, hrs_ne]
  · rw [dif_neg hr1]
    have hs1 : ¬ (s.val < n) := by omega
    have hs2 : ¬ (s.val = n) := by omega
    rw [dif_neg hs1, dif_neg hs2]
    have h0s : (0 : Fin (n + 1)) ≠ ⟨2 * n + 1 - s.val, by omega⟩ :=
      fin_zero_ne_mk (by omega) (by omega)
    by_cases hr2 : r.val = n
    · rw [dif_pos hr2, rootInner_add_right, rootInner_basis, rootInner_basis]
      simp [h0s]
    · rw [dif_neg hr2]
      have hr0 : (⟨2 * n + 1 - r.val, by omega⟩ : Fin (n + 1)) ≠ 0 :=
        fin_mk_ne_zero (by omega) (by omega)
      have hrs_ne : (⟨2 * n + 1 - r.val, by omega⟩ : Fin (n + 1)) ≠ ⟨2 * n + 1 - s.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [rootInner_add_left, rootInner_add_right, rootInner_add_right,
          rootInner_basis, rootInner_basis, rootInner_basis, rootInner_basis]
      simp [hr0, h0s, hrs_ne]

private lemma convexRoot_sum_eq_iff (n : ℕ) (r s u v : Fin (2 * n + 1))
    (hrs : r < s) (hru : r < u) (huv : u ≤ v) (hvs : v < s) :
    ((fun a => convexRoot n u a + convexRoot n v a) =
     (fun a => convexRoot n r a + convexRoot n s a)) ↔
    r.val + s.val = 2 * n ∧ u.val + v.val = 2 * n := by
  have hrLt := r.isLt
  have hsLt := s.isLt
  have huLt := u.isLt
  have hvLt := v.isLt
  constructor
  · intro heq
    have hrs_conj : r.val + s.val = 2 * n := by
      by_contra hneq
      by_cases hr : r.val < n
      · let a : Fin (n + 1) := ⟨r.val + 1, by omega⟩
        have ha : a ≠ 0 := fin_mk_ne_zero (by omega) (by omega)
        have hval := congrFun heq a
        rw [convexRoot_eval_pos n u a ha, convexRoot_eval_pos n v a ha,
            convexRoot_eval_pos n r a ha, convexRoot_eval_pos n s a ha] at hval
        have hru_ne : a.val ≠ u.val + 1 := by simp [a]; omega
        have hrv_ne : a.val ≠ v.val + 1 := by simp [a]; omega
        have hrs_ne1 : a.val ≠ s.val + 1 := by simp [a]; omega
        have hrs_ne2 : a.val ≠ 2 * n + 1 - s.val := by simp [a]; omega
        have hr_eq : a.val = r.val + 1 := by simp [a]
        simp only [hr, hr_eq, and_true, ↓reduceIte] at hval
        split_ifs at hval <;> omega
      · let a : Fin (n + 1) := ⟨2 * n + 1 - s.val, by omega⟩
        have ha : a ≠ 0 := fin_mk_ne_zero (by omega) (by omega)
        have hval := congrFun heq a
        rw [convexRoot_eval_pos n u a ha, convexRoot_eval_pos n v a ha,
            convexRoot_eval_pos n r a ha, convexRoot_eval_pos n s a ha] at hval
        have hu1 : ¬ (u.val < n) := by omega
        have hv1 : ¬ (v.val < n) := by omega
        have hs1 : ¬ (s.val < n) := by omega
        have hsgt : n < s.val := by omega
        have hsa : a.val = 2 * n + 1 - s.val := by simp [a]
        have hua : a.val ≠ 2 * n + 1 - u.val := by simp [a]; omega
        have hva : a.val ≠ 2 * n + 1 - v.val := by simp [a]; omega
        have hra : a.val ≠ 2 * n + 1 - r.val := by simp [a]; omega
        simp only [hr, hu1, hv1, hs1, hsgt, hsa, false_and, and_true, ↓reduceIte] at hval
        omega
    refine ⟨hrs_conj, ?_⟩
    have hrhs := (convexRoot_inner_conj n r s hrs hrs_conj).2
    rw [hrhs] at heq
    by_cases hu1 : u.val < n
    · let a : Fin (n + 1) := ⟨u.val + 1, by omega⟩
      have ha : a ≠ 0 := fin_mk_ne_zero (by omega) (by omega)
      have hval := congrFun heq a
      rw [convexRoot_eval_pos n u a ha, convexRoot_eval_pos n v a ha] at hval
      have h0a : rootBasis (0 : Fin (n + 1)) a = 0 := by simp [rootBasis, ha]
      rw [h0a, mul_zero] at hval
      have hua : a.val = u.val + 1 := by simp [a]
      simp only [hu1, hua, and_self, ↓reduceIte] at hval
      by_cases hv1 : v.val < n ∧ a.val = v.val + 1
      · rw [if_pos hv1] at hval; omega
      · rw [if_neg hv1] at hval
        by_cases hv2 : n < v.val ∧ a.val = 2 * n + 1 - v.val
        · simp [a] at hv2; omega
        · rw [if_neg hv2] at hval; omega
    · by_cases hu2 : u.val = n
      · by_cases hv2 : v.val = n
        · omega
        · have hvgt : n < v.val := by omega
          let a : Fin (n + 1) := ⟨2 * n + 1 - v.val, by omega⟩
          have ha : a ≠ 0 := fin_mk_ne_zero (by omega) (by omega)
          have hval := congrFun heq a
          rw [convexRoot_eval_pos n u a ha, convexRoot_eval_pos n v a ha] at hval
          have h0a : rootBasis (0 : Fin (n + 1)) a = 0 := by simp [rootBasis, ha]
          rw [h0a, mul_zero] at hval
          have hugt : ¬ (n < u.val) := by omega
          have hvlt : ¬ (v.val < n) := by omega
          have hva : a.val = 2 * n + 1 - v.val := by simp [a]
          simp only [hu1, hugt, hvlt, hvgt, hva, false_and, and_self, ↓reduceIte] at hval
          omega
      · have hugt : n < u.val := by omega
        let a : Fin (n + 1) := ⟨2 * n + 1 - u.val, by omega⟩
        have ha : a ≠ 0 := fin_mk_ne_zero (by omega) (by omega)
        have hval := congrFun heq a
        rw [convexRoot_eval_pos n u a ha, convexRoot_eval_pos n v a ha] at hval
        have h0a : rootBasis (0 : Fin (n + 1)) a = 0 := by simp [rootBasis, ha]
        rw [h0a, mul_zero] at hval
        have hvlt : ¬ (v.val < n) := by omega
        have hua : a.val = 2 * n + 1 - u.val := by simp [a]
        simp only [hu1, hugt, hvlt, hua, false_and, and_self, ↓reduceIte] at hval
        split_ifs at hval <;> omega
  · rintro ⟨hrs_conj, huv_conj⟩
    rw [(convexRoot_inner_conj n r s hrs hrs_conj).2]
    by_cases huv_eq : u = v
    · subst huv_eq
      have hun : u.val = n := by omega
      funext a
      unfold convexRoot
      have h1 : ¬ (u.val < n) := by omega
      rw [dif_neg h1, dif_pos hun]
      omega
    · have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
      exact (convexRoot_inner_conj n u v huv_lt huv_conj).2

end Part2InnerAndSupport

section Part3PresentationIsomorphism

private lemma central_qInv_mul_q {A : Type*} [Ring A] {q qInv : A}
    (hq : isCentralScalar q) (hqInv : q * qInv = 1) : qInv * q = 1 := by
  rw [← hq qInv, hqInv]

private lemma q_comm_iff {A : Type*} [Ring A] {q qInv : A}
    (hq : isCentralScalar q) (hqInv : q * qInv = 1) (a b : A) :
    a * b = q * (b * a) ↔ b * a = qInv * (a * b) := by
  have hInvq : qInv * q = 1 := central_qInv_mul_q hq hqInv
  constructor
  · intro h
    rw [h, ← mul_assoc, hInvq, one_mul]
  · intro h
    rw [h, ← mul_assoc, hqInv, one_mul]

private lemma eucToSchubert_schubertToEuc {A : Type*} {n : ℕ} (E : Fin (2 * n + 1) → A) :
    eucToSchubert (schubertToEucZ E) (schubertToEucX E) (schubertToEucY E) = E := by
  funext r
  have hrLt := r.isLt
  unfold eucToSchubert schubertToEucZ schubertToEucX schubertToEucY
  by_cases h1 : r.val < n
  · rw [dif_pos h1]; congr 1; apply Fin.ext; simp; omega
  · rw [dif_neg h1]
    by_cases h2 : r.val = n
    · rw [dif_pos h2]; congr 1; apply Fin.ext; simp [h2]
    · rw [dif_neg h2]; congr 1; apply Fin.ext; simp; omega

private lemma schubertToEuc_eucToSchubert {A : Type*} {n : ℕ}
    (z0 : A) (x y : Fin n → A) :
    schubertToEucZ (eucToSchubert z0 x y) = z0 ∧
    schubertToEucX (eucToSchubert z0 x y) = x ∧
    schubertToEucY (eucToSchubert z0 x y) = y := by
  refine ⟨?_, ?_, ?_⟩
  · unfold schubertToEucZ eucToSchubert
    have h1 : ¬ (n < n) := by omega
    rw [dif_neg h1, dif_pos rfl]
  · funext i
    unfold schubertToEucX eucToSchubert
    have h1 : ¬ (n + 1 + i.val < n) := by omega
    have h2 : ¬ (n + 1 + i.val = n) := by omega
    rw [dif_neg h1, dif_neg h2]
    congr 1; apply Fin.ext; simp
  · funext i
    have hiLt := i.isLt
    unfold schubertToEucY eucToSchubert
    have h1 : n - 1 - i.val < n := by omega
    rw [dif_pos h1]
    congr 1; apply Fin.ext; simp; omega

private lemma sum_euc_eq_sum_schubert {A : Type*} [Ring A] {n : ℕ}
    (z0 : A) (x y : Fin n → A) (i : Fin n) :
    (∑ l : Fin n, if l < i then y l * x l else 0) =
    ∑ u : Fin (2 * n + 1),
      if _ : n - 1 - i.val < u.val ∧ u.val < n then
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
      else 0 := by
  have hiLt := i.isLt
  have hfilter1 :
      (∑ l : Fin n, if l < i then y l * x l else 0) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin n => l < i), y l * x l := by
    rw [Finset.sum_filter]
  have hfilter2 :
      (∑ u : Fin (2 * n + 1),
        if _ : n - 1 - i.val < u.val ∧ u.val < n then
          eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
        else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * n + 1) => n - 1 - i.val < u.val ∧ u.val < n),
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro u _
    by_cases hu : n - 1 - i.val < u.val ∧ u.val < n
    · rw [dif_pos hu, if_pos hu]
    · rw [dif_neg hu, if_neg hu]
  rw [hfilter1, hfilter2]
  refine Finset.sum_bij (fun (l : Fin n) _ => (⟨n - 1 - l.val, by omega⟩ : Fin (2 * n + 1))) ?_ ?_ ?_ ?_
  · intro l hl
    have hlLt := l.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    have hlt : l.val < i.val := hl
    omega
  · intro l1 _ l2 _ heq
    have h1Lt := l1.isLt
    have h2Lt := l2.isLt
    have hval := congrArg Fin.val heq
    simp at hval
    apply Fin.ext
    omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨⟨n - 1 - u.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.mk_lt_mk.mpr (by omega)
    · apply Fin.ext; simp; omega
  · intro l _
    have hlLt := l.isLt
    unfold eucToSchubert
    have h1 : n - 1 - l.val < n := by omega
    have h2 : ¬ (2 * n - (n - 1 - l.val) < n) := by omega
    have h3 : ¬ (2 * n - (n - 1 - l.val) = n) := by omega
    rw [dif_pos h1, dif_neg h2, dif_neg h3]
    congr 1
    · congr 1; apply Fin.ext; simp; omega
    · congr 1; apply Fin.ext; simp; omega

private lemma presentation_iso {A : Type*} [Ring A] {n : ℕ}
    (q qInv lam : A) (hq : isCentralScalar q) (hqInv : q * qInv = 1)
    (z0 : A) (x y : Fin n → A) :
    satisfiesOddQuantumEuclidean q qInv lam z0 x y ↔
    satisfiesSchubertCellB qInv lam (eucToSchubert z0 x y) := by
  have hEn : eucToSchubert z0 x y ⟨n, by omega⟩ = z0 := (schubertToEuc_eucToSchubert z0 x y).1
  have hEx : ∀ i : Fin n, eucToSchubert z0 x y ⟨n + 1 + i.val, by omega⟩ = x i := fun i =>
    congrFun (schubertToEuc_eucToSchubert z0 x y).2.1 i
  have hEy : ∀ i : Fin n, eucToSchubert z0 x y ⟨n - 1 - i.val, by omega⟩ = y i := fun i =>
    congrFun (schubertToEuc_eucToSchubert z0 x y).2.2 i
  constructor
  · rintro ⟨hzx, hzy, hyy, hxy, hxx, hdiag⟩
    refine ⟨?_, ?_⟩
    · intro r s hrs hneq
      have hrLt := r.isLt
      have hsLt := s.isLt
      by_cases hr1 : r.val < n
      · let i : Fin n := ⟨n - 1 - r.val, by omega⟩
        have hEr : eucToSchubert z0 x y r = y i := by
          have : r = ⟨n - 1 - i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
          rw [this]; exact hEy i
        by_cases hs1 : s.val < n
        · let j : Fin n := ⟨n - 1 - s.val, by omega⟩
          have hEs : eucToSchubert z0 x y s = y j := by
            have : s = ⟨n - 1 - j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
            rw [this]; exact hEy j
          rw [hEr, hEs]
          exact hyy j i (Fin.mk_lt_mk.mpr (by omega))
        · by_cases hs2 : s.val = n
          · have hEs : eucToSchubert z0 x y s = z0 := by
              have : s = ⟨n, by omega⟩ := Fin.ext hs2
              rw [this]; exact hEn
            rw [hEr, hEs]
            exact hzy i
          · let j : Fin n := ⟨s.val - (n + 1), by omega⟩
            have hEs : eucToSchubert z0 x y s = x j := by
              have : s = ⟨n + 1 + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
              rw [this]; exact hEx j
            have hji : j ≠ i := by
              intro h; have := congrArg Fin.val h; simp [i, j] at this; omega
            rw [hEr, hEs]
            exact hxy j i hji
      · by_cases hr2 : r.val = n
        · have hEr : eucToSchubert z0 x y r = z0 := by
            have : r = ⟨n, by omega⟩ := Fin.ext hr2
            rw [this]; exact hEn
          let j : Fin n := ⟨s.val - (n + 1), by omega⟩
          have hEs : eucToSchubert z0 x y s = x j := by
            have : s = ⟨n + 1 + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
            rw [this]; exact hEx j
          rw [hEr, hEs]
          exact (q_comm_iff hq hqInv z0 (x j)).mp (hzx j)
        · let i : Fin n := ⟨r.val - (n + 1), by omega⟩
          let j : Fin n := ⟨s.val - (n + 1), by omega⟩
          have hEr : eucToSchubert z0 x y r = x i := by
            have : r = ⟨n + 1 + i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
            rw [this]; exact hEx i
          have hEs : eucToSchubert z0 x y s = x j := by
            have : s = ⟨n + 1 + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
            rw [this]; exact hEx j
          rw [hEr, hEs]
          exact (q_comm_iff hq hqInv (x i) (x j)).mp
            (hxx i j (Fin.mk_lt_mk.mpr (by omega)))
    · intro r hr
      let i : Fin n := ⟨n - 1 - r.val, by omega⟩
      have hEr : eucToSchubert z0 x y r = y i := by
        have : r = ⟨n - 1 - i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
        rw [this]; exact hEy i
      have hEc : eucToSchubert z0 x y ⟨2 * n - r.val, by omega⟩ = x i := by
        have : (⟨2 * n - r.val, by omega⟩ : Fin (2 * n + 1)) = ⟨n + 1 + i.val, by omega⟩ :=
          Fin.ext (by simp [i]; omega)
        rw [this]; exact hEx i
      rw [hEc, hEr, hEn, hdiag i]
      congr 3
      have hsum := sum_euc_eq_sum_schubert z0 x y i
      have hreq : n - 1 - i.val = r.val := by simp [i]; omega
      rw [hreq] at hsum
      exact hsum
  · rintro ⟨hnonconj, hconj⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [q_comm_iff hq hqInv]
      have h := hnonconj ⟨n, by omega⟩ ⟨n + 1 + i.val, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (by simp; omega)
      simpa [hEn, hEx i] using h
    · intro i
      have hiLt := i.isLt
      have h := hnonconj ⟨n - 1 - i.val, by omega⟩ ⟨n, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (by simp; omega)
      simpa [hEn, hEy i] using h
    · intro i j hij
      have hiLt := i.isLt
      have hjLt := j.isLt
      have h := hnonconj ⟨n - 1 - j.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (by simp; omega)
      simpa [hEy i, hEy j] using h
    · intro i j hij
      have hiLt := i.isLt
      have hjLt := j.isLt
      have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have h := hnonconj ⟨n - 1 - j.val, by omega⟩ ⟨n + 1 + i.val, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (by simp; omega)
      simpa [hEx i, hEy j] using h
    · intro i j hij
      rw [q_comm_iff hq hqInv]
      have h := hnonconj ⟨n + 1 + i.val, by omega⟩ ⟨n + 1 + j.val, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (by simp; omega)
      simpa [hEx i, hEx j] using h
    · intro i
      have hiLt := i.isLt
      have h := hconj ⟨n - 1 - i.val, by omega⟩ (by simp; omega)
      have hc : (⟨2 * n - (n - 1 - i.val), by omega⟩ : Fin (2 * n + 1)) =
          ⟨n + 1 + i.val, by omega⟩ := Fin.ext (by simp; omega)
      rw [hc] at h
      have hsum := sum_euc_eq_sum_schubert z0 x y i
      simpa [hEx i, hEy i, hEn, hsum] using h

end Part3PresentationIsomorphism

section Part4QuantumRadius

private lemma central_mul_mid {A : Type*} [Ring A] {c : A}
    (hc : isCentralScalar c) (a b : A) : a * (c * b) = c * (a * b) := by
  rw [← mul_assoc, ← hc a, mul_assoc]

private lemma sum_split_trichotomy {A : Type*} [Ring A] {n : ℕ}
    (f : Fin n → A) (i : Fin n) :
    (∑ l : Fin n, f l) =
    (∑ l : Fin n, if l < i then f l else 0) +
    f i +
    (∑ l : Fin n, if i < l then f l else 0) := by
  have h1 : (∑ l : Fin n, if l = i then f l else 0) = f i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [hli]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [← h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  rcases lt_trichotomy l i with hlt | rfl | hgt
  · have hne : l ≠ i := Fin.ne_of_lt hlt
    have hnot : ¬ (i < l) := not_lt_of_gt hlt
    simp [hlt, hne, hnot]
  · simp
  · have hne : l ≠ i := Fin.ne_of_gt hgt
    have hnot : ¬ (l < i) := not_lt_of_gt hgt
    simp [hgt, hne, hnot]

private lemma quantumRadius_central {A : Type*} [Ring A] {n : ℕ}
    (q qInv lam : A) (hq : isCentralScalar q) (hqInvC : isCentralScalar qInv)
    (hlam : isCentralScalar lam) (hqInv : q * qInv = 1)
    (z0 : A) (x y : Fin n → A)
    (hrel : satisfiesOddQuantumEuclidean q qInv lam z0 x y) :
    z0 * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * z0 ∧
    (∀ i : Fin n, y i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * y i) ∧
    (∀ i : Fin n, x i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * x i) := by
  rcases hrel with ⟨hzx, hzy, hyy, hxy, hxx, hdiag⟩
  have hInvq : qInv * q = 1 := central_qInv_mul_q hq hqInv
  have h1q_cent : isCentralScalar (1 - qInv * qInv) := by
    intro a
    rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hqInvC a, ← mul_assoc, hqInvC a, mul_assoc]
  have hq2_cent : isCentralScalar (q * q) := by
    intro a; rw [mul_assoc, hq a, ← mul_assoc, hq a, mul_assoc]
  have hqInv2_cent : isCentralScalar (qInv * qInv) := by
    intro a; rw [mul_assoc, hqInvC a, ← mul_assoc, hqInvC a, mul_assoc]
  have hqInv2_q2 : (qInv * qInv) * (q * q) = 1 := by
    calc (qInv * qInv) * (q * q) = qInv * ((qInv * q) * q) := by rw [mul_assoc, mul_assoc]
      _ = qInv * (1 * q) := by rw [hInvq]
      _ = 1 := by rw [one_mul, hInvq]
  refine ⟨?_, ?_, ?_⟩
  · -- (a) z0 commutes with quantumRadius
    unfold quantumRadius
    have hz_pair : ∀ l : Fin n, z0 * (y l * x l) = (y l * x l) * z0 := by
      intro l
      calc z0 * (y l * x l) = (z0 * y l) * x l := by rw [← mul_assoc]
        _ = (qInv * (y l * z0)) * x l := by rw [hzy l]
        _ = qInv * (y l * (z0 * x l)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (y l * (q * (x l * z0))) := by rw [hzx l]
        _ = qInv * (q * (y l * (x l * z0))) := by rw [central_mul_mid hq (y l)]
        _ = (qInv * q) * ((y l * x l) * z0) := by rw [← mul_assoc, mul_assoc (y l)]
        _ = (y l * x l) * z0 := by rw [hInvq, one_mul]
    have hz_sum : z0 * (∑ l : Fin n, y l * x l) = (∑ l : Fin n, y l * x l) * z0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro l _; exact hz_pair l
    rw [mul_add, add_mul, central_mul_mid hlam z0, mul_assoc lam, mul_assoc z0 z0 z0,
        ← mul_assoc lam, central_mul_mid h1q_cent z0, hz_sum, ← mul_assoc (1 - qInv * qInv)]
  · -- (b) y i commutes with quantumRadius
    intro i
    let Slt : A := ∑ l : Fin n, if l < i then y l * x l else 0
    let Sgt : A := ∑ l : Fin n, if i < l then y l * x l else 0
    let Ωi : A := lam * (z0 * z0) + (1 - qInv * qInv) * Slt
    have hrad : quantumRadius qInv lam z0 x y =
        Ωi + (1 - qInv * qInv) * (y i * x i) + (1 - qInv * qInv) * Sgt := by
      unfold quantumRadius
      rw [sum_split_trichotomy (fun l => y l * x l) i, mul_add, mul_add]
      simp only [Ωi, Slt, Sgt]
      rw [← add_assoc, ← add_assoc]
    have hy_z0 : y i * z0 = q * (z0 * y i) := (q_comm_iff hq hqInv (y i) z0).mpr (hzy i)
    have hy_z0sq : y i * (z0 * z0) = (q * q) * ((z0 * z0) * y i) := by
      calc y i * (z0 * z0) = (y i * z0) * z0 := by rw [← mul_assoc]
        _ = (q * (z0 * y i)) * z0 := by rw [hy_z0]
        _ = q * (z0 * (y i * z0)) := by rw [mul_assoc, mul_assoc]
        _ = q * (z0 * (q * (z0 * y i))) := by rw [hy_z0]
        _ = q * (q * (z0 * (z0 * y i))) := by rw [central_mul_mid hq z0]
        _ = (q * q) * ((z0 * z0) * y i) := by rw [← mul_assoc, mul_assoc z0]
    have hy_lt : ∀ l : Fin n, l < i → y i * (y l * x l) = (q * q) * ((y l * x l) * y i) := by
      intro l hli
      have hyyl : y i * y l = q * (y l * y i) := (q_comm_iff hq hqInv (y i) (y l)).mpr (hyy l i hli)
      have hyxl : y i * x l = q * (x l * y i) :=
        (q_comm_iff hq hqInv (y i) (x l)).mpr (hxy l i (Fin.ne_of_lt hli))
      calc y i * (y l * x l) = (y i * y l) * x l := by rw [← mul_assoc]
        _ = (q * (y l * y i)) * x l := by rw [hyyl]
        _ = q * (y l * (y i * x l)) := by rw [mul_assoc, mul_assoc]
        _ = q * (y l * (q * (x l * y i))) := by rw [hyxl]
        _ = q * (q * (y l * (x l * y i))) := by rw [central_mul_mid hq (y l)]
        _ = (q * q) * ((y l * x l) * y i) := by rw [← mul_assoc, mul_assoc (y l)]
    have hy_gt : ∀ l : Fin n, i < l → y i * (y l * x l) = (y l * x l) * y i := by
      intro l hil
      have hyxl : y i * x l = q * (x l * y i) :=
        (q_comm_iff hq hqInv (y i) (x l)).mpr (hxy l i (Fin.ne_of_gt hil))
      calc y i * (y l * x l) = (y i * y l) * x l := by rw [← mul_assoc]
        _ = (qInv * (y l * y i)) * x l := by rw [hyy i l hil]
        _ = qInv * (y l * (y i * x l)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (y l * (q * (x l * y i))) := by rw [hyxl]
        _ = qInv * (q * (y l * (x l * y i))) := by rw [central_mul_mid hq (y l)]
        _ = (qInv * q) * ((y l * x l) * y i) := by rw [← mul_assoc, mul_assoc (y l)]
        _ = (y l * x l) * y i := by rw [hInvq, one_mul]
    have hy_Slt : y i * Slt = (q * q) * (Slt * y i) := by
      simp only [Slt]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l _
      by_cases hli : l < i
      · simp [hli, hy_lt l hli]
      · simp [hli]
    have hy_Sgt : y i * Sgt = Sgt * y i := by
      simp only [Sgt]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro l _
      by_cases hil : i < l
      · simp [hil, hy_gt l hil]
      · simp [hil]
    have hy_Ωi : y i * Ωi = (q * q) * (Ωi * y i) := by
      simp only [Ωi]
      rw [mul_add, add_mul, mul_add]
      congr 1
      · calc y i * (lam * (z0 * z0)) = lam * (y i * (z0 * z0)) := central_mul_mid hlam (y i) _
          _ = lam * ((q * q) * ((z0 * z0) * y i)) := by rw [hy_z0sq]
          _ = (q * q) * (lam * ((z0 * z0) * y i)) := central_mul_mid hq2_cent lam _
          _ = (q * q) * (lam * (z0 * z0) * y i) := by rw [mul_assoc lam]
      · calc y i * ((1 - qInv * qInv) * Slt) = (1 - qInv * qInv) * (y i * Slt) :=
                central_mul_mid h1q_cent (y i) _
          _ = (1 - qInv * qInv) * ((q * q) * (Slt * y i)) := by rw [hy_Slt]
          _ = (q * q) * ((1 - qInv * qInv) * (Slt * y i)) := central_mul_mid hq2_cent _ _
          _ = (q * q) * ((1 - qInv * qInv) * Slt * y i) := by rw [mul_assoc (1 - qInv * qInv)]
    have hdiag_i : x i * y i = y i * x i + Ωi := by
      have h := hdiag i
      simp only [Ωi, Slt]
      rw [h, add_assoc, add_comm ((1 - qInv * qInv) * Slt) (lam * (z0 * z0)), ← add_assoc]
    have hcoeff : 1 + (1 - qInv * qInv) * (q * q) = q * q := by
      rw [sub_mul, one_mul, hqInv2_q2, add_sub_cancel]
    have hy_step : y i * (Ωi + (1 - qInv * qInv) * (y i * x i)) =
        (Ωi + (1 - qInv * qInv) * (y i * x i)) * y i := by
      calc y i * (Ωi + (1 - qInv * qInv) * (y i * x i))
          = y i * Ωi + y i * ((1 - qInv * qInv) * (y i * x i)) := by rw [mul_add]
        _ = (q * q) * (Ωi * y i) + (1 - qInv * qInv) * (y i * (y i * x i)) := by
              rw [hy_Ωi, central_mul_mid h1q_cent (y i)]
        _ = (1 + (1 - qInv * qInv) * (q * q)) * (Ωi * y i) +
            (1 - qInv * qInv) * (y i * (y i * x i)) := by rw [hcoeff]
        _ = Ωi * y i + (1 - qInv * qInv) * (y i * Ωi) +
            (1 - qInv * qInv) * (y i * (y i * x i)) := by
              rw [add_mul, one_mul, mul_assoc, ← hy_Ωi]
        _ = Ωi * y i + (1 - qInv * qInv) * (y i * (y i * x i + Ωi)) := by
              rw [add_assoc, add_comm ((1 - qInv * qInv) * (y i * Ωi)), ← mul_add, ← mul_add]
        _ = Ωi * y i + (1 - qInv * qInv) * (y i * (x i * y i)) := by rw [← hdiag_i]
        _ = (Ωi + (1 - qInv * qInv) * (y i * x i)) * y i := by
              rw [add_mul Ωi ((1 - qInv * qInv) * (y i * x i)) (y i),
                  mul_assoc (1 - qInv * qInv), mul_assoc (y i)]
    rw [hrad, mul_add, add_mul, hy_step]
    congr 1
    rw [central_mul_mid h1q_cent (y i), hy_Sgt, ← mul_assoc]
  · -- (c) x i commutes with quantumRadius
    intro i
    let Slt : A := ∑ l : Fin n, if l < i then y l * x l else 0
    let Sgt : A := ∑ l : Fin n, if i < l then y l * x l else 0
    let Ωi : A := lam * (z0 * z0) + (1 - qInv * qInv) * Slt
    have hrad : quantumRadius qInv lam z0 x y =
        Ωi + (1 - qInv * qInv) * (y i * x i) + (1 - qInv * qInv) * Sgt := by
      unfold quantumRadius
      rw [sum_split_trichotomy (fun l => y l * x l) i, mul_add, mul_add]
      simp only [Ωi, Slt, Sgt]
      rw [← add_assoc, ← add_assoc]
    have hx_z0 : x i * z0 = qInv * (z0 * x i) := (q_comm_iff hq hqInv z0 (x i)).mp (hzx i)
    have hx_z0sq : x i * (z0 * z0) = (qInv * qInv) * ((z0 * z0) * x i) := by
      calc x i * (z0 * z0) = (x i * z0) * z0 := by rw [← mul_assoc]
        _ = (qInv * (z0 * x i)) * z0 := by rw [hx_z0]
        _ = qInv * (z0 * (x i * z0)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (z0 * (qInv * (z0 * x i))) := by rw [hx_z0]
        _ = qInv * (qInv * (z0 * (z0 * x i))) := by rw [central_mul_mid hqInvC z0]
        _ = (qInv * qInv) * ((z0 * z0) * x i) := by rw [← mul_assoc, mul_assoc z0]
    have hx_lt : ∀ l : Fin n, l < i → x i * (y l * x l) = (qInv * qInv) * ((y l * x l) * x i) := by
      intro l hli
      have hxxl : x i * x l = qInv * (x l * x i) :=
        (q_comm_iff hq hqInv (x l) (x i)).mp (hxx l i hli)
      calc x i * (y l * x l) = (x i * y l) * x l := by rw [← mul_assoc]
        _ = (qInv * (y l * x i)) * x l := by rw [hxy i l (Fin.ne_of_gt hli)]
        _ = qInv * (y l * (x i * x l)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (y l * (qInv * (x l * x i))) := by rw [hxxl]
        _ = qInv * (qInv * (y l * (x l * x i))) := by rw [central_mul_mid hqInvC (y l)]
        _ = (qInv * qInv) * ((y l * x l) * x i) := by rw [← mul_assoc, mul_assoc (y l)]
    have hx_gt : ∀ l : Fin n, i < l → x i * (y l * x l) = (y l * x l) * x i := by
      intro l hil
      calc x i * (y l * x l) = (x i * y l) * x l := by rw [← mul_assoc]
        _ = (qInv * (y l * x i)) * x l := by rw [hxy i l (Fin.ne_of_lt hil)]
        _ = qInv * (y l * (x i * x l)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (y l * (q * (x l * x i))) := by rw [hxx i l hil]
        _ = qInv * (q * (y l * (x l * x i))) := by rw [central_mul_mid hq (y l)]
        _ = (qInv * q) * ((y l * x l) * x i) := by rw [← mul_assoc, mul_assoc (y l)]
        _ = (y l * x l) * x i := by rw [hInvq, one_mul]
    have hx_Slt : x i * Slt = (qInv * qInv) * (Slt * x i) := by
      simp only [Slt]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l _
      by_cases hli : l < i
      · simp [hli, hx_lt l hli]
      · simp [hli]
    have hx_Sgt : x i * Sgt = Sgt * x i := by
      simp only [Sgt]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro l _
      by_cases hil : i < l
      · simp [hil, hx_gt l hil]
      · simp [hil]
    have hx_Ωi : x i * Ωi = (qInv * qInv) * (Ωi * x i) := by
      simp only [Ωi]
      rw [mul_add, add_mul, mul_add]
      congr 1
      · calc x i * (lam * (z0 * z0)) = lam * (x i * (z0 * z0)) := central_mul_mid hlam (x i) _
          _ = lam * ((qInv * qInv) * ((z0 * z0) * x i)) := by rw [hx_z0sq]
          _ = (qInv * qInv) * (lam * ((z0 * z0) * x i)) := central_mul_mid hqInv2_cent lam _
          _ = (qInv * qInv) * (lam * (z0 * z0) * x i) := by rw [mul_assoc lam]
      · calc x i * ((1 - qInv * qInv) * Slt) = (1 - qInv * qInv) * (x i * Slt) :=
                central_mul_mid h1q_cent (x i) _
          _ = (1 - qInv * qInv) * ((qInv * qInv) * (Slt * x i)) := by rw [hx_Slt]
          _ = (qInv * qInv) * ((1 - qInv * qInv) * (Slt * x i)) := central_mul_mid hqInv2_cent _ _
          _ = (qInv * qInv) * ((1 - qInv * qInv) * Slt * x i) := by rw [mul_assoc (1 - qInv * qInv)]
    have hdiag_i : x i * y i = y i * x i + Ωi := by
      have h := hdiag i
      simp only [Ωi, Slt]
      rw [h, add_assoc, add_comm ((1 - qInv * qInv) * Slt) (lam * (z0 * z0)), ← add_assoc]
    have hx_step : x i * (Ωi + (1 - qInv * qInv) * (y i * x i)) =
        (Ωi + (1 - qInv * qInv) * (y i * x i)) * x i := by
      calc x i * (Ωi + (1 - qInv * qInv) * (y i * x i))
          = x i * Ωi + x i * ((1 - qInv * qInv) * (y i * x i)) := by rw [mul_add]
        _ = (qInv * qInv) * (Ωi * x i) + (1 - qInv * qInv) * ((x i * y i) * x i) := by
              rw [hx_Ωi, central_mul_mid h1q_cent (x i), mul_assoc (x i)]
        _ = (qInv * qInv) * (Ωi * x i) + (1 - qInv * qInv) * ((y i * x i) * x i + Ωi * x i) := by
              rw [hdiag_i, add_mul (y i * x i) Ωi (x i)]
        _ = (qInv * qInv + (1 - qInv * qInv)) * (Ωi * x i) +
            (1 - qInv * qInv) * ((y i * x i) * x i) := by
              rw [mul_add, add_comm ((1 - qInv * qInv) * ((y i * x i) * x i)), ← add_assoc,
                  ← add_mul]
        _ = Ωi * x i + (1 - qInv * qInv) * ((y i * x i) * x i) := by
              rw [add_sub_cancel, one_mul]
        _ = (Ωi + (1 - qInv * qInv) * (y i * x i)) * x i := by
              rw [add_mul Ωi ((1 - qInv * qInv) * (y i * x i)) (x i),
                  mul_assoc (1 - qInv * qInv)]
    rw [hrad, mul_add, add_mul, hx_step]
    congr 1
    rw [central_mul_mid h1q_cent (x i), hx_Sgt, ← mul_assoc]

end Part4QuantumRadius

end OMA.P_mo_462348

theorem OMA.solution : type_of% @OMA.S_mo_462348.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨OMA.P_mo_462348.weylWord_length n,
           OMA.P_mo_462348.applyWord_weylWord n,
           fun r => ⟨OMA.P_mo_462348.convexRoot_isPosRootB n r,
                     OMA.P_mo_462348.applyWord_convexRoot n r⟩,
           OMA.P_mo_462348.inversion_set_mem n⟩
  · intro n r s hrs
    exact ⟨OMA.P_mo_462348.convexRoot_inner_conj n r s hrs,
           OMA.P_mo_462348.convexRoot_inner_nonconj n r s hrs,
           fun u v hru huv hvs => OMA.P_mo_462348.convexRoot_sum_eq_iff n r s u v hrs hru huv hvs⟩
  · intro A _ n q qInv lam hq hqInv
    exact ⟨OMA.P_mo_462348.presentation_iso q qInv lam hq hqInv,
           OMA.P_mo_462348.eucToSchubert_schubertToEuc,
           OMA.P_mo_462348.schubertToEuc_eucToSchubert⟩
  · intro A _ n q qInv lam z0 x y hq hqInvC hlam hqInv hrel
    exact OMA.P_mo_462348.quantumRadius_central q qInv lam hq hqInvC hlam hqInv z0 x y hrel
