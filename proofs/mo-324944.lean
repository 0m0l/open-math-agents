import OMAStatements.S_mo_324944

open OMA.S_mo_324944

lemma ortho_seg_aux {P A B : Fin 3 → ℝ} {k : Fin 3}
    (hA : ∀ j, j ≠ k → A j = P j) (hB : ∀ j, j ≠ k → B j = P j)
    (h : 0 < (A k - P k) * (B k - P k)) (hle : |A k - P k| ≤ |B k - P k|) :
    A ∈ segment ℝ P B := by
  have hβ : B k - P k ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have ht : 0 < (A k - P k) / (B k - P k) := by
    have := div_pos h (sq_pos_of_ne_zero hβ)
    have e : (A k - P k) * (B k - P k) / (B k - P k) ^ 2 = (A k - P k) / (B k - P k) := by
      field_simp
    rwa [e] at this
  have ht1 : (A k - P k) / (B k - P k) ≤ 1 := by
    have h1 : |(A k - P k) / (B k - P k)| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.2 hβ)).2 hle
    exact (abs_le.1 h1).2
  refine ⟨1 - (A k - P k) / (B k - P k), (A k - P k) / (B k - P k), by linarith, ht.le, by ring, ?_⟩
  funext j
  by_cases hj : j = k
  · subst hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA j hj, hB j hj]
    ring

lemma ortho_not_mem_seg {V : Type} {G : SimpleGraph V} {f : V → Fin 3 → ℝ}
    (hf : IsOrthEmbedding G f) {p a b : V} (hpa : G.Adj p a) (hpb : G.Adj p b) (hab : a ≠ b) :
    f b ∉ segment ℝ (f p) (f a) := by
  intro hmem
  obtain ⟨hinj, -, hdis⟩ := hf
  have hne : s(p, b) ≠ s(p, a) := by
    intro h
    exact hab (Sym2.congr_right.1 h).symm
  obtain ⟨w, hw1, hw2, hx⟩ :=
    hdis p b p a hpb hpa hne (f b) ⟨right_mem_segment ℝ _ _, hmem⟩
  rcases hw1 with h1 | h1
  · subst h1
    exact hpb.ne (hinj hx).symm
  · subst h1
    rcases hw2 with h2 | h2
    · exact hpb.ne h2.symm
    · exact hab h2.symm

lemma ortho_same_side {V : Type} {G : SimpleGraph V} {f : V → Fin 3 → ℝ}
    (hf : IsOrthEmbedding G f) {p x y : V} (hpx : G.Adj p x) (hpy : G.Adj p y) (hxy : x ≠ y)
    {k : Fin 3} (hx : ∀ j, j ≠ k → f x j = f p j) (hy : ∀ j, j ≠ k → f y j = f p j) :
    ¬ (0 < (f x k - f p k) * (f y k - f p k)) := by
  intro h
  rcases le_total |f x k - f p k| |f y k - f p k| with hle | hle
  · exact ortho_not_mem_seg hf hpy hpx hxy.symm (ortho_seg_aux hx hy h hle)
  · have h' : 0 < (f y k - f p k) * (f x k - f p k) := by linarith [mul_comm (f x k - f p k) (f y k - f p k)]
    exact ortho_not_mem_seg hf hpx hpy hxy (ortho_seg_aux hy hx h' hle)

lemma three_reals (α β γ : ℝ) (h1 : α ≠ 0) (h2 : β ≠ 0) (h3 : γ ≠ 0) :
    0 < α * β ∨ 0 < β * γ ∨ 0 < α * γ := by
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
    rcases lt_or_gt_of_ne h3 with c | c <;>
    first
    | (left; nlinarith)
    | (right; left; nlinarith)
    | (right; right; nlinarith)

lemma common_nbr_caseA {V : Type} {G : SimpleGraph V} {f : V → Fin 3 → ℝ}
    (hf : IsOrthEmbedding G f) {p q x : V} (hpx : G.Adj p x) (hqx : G.Adj q x)
    {k l : Fin 3} (hkl : k ≠ l) (hk : f p k ≠ f q k) (hl : f p l ≠ f q l) :
    ∃ i, (i = k ∨ i = l) ∧ (∀ m, f x m = if m = i then f q m else f p m) ∧
      (∀ m, m ≠ k → m ≠ l → f p m = f q m) := by
  obtain ⟨-, hadj, -⟩ := hf
  obtain ⟨i, hi⟩ := hadj p x hpx
  obtain ⟨j, hj⟩ := hadj q x hqx
  have hij : i ≠ j := by
    intro h
    subst h
    by_cases hki : k = i
    · subst hki
      apply hl
      rw [hi l (Ne.symm hkl), hj l (Ne.symm hkl)]
    · apply hk
      rw [hi k hki, hj k hki]
  have hkij : k = i ∨ k = j := by
    by_contra hc
    push Not at hc
    apply hk
    rw [hi k hc.1, hj k hc.2]
  have hlij : l = i ∨ l = j := by
    by_contra hc
    push Not at hc
    apply hl
    rw [hi l hc.1, hj l hc.2]
  have hik : i = k ∨ i = l := by
    rcases hkij with h | h
    · exact Or.inl h.symm
    · rcases hlij with h' | h'
      · exact Or.inr h'.symm
      · exact absurd (h.trans h'.symm) hkl
  have hjk : j = k ∨ j = l := by
    rcases hkij with h | h
    · rcases hlij with h' | h'
      · exact absurd (h.trans h'.symm) hkl
      · exact Or.inr h'.symm
    · exact Or.inl h.symm
  refine ⟨i, hik, fun m => ?_, fun m hmk hml => ?_⟩
  · by_cases hm : m = i
    · subst hm
      rw [if_pos rfl]
      exact (hj m hij).symm
    · rw [if_neg hm]
      exact (hi m hm).symm
  · have hmi : m ≠ i := by
      rcases hik with h | h
      · rw [h]; exact hmk
      · rw [h]; exact hml
    have hmj : m ≠ j := by
      rcases hjk with h | h
      · rw [h]; exact hmk
      · rw [h]; exact hml
    rw [hi m hmi, hj m hmj]

lemma common_nbr_caseB {V : Type} {G : SimpleGraph V} {f : V → Fin 3 → ℝ}
    (hf : IsOrthEmbedding G f) {p q x : V} (hpx : G.Adj p x) (hqx : G.Adj q x)
    {k : Fin 3} (hk : f p k ≠ f q k)
    (hrest : ∀ m, m ≠ k → f p m = f q m) :
    (∀ m, m ≠ k → f x m = f p m) ∧ f x k ≠ f p k := by
  obtain ⟨hinj, hadj, -⟩ := hf
  obtain ⟨i, hi⟩ := hadj p x hpx
  obtain ⟨j, hj⟩ := hadj q x hqx
  have hik : i = k := by
    by_contra hne
    have h1 : f p k = f x k := hi k (Ne.symm hne)
    have hjk : j = k := by
      by_contra hjk
      apply hk
      rw [h1, hj k (Ne.symm hjk)]
    subst hjk
    apply hpx.ne
    apply hinj
    funext m
    by_cases hmi : m = i
    · subst hmi
      rw [hrest m hne, hj m hne]
    · exact hi m hmi
  subst hik
  refine ⟨fun m hm => (hi m hm).symm, fun h => hpx.ne (hinj (funext fun m => ?_)).symm⟩
  by_cases hm : m = i
  · subst hm; exact h
  · exact (hi m hm).symm

lemma no_k23 (V : Type) (G : SimpleGraph V) (f : V → Fin 3 → ℝ) (hf : IsOrthEmbedding G f)
    (p q : V) (hpq : p ≠ q) (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : G.Adj p a) (hpb : G.Adj p b) (hpc : G.Adj p c) (hqa : G.Adj q a) (hqb : G.Adj q b)
    (hqc : G.Adj q c) : False := by
  have hinj := hf.1
  have hPQ : f p ≠ f q := fun h => hpq (hinj h)
  by_cases hA : ∃ k l : Fin 3, k ≠ l ∧ f p k ≠ f q k ∧ f p l ≠ f q l
  · obtain ⟨k, l, hkl, hk, hl⟩ := hA
    obtain ⟨ia, hia, ha, -⟩ := common_nbr_caseA hf hpa hqa hkl hk hl
    obtain ⟨ib, hib, hb, -⟩ := common_nbr_caseA hf hpb hqb hkl hk hl
    obtain ⟨ic, hic, hc, -⟩ := common_nbr_caseA hf hpc hqc hkl hk hl
    have eq_of : ∀ {x y : V} {ix iy : Fin 3}, ix = iy →
        (∀ m, f x m = if m = ix then f q m else f p m) →
        (∀ m, f y m = if m = iy then f q m else f p m) → x = y := by
      intro x y ix iy h hx hy
      subst h
      apply hinj
      funext m
      rw [hx m, hy m]
    rcases hia with h1 | h1 <;> rcases hib with h2 | h2 <;> rcases hic with h3 | h3
    · exact hab (eq_of (h1.trans h2.symm) ha hb)
    · exact hab (eq_of (h1.trans h2.symm) ha hb)
    · exact hac (eq_of (h1.trans h3.symm) ha hc)
    · exact hbc (eq_of (h2.trans h3.symm) hb hc)
    · exact hbc (eq_of (h2.trans h3.symm) hb hc)
    · exact hac (eq_of (h1.trans h3.symm) ha hc)
    · exact hab (eq_of (h1.trans h2.symm) ha hb)
    · exact hab (eq_of (h1.trans h2.symm) ha hb)
  · push Not at hA
    have hex : ∃ k, f p k ≠ f q k := by
      by_contra h
      push Not at h
      exact hPQ (funext h)
    obtain ⟨k, hk⟩ := hex
    have hrest : ∀ m, m ≠ k → f p m = f q m := fun m hm => hA k m (Ne.symm hm) hk
    obtain ⟨ha1, ha2⟩ := common_nbr_caseB hf hpa hqa hk hrest
    obtain ⟨hb1, hb2⟩ := common_nbr_caseB hf hpb hqb hk hrest
    obtain ⟨hc1, hc2⟩ := common_nbr_caseB hf hpc hqc hk hrest
    have na : f a k - f p k ≠ 0 := sub_ne_zero.2 ha2
    have nb : f b k - f p k ≠ 0 := sub_ne_zero.2 hb2
    have nc : f c k - f p k ≠ 0 := sub_ne_zero.2 hc2
    rcases three_reals _ _ _ na nb nc with h | h | h
    · exact ortho_same_side hf hpa hpb hab ha1 hb1 h
    · exact ortho_same_side hf hpb hpc hbc hb1 hc1 h
    · exact ortho_same_side hf hpa hpc hac ha1 hc1 h

lemma ortho_not_mem_seg2 {V : Type} {G : SimpleGraph V} {f : V → Fin 3 → ℝ}
    (hf : IsOrthEmbedding G f) {p b q a : V} (hpb : G.Adj p b) (hqa : G.Adj q a)
    (hpq : p ≠ q) (hpa : p ≠ a) (hbq : b ≠ q) (hba : b ≠ a) :
    f q ∉ segment ℝ (f p) (f b) := by
  intro hmem
  obtain ⟨-, -, hdis⟩ := hf
  have hne : s(p, b) ≠ s(q, a) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpq h1
    · exact hpa h1
  obtain ⟨w, hw1, hw2, -⟩ :=
    hdis p b q a hpb hqa hne (f q) ⟨hmem, left_mem_segment ℝ _ _⟩
  rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
  · exact hpq (h1.symm.trans h2)
  · exact hpa (h1.symm.trans h2)
  · exact hbq (h1.symm.trans h2)
  · exact hba (h1.symm.trans h2)

lemma real_between (P Q A B : ℝ) (hAP : A ≠ P) (hBP : B ≠ P) (hQP : Q ≠ P)
    (h1 : (A - P) * (B - P) < 0) (h2 : (A - Q) * (B - Q) < 0) :
    (0 < (Q - P) * (B - P) ∧ |Q - P| ≤ |B - P|) ∨ (0 < (Q - P) * (A - P) ∧ |Q - P| ≤ |A - P|) := by
  rcases lt_or_gt_of_ne hAP with a | a <;> rcases lt_or_gt_of_ne hBP with b | b <;>
    rcases lt_or_gt_of_ne hQP with q | q
  · exfalso; nlinarith
  · exfalso; nlinarith
  · -- A < P, B > P, Q < P
    right
    have : A < Q := by
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨by nlinarith, ?_⟩
    rw [abs_of_neg (by linarith : Q - P < 0), abs_of_neg (by linarith : A - P < 0)]
    linarith
  · -- A < P, B > P, Q > P
    left
    have : Q < B := by
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨by nlinarith, ?_⟩
    rw [abs_of_pos (by linarith : 0 < Q - P), abs_of_pos (by linarith : 0 < B - P)]
    linarith
  · -- A > P, B < P, Q < P
    left
    have : B < Q := by
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨by nlinarith, ?_⟩
    rw [abs_of_neg (by linarith : Q - P < 0), abs_of_neg (by linarith : B - P < 0)]
    linarith
  · -- A > P, B < P, Q > P
    right
    have : Q < A := by
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨by nlinarith, ?_⟩
    rw [abs_of_pos (by linarith : 0 < Q - P), abs_of_pos (by linarith : 0 < A - P)]
    linarith
  · exfalso; nlinarith
  · exfalso; nlinarith

lemma ortho_para {V : Type} {G : SimpleGraph V} {f : V → Fin 3 → ℝ}
    (hf : IsOrthEmbedding G f) {p q a b : V} (hpq : p ≠ q) (hab : a ≠ b)
    (hpa : G.Adj p a) (hpb : G.Adj p b) (hqa : G.Adj q a) (hqb : G.Adj q b) :
    ∀ m, f a m + f b m = f p m + f q m := by
  have hinj := hf.1
  by_cases hA : ∃ k l : Fin 3, k ≠ l ∧ f p k ≠ f q k ∧ f p l ≠ f q l
  · obtain ⟨k, l, hkl, hk, hl⟩ := hA
    obtain ⟨ia, hia, ha, hoff⟩ := common_nbr_caseA hf hpa hqa hkl hk hl
    obtain ⟨ib, hib, hb, -⟩ := common_nbr_caseA hf hpb hqb hkl hk hl
    have hne : ia ≠ ib := by
      intro h
      subst h
      apply hab
      apply hinj
      funext m
      rw [ha m, hb m]
    intro m
    by_cases h1 : m = ia
    · have h2 : m ≠ ib := fun h => hne (h1.symm.trans h)
      rw [ha m, hb m, if_pos h1, if_neg h2]
      ring
    · by_cases h2 : m = ib
      · rw [ha m, hb m, if_neg h1, if_pos h2]
      · rw [ha m, hb m, if_neg h1, if_neg h2]
        have hmk : m ≠ k := by
          intro hm
          rcases hia with h | h
          · exact h1 (hm.trans h.symm)
          · rcases hib with h' | h'
            · exact h2 (hm.trans h'.symm)
            · exact hne (h.trans h'.symm)
        have hml : m ≠ l := by
          intro hm
          rcases hia with h | h
          · rcases hib with h' | h'
            · exact hne (h.trans h'.symm)
            · exact h2 (hm.trans h'.symm)
          · exact h1 (hm.trans h.symm)
        rw [hoff m hmk hml]
  · exfalso
    push Not at hA
    have hPQ : f p ≠ f q := fun h => hpq (hinj h)
    have hex : ∃ k, f p k ≠ f q k := by
      by_contra h
      push Not at h
      exact hPQ (funext h)
    obtain ⟨k, hk⟩ := hex
    have hrest : ∀ m, m ≠ k → f p m = f q m := fun m hm => hA k m (Ne.symm hm) hk
    obtain ⟨ha1, ha2⟩ := common_nbr_caseB hf hpa hqa hk hrest
    obtain ⟨hb1, hb2⟩ := common_nbr_caseB hf hpb hqb hk hrest
    have ha1' : ∀ m, m ≠ k → f a m = f q m := fun m hm => (ha1 m hm).trans (hrest m hm)
    have hb1' : ∀ m, m ≠ k → f b m = f q m := fun m hm => (hb1 m hm).trans (hrest m hm)
    have hsp := ortho_same_side hf hpa hpb hab ha1 hb1
    have hsq := ortho_same_side hf hqa hqb hab ha1' hb1'
    have hAP : f a k ≠ f p k := ha2
    have hBP : f b k ≠ f p k := hb2
    have hQP : f q k ≠ f p k := fun h => hk h.symm
    have hAQ : f a k - f q k ≠ 0 := by
      intro h
      apply hqa.ne
      apply hinj
      funext m
      by_cases hm : m = k
      · subst hm; linarith
      · exact (ha1' m hm).symm
    have hBQ : f b k - f q k ≠ 0 := by
      intro h
      apply hqb.ne
      apply hinj
      funext m
      by_cases hm : m = k
      · subst hm; linarith
      · exact (hb1' m hm).symm
    have h1 : (f a k - f p k) * (f b k - f p k) < 0 := by
      rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hAP) (sub_ne_zero.2 hBP)) with h | h
      · exact h
      · exact absurd h hsp
    have h2 : (f a k - f q k) * (f b k - f q k) < 0 := by
      rcases lt_or_gt_of_ne (mul_ne_zero hAQ hBQ) with h | h
      · exact h
      · exact absurd h hsq
    have hQp : ∀ j, j ≠ k → f q j = f p j := fun j hj => (hrest j hj).symm
    rcases real_between (f p k) (f q k) (f a k) (f b k) hAP hBP hQP h1 h2 with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact ortho_not_mem_seg2 hf hpb hqa hpq hpa.ne hqb.ne.symm hab.symm
        (ortho_seg_aux hQp hb1 c1 c2)
    · exact ortho_not_mem_seg2 hf hpa hqb hpq hpb.ne hqa.ne.symm hab
        (ortho_seg_aux hQp ha1 c1 c2)

lemma mobius_none (k : ℕ) (hk : 2 ≤ k) (f : ZMod (2 * k) → Fin 3 → ℝ) :
    ¬ IsOrthEmbedding (mobiusLadder k) f := by
  intro hf
  have hz : ∀ t : ℕ, 0 < t → t < 2 * k → (t : ZMod (2 * k)) ≠ 0 := by
    intro t h0 h1 h
    have h2 := (ZMod.natCast_eq_zero_iff t (2 * k)).1 h
    have h3 := Nat.le_of_dvd h0 h2
    omega
  have h1ne : (1 : ZMod (2 * k)) ≠ 0 := by simpa using hz 1 (by omega) (by omega)
  have hkne : (k : ZMod (2 * k)) ≠ 0 := hz k (by omega) (by omega)
  have hk1ne : (k : ZMod (2 * k)) + 1 ≠ 0 := by
    have := hz (k + 1) (by omega) (by omega)
    simpa [Nat.cast_add] using this
  have h1k : (1 : ZMod (2 * k)) ≠ k := by
    intro h
    apply hz (k - 1) (by omega) (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← h]
    exact sub_self 1
  have hkk : (k : ZMod (2 * k)) + k = 0 := by
    have := ZMod.natCast_self (2 * k)
    push_cast at this
    linear_combination this
  have hadj1 : ∀ i : ZMod (2 * k), (mobiusLadder k).Adj i (i + 1) := by
    intro i
    rw [mobiusLadder, SimpleGraph.fromRel_adj]
    exact ⟨fun h => h1ne (by linear_combination -h), Or.inl (Or.inl rfl)⟩
  have hadjk : ∀ i : ZMod (2 * k), (mobiusLadder k).Adj i (i + k) := by
    intro i
    rw [mobiusLadder, SimpleGraph.fromRel_adj]
    exact ⟨fun h => hkne (by linear_combination -h), Or.inl (Or.inr rfl)⟩
  have hstep : ∀ (i : ZMod (2 * k)) (m : Fin 3),
      f (i + 1 + k) m - f (i + 1) m = f (i + k) m - f i m := by
    intro i m
    have hpq : i ≠ i + 1 + k := fun h => hk1ne (by linear_combination -h)
    have hab : i + 1 ≠ i + k := fun h => h1k (by linear_combination h)
    have hqb : (mobiusLadder k).Adj (i + 1 + k) (i + k) := by
      have e : i + 1 + k = i + k + 1 := by ring
      rw [e]
      exact (hadj1 (i + k)).symm
    have := ortho_para hf hpq hab (hadj1 i) (hadjk i) (hadjk (i + 1)).symm hqb m
    linarith
  have hconst : ∀ (m : Fin 3) (t : ℕ), f ((t : ZMod (2 * k)) + k) m - f (t : ZMod (2 * k)) m
      = f ((0 : ZMod (2 * k)) + k) m - f 0 m := by
    intro m t
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.cast_succ, hstep, ih]
  have heq : f (k : ZMod (2 * k)) = f 0 := by
    funext m
    have := hconst m k
    rw [hkk, zero_add] at this
    linarith
  exact hkne (hf.1 heq)

theorem OMA.solution : type_of% @OMA.S_mo_324944.main :=
  ⟨fun V G f hf p q hpq a b c hab hac hbc hpa hpb hpc hqa hqb hqc =>
    no_k23 V G f hf p q hpq a b c hab hac hbc hpa hpb hpc hqa hqb hqc,
   fun k hk f => mobius_none k hk f⟩
