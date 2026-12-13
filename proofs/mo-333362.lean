import OMAStatements.S_mo_333362

open scoped Classical

namespace OMA.P_mo_333362

abbrev V (m : ℕ) : Type := Fin 2 ⊕ Fin (2 * m + 1) ⊕ Fin 4 ⊕ Fin 4

def u {m : ℕ} : V m := Sum.inl 0
def w {m : ℕ} : V m := Sum.inl 1
def cyc {m : ℕ} (i : Fin (2 * m + 1)) : V m := Sum.inr (Sum.inl i)
def a {m : ℕ} (j : Fin 4) : V m := Sum.inr (Sum.inr (Sum.inl j))
def b {m : ℕ} (j : Fin 4) : V m := Sum.inr (Sum.inr (Sum.inr j))

lemma card_V (m : ℕ) : Fintype.card (V m) = 2 * m + 11 := by
  simp only [V, Fintype.card_sum, Fintype.card_fin]
  omega

def adjDir {m : ℕ} (x y : V m) : Prop :=
  (x = u ∧ y = w) ∨
  (∃ i : Fin (2 * m + 1), i ≠ 0 ∧ x = u ∧ y = cyc i) ∨
  (∃ i : Fin (2 * m + 1), i ≠ 1 ∧ x = w ∧ y = cyc i) ∨
  (∃ i j : Fin (2 * m + 1), i ≠ j ∧ (i.val + 1) % (2 * m + 1) = j.val ∧ x = cyc i ∧ y = cyc j) ∨
  (x = cyc 0 ∧ y = a 0) ∨
  (x = cyc 1 ∧ y = b 0) ∨
  (∃ j : Fin 4, j ≠ 0 ∧ x = u ∧ y = a j) ∨
  (∃ j : Fin 4, j ≠ 0 ∧ x = w ∧ y = b j) ∨
  (∃ i j : Fin 4, i ≠ j ∧ x = a i ∧ y = a j) ∨
  (∃ i j : Fin 4, i ≠ j ∧ x = b i ∧ y = b j)

def adjRel {m : ℕ} (x y : V m) : Prop := adjDir x y ∨ adjDir y x

lemma adjDir_ne {m : ℕ} {x y : V m} (h : adjDir x y) : x ≠ y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ |
    ⟨i, j, hij, _, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, _, rfl, rfl⟩ |
    ⟨j, _, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
  all_goals intro h_eq
  all_goals simp_all [u, w, cyc, a, b]

def G (m : ℕ) : SimpleGraph (V m) where
  Adj := adjRel
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with h1 | h2
    · exact adjDir_ne h1 rfl
    · exact adjDir_ne h2 rfl⟩

lemma adj_u_w (m : ℕ) : (G m).Adj u w :=
  Or.inl (Or.inl ⟨rfl, rfl⟩)

lemma adj_u_cyc {m : ℕ} {i : Fin (2 * m + 1)} (hi : i ≠ 0) : (G m).Adj u (cyc i) :=
  Or.inl (Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩))

lemma adj_w_cyc {m : ℕ} {i : Fin (2 * m + 1)} (hi : i ≠ 1) : (G m).Adj w (cyc i) :=
  Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)))

lemma adj_cyc_step {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 1)) :
    (G m).Adj (cyc i) (cyc ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩) := by
  refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, _, ?_, rfl, rfl, rfl⟩))))
  intro heq
  have hv := congrArg Fin.val heq
  dsimp at hv
  have hlt : i.val < 2 * m + 1 := i.isLt
  by_cases hlast : i.val + 1 < 2 * m + 1
  · rw [Nat.mod_eq_of_lt hlast] at hv
    omega
  · have : i.val = 2 * m := by omega
    rw [this] at hv
    simp only [Nat.mod_self] at hv
    omega

lemma adj_cyc0_a0 (m : ℕ) : (G m).Adj (cyc 0) (a 0) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

lemma adj_cyc1_b0 (m : ℕ) : (G m).Adj (cyc 1) (b 0) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))

lemma adj_u_a {m : ℕ} {j : Fin 4} (hj : j ≠ 0) : (G m).Adj u (a j) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩)))))))

lemma adj_w_b {m : ℕ} {j : Fin 4} (hj : j ≠ 0) : (G m).Adj w (b j) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))))))))

lemma adj_a_a {m : ℕ} {i j : Fin 4} (hij : i ≠ j) : (G m).Adj (a i) (a j) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)))))))))

lemma adj_b_b {m : ℕ} {i j : Fin 4} (hij : i ≠ j) : (G m).Adj (b i) (b j) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl, rfl⟩)))))))))

def color5 (m : ℕ) : V m → Fin 5
  | Sum.inl 0 => 0
  | Sum.inl 1 => 1
  | Sum.inr (Sum.inl i) =>
      if i.val = 2 * m then 4 else if i.val % 2 = 0 then 2 else 3
  | Sum.inr (Sum.inr (Sum.inl j)) => ![0, 1, 2, 3] j
  | Sum.inr (Sum.inr (Sum.inr j)) => ![1, 0, 2, 3] j

lemma color5_valid {m : ℕ} (hm : 1 ≤ m) {x y : V m} (h : adjDir x y) :
    color5 m x ≠ color5 m y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ |
    ⟨i, j, hij, hstep, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
    ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
  · simp only [color5, u, w]; decide
  · simp only [color5, cyc, u]
    split_ifs <;> decide
  · simp only [color5, cyc, w]
    split_ifs <;> decide
  · simp only [color5, cyc]
    have hi_lt : i.val < 2 * m + 1 := i.isLt
    have hj_lt : j.val < 2 * m + 1 := j.isLt
    by_cases him : i.val = 2 * m
    · have hj0 : j.val = 0 := by rw [← hstep, him, Nat.mod_self]
      have h0m : (0 : ℕ) ≠ 2 * m := by omega
      simp only [him, ↓reduceIte, hj0, h0m, Nat.zero_mod]
      decide
    · have hij_step : j.val = i.val + 1 := by
        rw [← hstep, Nat.mod_eq_of_lt (by omega)]
      by_cases hjm : j.val = 2 * m
      · simp only [him, ↓reduceIte, hjm]
        split_ifs <;> decide
      · have hi1m : i.val + 1 ≠ 2 * m := by omega
        simp only [him, ↓reduceIte, hij_step, hi1m]
        rcases Nat.mod_two_eq_zero_or_one i.val with hp | hp
        · have hp1 : (i.val + 1) % 2 = 1 := by omega
          simp [hp, hp1]
        · have hp1 : (i.val + 1) % 2 = 0 := by omega
          simp [hp, hp1]
  · have h0m : (0 : ℕ) ≠ 2 * m := by omega
    simp only [color5, cyc, a, Fin.val_zero, h0m, ↓reduceIte, Nat.zero_mod]
    decide
  · have h1val : (1 : Fin (2 * m + 1)).val = 1 := by
      change 1 % (2 * m + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have h1m : (1 : ℕ) ≠ 2 * m := by omega
    simp only [color5, cyc, b, h1val, h1m, ↓reduceIte]
    decide
  · dsimp only [color5, u, a]
    fin_cases j <;> first | exact absurd rfl hj | decide
  · dsimp only [color5, w, b]
    fin_cases j <;> first | exact absurd rfl hj | decide
  · dsimp only [color5, a]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · dsimp only [color5, b]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

lemma G_colorable5 {m : ℕ} (hm : 1 ≤ m) : (G m).Colorable 5 :=
  ⟨SimpleGraph.Coloring.mk (color5 m) fun {x y} h => by
    rcases h with h1 | h2
    · exact color5_valid hm h1
    · exact (color5_valid hm h2).symm⟩

lemma not_colorable4 {m : ℕ} (hm : 1 ≤ m) : ¬ (G m).Colorable 4 := by
  rintro ⟨c⟩
  have h12 : c (a 1) ≠ c (a 2) := c.valid (adj_a_a (by decide))
  have h13 : c (a 1) ≠ c (a 3) := c.valid (adj_a_a (by decide))
  have h23 : c (a 2) ≠ c (a 3) := c.valid (adj_a_a (by decide))
  have ha0_eq_u : c (a 0) = c u := by
    let s : Finset (Fin 4) := {c (a 1), c (a 2), c (a 3)}
    have hs_card : s.card = 3 := by
      simp only [s, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert,
        Finset.card_singleton, not_or, h12, h13, h23, not_false_eq_true, and_self]
    have hu_nmem : c u ∉ s := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨c.valid (adj_u_a (by decide)), c.valid (adj_u_a (by decide)),
        c.valid (adj_u_a (by decide))⟩
    have ha0_nmem : c (a 0) ∉ s := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨c.valid (adj_a_a (by decide)), c.valid (adj_a_a (by decide)),
        c.valid (adj_a_a (by decide))⟩
    have huniv : insert (c u) s = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hu_nmem, hs_card, Fintype.card_fin]
    have hmem : c (a 0) ∈ insert (c u) s := huniv ▸ Finset.mem_univ _
    exact (Finset.mem_insert.mp hmem).resolve_right ha0_nmem
  have hb0_eq_w : c (b 0) = c w := by
    have hb12 : c (b 1) ≠ c (b 2) := c.valid (adj_b_b (by decide))
    have hb13 : c (b 1) ≠ c (b 3) := c.valid (adj_b_b (by decide))
    have hb23 : c (b 2) ≠ c (b 3) := c.valid (adj_b_b (by decide))
    let s : Finset (Fin 4) := {c (b 1), c (b 2), c (b 3)}
    have hs_card : s.card = 3 := by
      simp only [s, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert,
        Finset.card_singleton, not_or, hb12, hb13, hb23, not_false_eq_true, and_self]
    have hw_nmem : c w ∉ s := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨c.valid (adj_w_b (by decide)), c.valid (adj_w_b (by decide)),
        c.valid (adj_w_b (by decide))⟩
    have hb0_nmem : c (b 0) ∉ s := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨c.valid (adj_b_b (by decide)), c.valid (adj_b_b (by decide)),
        c.valid (adj_b_b (by decide))⟩
    have huniv : insert (c w) s = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hw_nmem, hs_card, Fintype.card_fin]
    have hmem : c (b 0) ∈ insert (c w) s := huniv ▸ Finset.mem_univ _
    exact (Finset.mem_insert.mp hmem).resolve_right hb0_nmem
  have huw : c u ≠ c w := c.valid (adj_u_w m)
  have hcyc_ne_u : ∀ i : Fin (2 * m + 1), c (cyc i) ≠ c u := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; rw [← ha0_eq_u]; exact c.valid (adj_cyc0_a0 m)
    · exact (c.valid (adj_u_cyc hi0)).symm
  have hcyc_ne_w : ∀ i : Fin (2 * m + 1), c (cyc i) ≠ c w := by
    intro i
    by_cases hi1 : i = 1
    · subst hi1; rw [← hb0_eq_w]; exact c.valid (adj_cyc1_b0 m)
    · exact (c.valid (adj_w_cyc hi1)).symm
  have h01_adj : (G m).Adj (cyc 0) (cyc 1) := by
    have hstep := adj_cyc_step hm (0 : Fin (2 * m + 1))
    convert hstep using 2
    ext
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
  have hc01 : c (cyc 0) ≠ c (cyc 1) := c.valid h01_adj
  have hcyc_two : ∀ i : Fin (2 * m + 1), c (cyc i) = c (cyc 0) ∨ c (cyc i) = c (cyc 1) := by
    intro i
    have hcard : ({c u, c w, c (cyc 0), c (cyc 1)} : Finset (Fin 4)).card = 4 := by
      simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        Finset.card_singleton, not_or, huw, (hcyc_ne_u 0).symm, (hcyc_ne_w 0).symm,
        (hcyc_ne_u 1).symm, (hcyc_ne_w 1).symm, hc01, not_false_eq_true, and_self]
    have huniv : ({c u, c w, c (cyc 0), c (cyc 1)} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    have hmem : c (cyc i) ∈ ({c u, c w, c (cyc 0), c (cyc 1)} : Finset (Fin 4)) :=
      huniv ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact absurd h (hcyc_ne_u i)
    · exact absurd h (hcyc_ne_w i)
    · exact Or.inl h
    · exact Or.inr h
  have hpar : ∀ k : ℕ, (hk : k < 2 * m + 1) →
      c (cyc ⟨k, hk⟩) = if k % 2 = 0 then c (cyc 0) else c (cyc 1) := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp only [Nat.zero_mod, ↓reduceIte]
        congr 1
    | succ k ih =>
        intro hk
        have hk_prev : k < 2 * m + 1 := by omega
        have hadj : (G m).Adj (cyc ⟨k, hk_prev⟩) (cyc ⟨k + 1, hk⟩) := by
          have hs := adj_cyc_step hm ⟨k, hk_prev⟩
          convert hs using 2
          ext
          exact (Nat.mod_eq_of_lt hk).symm
        have hne := (c.valid hadj).symm
        have ih_k := ih hk_prev
        rcases hcyc_two ⟨k + 1, hk⟩ with h0 | h1
        · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · simp [hk0] at ih_k
            exact absurd (h0.trans ih_k.symm) hne
          · have hmod : (k + 1) % 2 = 0 := by omega
            simp [h0, hmod]
        · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · have hmod : (k + 1) % 2 = 1 := by omega
            simp [h1, hmod]
          · simp [hk1] at ih_k
            exact absurd (h1.trans ih_k.symm) hne
  have hlast := hpar (2 * m) (by omega)
  simp only [Nat.mul_mod_right, ↓reduceIte] at hlast
  have hadj_last : (G m).Adj (cyc ⟨2 * m, by omega⟩) (cyc 0) := by
    have hs := adj_cyc_step hm ⟨2 * m, by omega⟩
    convert hs using 2
    ext
    simp
  exact c.valid hadj_last hlast

def pathColor {m : ℕ} (i₀ j : Fin (2 * m + 1)) : Fin 4 :=
  if ((j.val + (2 * m + 1) - i₀.val) % (2 * m + 1)) % 2 = 1 then 2 else 3

lemma pathColor_valid {m : ℕ} (hm : 1 ≤ m) (i₀ i j : Fin (2 * m + 1))
    (hi : i ≠ i₀) (hj : j ≠ i₀) (hstep : (i.val + 1) % (2 * m + 1) = j.val) :
    pathColor i₀ i ≠ pathColor i₀ j := by
  have hn : 0 < 2 * m + 1 := by omega
  have hdi : 0 < (i.val + (2 * m + 1) - i₀.val) % (2 * m + 1) := by
    by_contra h0
    have h0' : (i.val + (2 * m + 1) - i₀.val) % (2 * m + 1) = 0 := by omega
    have hdiv : (2 * m + 1) ∣ (i.val + (2 * m + 1) - i₀.val) := Nat.dvd_of_mod_eq_zero h0'
    rcases hdiv with ⟨q, hq⟩
    have hle : i.val + (2 * m + 1) - i₀.val < 2 * (2 * m + 1) := by omega
    have hq2 : q < 2 := by
      by_contra hge
      have := Nat.mul_le_mul_left (2 * m + 1) (show 2 ≤ q by omega)
      omega
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> apply hi <;> ext <;> omega
  have hdj : 0 < (j.val + (2 * m + 1) - i₀.val) % (2 * m + 1) := by
    by_contra h0
    have h0' : (j.val + (2 * m + 1) - i₀.val) % (2 * m + 1) = 0 := by omega
    have hdiv : (2 * m + 1) ∣ (j.val + (2 * m + 1) - i₀.val) := Nat.dvd_of_mod_eq_zero h0'
    rcases hdiv with ⟨q, hq⟩
    have hle : j.val + (2 * m + 1) - i₀.val < 2 * (2 * m + 1) := by omega
    have hq2 : q < 2 := by
      by_contra hge
      have := Nat.mul_le_mul_left (2 * m + 1) (show 2 ≤ q by omega)
      omega
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> apply hj <;> ext <;> omega
  have hdi_lt : (i.val + (2 * m + 1) - i₀.val) % (2 * m + 1) < 2 * m := by
    have hlt := Nat.mod_lt (i.val + (2 * m + 1) - i₀.val) hn
    by_contra hge
    have heq : (i.val + (2 * m + 1) - i₀.val) % (2 * m + 1) = 2 * m := by omega
    have hmod_j : (j.val + (2 * m + 1) - i₀.val) % (2 * m + 1) = 0 := by
      have : (j.val + (2 * m + 1) - i₀.val) % (2 * m + 1) =
          (i.val + 1 + (2 * m + 1) - i₀.val) % (2 * m + 1) := by
        by_cases hlast : i.val + 1 < 2 * m + 1
        · rw [← hstep, Nat.mod_eq_of_lt hlast]
        · have him : i.val = 2 * m := by omega
          rw [← hstep, him, Nat.mod_self]
          have : (2 * m + 1 + (2 * m + 1) - i₀.val) = (0 + (2 * m + 1) - i₀.val) + (2 * m + 1) := by omega
          rw [this, Nat.add_mod_right]
      rw [this]
      have : i.val + 1 + (2 * m + 1) - i₀.val = (i.val + (2 * m + 1) - i₀.val) + 1 := by omega
      rw [this, Nat.add_mod, heq]
      simp [Nat.mod_eq_of_lt hn]
    omega
  have hrel : (j.val + (2 * m + 1) - i₀.val) % (2 * m + 1) =
      (i.val + (2 * m + 1) - i₀.val) % (2 * m + 1) + 1 := by
    have hsum : (j.val + (2 * m + 1) - i₀.val) % (2 * m + 1) =
        ((i.val + (2 * m + 1) - i₀.val) + 1) % (2 * m + 1) := by
      by_cases hlast : i.val + 1 < 2 * m + 1
      · rw [← hstep, Nat.mod_eq_of_lt hlast]
        congr 1; omega
      · have him : i.val = 2 * m := by omega
        rw [← hstep, him, Nat.mod_self]
        have : (2 * m + (2 * m + 1) - i₀.val) + 1 = (0 + (2 * m + 1) - i₀.val) + (2 * m + 1) := by omega
        rw [this, Nat.add_mod_right]
    rw [hsum, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [pathColor, hrel]
  have hpar : ((i.val + (2 * m + 1) - i₀.val) % (2 * m + 1) + 1) % 2 ≠
      ((i.val + (2 * m + 1) - i₀.val) % (2 * m + 1)) % 2 := by omega
  split_ifs <;> first | omega | decide

lemma pathColor_range {m : ℕ} (i₀ j : Fin (2 * m + 1)) :
    pathColor i₀ j = 2 ∨ pathColor i₀ j = 3 := by
  simp only [pathColor]
  split_ifs <;> simp

lemma delete_u_w_colorable {m : ℕ} (hm : 1 ≤ m) :
    ((G m).deleteEdges {s(u, w)}).Colorable 4 := by
  let col : V m → Fin 4
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl i) => if i.val = 2 * m then 3 else if i.val % 2 = 0 then 1 else 2
    | Sum.inr (Sum.inr (Sum.inl j)) => j
    | Sum.inr (Sum.inr (Sum.inr j)) => j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rcases hxy with ⟨hxy_adj, hne_edge⟩
  have checkDir : ∀ p q : V m, adjDir p q → s(p, q) ≠ s(u, w) → col p ≠ col q := by
    intro p q hpq hpq_ne
    rcases hpq with ⟨rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ |
      ⟨i, j, hij, hstep, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · exact absurd rfl hpq_ne
    · simp only [col, cyc, u]; split_ifs <;> decide
    · simp only [col, cyc, w]; split_ifs <;> decide
    · simp only [col, cyc]
      have hi_lt : i.val < 2 * m + 1 := i.isLt
      by_cases him : i.val = 2 * m
      · have hj0 : j.val = 0 := by rw [← hstep, him, Nat.mod_self]
        have h0m : (0 : ℕ) ≠ 2 * m := by omega
        simp [him, h0m, hj0]
      · have hij_step : j.val = i.val + 1 := by rw [← hstep, Nat.mod_eq_of_lt (by omega)]
        by_cases hjm : j.val = 2 * m
        · simp [him, hjm]; split_ifs <;> decide
        · have hi1m : i.val + 1 ≠ 2 * m := by omega
          simp [him, hij_step, hi1m]
          rcases Nat.mod_two_eq_zero_or_one i.val with hp | hp
          · have hp1 : (i.val + 1) % 2 = 1 := by omega
            simp [hp, hp1]
          · have hp1 : (i.val + 1) % 2 = 0 := by omega
            simp [hp, hp1]
    · have h0m : (0 : ℕ) ≠ 2 * m := by omega
      simp [col, cyc, a, h0m]
    · have h1mod : 1 % (2 * m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      have h1m : (1 : ℕ) ≠ 2 * m := by omega
      simp [col, cyc, b, h1mod, h1m]
    · dsimp only [col, u, a]
      exact fun h => hj (Fin.ext (congrArg Fin.val h).symm)
    · dsimp only [col, w, b]
      exact fun h => hj (Fin.ext (congrArg Fin.val h).symm)
    · dsimp only [col, a]; exact hij
    · dsimp only [col, b]; exact hij
  rcases (show adjDir x y ∨ adjDir y x from hxy_adj) with h1 | h2
  · exact checkDir x y h1 (fun he => (G m).ne_of_adj hxy_adj (by simpa [Set.mem_singleton_iff, he] using hne_edge))
  · exact (checkDir y x h2 (fun he => (G m).ne_of_adj hxy_adj (by rw [Sym2.eq_swap] at he; simpa [Set.mem_singleton_iff, he] using hne_edge))).symm

lemma delete_cyc_step_colorable {m : ℕ} (hm : 1 ≤ m) (i₁ j₁ : Fin (2 * m + 1))
    (hstep1 : (i₁.val + 1) % (2 * m + 1) = j₁.val) :
    ((G m).deleteEdges {s(cyc i₁, cyc j₁)}).Colorable 4 := by
  let col : V m → Fin 4
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl i) => pathColor j₁ i
    | Sum.inr (Sum.inr (Sum.inl j)) => j
    | Sum.inr (Sum.inr (Sum.inr j)) => ![1, 0, 2, 3] j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rcases hxy with ⟨hxy_adj, hne_edge⟩
  have checkDir : ∀ p q : V m, adjDir p q → s(p, q) ≠ s(cyc i₁, cyc j₁) → col p ≠ col q := by
    intro p q hpq hpq_ne
    rcases hpq with ⟨rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ |
      ⟨i, j, hij, hstep, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · simp only [col, u, w]; decide
    · rcases pathColor_range j₁ i with h | h <;> simp [col, cyc, u, h]
    · rcases pathColor_range j₁ i with h | h <;> simp [col, cyc, w, h]
    · by_cases hj_eq : j = j₁
      · subst hj_eq
        have hi_eq : i = i₁ := by
          ext
          have hn : 0 < 2 * m + 1 := by omega
          have hi_lt : i.val < 2 * m + 1 := i.isLt
          have hi1_lt : i₁.val < 2 * m + 1 := i₁.isLt
          by_cases h1 : i.val + 1 < 2 * m + 1 <;> by_cases h2 : i₁.val + 1 < 2 * m + 1
          · rw [Nat.mod_eq_of_lt h1] at hstep; rw [Nat.mod_eq_of_lt h2] at hstep1; omega
          · rw [Nat.mod_eq_of_lt h1] at hstep
            have : i₁.val = 2 * m := by omega
            rw [this, Nat.mod_self] at hstep1; omega
          · rw [Nat.mod_eq_of_lt h2] at hstep1
            have : i.val = 2 * m := by omega
            rw [this, Nat.mod_self] at hstep; omega
          · omega
        subst hi_eq
        exact absurd rfl hpq_ne
      · by_cases hi_eq : i = j₁
        · have hdi : (j₁.val + (2 * m + 1) - j₁.val) % (2 * m + 1) = 0 := by
            have : j₁.val + (2 * m + 1) - j₁.val = 2 * m + 1 := by omega
            rw [this, Nat.mod_self]
          have hdj : (j.val + (2 * m + 1) - j₁.val) % (2 * m + 1) = 1 := by
            have hjj : j.val = (j₁.val + 1) % (2 * m + 1) := by rw [← hi_eq]; exact hstep.symm
            by_cases hlast : j₁.val + 1 < 2 * m + 1
            · rw [hjj, Nat.mod_eq_of_lt hlast]
              have : j₁.val + 1 + (2 * m + 1) - j₁.val = (2 * m + 1) + 1 := by omega
              rw [this, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by omega)
            · have : j₁.val = 2 * m := by omega
              rw [hjj, this, Nat.mod_self]
              have : 0 + (2 * m + 1) - 2 * m = 1 := by omega
              rw [this]
              exact Nat.mod_eq_of_lt (by omega)
          rw [hi_eq]
          dsimp only [col, cyc, pathColor]
          rw [hdi, hdj]
          decide
        · exact pathColor_valid hm j₁ i j hi_eq hj_eq hstep
    · rcases pathColor_range j₁ 0 with h | h <;> simp [col, cyc, a, h]
    · rcases pathColor_range j₁ 1 with h | h <;> simp [col, cyc, b, h]
    · dsimp only [col, u, a]
      exact fun h => hj (Fin.ext (congrArg Fin.val h).symm)
    · dsimp only [col, w, b]
      fin_cases j <;> first | exact absurd rfl hj | decide
    · dsimp only [col, a]; exact hij
    · dsimp only [col, b]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  rcases (show adjDir x y ∨ adjDir y x from hxy_adj) with h1 | h2
  · exact checkDir x y h1 (fun he => (G m).ne_of_adj hxy_adj (by simpa [Set.mem_singleton_iff, he] using hne_edge))
  · exact (checkDir y x h2 (fun he => (G m).ne_of_adj hxy_adj (by rw [Sym2.eq_swap] at he; simpa [Set.mem_singleton_iff, he] using hne_edge))).symm

lemma delete_u_cyc_or_cyc0_a0_colorable {m : ℕ} (hm : 1 ≤ m) (i₀ : Fin (2 * m + 1)) :
    ((G m).deleteEdges {if i₀ = 0 then s(cyc 0, a 0) else s(u, cyc i₀)}).Colorable 4 := by
  let col : V m → Fin 4
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl i) => if i = i₀ then 0 else pathColor i₀ i
    | Sum.inr (Sum.inr (Sum.inl j)) => j
    | Sum.inr (Sum.inr (Sum.inr j)) => ![1, 0, 2, 3] j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rcases hxy with ⟨hxy_adj, hne_edge⟩
  let e := if i₀ = 0 then s(cyc 0, a 0) else s(u, cyc i₀)
  have checkDir : ∀ p q : V m, adjDir p q → s(p, q) ≠ e → col p ≠ col q := by
    intro p q hpq hpq_ne
    rcases hpq with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ |
      ⟨i, j, hij, hstep, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · simp only [col, u, w]; decide
    · by_cases hii : i = i₀
      · subst hii
        have hi0' : i ≠ 0 := hi
        simp [e, hi0'] at hpq_ne
      · rcases pathColor_range i₀ i with h | h <;> simp [col, cyc, u, hii, h]
    · by_cases hii : i = i₀
      · simp [col, cyc, w, hii]
      · rcases pathColor_range i₀ i with h | h <;> simp [col, cyc, w, hii, h]
    · by_cases hii : i = i₀ <;> by_cases hji : j = i₀
      · exact absurd (hii.trans hji.symm) hij
      · rcases pathColor_range i₀ j with h | h <;> simp [col, cyc, hii, hji, h]
      · rcases pathColor_range i₀ i with h | h <;> simp [col, cyc, hii, hji, h]
      · simp only [col, cyc, hii, hji, ↓reduceIte]
        exact pathColor_valid hm i₀ i j hii hji hstep
    · by_cases hi0 : i₀ = 0
      · subst hi0; simp [e] at hpq_ne
      · rcases pathColor_range i₀ 0 with h | h <;> simp [col, cyc, a, Ne.symm hi0, h]
    · by_cases hi1 : i₀ = 1
      · simp [col, cyc, b, hi1]
      · rcases pathColor_range i₀ 1 with h | h <;> simp [col, cyc, b, h] <;> split_ifs <;> decide
    · dsimp only [col, u, a]
      exact fun h => hj (Fin.ext (congrArg Fin.val h).symm)
    · dsimp only [col, w, b]
      fin_cases j <;> first | exact absurd rfl hj | decide
    · dsimp only [col, a]; exact hij
    · dsimp only [col, b]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  rcases (show adjDir x y ∨ adjDir y x from hxy_adj) with h1 | h2
  · exact checkDir x y h1 (fun he => (G m).ne_of_adj hxy_adj (by simpa [e, Set.mem_singleton_iff, he] using hne_edge))
  · exact (checkDir y x h2 (fun he => (G m).ne_of_adj hxy_adj (by rw [Sym2.eq_swap] at he; simpa [e, Set.mem_singleton_iff, he] using hne_edge))).symm

lemma delete_w_cyc_or_cyc1_b0_colorable {m : ℕ} (hm : 1 ≤ m) (i₀ : Fin (2 * m + 1)) :
    ((G m).deleteEdges {if i₀ = 1 then s(cyc 1, b 0) else s(w, cyc i₀)}).Colorable 4 := by
  let col : V m → Fin 4
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl i) => if i = i₀ then 1 else pathColor i₀ i
    | Sum.inr (Sum.inr (Sum.inl j)) => j
    | Sum.inr (Sum.inr (Sum.inr j)) => ![1, 0, 2, 3] j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rcases hxy with ⟨hxy_adj, hne_edge⟩
  let e := if i₀ = 1 then s(cyc 1, b 0) else s(w, cyc i₀)
  have checkDir : ∀ p q : V m, adjDir p q → s(p, q) ≠ e → col p ≠ col q := by
    intro p q hpq hpq_ne
    rcases hpq with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ |
      ⟨i, j, hij, hstep, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · simp only [col, u, w]; decide
    · by_cases hii : i = i₀
      · simp [col, cyc, u, hii]
      · rcases pathColor_range i₀ i with h | h <;> simp [col, cyc, u, hii, h]
    · by_cases hii : i = i₀
      · subst hii
        have hi1' : i ≠ 1 := hi
        simp [e, hi1'] at hpq_ne
      · rcases pathColor_range i₀ i with h | h <;> simp [col, cyc, w, hii, h]
    · by_cases hii : i = i₀ <;> by_cases hji : j = i₀
      · exact absurd (hii.trans hji.symm) hij
      · rcases pathColor_range i₀ j with h | h <;> simp [col, cyc, hii, hji, h]
      · rcases pathColor_range i₀ i with h | h <;> simp [col, cyc, hii, hji, h]
      · simp only [col, cyc, hii, hji, ↓reduceIte]
        exact pathColor_valid hm i₀ i j hii hji hstep
    · by_cases hi0 : i₀ = 0
      · simp [col, cyc, a, hi0]
      · rcases pathColor_range i₀ 0 with h | h <;> simp [col, cyc, a, h] <;> split_ifs <;> decide
    · by_cases hi1 : i₀ = 1
      · subst hi1; simp [e] at hpq_ne
      · rcases pathColor_range i₀ 1 with h | h <;> simp [col, cyc, b, Ne.symm hi1, h]
    · dsimp only [col, u, a]
      exact fun h => hj (Fin.ext (congrArg Fin.val h).symm)
    · dsimp only [col, w, b]
      fin_cases j <;> first | exact absurd rfl hj | decide
    · dsimp only [col, a]; exact hij
    · dsimp only [col, b]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  rcases (show adjDir x y ∨ adjDir y x from hxy_adj) with h1 | h2
  · exact checkDir x y h1 (fun he => (G m).ne_of_adj hxy_adj (by simpa [e, Set.mem_singleton_iff, he] using hne_edge))
  · exact (checkDir y x h2 (fun he => (G m).ne_of_adj hxy_adj (by rw [Sym2.eq_swap] at he; simpa [e, Set.mem_singleton_iff, he] using hne_edge))).symm

lemma delete_A_colorable_aux {m : ℕ} (hm : 1 ≤ m) (e : Sym2 (V m))
    (colA : Fin 4 → Fin 4) (hA0 : colA 0 ≠ 0)
    (hAu : ∀ j : Fin 4, j ≠ 0 → s(u, a j) ≠ e → colA j ≠ 0)
    (hAA : ∀ i j : Fin 4, i ≠ j → s(a i, a j) ≠ e → colA i ≠ colA j) :
    ((G m).deleteEdges {e}).Colorable 4 := by
  let col : V m → Fin 4
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl i) => if i = 0 then 0 else pathColor 0 i
    | Sum.inr (Sum.inr (Sum.inl j)) => colA j
    | Sum.inr (Sum.inr (Sum.inr j)) => ![1, 0, 2, 3] j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rcases hxy with ⟨hxy_adj, hne_edge⟩
  have checkDir : ∀ p q : V m, adjDir p q → s(p, q) ≠ e → col p ≠ col q := by
    intro p q hpq hpq_ne
    rcases hpq with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ |
      ⟨i, j, hij, hstep, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · simp only [col, u, w]; decide
    · rcases pathColor_range 0 i with h | h <;> simp [col, cyc, u, hi, h]
    · by_cases hi0 : i = 0
      · simp [col, cyc, w, hi0]
      · rcases pathColor_range 0 i with h | h <;> simp [col, cyc, w, hi0, h]
    · by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · exact absurd (hi0.trans hj0.symm) hij
      · rcases pathColor_range 0 j with h | h <;> simp [col, cyc, hi0, hj0, h]
      · rcases pathColor_range 0 i with h | h <;> simp [col, cyc, hi0, hj0, h]
      · simp only [col, cyc, hi0, hj0, ↓reduceIte]
        exact pathColor_valid hm 0 i j hi0 hj0 hstep
    · simp only [col, cyc, a, ↓reduceIte]
      exact hA0.symm
    · have h10 : (1 : Fin (2 * m + 1)) ≠ 0 := by
        intro h0
        have hv : (1 : Fin (2 * m + 1)).val = 0 := congrArg Fin.val h0
        have h1v : (1 : Fin (2 * m + 1)).val = 1 := by
          change 1 % (2 * m + 1) = 1
          exact Nat.mod_eq_of_lt (by omega)
        omega
      rcases pathColor_range 0 1 with h | h <;> simp [col, cyc, b, h10] <;> rw [h] <;> decide
    · exact (hAu j hj hpq_ne).symm
    · dsimp only [col, w, b]
      fin_cases j <;> first | exact absurd rfl hj | decide
    · exact hAA i j hij hpq_ne
    · dsimp only [col, b]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  rcases (show adjDir x y ∨ adjDir y x from hxy_adj) with h1 | h2
  · exact checkDir x y h1 (fun he => (G m).ne_of_adj hxy_adj (by simpa [Set.mem_singleton_iff, he] using hne_edge))
  · exact (checkDir y x h2 (fun he => (G m).ne_of_adj hxy_adj (by rw [Sym2.eq_swap] at he; simpa [Set.mem_singleton_iff, he] using hne_edge))).symm

lemma delete_B_colorable_aux {m : ℕ} (hm : 1 ≤ m) (e : Sym2 (V m))
    (colB : Fin 4 → Fin 4) (hB0 : colB 0 ≠ 1)
    (hBw : ∀ j : Fin 4, j ≠ 0 → s(w, b j) ≠ e → colB j ≠ 1)
    (hBB : ∀ i j : Fin 4, i ≠ j → s(b i, b j) ≠ e → colB i ≠ colB j) :
    ((G m).deleteEdges {e}).Colorable 4 := by
  let col : V m → Fin 4
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl i) => if i = 1 then 1 else pathColor 1 i
    | Sum.inr (Sum.inr (Sum.inl j)) => j
    | Sum.inr (Sum.inr (Sum.inr j)) => colB j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rcases hxy with ⟨hxy_adj, hne_edge⟩
  have checkDir : ∀ p q : V m, adjDir p q → s(p, q) ≠ e → col p ≠ col q := by
    intro p q hpq hpq_ne
    rcases hpq with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ |
      ⟨i, j, hij, hstep, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · simp only [col, u, w]; decide
    · by_cases hi1 : i = 1
      · simp [col, cyc, u, hi1]
      · rcases pathColor_range 1 i with h | h <;> simp [col, cyc, u, hi1, h]
    · rcases pathColor_range 1 i with h | h <;> simp [col, cyc, w, hi, h]
    · by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1
      · exact absurd (hi1.trans hj1.symm) hij
      · rcases pathColor_range 1 j with h | h <;> simp [col, cyc, hi1, hj1, h]
      · rcases pathColor_range 1 i with h | h <;> simp [col, cyc, hi1, hj1, h]
      · simp only [col, cyc, hi1, hj1, ↓reduceIte]
        exact pathColor_valid hm 1 i j hi1 hj1 hstep
    · have h01 : (0 : Fin (2 * m + 1)) ≠ 1 := by
        intro h0
        have hv : (0 : Fin (2 * m + 1)).val = (1 : Fin (2 * m + 1)).val := congrArg Fin.val h0
        have h1v : (1 : Fin (2 * m + 1)).val = 1 := by
          change 1 % (2 * m + 1) = 1
          exact Nat.mod_eq_of_lt (by omega)
        have h0v : (0 : Fin (2 * m + 1)).val = 0 := rfl
        omega
      rcases pathColor_range 1 0 with h | h <;> simp [col, cyc, a, h01] <;> rw [h] <;> decide
    · simp only [col, cyc, b, ↓reduceIte]
      exact hB0.symm
    · dsimp only [col, u, a]
      exact fun h => hj (Fin.ext (congrArg Fin.val h).symm)
    · exact (hBw j hj hpq_ne).symm
    · dsimp only [col, a]; exact hij
    · exact hBB i j hij hpq_ne
  rcases (show adjDir x y ∨ adjDir y x from hxy_adj) with h1 | h2
  · exact checkDir x y h1 (fun he => (G m).ne_of_adj hxy_adj (by simpa [Set.mem_singleton_iff, he] using hne_edge))
  · exact (checkDir y x h2 (fun he => (G m).ne_of_adj hxy_adj (by rw [Sym2.eq_swap] at he; simpa [Set.mem_singleton_iff, he] using hne_edge))).symm

lemma delete_edge_colorable {m : ℕ} (hm : 1 ≤ m) {x y : V m} (hxy : (G m).Adj x y) :
    ((G m).deleteEdges {s(x, y)}).Colorable 4 := by
  have hdir : ∀ p q : V m, adjDir p q → ((G m).deleteEdges {s(p, q)}).Colorable 4 := by
    intro p q hpq
    rcases hpq with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ |
      ⟨i, j, hij, hstep, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · exact delete_u_w_colorable hm
    · simpa [hi] using delete_u_cyc_or_cyc0_a0_colorable hm i
    · simpa [hi] using delete_w_cyc_or_cyc1_b0_colorable hm i
    · exact delete_cyc_step_colorable hm i j hstep
    · simpa using delete_u_cyc_or_cyc0_a0_colorable hm 0
    · simpa using delete_w_cyc_or_cyc1_b0_colorable hm 1
    · fin_cases j
      · exact absurd rfl hj
      · refine delete_A_colorable_aux hm s(u, a 1) ![1, 0, 2, 3] (by decide) ?_ ?_
        · intro k hk hne; fin_cases k <;> first | exact absurd rfl hk | exact absurd rfl hne | decide
        · intro k l hkl _; fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | decide
      · refine delete_A_colorable_aux hm s(u, a 2) ![1, 2, 0, 3] (by decide) ?_ ?_
        · intro k hk hne; fin_cases k <;> first | exact absurd rfl hk | exact absurd rfl hne | decide
        · intro k l hkl _; fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | decide
      · refine delete_A_colorable_aux hm s(u, a 3) ![1, 2, 3, 0] (by decide) ?_ ?_
        · intro k hk hne; fin_cases k <;> first | exact absurd rfl hk | exact absurd rfl hne | decide
        · intro k l hkl _; fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | decide
    · fin_cases j
      · exact absurd rfl hj
      · refine delete_B_colorable_aux hm s(w, b 1) ![0, 1, 2, 3] (by decide) ?_ ?_
        · intro k hk hne; fin_cases k <;> first | exact absurd rfl hk | exact absurd rfl hne | decide
        · intro k l hkl _; fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | decide
      · refine delete_B_colorable_aux hm s(w, b 2) ![0, 2, 1, 3] (by decide) ?_ ?_
        · intro k hk hne; fin_cases k <;> first | exact absurd rfl hk | exact absurd rfl hne | decide
        · intro k l hkl _; fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | decide
      · refine delete_B_colorable_aux hm s(w, b 3) ![0, 2, 3, 1] (by decide) ?_ ?_
        · intro k hk hne; fin_cases k <;> first | exact absurd rfl hk | exact absurd rfl hne | decide
        · intro k l hkl _; fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | decide
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · refine delete_A_colorable_aux hm s(a 0, a 1) ![1, 1, 2, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_A_colorable_aux hm s(a 0, a 2) ![1, 2, 1, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_A_colorable_aux hm s(a 0, a 3) ![1, 2, 3, 1] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_A_colorable_aux hm s(a 1, a 0) ![1, 1, 2, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · exact absurd rfl hij
      · refine delete_A_colorable_aux hm s(a 1, a 2) ![1, 2, 2, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_A_colorable_aux hm s(a 1, a 3) ![1, 2, 3, 2] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_A_colorable_aux hm s(a 2, a 0) ![1, 2, 1, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_A_colorable_aux hm s(a 2, a 1) ![1, 2, 2, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · exact absurd rfl hij
      · refine delete_A_colorable_aux hm s(a 2, a 3) ![1, 3, 2, 2] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_A_colorable_aux hm s(a 3, a 0) ![1, 2, 3, 1] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_A_colorable_aux hm s(a 3, a 1) ![1, 2, 3, 2] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_A_colorable_aux hm s(a 3, a 2) ![1, 3, 2, 2] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · exact absurd rfl hij
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · refine delete_B_colorable_aux hm s(b 0, b 1) ![0, 0, 2, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_B_colorable_aux hm s(b 0, b 2) ![0, 2, 0, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_B_colorable_aux hm s(b 0, b 3) ![0, 2, 3, 0] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_B_colorable_aux hm s(b 1, b 0) ![0, 0, 2, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · exact absurd rfl hij
      · refine delete_B_colorable_aux hm s(b 1, b 2) ![0, 2, 2, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_B_colorable_aux hm s(b 1, b 3) ![0, 2, 3, 2] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_B_colorable_aux hm s(b 2, b 0) ![0, 2, 0, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_B_colorable_aux hm s(b 2, b 1) ![0, 2, 2, 3] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · exact absurd rfl hij
      · refine delete_B_colorable_aux hm s(b 2, b 3) ![0, 3, 2, 2] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_B_colorable_aux hm s(b 3, b 0) ![0, 2, 3, 0] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_B_colorable_aux hm s(b 3, b 1) ![0, 2, 3, 2] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · refine delete_B_colorable_aux hm s(b 3, b 2) ![0, 3, 2, 2] (by decide) ?_ ?_
        · intro k hk _; fin_cases k <;> first | exact absurd rfl hk | decide
        · intro k l hkl hne; fin_cases k <;> fin_cases l <;>
            first | exact absurd rfl hkl | exact absurd rfl hne |
              exact absurd Sym2.eq_swap hne | decide
      · exact absurd rfl hij
  rcases (show adjDir x y ∨ adjDir y x from hxy) with h1 | h2
  · exact hdir x y h1
  · rw [Sym2.eq_swap]
    exact hdir y x h2

lemma critical_G {m : ℕ} (hm : 1 ≤ m) : OMA.S_mo_333362.Critical (G m) 5 := by
  refine ⟨G_colorable5 hm, not_colorable4 hm, ?_, ?_⟩
  · intro v
    have hex : ∃ y : V m, (G m).Adj v y := by
      rcases v with i | i | j | j
      · fin_cases i
        · exact ⟨w, adj_u_w m⟩
        · exact ⟨u, (adj_u_w m).symm⟩
      · exact ⟨cyc ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩, adj_cyc_step hm i⟩
      · fin_cases j
        · exact ⟨a 1, adj_a_a (by decide)⟩
        · exact ⟨a 0, adj_a_a (by decide)⟩
        · exact ⟨a 0, adj_a_a (by decide)⟩
        · exact ⟨a 0, adj_a_a (by decide)⟩
      · fin_cases j
        · exact ⟨b 1, adj_b_b (by decide)⟩
        · exact ⟨b 0, adj_b_b (by decide)⟩
        · exact ⟨b 0, adj_b_b (by decide)⟩
        · exact ⟨b 0, adj_b_b (by decide)⟩
    rcases hex with ⟨y, hvy⟩
    rcases delete_edge_colorable hm hvy with ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk (fun z => c z.1) fun {z₁ z₂} h => ?_⟩
    apply c.valid
    refine ⟨h, fun hadj => ?_⟩
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    rcases hadj.1 with ⟨hz1, _⟩ | ⟨_, hz2⟩
    · exact z₁.2 (by simp [hz1])
    · exact z₂.2 (by simp [hz2])
  · intro H hH
    have hex : ∃ x y : V m, (G m).Adj x y ∧ ¬ H.Adj x y := by
      by_contra hnone
      push Not at hnone
      exact hH.not_ge hnone
    rcases hex with ⟨x, y, hxy, hnot⟩
    rcases delete_edge_colorable hm hxy with ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk c fun {p q} hpq => ?_⟩
    apply c.valid
    refine ⟨hH.le hpq, fun hadj => ?_⟩
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hpq
    · exact hnot hpq.symm

lemma compl_adj_of {m : ℕ} {x y : V m} (hne : x ≠ y) (h1 : ¬ adjDir x y) (h2 : ¬ adjDir y x) :
    (G m)ᶜ.Adj x y :=
  ⟨hne, fun h => Or.elim h h1 h2⟩

lemma compl_connected {m : ℕ} (hm : 2 ≤ m) : ((G m)ᶜ).Connected := by
  have reach0 : ∀ x : V m, (G m)ᶜ.Reachable (cyc 0) x := by
    have hadj_c0_u : (G m)ᶜ.Adj (cyc 0) u := by
      refine compl_adj_of (by simp [cyc, u]) ?_ ?_
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
        · exact hi hy.symm
    have hadj_c0_aj : ∀ j : Fin 4, j ≠ 0 → (G m)ᶜ.Adj (cyc 0) (a j) := by
      intro j hj
      refine compl_adj_of (by simp [cyc, a]) ?_ ?_
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
        · exact hj hy
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
    have hadj_c0_b : ∀ j : Fin 4, (G m)ᶜ.Adj (cyc 0) (b j) := by
      intro j
      refine compl_adj_of (by simp [cyc, b]) ?_ ?_
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
        · omega
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
    have hadj_a1_w : (G m)ᶜ.Adj (a 1) w := by
      refine compl_adj_of (by simp [a, w]) ?_ ?_
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
    have hadj_u_a0 : (G m)ᶜ.Adj u (a 0) := by
      refine compl_adj_of (by simp [u, a]) ?_ ?_
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
        · exact hj' hy.symm
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, j', hij, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨j', hj', hx, hy⟩ | ⟨i, j', hij, hx, hy⟩ | ⟨i, j', hij, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
    have hadj_cyc_far : ∀ i j : Fin (2 * m + 1), i ≠ j →
        (i.val + 1) % (2 * m + 1) ≠ j.val → (j.val + 1) % (2 * m + 1) ≠ i.val →
        (G m)ᶜ.Adj (cyc i) (cyc j) := by
      intro i j hij h1 h2
      refine compl_adj_of (by intro heq; apply hij; simp [cyc] at heq; exact heq) ?_ ?_
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨i', j', _, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
        · subst hx hy; exact h1 hst
      · intro h
        rcases h with ⟨hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨i', j', _, hst, hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩
          <;> simp [u, w, cyc, a, b] at hx hy
        · subst hx hy; exact h2 hst
    intro x
    rcases x with k | i | j | j
    · fin_cases k
      · exact hadj_c0_u.reachable
      · exact (hadj_c0_aj 1 (by decide)).reachable.trans hadj_a1_w.reachable
    · have hi_lt : i.val < 2 * m + 1 := i.isLt
      by_cases hi0 : i.val = 0
      · have : i = 0 := Fin.ext hi0
        subst this; exact SimpleGraph.Reachable.refl _
      · by_cases hi1 : i.val = 1
        · have : i = 1 := Fin.ext (by
            rw [hi1]; exact (Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)).symm)
          have h3 : (G m)ᶜ.Adj (cyc 0) (cyc ⟨3, by omega⟩) :=
            hadj_cyc_far 0 ⟨3, by omega⟩ (Fin.ne_of_val_ne (by
                change (0 : Fin (2 * m + 1)).val ≠ 3
                rw [Fin.val_zero]; decide))
              (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)])
              (by simp [Nat.mod_eq_of_lt (by omega : 4 < 2 * m + 1)])
          have h31 : (G m)ᶜ.Adj (cyc ⟨3, by omega⟩) (cyc i) :=
            hadj_cyc_far ⟨3, by omega⟩ i (Fin.ne_of_val_ne (by simp [hi1]))
              (by simp [hi1, Nat.mod_eq_of_lt (by omega : 4 < 2 * m + 1)])
              (by simp [hi1, Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1)])
          exact h3.reachable.trans h31.reachable
        · by_cases him : i.val = 2 * m
          · have h2 : (G m)ᶜ.Adj (cyc 0) (cyc ⟨2, by omega⟩) :=
              hadj_cyc_far 0 ⟨2, by omega⟩ (Fin.ne_of_val_ne (by
                  change (0 : Fin (2 * m + 1)).val ≠ 2
                  rw [Fin.val_zero]; decide))
                (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)])
                (by simp [Nat.mod_eq_of_lt (by omega : 3 < 2 * m + 1)])
            have h2m : (G m)ᶜ.Adj (cyc ⟨2, by omega⟩) (cyc i) :=
              hadj_cyc_far ⟨2, by omega⟩ i (Fin.ne_of_val_ne (by change 2 ≠ i.val; omega))
                (by simp [him, Nat.mod_eq_of_lt (by omega : 3 < 2 * m + 1)]; omega)
                (by simp [him])
            exact h2.reachable.trans h2m.reachable
          · have h0i : (G m)ᶜ.Adj (cyc 0) (cyc i) :=
              hadj_cyc_far 0 i (Fin.ne_of_val_ne (by
                  change (0 : Fin (2 * m + 1)).val ≠ i.val; rw [Fin.val_zero]; omega))
                (by
                  rw [show ((0 : Fin (2 * m + 1)).val + 1) % (2 * m + 1) = 1 by
                    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]]
                  exact Ne.symm hi1)
                (by
                  rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < 2 * m + 1)]
                  change i.val + 1 ≠ (0 : Fin (2 * m + 1)).val
                  rw [Fin.val_zero]; omega)
            exact h0i.reachable
    · fin_cases j
      · exact hadj_c0_u.reachable.trans hadj_u_a0.reachable
      · exact (hadj_c0_aj 1 (by decide)).reachable
      · exact (hadj_c0_aj 2 (by decide)).reachable
      · exact (hadj_c0_aj 3 (by decide)).reachable
    · exact (hadj_c0_b j).reachable
  exact ⟨fun x y => (reach0 x).symm.trans (reach0 y)⟩

lemma between_u_w_le {m : ℕ} (c : (G m).Coloring (Fin 5)) :
    OMA.S_mo_333362.between (G m) c (c u) (c w) ≤ 144 := by
  let small : Finset (V m) :=
    {u, w, cyc 0, cyc 1, a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3}
  have hsmall_card : small.card ≤ 12 := by
    simp only [small]
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hmem_small : ∀ p : V m, c p = c u ∨ c p = c w → p ∈ small := by
    intro p hp
    rcases p with k | i | j | j
    · fin_cases k <;> simp [small, u, w]
    · by_cases hi0 : i = 0
      · subst hi0; simp [small, cyc]
      · by_cases hi1 : i = 1
        · subst hi1; simp [small, cyc]
        · rcases hp with hcu | hcw
          · exact absurd hcu (c.valid (adj_u_cyc hi0)).symm
          · exact absurd hcw (c.valid (adj_w_cyc hi1)).symm
    · fin_cases j <;> simp [small, a]
    · fin_cases j <;> simp [small, b]
  have hsub : (Finset.univ : Finset (V m × V m)).filter
      (fun p => c p.1 = c u ∧ c p.2 = c w ∧ (G m).Adj p.1 p.2) ⊆ small ×ˢ small := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
    exact ⟨hmem_small p.1 (Or.inl hp.1), hmem_small p.2 (Or.inr hp.2.1)⟩
  calc OMA.S_mo_333362.between (G m) c (c u) (c w)
      ≤ (small ×ˢ small).card := Finset.card_le_card hsub
    _ = small.card * small.card := Finset.card_product small small
    _ ≤ 12 * 12 := Nat.mul_le_mul hsmall_card hsmall_card
    _ = 144 := by norm_num

end OMA.P_mo_333362

theorem OMA.solution : type_of% @OMA.S_mo_333362.main := by
  intro h
  obtain ⟨n₀, hn₀⟩ := h 5 (by norm_num) (1 / 2) (by norm_num)
  let m := max 2 (n₀ + 800)
  have hm1 : 1 ≤ m := le_trans (by norm_num) (le_max_left 2 _)
  have hm2 : 2 ≤ m := le_max_left 2 _
  have hcard_ge : n₀ ≤ Fintype.card (OMA.P_mo_333362.V m) := by
    rw [OMA.P_mo_333362.card_V]
    have := le_max_right 2 (n₀ + 800)
    omega
  obtain ⟨c, hc⟩ := hn₀ (OMA.P_mo_333362.V m) (OMA.P_mo_333362.G m) hcard_ge
    (OMA.P_mo_333362.critical_G hm1) (OMA.P_mo_333362.compl_connected hm2)
  have hne : c OMA.P_mo_333362.u ≠ c OMA.P_mo_333362.w :=
    c.valid (OMA.P_mo_333362.adj_u_w m)
  have hlow := hc (c OMA.P_mo_333362.u) (c OMA.P_mo_333362.w) hne
  have hhigh : (OMA.S_mo_333362.between (OMA.P_mo_333362.G m) c
      (c OMA.P_mo_333362.u) (c OMA.P_mo_333362.w) : ℝ) ≤ 144 := by
    exact_mod_cast OMA.P_mo_333362.between_u_w_le c
  have hm_ge : (800 : ℝ) ≤ (m : ℝ) := by
    have : 800 ≤ m := le_trans (by omega) (le_max_right 2 (n₀ + 800))
    exact_mod_cast this
  rw [OMA.P_mo_333362.card_V] at hlow
  push_cast at hlow
  linarith
