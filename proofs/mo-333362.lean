import OMAStatements.S_mo_333362

/-!
Disproof using the Hajós join `G = H(C_{2m+1} + K₂, K₅)` for arbitrarily large `m`:
`G` is 5-color-critical, its complement `Gᶜ` is connected (every vertex is within
distance 2 of `h₂`), yet in any proper 5-coloring of `G`, the colors of `h₁` and `h₂`
have at most `3 · 5 = 15` edges between them, failing the linear lower bound `(2m+7)/5 · (1 - 1/2)`.
-/

namespace OMA.Proof_mo_333362

def cycAdj (m : ℕ) (i j : Fin (2 * m + 1)) : Prop :=
  (i.val + 1) % (2 * m + 1) = j.val ∨ (j.val + 1) % (2 * m + 1) = i.val

lemma cycAdj_symm {m : ℕ} {i j : Fin (2 * m + 1)} (h : cycAdj m i j) : cycAdj m j i :=
  h.symm

lemma cycAdj_irrefl {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 1)) : ¬ cycAdj m i i := by
  rintro (h | h) <;>
  · have hi : i.val < 2 * m + 1 := i.isLt
    have hmod : (i.val + 1) % (2 * m + 1) = if i.val + 1 < 2 * m + 1 then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : i.val + 1 = 2 * m + 1 := by omega
        rw [heq, Nat.mod_self]
    rw [hmod] at h
    split_ifs at h <;> omega

def cycDist (m : ℕ) (i₀ i : Fin (2 * m + 1)) : ℕ :=
  (i.val + (2 * m + 1) - i₀.val) % (2 * m + 1)

lemma cycDist_lt (m : ℕ) (i₀ i : Fin (2 * m + 1)) : cycDist m i₀ i < 2 * m + 1 :=
  Nat.mod_lt _ (by omega)

lemma cycDist_eq_zero_iff {m : ℕ} (i₀ i : Fin (2 * m + 1)) :
    cycDist m i₀ i = 0 ↔ i = i₀ := by
  have hi : i.val < 2 * m + 1 := i.isLt
  have hi₀ : i₀.val < 2 * m + 1 := i₀.isLt
  dsimp [cycDist]
  rw [Nat.dvd_iff_mod_eq_zero.symm]
  constructor
  · intro hdvd
    ext
    rcases hdvd with ⟨q, hq⟩
    have hle : i.val + (2 * m + 1) - i₀.val < 2 * (2 * m + 1) := by omega
    have hq_le : q < 2 := by nlinarith
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
  · intro heq
    subst heq
    have : i.val + (2 * m + 1) - i.val = 2 * m + 1 := by omega
    rw [this]

lemma cycDist_step {m : ℕ} (i₀ i j : Fin (2 * m + 1))
    (h : (i.val + 1) % (2 * m + 1) = j.val) :
    cycDist m i₀ j = (cycDist m i₀ i + 1) % (2 * m + 1) := by
  have hi : i.val < 2 * m + 1 := i.isLt
  have hi₀ : i₀.val < 2 * m + 1 := i₀.isLt
  dsimp [cycDist]
  rw [← h]
  have h1 : (i.val + 1) % (2 * m + 1) + (2 * m + 1) - i₀.val ≡
      (i.val + (2 * m + 1) - i₀.val) + 1 [MOD (2 * m + 1)] := by
    rw [Nat.ModEq]
    by_cases hlt : i.val + 1 < 2 * m + 1
    · rw [Nat.mod_eq_of_lt hlt]
      have : i.val + 1 + (2 * m + 1) - i₀.val = i.val + (2 * m + 1) - i₀.val + 1 := by omega
      rw [this]
    · have heq : i.val + 1 = 2 * m + 1 := by omega
      rw [heq, Nat.mod_self, zero_add]
      have hdiff : i.val + (2 * m + 1) - i₀.val + 1 = (2 * m + 1 - i₀.val) + (2 * m + 1) := by omega
      rw [hdiff, Nat.add_mod_right]
  have h2 : (i.val + (2 * m + 1) - i₀.val) + 1 ≡
      (i.val + (2 * m + 1) - i₀.val) % (2 * m + 1) + 1 [MOD (2 * m + 1)] :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq _ _).symm
  exact h1.trans h2

def cyc3Color (m : ℕ) (i₀ i : Fin (2 * m + 1)) : Fin 3 :=
  if cycDist m i₀ i = 0 then 2
  else if cycDist m i₀ i % 2 = 1 then 1
  else 0

lemma cyc3Color_eq_two_iff {m : ℕ} (i₀ i : Fin (2 * m + 1)) :
    cyc3Color m i₀ i = 2 ↔ i = i₀ := by
  dsimp [cyc3Color]
  split_ifs with h0 h1
  · exact ⟨fun _ => (cycDist_eq_zero_iff i₀ i).mp h0, fun _ => rfl⟩
  · exact ⟨fun h => by simp at h, fun heq => absurd ((cycDist_eq_zero_iff i₀ i).mpr heq) h0⟩
  · exact ⟨fun h => by simp at h, fun heq => absurd ((cycDist_eq_zero_iff i₀ i).mpr heq) h0⟩

lemma cyc3Color_proper {m : ℕ} (hm : 1 ≤ m) (i₀ : Fin (2 * m + 1))
    {i j : Fin (2 * m + 1)} (hadj : cycAdj m i j) :
    cyc3Color m i₀ i ≠ cyc3Color m i₀ j := by
  suffices key : ∀ a b : Fin (2 * m + 1), (a.val + 1) % (2 * m + 1) = b.val →
      cyc3Color m i₀ a ≠ cyc3Color m i₀ b by
    rcases hadj with h | h
    · exact key i j h
    · exact (key j i h).symm
  intro a b hab
  have hstep := cycDist_step i₀ a b hab
  have hda : cycDist m i₀ a < 2 * m + 1 := cycDist_lt m i₀ a
  dsimp [cyc3Color]
  by_cases ha0 : cycDist m i₀ a = 0
  · have hb : cycDist m i₀ b = 1 := by
      rw [hstep, ha0, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos ha0, if_neg (by omega), if_pos (by rw [hb])]
    decide
  · by_cases ha2m : cycDist m i₀ a = 2 * m
    · have hb : cycDist m i₀ b = 0 := by
        rw [hstep, ha2m, Nat.mod_self]
      have ha1 : cycDist m i₀ a % 2 ≠ 1 := by omega
      rw [if_neg ha0, if_neg ha1, if_pos hb]
      decide
    · have hb : cycDist m i₀ b = cycDist m i₀ a + 1 := by
        rw [hstep, Nat.mod_eq_of_lt (by omega)]
      have hb0 : cycDist m i₀ b ≠ 0 := by omega
      rw [if_neg ha0, if_neg hb0]
      split_ifs with h1 h2 h3
      · omega
      · decide
      · decide
      · omega

def cycNext {m : ℕ} (i : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩

lemma cycAdj_iff_cycNext {m : ℕ} (i j : Fin (2 * m + 1)) :
    cycAdj m i j ↔ j = cycNext i ∨ i = cycNext j := by
  simp [cycAdj, cycNext, Fin.ext_iff, eq_comm]

def cyc2ColorDel (m : ℕ) (i₀ i : Fin (2 * m + 1)) : Fin 2 :=
  ⟨cycDist m (cycNext i₀) i % 2, Nat.mod_lt _ (by decide)⟩

lemma cyc2ColorDel_proper {m : ℕ} (_hm : 1 ≤ m) (i₀ : Fin (2 * m + 1))
    {i j : Fin (2 * m + 1)} (hadj : cycAdj m i j)
    (hdel : ¬ ((i = i₀ ∧ j = cycNext i₀) ∨ (i = cycNext i₀ ∧ j = i₀))) :
    cyc2ColorDel m i₀ i ≠ cyc2ColorDel m i₀ j := by
  suffices key : ∀ a b : Fin (2 * m + 1), (a.val + 1) % (2 * m + 1) = b.val →
      a ≠ i₀ → cyc2ColorDel m i₀ a ≠ cyc2ColorDel m i₀ b by
    rcases hadj with h | h
    · refine key i j h ?_
      intro hi
      apply hdel
      left
      refine ⟨hi, ?_⟩
      ext
      rw [← h, hi]
      rfl
    · refine (key j i h ?_).symm
      intro hj
      apply hdel
      right
      refine ⟨?_, hj⟩
      ext
      rw [← h, hj]
      rfl
  intro a b hab hne
  have hstep := cycDist_step (cycNext i₀) a b hab
  have hda : cycDist m (cycNext i₀) a < 2 * m + 1 := cycDist_lt m (cycNext i₀) a
  have hnot2m : cycDist m (cycNext i₀) a ≠ 2 * m := by
    intro h2m
    apply hne
    have hstep_a : cycDist m (cycNext i₀) (cycNext a) = 0 := by
      rw [cycDist_step (cycNext i₀) a (cycNext a) rfl, h2m, Nat.mod_self]
    have ha_next := (cycDist_eq_zero_iff (cycNext i₀) (cycNext a)).mp hstep_a
    have hval : (a.val + 1) % (2 * m + 1) = (i₀.val + 1) % (2 * m + 1) :=
      congrArg Fin.val ha_next
    ext
    have ha_lt : a.val < 2 * m + 1 := a.isLt
    have hi_lt : i₀.val < 2 * m + 1 := i₀.isLt
    by_cases ha1 : a.val + 1 < 2 * m + 1 <;> by_cases hi1 : i₀.val + 1 < 2 * m + 1
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hi1] at hval; omega
    · have hi_eq : i₀.val + 1 = 2 * m + 1 := by omega
      rw [Nat.mod_eq_of_lt ha1, hi_eq, Nat.mod_self] at hval; omega
    · have ha_eq : a.val + 1 = 2 * m + 1 := by omega
      rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hi1] at hval; omega
    · omega
  have hb : cycDist m (cycNext i₀) b = cycDist m (cycNext i₀) a + 1 := by
    rw [hstep, Nat.mod_eq_of_lt (by omega)]
  intro hcol
  have hmod := congrArg Fin.val hcol
  dsimp [cyc2ColorDel] at hmod
  rw [hb] at hmod
  omega

lemma cyc_not_2_colorable {m : ℕ} (_hm : 1 ≤ m) {c : Fin (2 * m + 1) → Fin 2}
    (hc : ∀ i j, cycAdj m i j → c i ≠ c j) : False := by
  have hstep : ∀ k : ℕ, k ≤ 2 * m → ∀ (hk : k < 2 * m + 1),
      (k % 2 = 0 → c ⟨k, hk⟩ = c 0) ∧
      (k % 2 = 1 → c ⟨k, hk⟩ ≠ c 0) := by
    intro k
    induction k with
    | zero =>
      intro _ hk
      exact ⟨fun _ => rfl, fun h => by simp at h⟩
    | succ k ih =>
      intro hle hk
      obtain ⟨ih0, ih1⟩ := ih (by omega) (by omega)
      have hadj : cycAdj m ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        left
        dsimp
        exact Nat.mod_eq_of_lt hk
      have hne := hc _ _ hadj
      constructor
      · intro hev
        have hkodd : k % 2 = 1 := by omega
        have hprev := ih1 hkodd
        have h01 : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by decide
        exact h01 _ _ (c 0) hne.symm hprev
      · intro hodd
        have hkev : k % 2 = 0 := by omega
        have hprev := ih0 hkev
        rw [← hprev]
        exact hne.symm
  have h2m := (hstep (2 * m) le_rfl (by omega)).1 (by omega)
  have hadj0 : cycAdj m ⟨2 * m, by omega⟩ 0 := by
    left
    change (2 * m + 1) % (2 * m + 1) = 0
    exact Nat.mod_self _
  exact hc _ _ hadj0 h2m

abbrev HVert (m : ℕ) := Sum (Fin (2 * m + 1)) (Fin 6)

def rAdj (t₁ t₂ : Fin 6) : Bool :=
  t₁ != t₂ && ((t₁ == 0 && t₂ != 2) || (t₂ == 0 && t₁ != 2) || (2 ≤ t₁.val && 2 ≤ t₂.val))

lemma rAdj_symm : ∀ t₁ t₂ : Fin 6, rAdj t₁ t₂ = true → rAdj t₂ t₁ = true := by decide
lemma rAdj_irrefl : ∀ t : Fin 6, rAdj t t = false := by decide

def hajosAdj (m : ℕ) : HVert m → HVert m → Prop
  | Sum.inl i, Sum.inl j => cycAdj m i j
  | Sum.inl i, Sum.inr t => (t = 0 ∧ i ≠ 0) ∨ t = 1 ∨ (t = 2 ∧ i = 0)
  | Sum.inr t, Sum.inl i => (t = 0 ∧ i ≠ 0) ∨ t = 1 ∨ (t = 2 ∧ i = 0)
  | Sum.inr t₁, Sum.inr t₂ => rAdj t₁ t₂ = true

def hajosGraph (m : ℕ) (hm : 1 ≤ m) : SimpleGraph (HVert m) where
  Adj := hajosAdj m
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp only [hajosAdj] at h ⊢
    · exact cycAdj_symm h
    · exact h
    · exact h
    · exact rAdj_symm _ _ h⟩
  loopless := ⟨by
    intro u h
    cases u with
    | inl i => exact cycAdj_irrefl hm i h
    | inr t =>
      change rAdj t t = true at h
      rw [rAdj_irrefl t] at h
      cases h⟩

lemma hajos_inl_inr (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m + 1)) (t : Fin 6) :
    (hajosGraph m hm).Adj (Sum.inl i) (Sum.inr t) ↔ (t = 0 ∧ i ≠ 0) ∨ t = 1 ∨ (t = 2 ∧ i = 0) :=
  Iff.rfl

lemma hajos_inr_inl (m : ℕ) (hm : 1 ≤ m) (t : Fin 6) (i : Fin (2 * m + 1)) :
    (hajosGraph m hm).Adj (Sum.inr t) (Sum.inl i) ↔ (t = 0 ∧ i ≠ 0) ∨ t = 1 ∨ (t = 2 ∧ i = 0) :=
  Iff.rfl

lemma hajosGraph_compl_connected (m : ℕ) (hm : 1 ≤ m) :
    (hajosGraph m hm)ᶜ.Connected := by
  have hreach : ∀ u : HVert m, (hajosGraph m hm)ᶜ.Reachable u (Sum.inr 1) := by
    intro u
    rcases u with i | t
    · have h1 : (hajosGraph m hm)ᶜ.Adj (Sum.inl i) (Sum.inr 3) := by
        refine ⟨Sum.inl_ne_inr, ?_⟩
        rw [hajos_inl_inr]
        rintro (⟨h, _⟩ | h | ⟨h, _⟩) <;> exact absurd h (by decide)
      have h2 : (hajosGraph m hm)ᶜ.Adj (Sum.inr 3) (Sum.inr 1) := by
        refine ⟨by simp, ?_⟩
        change ¬ rAdj 3 1 = true
        decide
      exact h1.reachable.trans h2.reachable
    · fin_cases t
      · have h1 : (hajosGraph m hm)ᶜ.Adj (Sum.inr 0) (Sum.inr 2) := by
          refine ⟨by simp, ?_⟩
          change ¬ rAdj 0 2 = true
          decide
        have h2 : (hajosGraph m hm)ᶜ.Adj (Sum.inr 2) (Sum.inr 1) := by
          refine ⟨by simp, ?_⟩
          change ¬ rAdj 2 1 = true
          decide
        exact h1.reachable.trans h2.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨by simp, by change ¬ rAdj 2 1 = true; decide⟩
      · exact SimpleGraph.Adj.reachable ⟨by simp, by change ¬ rAdj 3 1 = true; decide⟩
      · exact SimpleGraph.Adj.reachable ⟨by simp, by change ¬ rAdj 4 1 = true; decide⟩
      · exact SimpleGraph.Adj.reachable ⟨by simp, by change ¬ rAdj 5 1 = true; decide⟩
  have : Nonempty (HVert m) := ⟨Sum.inr 1⟩
  exact SimpleGraph.Connected.mk (fun u v => (hreach u).trans (hreach v).symm)

lemma hajosGraph_colorable_5 (m : ℕ) (hm : 1 ≤ m) :
    (hajosGraph m hm).Colorable 5 := by
  let col : HVert m → Fin 5
    | Sum.inl i => ⟨(cyc3Color m 0 i).val, by omega⟩
    | Sum.inr 0 => 3
    | Sum.inr 1 => 4
    | Sum.inr 2 => 3
    | Sum.inr 3 => 0
    | Sum.inr 4 => 1
    | Sum.inr 5 => 2
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v hadj
  rcases u with i | t₁ <;> rcases v with j | t₂
  · have hc := cyc3Color_proper hm 0 hadj
    intro h
    apply hc
    ext
    simpa [col] using h
  · rw [hajos_inl_inr] at hadj
    rcases hadj with ⟨rfl, hi0⟩ | rfl | ⟨rfl, rfl⟩
    · have hne2 : cyc3Color m 0 i ≠ 2 := (cyc3Color_eq_two_iff 0 i).not.mpr hi0
      have hlt : (cyc3Color m 0 i).val < 3 := (cyc3Color m 0 i).isLt
      simp [col, Fin.ext_iff]
      omega
    · have hlt : (cyc3Color m 0 i).val < 3 := (cyc3Color m 0 i).isLt
      simp [col, Fin.ext_iff]
      omega
    · have heq : cyc3Color m 0 0 = 2 := (cyc3Color_eq_two_iff 0 0).mpr rfl
      simp [col, heq]
  · rw [hajos_inr_inl] at hadj
    rcases hadj with ⟨rfl, hj0⟩ | rfl | ⟨rfl, rfl⟩
    · have hne2 : cyc3Color m 0 j ≠ 2 := (cyc3Color_eq_two_iff 0 j).not.mpr hj0
      have hlt : (cyc3Color m 0 j).val < 3 := (cyc3Color m 0 j).isLt
      simp [col, Fin.ext_iff]
      omega
    · have hlt : (cyc3Color m 0 j).val < 3 := (cyc3Color m 0 j).isLt
      simp [col, Fin.ext_iff]
      omega
    · have heq : cyc3Color m 0 0 = 2 := (cyc3Color_eq_two_iff 0 0).mpr rfl
      simp [col, heq]
  · change rAdj t₁ t₂ = true at hadj
    have hok : ∀ a b : Fin 6, rAdj a b = true →
        ![(3 : Fin 5), 4, 3, 0, 1, 2] a ≠ ![3, 4, 3, 0, 1, 2] b := by decide
    have h := hok t₁ t₂ hadj
    fin_cases t₁ <;> fin_cases t₂ <;> exact h

lemma hajosGraph_not_colorable_4 (m : ℕ) (hm : 1 ≤ m) :
    ¬ (hajosGraph m hm).Colorable 4 := by
  rintro ⟨c⟩
  have hk4 : ∀ a b : Fin 6, rAdj a b = true → c (Sum.inr a) ≠ c (Sum.inr b) :=
    fun a b hab => c.valid hab
  have hw_x : c (Sum.inr 2) ≠ c (Sum.inr 3) := hk4 2 3 (by decide)
  have hw_y : c (Sum.inr 2) ≠ c (Sum.inr 4) := hk4 2 4 (by decide)
  have hw_z : c (Sum.inr 2) ≠ c (Sum.inr 5) := hk4 2 5 (by decide)
  have hx_y : c (Sum.inr 3) ≠ c (Sum.inr 4) := hk4 3 4 (by decide)
  have hx_z : c (Sum.inr 3) ≠ c (Sum.inr 5) := hk4 3 5 (by decide)
  have hy_z : c (Sum.inr 4) ≠ c (Sum.inr 5) := hk4 4 5 (by decide)
  have hh1_x : c (Sum.inr 0) ≠ c (Sum.inr 3) := hk4 0 3 (by decide)
  have hh1_y : c (Sum.inr 0) ≠ c (Sum.inr 4) := hk4 0 4 (by decide)
  have hh1_z : c (Sum.inr 0) ≠ c (Sum.inr 5) := hk4 0 5 (by decide)
  have hh1_w : c (Sum.inr 0) = c (Sum.inr 2) := by
    have key : ∀ a b c1 d e : Fin 4,
        b ≠ c1 → b ≠ d → b ≠ e → c1 ≠ d → c1 ≠ e → d ≠ e →
        a ≠ c1 → a ≠ d → a ≠ e → a = b := by decide
    exact key _ _ _ _ _ hw_x hw_y hw_z hx_y hx_z hy_z hh1_x hh1_y hh1_z
  have hvi_h1 : ∀ i : Fin (2 * m + 1), c (Sum.inl i) ≠ c (Sum.inr 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hh1_w]
      exact c.valid (by simp [hajosGraph, hajosAdj])
    · exact c.valid (by simp [hajosGraph, hajosAdj, hi])
  have hvi_h2 : ∀ i : Fin (2 * m + 1), c (Sum.inl i) ≠ c (Sum.inr 1) := by
    intro i
    exact c.valid (by simp [hajosGraph, hajosAdj])
  have hh1_h2 : c (Sum.inr 0) ≠ c (Sum.inr 1) := hk4 0 1 (by decide)
  have pair_two : ∀ a b : Fin 4, a ≠ b →
      ∃ f : Fin 4 → Fin 2, ∀ x y : Fin 4, x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y → f x ≠ f y := by
    decide
  obtain ⟨f, hf⟩ := pair_two (c (Sum.inr 0)) (c (Sum.inr 1)) hh1_h2
  refine cyc_not_2_colorable hm (c := fun i => f (c (Sum.inl i))) ?_
  intro i j hadj
  exact hf _ _ (hvi_h1 i) (hvi_h2 i) (hvi_h1 j) (hvi_h2 j) (c.valid hadj)

lemma mkDelColorable {m : ℕ} {hm : 1 ≤ m} {u v : HVert m} (col : HVert m → Fin 4)
    (hcol : ∀ x y, (hajosGraph m hm).Adj x y → s(x, y) ≠ s(u, v) → col x ≠ col y) :
    ((hajosGraph m hm).deleteEdges {s(u, v)}).Colorable 4 := by
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hxy
  rw [SimpleGraph.deleteEdges_adj] at hxy
  exact hcol x y hxy.1 (by simpa [Set.mem_singleton_iff] using hxy.2)

lemma color_via_cyc3 {m : ℕ} {hm : 1 ≤ m} {u v : HVert m} (i₀ : Fin (2 * m + 1))
    (rcol : Fin 6 → Fin 4)
    (hR : ∀ t₁ t₂ : Fin 6, rAdj t₁ t₂ = true →
      s(Sum.inr t₁, Sum.inr t₂) ≠ s(u, v) → rcol t₁ ≠ rcol t₂)
    (hLR : ∀ (i : Fin (2 * m + 1)) (t : Fin 6), (hajosGraph m hm).Adj (Sum.inl i) (Sum.inr t) →
      s(Sum.inl i, Sum.inr t) ≠ s(u, v) →
      (⟨(cyc3Color m i₀ i).val, by omega⟩ : Fin 4) ≠ rcol t) :
    ((hajosGraph m hm).deleteEdges {s(u, v)}).Colorable 4 := by
  let col : HVert m → Fin 4
    | Sum.inl i => ⟨(cyc3Color m i₀ i).val, by omega⟩
    | Sum.inr t => rcol t
  refine mkDelColorable col ?_
  intro x y hxy hne
  rcases x with i | t₁ <;> rcases y with j | t₂
  · have hc := cyc3Color_proper hm i₀ hxy
    intro h
    apply hc
    ext
    simpa [col] using h
  · exact hLR i t₂ hxy hne
  · exact (hLR j t₁ hxy.symm (by rwa [Sym2.eq_swap])).symm
  · exact hR t₁ t₂ hxy hne

lemma del_inl_inr_colorable {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 1)) (t : Fin 6)
    (hit : (hajosGraph m hm).Adj (Sum.inl i) (Sum.inr t)) :
    ((hajosGraph m hm).deleteEdges {s(Sum.inl i, Sum.inr t)}).Colorable 4 := by
  fin_cases t <;> rw [hajos_inl_inr] at hit
  · rcases hit with ⟨_, hi0⟩ | h | ⟨h, _⟩
    · refine color_via_cyc3 i ![2, 3, 2, 0, 1, 3] (fun a b h _ => (by decide : ∀ x y : Fin 6, rAdj x y = true → ![(2 : Fin 4), 3, 2, 0, 1, 3] x ≠ ![2, 3, 2, 0, 1, 3] y) a b h) ?_
      intro a t hat hne
      fin_cases t <;> rw [hajos_inl_inr] at hat
      · have hax : a ≠ i := by rintro rfl; exact hne rfl
        have hne2 : cyc3Color m i a ≠ 2 := (cyc3Color_eq_two_iff i a).not.mpr hax
        have hlt : (cyc3Color m i a).val < 3 := (cyc3Color m i a).isLt
        simp [Fin.ext_iff]; omega
      · have hlt : (cyc3Color m i a).val < 3 := (cyc3Color m i a).isLt
        simp [Fin.ext_iff]; omega
      · rcases hat with ⟨h1, _⟩ | h1 | ⟨_, rfl⟩
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · have hne2 : cyc3Color m i 0 ≠ 2 := (cyc3Color_eq_two_iff i 0).not.mpr (Ne.symm hi0)
          have hlt : (cyc3Color m i 0).val < 3 := (cyc3Color m i 0).isLt
          simp [Fin.ext_iff]; omega
      · rcases hat with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
      · rcases hat with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
      · rcases hat with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · refine color_via_cyc3 i ![3, 2, 3, 0, 1, 2] (fun a b h _ => (by decide : ∀ x y : Fin 6, rAdj x y = true → ![(3 : Fin 4), 2, 3, 0, 1, 2] x ≠ ![3, 2, 3, 0, 1, 2] y) a b h) ?_
    intro a t hat hne
    fin_cases t <;> rw [hajos_inl_inr] at hat
    · have hlt : (cyc3Color m i a).val < 3 := (cyc3Color m i a).isLt
      simp [Fin.ext_iff]; omega
    · have hax : a ≠ i := by rintro rfl; exact hne rfl
      have hne2 : cyc3Color m i a ≠ 2 := (cyc3Color_eq_two_iff i a).not.mpr hax
      have hlt : (cyc3Color m i a).val < 3 := (cyc3Color m i a).isLt
      simp [Fin.ext_iff]; omega
    · have hlt : (cyc3Color m i a).val < 3 := (cyc3Color m i a).isLt
      simp [Fin.ext_iff]; omega
    · rcases hat with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    · rcases hat with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    · rcases hat with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  · rcases hit with ⟨h, _⟩ | h | ⟨_, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · refine color_via_cyc3 0 ![2, 3, 2, 0, 1, 3] (fun a b h _ => (by decide : ∀ x y : Fin 6, rAdj x y = true → ![(2 : Fin 4), 3, 2, 0, 1, 3] x ≠ ![2, 3, 2, 0, 1, 3] y) a b h) ?_
      intro a t hat hne
      fin_cases t <;> rw [hajos_inl_inr] at hat
      · rcases hat with ⟨_, ha0⟩ | h1 | ⟨h1, _⟩
        · have hne2 : cyc3Color m 0 a ≠ 2 := (cyc3Color_eq_two_iff 0 a).not.mpr ha0
          have hlt : (cyc3Color m 0 a).val < 3 := (cyc3Color m 0 a).isLt
          simp [Fin.ext_iff]; omega
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
      · have hlt : (cyc3Color m 0 a).val < 3 := (cyc3Color m 0 a).isLt
        simp [Fin.ext_iff]; omega
      · rcases hat with ⟨h1, _⟩ | h1 | ⟨_, rfl⟩
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd rfl hne
      · rcases hat with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
      · rcases hat with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
      · rcases hat with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  · rcases hit with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
  · rcases hit with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
  · rcases hit with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)

lemma hajosGraph_del_edge_colorable_4 (m : ℕ) (hm : 1 ≤ m) (u v : HVert m)
    (huv : (hajosGraph m hm).Adj u v) :
    ((hajosGraph m hm).deleteEdges {s(u, v)}).Colorable 4 := by
  rcases u with i | t₁ <;> rcases v with j | t₂
  · have hij : j = cycNext i ∨ i = cycNext j := (cycAdj_iff_cycNext i j).mp huv
    suffices key : ∀ i₀ : Fin (2 * m + 1),
        ((hajosGraph m hm).deleteEdges {s(Sum.inl i₀, Sum.inl (cycNext i₀))}).Colorable 4 by
      rcases hij with rfl | rfl
      · exact key i
      · rw [Sym2.eq_swap]
        exact key j
    intro i₀
    let rcol : Fin 6 → Fin 4 := ![2, 3, 2, 0, 1, 3]
    let col : HVert m → Fin 4
      | Sum.inl x => ⟨(cyc2ColorDel m i₀ x).val, by omega⟩
      | Sum.inr t => rcol t
    refine mkDelColorable col ?_
    intro x y hxy hne
    rcases x with a | sa <;> rcases y with b | sb
    · have hdel : ¬ ((a = i₀ ∧ b = cycNext i₀) ∨ (a = cycNext i₀ ∧ b = i₀)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne rfl
        · exact hne Sym2.eq_swap
      have hc := cyc2ColorDel_proper hm i₀ hxy hdel
      intro h
      apply hc
      ext
      simpa [col] using h
    · fin_cases sb <;> rw [hajos_inl_inr] at hxy
      · have hlt : (cyc2ColorDel m i₀ a).val < 2 := (cyc2ColorDel m i₀ a).isLt
        simp [col, rcol, Fin.ext_iff]; omega
      · have hlt : (cyc2ColorDel m i₀ a).val < 2 := (cyc2ColorDel m i₀ a).isLt
        simp [col, rcol, Fin.ext_iff]; omega
      · have hlt : (cyc2ColorDel m i₀ a).val < 2 := (cyc2ColorDel m i₀ a).isLt
        simp [col, rcol, Fin.ext_iff]; omega
      · rcases hxy with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases hxy with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases hxy with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
    · fin_cases sa <;> rw [hajos_inr_inl] at hxy
      · have hlt : (cyc2ColorDel m i₀ b).val < 2 := (cyc2ColorDel m i₀ b).isLt
        simp [col, rcol, Fin.ext_iff]; omega
      · have hlt : (cyc2ColorDel m i₀ b).val < 2 := (cyc2ColorDel m i₀ b).isLt
        simp [col, rcol, Fin.ext_iff]; omega
      · have hlt : (cyc2ColorDel m i₀ b).val < 2 := (cyc2ColorDel m i₀ b).isLt
        simp [col, rcol, Fin.ext_iff]; omega
      · rcases hxy with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases hxy with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases hxy with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
    · change rAdj sa sb = true at hxy
      have hok : ∀ a b : Fin 6, rAdj a b = true → rcol a ≠ rcol b := by decide
      exact hok sa sb hxy
  · exact del_inl_inr_colorable hm i t₂ huv
  · rw [Sym2.eq_swap]
    exact del_inl_inr_colorable hm j t₁ huv.symm
  · suffices key : ∀ a b : Fin 6, a < b → rAdj a b = true →
        ((hajosGraph m hm).deleteEdges {s(Sum.inr a, Sum.inr b)}).Colorable 4 by
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact key t₁ t₂ hlt huv
      · exact absurd huv ((hajosGraph m hm).loopless.irrefl _)
      · rw [Sym2.eq_swap]
        exact key t₂ t₁ hgt huv.symm
    intro a b hlt hab
    have lr_std : ∀ rcol : Fin 6 → Fin 4, rcol 0 = 2 → rcol 1 = 3 → rcol 2 ≠ 2 →
        ∀ (i : Fin (2 * m + 1)) (t : Fin 6), (hajosGraph m hm).Adj (Sum.inl i) (Sum.inr t) →
        s(Sum.inl i, Sum.inr t) ≠ s(Sum.inr a, Sum.inr b) →
        (⟨(cyc3Color m 0 i).val, by omega⟩ : Fin 4) ≠ rcol t := by
      intro rcol hr0 hr1 hr2 i t hat _
      rw [hajos_inl_inr] at hat
      rcases hat with ⟨rfl, hi0⟩ | rfl | ⟨rfl, rfl⟩
      · have hne2 : cyc3Color m 0 i ≠ 2 := (cyc3Color_eq_two_iff 0 i).not.mpr hi0
        have hlti : (cyc3Color m 0 i).val < 3 := (cyc3Color m 0 i).isLt
        rw [hr0]; simp [Fin.ext_iff]; omega
      · have hlti : (cyc3Color m 0 i).val < 3 := (cyc3Color m 0 i).isLt
        rw [hr1]; simp [Fin.ext_iff]; omega
      · have heq2 : cyc3Color m 0 0 = 2 := (cyc3Color_eq_two_iff 0 0).mpr rfl
        simp [heq2, Fin.ext_iff]
        intro hc
        apply hr2
        ext
        exact hc.symm
    have h01 : ∀ (rcol : Fin 6 → Fin 4),
        (∀ x y : Fin 6, rAdj x y = true → s(x, y) ≠ s(a, b) → rcol x ≠ rcol y) →
        ∀ t₁ t₂ : Fin 6, rAdj t₁ t₂ = true →
          (s(Sum.inr t₁, Sum.inr t₂) : Sym2 (HVert m)) ≠ s(Sum.inr a, Sum.inr b) → rcol t₁ ≠ rcol t₂ := by
      intro rcol h t₁ t₂ ht hne
      apply h t₁ t₂ ht
      intro heq
      apply hne
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    fin_cases a <;> fin_cases b <;> first | exact absurd hlt (by decide) | exact absurd hab (by decide) | skip
    · refine color_via_cyc3 0 ![3, 3, 3, 0, 1, 2] (h01 _ (by decide)) ?_
      intro i t hat _
      fin_cases t <;> rw [hajos_inl_inr] at hat
      · have hlti : (cyc3Color m 0 i).val < 3 := (cyc3Color m 0 i).isLt; simp [Fin.ext_iff]; omega
      · have hlti : (cyc3Color m 0 i).val < 3 := (cyc3Color m 0 i).isLt; simp [Fin.ext_iff]; omega
      · have hlti : (cyc3Color m 0 i).val < 3 := (cyc3Color m 0 i).isLt; simp [Fin.ext_iff]; omega
      · rcases hat with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases hat with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases hat with ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact absurd h (by decide)
    · exact color_via_cyc3 0 ![2, 3, 3, 2, 0, 1] (h01 _ (by decide)) (lr_std _ rfl rfl (by decide))
    · exact color_via_cyc3 0 ![2, 3, 3, 0, 2, 1] (h01 _ (by decide)) (lr_std _ rfl rfl (by decide))
    · exact color_via_cyc3 0 ![2, 3, 3, 0, 1, 2] (h01 _ (by decide)) (lr_std _ rfl rfl (by decide))
    · exact color_via_cyc3 0 ![2, 3, 0, 0, 1, 3] (h01 _ (by decide)) (lr_std _ rfl rfl (by decide))
    · exact color_via_cyc3 0 ![2, 3, 0, 1, 0, 3] (h01 _ (by decide)) (lr_std _ rfl rfl (by decide))
    · exact color_via_cyc3 0 ![2, 3, 0, 1, 3, 0] (h01 _ (by decide)) (lr_std _ rfl rfl (by decide))
    · exact color_via_cyc3 0 ![2, 3, 0, 1, 1, 3] (h01 _ (by decide)) (lr_std _ rfl rfl (by decide))
    · exact color_via_cyc3 0 ![2, 3, 0, 1, 3, 1] (h01 _ (by decide)) (lr_std _ rfl rfl (by decide))
    · exact color_via_cyc3 0 ![2, 3, 0, 3, 1, 1] (h01 _ (by decide)) (lr_std _ rfl rfl (by decide))

lemma hajosGraph_critical (m : ℕ) (hm : 1 ≤ m) :
    OMA.S_mo_333362.Critical (hajosGraph m hm) 5 := by
  refine ⟨hajosGraph_colorable_5 m hm, hajosGraph_not_colorable_4 m hm, ?_, ?_⟩
  · intro v
    have hnbr : ∃ u : HVert m, (hajosGraph m hm).Adj v u := by
      rcases v with i | t
      · exact ⟨Sum.inr 1, by simp [hajosGraph, hajosAdj]⟩
      · fin_cases t
        · exact ⟨Sum.inr 1, by change rAdj 0 1 = true; decide⟩
        · exact ⟨Sum.inr 0, by change rAdj 1 0 = true; decide⟩
        · exact ⟨Sum.inr 3, by change rAdj 2 3 = true; decide⟩
        · exact ⟨Sum.inr 2, by change rAdj 3 2 = true; decide⟩
        · exact ⟨Sum.inr 2, by change rAdj 4 2 = true; decide⟩
        · exact ⟨Sum.inr 2, by change rAdj 5 2 = true; decide⟩
    obtain ⟨u, huv⟩ := hnbr
    obtain ⟨c⟩ := hajosGraph_del_edge_colorable_4 m hm v u huv
    refine ⟨SimpleGraph.Coloring.mk (fun x => c x.1) ?_⟩
    intro x y hxy
    apply c.valid
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hxy, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
    rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact x.2 (by simpa using hx)
    · exact y.2 (by simpa using hy)
  · intro H hH
    have hle : H ≤ hajosGraph m hm := hH.le
    have hlt : ∃ u v : HVert m, (hajosGraph m hm).Adj u v ∧ ¬ H.Adj u v := by
      by_contra hnone
      push Not at hnone
      apply hH.ne
      ext u v
      exact ⟨fun huv => hle huv, fun huv => hnone u v huv⟩
    obtain ⟨u, v, huv, hnuv⟩ := hlt
    obtain ⟨c⟩ := hajosGraph_del_edge_colorable_4 m hm u v huv
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x y hxy
    apply c.valid
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hle hxy, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnuv hxy
    · exact hnuv hxy.symm

lemma between_le_15 (m : ℕ) (hm : 1 ≤ m) (c : (hajosGraph m hm).Coloring (Fin 5)) :
    OMA.S_mo_333362.between (hajosGraph m hm) c (c (Sum.inr 0)) (c (Sum.inr 1)) ≤ 15 := by
  classical
  let A : Finset (HVert m) := {Sum.inr 0, Sum.inl 0, Sum.inr 2}
  let B : Finset (HVert m) := {Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5}
  have hA : A.card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  have hB : B.card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  have hsub : (Finset.univ : Finset (HVert m × HVert m)).filter
      (fun p => c p.1 = c (Sum.inr 0) ∧ c p.2 = c (Sum.inr 1) ∧
        (hajosGraph m hm).Adj p.1 p.2) ⊆ A ×ˢ B := by
    intro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, hcx, hcy, _⟩
    rw [Finset.mem_product]
    constructor
    · rcases x with i | t
      · by_cases hi : i = 0
        · subst hi; simp [A]
        · exact absurd hcx (c.valid (by simp [hajosGraph, hajosAdj, hi]))
      · fin_cases t
        · simp [A]
        · exact absurd hcx (c.valid (by change rAdj 1 0 = true; decide))
        · simp [A]
        · exact absurd hcx (c.valid (by change rAdj 3 0 = true; decide))
        · exact absurd hcx (c.valid (by change rAdj 4 0 = true; decide))
        · exact absurd hcx (c.valid (by change rAdj 5 0 = true; decide))
    · rcases y with j | t
      · exact absurd hcy (c.valid (by simp [hajosGraph, hajosAdj]))
      · fin_cases t
        · exact absurd hcy (c.valid (by change rAdj 0 1 = true; decide))
        · simp [B]
        · simp [B]
        · simp [B]
        · simp [B]
        · simp [B]
  change ((Finset.univ : Finset (HVert m × HVert m)).filter
      (fun p => c p.1 = c (Sum.inr 0) ∧ c p.2 = c (Sum.inr 1) ∧
        (hajosGraph m hm).Adj p.1 p.2)).card ≤ 15
  calc _ ≤ (A ×ˢ B).card := Finset.card_le_card hsub
    _ = A.card * B.card := Finset.card_product A B
    _ ≤ 3 * 5 := Nat.mul_le_mul hA hB
    _ = 15 := rfl

end OMA.Proof_mo_333362

theorem OMA.solution : type_of% @OMA.S_mo_333362.main := by
  intro hall
  obtain ⟨n₀, hn₀⟩ := hall 5 (by decide) (1 / 2 : ℝ) (by norm_num)
  let m : ℕ := max 1 (n₀ + 100)
  have hm : 1 ≤ m := le_max_left 1 (n₀ + 100)
  have hm_n₀ : n₀ + 100 ≤ m := le_max_right 1 (n₀ + 100)
  have hcard : Fintype.card (OMA.Proof_mo_333362.HVert m) = 2 * m + 7 := by
    simp [OMA.Proof_mo_333362.HVert]
  have hn₀_le : n₀ ≤ Fintype.card (OMA.Proof_mo_333362.HVert m) := by
    rw [hcard]
    omega
  obtain ⟨c, hc⟩ := hn₀ (OMA.Proof_mo_333362.HVert m) (OMA.Proof_mo_333362.hajosGraph m hm)
    hn₀_le (OMA.Proof_mo_333362.hajosGraph_critical m hm)
    (OMA.Proof_mo_333362.hajosGraph_compl_connected m hm)
  have hne : c (Sum.inr 0) ≠ c (Sum.inr 1) :=
    c.valid (by change OMA.Proof_mo_333362.rAdj 0 1 = true; decide)
  have hlow := hc (c (Sum.inr 0)) (c (Sum.inr 1)) hne
  have hup : (OMA.S_mo_333362.between (OMA.Proof_mo_333362.hajosGraph m hm) c
      (c (Sum.inr 0)) (c (Sum.inr 1)) : ℝ) ≤ 15 := by
    exact_mod_cast OMA.Proof_mo_333362.between_le_15 m hm c
  have hcard_ge : (207 : ℝ) ≤ (Fintype.card (OMA.Proof_mo_333362.HVert m) : ℝ) := by
    rw [hcard]
    exact_mod_cast (by omega : 207 ≤ 2 * m + 7)
  linarith
