import OMAReductions.R_opg_multicolour_erdos_hajnal_conjecture_R1

-- Reduction opg-multicolour-erdos-hajnal-conjecture.R1.H2.R1
-- of step opg-multicolour-erdos-hajnal-conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Resolution of `k = 2` and non-rainbow `k = 3`, and 2-color vs multicolour split for Erdős–Hajnal

We unconditionally reduce `opg-multicolour-erdos-hajnal-conjecture.R1.H2` (the integer-exponent
core of the multicolour Erdős–Hajnal conjecture) by resolving all `k = 2` patterns and all
non-rainbow `k = 3` patterns (including all `m = 2, k = 3` patterns), then separating the classical
2-color Erdős–Hajnal conjecture from the multicolour (`3 ≤ m`) regime:
1. **`k = 2`, all `m ≥ 2` (`case_k_eq_two`):** proved unconditionally with `t = 1` (either an edge
   has color `χ s(0, 1)`, yielding a copy of `χ`, or `Finset.univ` avoids `χ s(0, 1)`).
2. **Greedy color-avoiding extraction (`greedy_avoiding_set`):** if every vertex in `K_n` has fewer
   than `D` incident edges of color `c₁`, greedy peeling yields a subset `S` with `n ≤ D * S.card`
   that completely avoids color `c₁`.
3. **All non-rainbow `k = 3` patterns (`case_k_eq_three_nonrainbow`):** for any `χ : Sym2 (Fin 3) → Fin m`
   with two edges sharing a color `c₁` (say `χ s(a, b) = χ s(a, c) = c₁` and `χ s(b, c) = c₂`),
   proved unconditionally with `t = 3` using `D = Nat.sqrt n + 1`: either some vertex has `≥ D`
   neighbors in color `c₁` (which either contain a `c₂`-edge completing `χ` or avoid `c₂`), or
   `greedy_avoiding_set` produces a `c₁`-avoiding set of size `≥ Nat.sqrt n`. Since `m = 2` cannot
   rainbow-color `K_3`, this resolves all `(k = 3, m = 2)` cases as well!
4. **Two-way structural split of the remaining core:**
   - `H1`: **Classical 2-color Erdős–Hajnal conjecture** (`m = 2`, `4 ≤ k`);
   - `H2`: **Multicolour Erdős–Hajnal conjecture** (`3 ≤ m`, `3 ≤ k`, with `4 ≤ k` or `χ` rainbow).
-/

namespace OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1_H2_R1

open OMA.S_opg_multicolour_erdos_hajnal_conjecture

private theorem colorsOn_card_le_of_notMem {n m : ℕ} (col : Sym2 (Fin n) → Fin m)
    (S : Finset (Fin n)) {c : Fin m} (hnot : c ∉ colorsOn col S) :
    (colorsOn col S).card ≤ m - 1 := by
  have hsub : colorsOn col S ⊆ Finset.univ.erase c := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hx), Finset.mem_univ x⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin] at hle
  exact hle

private theorem notMem_colorsOn_of_forall {n m : ℕ} (col : Sym2 (Fin n) → Fin m)
    (S : Finset (Fin n)) {c : Fin m}
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → col s(u, v) ≠ c) : c ∉ colorsOn col S := by
  intro hmem
  unfold colorsOn at hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨⟨u, v⟩, hp, hcol⟩ := hmem
  rw [Finset.mem_filter, Finset.mem_product] at hp
  exact h u hp.1.1 v hp.1.2 hp.2 hcol

private theorem case_k_eq_two (m : ℕ) (hm : 2 ≤ m) (χ : Sym2 (Fin 2) → Fin m) :
    ∃ t : ℕ, 0 < t ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin 2 → Fin n, Function.Injective f ∧
        ∀ a b : Fin 2, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), n ≤ S.card ^ t ∧ (colorsOn col S).card ≤ m - 1) := by
  refine ⟨1, by omega, fun n col => ?_⟩
  let c₀ : Fin m := χ s(0, 1)
  by_cases hex : ∃ u v : Fin n, u ≠ v ∧ col s(u, v) = c₀
  · left
    obtain ⟨u, v, huv, hcol⟩ := hex
    refine ⟨![u, v], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab huv
      · exact absurd hab huv.symm
      · rfl
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · simpa [c₀] using hcol
      · rw [Sym2.eq_swap]; simpa [c₀, Sym2.eq_swap] using hcol
      · exact absurd rfl hab
  · right
    push Not at hex
    refine ⟨Finset.univ, by simp, colorsOn_card_le_of_notMem col Finset.univ (c := c₀) ?_⟩
    exact notMem_colorsOn_of_forall col Finset.univ fun u _ v _ huv => hex u v huv

private theorem greedy_avoiding_set {n m : ℕ} (col : Sym2 (Fin n) → Fin m) (c : Fin m)
    (D : ℕ) (_hD : 1 ≤ D)
    (hdeg : ∀ v : Fin n, ((Finset.univ.erase v).filter fun w => col s(v, w) = c).card < D) :
    ∀ (r : ℕ) (A : Finset (Fin n)), A.card = r →
      ∃ S : Finset (Fin n), S ⊆ A ∧ A.card ≤ D * S.card ∧ c ∉ colorsOn col S := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro A hA
    by_cases h0 : A = ∅
    · subst h0
      refine ⟨∅, Finset.Subset.refl _, by simp, notMem_colorsOn_of_forall col ∅ (by simp)⟩
    · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      obtain ⟨v, hv⟩ := hne
      let A' : Finset (Fin n) := A.filter fun w => w ≠ v ∧ col s(v, w) ≠ c
      have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
      have hv_not : v ∉ A' := by simp [A']
      have hA'_lt : A'.card < r := by
        rw [← hA]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA'_sub, fun h => hv_not (h ▸ hv)⟩)
      have hdiff_sub : A \ A' ⊆ insert v ((Finset.univ.erase v).filter fun w => col s(v, w) = c) := by
        intro w hw
        rw [Finset.mem_sdiff] at hw
        simp only [A', Finset.mem_filter, not_and, not_not] at hw
        rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
        by_cases hwv : w = v
        · exact Or.inl hwv
        · exact Or.inr ⟨⟨hwv, Finset.mem_univ w⟩, hw.2 hw.1 hwv⟩
      have hdiff_le : (A \ A').card ≤ D := by
        have h1 := Finset.card_le_card hdiff_sub
        have h2 := Finset.card_insert_le v ((Finset.univ.erase v).filter fun w => col s(v, w) = c)
        have h3 := hdeg v
        omega
      have hA_le : A.card ≤ A'.card + D := by
        have := Finset.card_sdiff_add_card_eq_card hA'_sub
        omega
      obtain ⟨S', hS'_sub, hS'_card, hS'_not⟩ := ih A'.card hA'_lt A' rfl
      refine ⟨insert v S', Finset.insert_subset hv (hS'_sub.trans hA'_sub), ?_, ?_⟩
      · have hv_not_S' : v ∉ S' := fun h => hv_not (hS'_sub h)
        rw [Finset.card_insert_of_notMem hv_not_S', Nat.mul_succ]
        omega
      · apply notMem_colorsOn_of_forall
        intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp (hS'_sub hy')).2.2
        · rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp (hS'_sub hx')).2.2
        · intro heq
          apply hS'_not
          unfold colorsOn
          exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx', hy'⟩, hxy⟩, heq⟩

private theorem case_k_eq_three_nonrainbow (m : ℕ) (hm : 2 ≤ m) (χ : Sym2 (Fin 3) → Fin m)
    (hnonr : ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ χ s(a, b) = χ s(a, c)) :
    ∃ t : ℕ, 0 < t ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin 3 → Fin n, Function.Injective f ∧
        ∀ x y : Fin 3, x ≠ y → col s(f x, f y) = χ s(x, y)) ∨
      (∃ S : Finset (Fin n), n ≤ S.card ^ t ∧ (colorsOn col S).card ≤ m - 1) := by
  obtain ⟨a, b, c, hab, hbc, hac, heq_col⟩ := hnonr
  let c₁ : Fin m := χ s(a, b)
  let c₂ : Fin m := χ s(b, c)
  have hca_col : χ s(a, c) = c₁ := heq_col.symm
  have hall3 : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
    intro x
    have hsub : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, Fintype.card_fin]
    have hx : x ∈ ({a, b, c} : Finset (Fin 3)) := hsub ▸ Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  refine ⟨3, by omega, fun n col => ?_⟩
  by_cases hn2 : n ≤ 2
  · right
    refine ⟨Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
    · by_cases hn01 : n ≤ 1
      · have hempty : colorsOn col Finset.univ = ∅ := by
          ext x; simp only [colorsOn, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
            Finset.notMem_empty, iff_false, not_exists, not_and]
          rintro ⟨u, v⟩ ⟨_, huv⟩ _
          exact huv (Fin.ext (by omega))
        rw [hempty, Finset.card_empty]; omega
      · have hn_eq2 : n = 2 := by omega
        subst hn_eq2
        have hsub : colorsOn col Finset.univ ⊆ {col s(0, 1)} := by
          intro x hx
          unfold colorsOn at hx
          rw [Finset.mem_image] at hx
          obtain ⟨⟨u, v⟩, hp, rfl⟩ := hx
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_singleton]
          fin_cases u <;> fin_cases v
          · exact absurd rfl hp.2
          · rfl
          · rw [Sym2.eq_swap]; rfl
          · exact absurd rfl hp.2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
  · let r := Nat.sqrt n
    let D := r + 1
    have hr1 : 1 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hr_sq : r * r ≤ n := Nat.sqrt_le n
    have hn_lt : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
    by_cases hbig : ∃ v : Fin n, D ≤ ((Finset.univ.erase v).filter fun w => col s(v, w) = c₁).card
    · obtain ⟨v, hv_big⟩ := hbig
      let N : Finset (Fin n) := (Finset.univ.erase v).filter fun w => col s(v, w) = c₁
      by_cases hex2 : ∃ u ∈ N, ∃ w ∈ N, u ≠ w ∧ col s(u, w) = c₂
      · left
        obtain ⟨u, huN, w, hwN, huw, hcol_uw⟩ := hex2
        have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp huN).1).1
        have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hwN).1).1
        have hvu_col : col s(v, u) = c₁ := (Finset.mem_filter.mp huN).2
        have hvw_col : col s(v, w) = c₁ := (Finset.mem_filter.mp hwN).2
        let f : Fin 3 → Fin n := fun x => if x = a then v else if x = b then u else w
        have hfa : f a = v := if_pos rfl
        have hfb : f b = u := by simp [f, hab.symm]
        have hfc : f c = w := by simp [f, hac.symm, hbc.symm]
        refine ⟨f, ?_, ?_⟩
        · intro x y hxy
          rcases hall3 x with rfl | rfl | rfl <;> rcases hall3 y with rfl | rfl | rfl
          · rfl
          · rw [hfa, hfb] at hxy; exact absurd hxy huv.symm
          · rw [hfa, hfc] at hxy; exact absurd hxy hwv.symm
          · rw [hfa, hfb] at hxy; exact absurd hxy huv
          · rfl
          · rw [hfb, hfc] at hxy; exact absurd hxy huw
          · rw [hfa, hfc] at hxy; exact absurd hxy hwv
          · rw [hfb, hfc] at hxy; exact absurd hxy huw.symm
          · rfl
        · intro x y hxy
          rcases hall3 x with hxa | hxb | hxc <;> rcases hall3 y with hya | hyb | hyc
          · exact absurd (hxa.trans hya.symm) hxy
          · rw [hxa, hyb, hfa, hfb]; exact hvu_col
          · rw [hxa, hyc, hfa, hfc, hca_col]; exact hvw_col
          · rw [hxb, hya, hfa, hfb, Sym2.eq_swap, Sym2.eq_swap (a := b)]; exact hvu_col
          · exact absurd (hxb.trans hyb.symm) hxy
          · rw [hxb, hyc, hfb, hfc]; exact hcol_uw
          · rw [hxc, hya, hfa, hfc, Sym2.eq_swap, Sym2.eq_swap (a := c), hca_col]; exact hvw_col
          · rw [hxc, hyb, hfb, hfc, Sym2.eq_swap, Sym2.eq_swap (a := c)]; exact hcol_uw
          · exact absurd (hxc.trans hyc.symm) hxy
      · right
        push Not at hex2
        refine ⟨N, ?_, colorsOn_card_le_of_notMem col N (c := c₂) (notMem_colorsOn_of_forall col N hex2)⟩
        have hD_le : r + 1 ≤ N.card := hv_big
        have hN_sq : n ≤ N.card * N.card := by nlinarith
        have hN_pos : 1 ≤ N.card := by omega
        calc n ≤ N.card * N.card := hN_sq
          _ = N.card * N.card * 1 := by ring
          _ ≤ N.card * N.card * N.card := Nat.mul_le_mul_left _ hN_pos
          _ = N.card ^ 3 := by ring
    · right
      push Not at hbig
      obtain ⟨S, _, hS_card, hS_not⟩ :=
        greedy_avoiding_set col c₁ D (by omega) hbig n Finset.univ (by simp)
      rw [Finset.card_univ, Fintype.card_fin] at hS_card
      refine ⟨S, ?_, colorsOn_card_le_of_notMem col S (c := c₁) hS_not⟩
      by_cases hn3 : n = 3
      · subst hn3
        have hr_eq : r = 1 := by
          have h1 : r * r ≤ 3 := hr_sq
          have h2 : 3 < (r + 1) * (r + 1) := hn_lt
          nlinarith
        have hD_eq : D = 2 := by simp [D, hr_eq]
        rw [hD_eq] at hS_card
        have hS2 : 2 ≤ S.card := by omega
        have : 2 ^ 3 ≤ S.card ^ 3 := Nat.pow_le_pow_left hS2 3
        omega
      · have hr2 : 2 ≤ r := Nat.le_sqrt.mpr (by omega)
        have hr_le_S : r ≤ S.card := by
          by_contra hlt
          have hle : S.card ≤ r - 1 := by omega
          have h1 : D * S.card ≤ (r + 1) * (r - 1) := Nat.mul_le_mul_left D hle
          have h2 : (r + 1) * (r - 1) < r * r := by
            zify [hr1]; nlinarith
          omega
        have hn_le_r3 : n ≤ r ^ 3 := by
          have : r ^ 3 = r * r * r := by ring
          nlinarith
        exact le_trans hn_le_r3 (Nat.pow_le_pow_left hr_le_S 3)

/-- Classical 2-color Erdős–Hajnal conjecture (`m = 2`, `4 ≤ k`). -/
def H1 : Prop :=
  ∀ (k : ℕ) (χ : Sym2 (Fin k) → Fin 2), 4 ≤ k →
    ∃ t : ℕ, 0 < t ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin 2),
      (∃ f : Fin k → Fin n, Function.Injective f ∧
        ∀ a b : Fin k, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), n ≤ S.card ^ t ∧ (colorsOn col S).card ≤ 1)

/-- Multicolour Erdős–Hajnal conjecture (`3 ≤ m`, `3 ≤ k`, with `4 ≤ k` or `χ` rainbow on `K_3`). -/
def H2 : Prop :=
  ∀ (k m : ℕ) (χ : Sym2 (Fin k) → Fin m), 3 ≤ k → 3 ≤ m →
    (4 ≤ k ∨ (k = 3 ∧ ∀ a b c : Fin k, a ≠ b → b ≠ c → a ≠ c → χ s(a, b) ≠ χ s(a, c))) →
    ∃ t : ℕ, 0 < t ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin k → Fin n, Function.Injective f ∧
        ∀ a b : Fin k, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), n ≤ S.card ^ t ∧ (colorsOn col S).card ≤ m - 1)

theorem main : H1 → H2 → OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1.H2 := by
  intro h2col hmulti k m χ hk hm
  by_cases hk2 : k = 2
  · subst hk2
    exact case_k_eq_two m hm χ
  · have hk3 : 3 ≤ k := by omega
    by_cases hk3_eq : k = 3
    · subst hk3_eq
      by_cases hnonr : ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ χ s(a, b) = χ s(a, c)
      · exact case_k_eq_three_nonrainbow m hm χ hnonr
      · push Not at hnonr
        have hm3 : 3 ≤ m := by
          by_contra hlt
          have hm2 : m = 2 := by omega
          subst hm2
          have h012 : χ s(0, 1) = χ s(0, 2) ∨ χ s(1, 0) = χ s(1, 2) ∨ χ s(2, 0) = χ s(2, 1) := by
            have h0 := (χ s(0, 1)).isLt
            have h1 := (χ s(0, 2)).isLt
            have h2 := (χ s(1, 2)).isLt
            by_cases e1 : χ s(0, 1) = χ s(0, 2)
            · exact Or.inl e1
            · by_cases e2 : χ s(0, 1) = χ s(1, 2)
              · exact Or.inr (Or.inl (by rw [Sym2.eq_swap]; exact e2))
              · right; right
                rw [Sym2.eq_swap, Sym2.eq_swap (a := (2 : Fin 3))]
                apply Fin.ext
                have ne1 : (χ s(0, 1)).val ≠ (χ s(0, 2)).val := fun h => e1 (Fin.ext h)
                have ne2 : (χ s(0, 1)).val ≠ (χ s(1, 2)).val := fun h => e2 (Fin.ext h)
                omega
          rcases h012 with h | h | h
          · exact hnonr 0 1 2 (by decide) (by decide) (by decide) h
          · exact hnonr 1 0 2 (by decide) (by decide) (by decide) h
          · exact hnonr 2 0 1 (by decide) (by decide) (by decide) h
        exact hmulti 3 m χ (by omega) hm3 (Or.inr ⟨rfl, hnonr⟩)
    · have hk4 : 4 ≤ k := by omega
      by_cases hm2 : m = 2
      · subst hm2
        exact h2col k χ hk4
      · exact hmulti k m χ hk3 (by omega) (Or.inl hk4)

end OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1_H2_R1
