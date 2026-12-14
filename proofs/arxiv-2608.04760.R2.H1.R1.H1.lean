import OMAReductions.R_arxiv_2608_04760_R2_H1_R1


-- Local copy of the restricted sumset in the A ×ˢ A form these proofs were written for. It is definitionally equal to
-- OMA.S_arxiv_2608_04760.restrictedSumset (A ×ˢ A unfolds to A.product A); OMA.solution below meets the
-- hypothesis of this problem through that definitional equality.
namespace OMA.S_arxiv_2402_01471
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
end OMA.S_arxiv_2402_01471

-- ===== Common.lean =====
/-!
Project Freiman–Lev, FL/Common.lean (lead, interface v0). Shared API for every step file.
Sets are `Finset ℕ`, normalized (`0 ∈ A`, max `l`), `R A := restrictedSumset A` (sums of two
distinct elements). Conditions of the papers are stated in counting form where possible
(e.g. `a_i < 2i` ⇔ `i + 1 ≤ #(A ∩ [0, 2i))`), so signatures avoid sorted-index plumbing.
-/

namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset

/-- The restricted sumset (the site's definition). -/
abbrev R (A : Finset ℕ) : Finset ℕ := restrictedSumset A

theorem mem_R {A : Finset ℕ} {s : ℕ} : s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

theorem R_mono {A B : Finset ℕ} (h : A ⊆ B) : R A ⊆ R B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hs
  exact mem_R.2 ⟨a, h ha, b, h hb, hab, rfl⟩

/-- The second largest element is below `t`. -/
def SecondMaxLt (A : Finset ℕ) (l t : ℕ) : Prop := ∀ a ∈ A, a ≠ l → a < t

/-- Locally dense prefix in counting form: `a_i < 2i` for `1 ≤ i ≤ k − 2`. -/
def LocallyDense (A : Finset ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 2 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card

/-- Translation: shifting by `c` shifts the restricted sumset by `2c`. -/
theorem R_add_const (A : Finset ℕ) (c : ℕ) :
    R (A.image (· + c)) = (R A).image (· + 2 * c) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    refine ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    exact ⟨a + c, ⟨a, ha, rfl⟩, b + c, ⟨b, hb, rfl⟩, by omega, by ring⟩

/-- Reflection of a normalized set: `a ↦ l − a`. -/
theorem R_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    R (A.image (l - ·)) = (R A).image (2 * l - ·) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    have := hA a ha; have := hA b hb
    exact ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by omega⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    have := hA a ha; have := hA b hb
    exact ⟨l - a, ⟨a, ha, rfl⟩, l - b, ⟨b, hb, rfl⟩, by omega, by omega⟩

theorem card_R_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (R (A.image (l - ·))).card = (R A).card := by
  rw [R_reflect A l hA]
  apply card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨a, ha, b, hb, -, rfl⟩ := mem_R.1 hx
  obtain ⟨c, hc, d, hd, -, rfl⟩ := mem_R.1 hy
  have := hA a ha; have := hA b hb; have := hA c hc; have := hA d hd
  simp only at hxy
  omega

/-- Adding a new maximum `m` to a set with at least two elements adds at least two sums. -/
theorem card_R_insert_max (A : Finset ℕ) (m : ℕ) (hm : ∀ a ∈ A, a < m) (h : 2 ≤ A.card) :
    (R A).card + 2 ≤ (R (insert m A)).card := by
  classical
  have hne : A.Nonempty := card_pos.1 (by omega)
  set x := A.max' hne with hx
  have hxA : x ∈ A := max'_mem A hne
  have hne' : (A.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hxA]; omega
  set y := (A.erase x).max' hne' with hy
  have hyA' : y ∈ A.erase x := max'_mem _ hne'
  have hyA : y ∈ A := mem_of_mem_erase hyA'
  have hyx : y < x := by
    have h1 : y ≤ x := le_max' A y hyA
    have h2 : y ≠ x := ne_of_mem_erase hyA'
    omega
  -- every old sum is at most x + y
  have hold : ∀ s ∈ R A, s ≤ x + y := by
    intro s hs
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hs
    have hax : a ≤ x := le_max' A a ha
    have hbx : b ≤ x := le_max' A b hb
    rcases lt_or_eq_of_le hax with hax' | hax'
    · have hay : a ≤ y := le_max' _ a (mem_erase.2 ⟨by omega, ha⟩)
      omega
    · have hby : b ≤ y := le_max' _ b (mem_erase.2 ⟨by omega, hb⟩)
      omega
  have hsub : R A ∪ {m + y, m + x} ⊆ R (insert m A) := by
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · exact R_mono (subset_insert m A) hs
    · simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact mem_R.2 ⟨m, mem_insert_self m A, y, mem_insert_of_mem hyA, by have := hm y hyA; omega, rfl⟩
      · exact mem_R.2 ⟨m, mem_insert_self m A, x, mem_insert_of_mem hxA, by have := hm x hxA; omega, rfl⟩
  have hdisj : Disjoint (R A) {m + y, m + x} := by
    rw [disjoint_left]
    intro s hs hs'
    have := hold s hs
    have hmx := hm x hxA
    simp only [mem_insert, mem_singleton] at hs'
    rcases hs' with rfl | rfl <;> omega
  have hpair : ({m + y, m + x} : Finset ℕ).card = 2 := by
    rw [card_pair]; omega
  calc (R A).card + 2 = (R A ∪ {m + y, m + x}).card := by
        rw [card_union_of_disjoint hdisj, hpair]
    _ ≤ _ := card_le_card hsub

/-- The elementary bound `|R A| ≥ 2|A| − 3`. -/
theorem card_R_ge (A : Finset ℕ) (h : 2 ≤ A.card) : 2 * A.card - 3 ≤ (R A).card := by
  classical
  induction hn : A.card generalizing A with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · -- |A| = 2: one sum
      have h2 : A.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
      have : a + b ∈ R {a, b} := mem_R.2 ⟨a, by simp, b, by simp, hab, rfl⟩
      have := card_pos.2 ⟨_, this⟩
      omega
    · have hne : A.Nonempty := card_pos.1 (by omega)
      set m := A.max' hne
      have hmA : m ∈ A := max'_mem A hne
      have hcard : (A.erase m).card = n := by rw [card_erase_of_mem hmA]; omega
      have hlt : ∀ a ∈ A.erase m, a < m := fun a ha =>
        lt_of_le_of_ne (le_max' A a (mem_of_mem_erase ha)) (ne_of_mem_erase ha)
      have h1 := ih (A.erase m) (by omega) hcard
      have h2 := card_R_insert_max (A.erase m) m hlt (by omega)
      rw [insert_erase hmA] at h2
      omega

end OMA.FL

-- ===== B2_Gap.lean =====
/-!
B2 (critical diameters), part 1: the gap set `W` and the bound `|W| ≤ 2`
(Wang–Tang, Contrib. Discrete Math. 20 (2025), Lemmas 2.1, 2.2 and Theorem 1.1),
proved modulo `l`: the paper's parity case analysis and reflection are replaced by a
three-line group argument.
-/

namespace OMA.FL.B2
open Finset OMA.FL

/-- Three distinct gap elements are impossible (pure group lemma).
`AI w`: two elements of `P` summing to `w` are equal halves; `CV w`: `P` meets every pair
`{x, w - x}`. -/
theorem three_gaps_false {G : Type*} [AddCommGroup G] (P : Set G) {w₁ w₂ w₃ : G}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (AI₁ : ∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
    (AI₂ : ∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
    (AI₃ : ∀ x, x ∈ P → w₃ - x ∈ P → x + x = w₃)
    (CV₁ : ∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂ : ∀ x, x ∈ P ∨ w₂ - x ∈ P)
    (CV₃ : ∀ x, x ∈ P ∨ w₃ - x ∈ P)
    {c₁ c₂ : G} (hc₁ : c₁ + c₁ = w₁) (hc₂ : c₂ + c₂ = w₂) : False := by
  have half_mem : ∀ {c w : G}, c + c = w → (∀ x, x ∈ P ∨ w - x ∈ P) → c ∈ P := by
    intro c w hc CV
    rcases CV c with h | h
    · exact h
    · rwa [show w - c = c by rw [← hc]; abel] at h
  have hc₁P := half_mem hc₁ CV₁
  have n2 : w₂ - c₁ ∉ P := fun h => h12 (by rw [← hc₁, AI₂ c₁ hc₁P h])
  have n3 : w₃ - c₁ ∉ P := fun h => h13 (by rw [← hc₁, AI₃ c₁ hc₁P h])
  have y3 : w₃ - (w₂ - c₁) ∈ P := (CV₃ _).resolve_left n2
  have y2 : w₂ - (w₃ - c₁) ∈ P := (CV₂ _).resolve_left n3
  have e1 : w₁ - (w₃ - (w₂ - c₁)) = w₂ - (w₃ - c₁) := by rw [← hc₁]; abel
  have h2 := AI₁ _ y3 (by rw [e1]; exact y2)
  -- so t := w₃ - w₂ has order two
  have ht : (w₃ - w₂) + (w₃ - w₂) = 0 := by
    have : (w₃ - (w₂ - c₁)) + (w₃ - (w₂ - c₁)) - (c₁ + c₁) = (w₃ - w₂) + (w₃ - w₂) := by abel
    rw [← this, h2, hc₁, sub_self]
  have hc₂P := half_mem hc₂ CV₂
  have hc₂t : c₂ + (w₃ - w₂) ∈ P := by
    rcases CV₂ (c₂ + (w₃ - w₂)) with h | h
    · exact h
    · have : w₂ - (c₂ + (w₃ - w₂)) = c₂ + (w₃ - w₂) := by
        rw [← sub_eq_zero, show w₂ - (c₂ + (w₃ - w₂)) - (c₂ + (w₃ - w₂)) =
          (w₂ - (c₂ + c₂)) - ((w₃ - w₂) + (w₃ - w₂)) by abel, hc₂, ht]
        abel
      rwa [this] at h
  have e3 : w₃ - c₂ = c₂ + (w₃ - w₂) := by rw [← sub_eq_zero, show w₃ - c₂ - (c₂ + (w₃ - w₂)) = w₂ - (c₂ + c₂) by abel, hc₂, sub_self]
  have := AI₃ c₂ hc₂P (by rw [e3]; exact hc₂t)
  exact h23 (by rw [← hc₂, this])

/-- In `ZMod l`, an element of order dividing two is `0` or has `2 * val = l`. -/
lemma zmod_two_torsion {l : ℕ} [NeZero l] (z : ZMod l) (hz : z + z = 0) :
    z.val = 0 ∨ 2 * z.val = l := by
  have hlt := ZMod.val_lt z
  have h := congrArg ZMod.val hz
  rw [ZMod.val_add, ZMod.val_zero] at h
  have hd : l ∣ z.val + z.val := Nat.dvd_of_mod_eq_zero h
  obtain ⟨c, hc⟩ := hd
  have hc2 : c < 2 := by
    by_contra hge
    push Not at hge
    have : l * 2 ≤ l * c := Nat.mul_le_mul_left l hge
    omega
  interval_cases c <;> omega

/-- The halves of `w` in `ZMod l`: at most two, and at most one when `l` is odd. -/
lemma card_halves_le {l : ℕ} [NeZero l] (w : ZMod l) :
    (univ.filter (fun x : ZMod l => x + x = w)).card ≤ (if l % 2 = 0 then 2 else 1) := by
  set F := univ.filter (fun x : ZMod l => x + x = w)
  rcases F.eq_empty_or_nonempty with hF | ⟨x₀, hx₀⟩
  · rw [hF]; split_ifs <;> simp
  · have hx₀' : x₀ + x₀ = w := (mem_filter.mp hx₀).2
    -- F ⊆ x₀ + {0, h} where h = (l/2 : ℕ)
    have hsub : F ⊆ (if l % 2 = 0 then ({x₀, x₀ + ((l / 2 : ℕ) : ZMod l)} : Finset (ZMod l))
        else {x₀}) := by
      intro y hy
      have hy' : y + y = w := (mem_filter.mp hy).2
      have htor : (y - x₀) + (y - x₀) = 0 := by
        rw [show (y - x₀) + (y - x₀) = (y + y) - (x₀ + x₀) by abel, hy', hx₀', sub_self]
      have hval : (y - x₀) = ((y - x₀).val : ZMod l) := (ZMod.natCast_zmod_val _).symm
      rcases zmod_two_torsion _ htor with h0 | h2
      · have : y - x₀ = 0 := by rw [hval, h0, Nat.cast_zero]
        have hy0 : y = x₀ := sub_eq_zero.mp this
        split_ifs <;> simp [hy0]
      · have hev : l % 2 = 0 := by omega
        have hl2 : (y - x₀).val = l / 2 := by omega
        have : y = x₀ + ((l / 2 : ℕ) : ZMod l) := by
          rw [← hl2, ZMod.natCast_zmod_val]; abel
        simp [hev, this]
    refine (card_le_card hsub).trans ?_
    split_ifs
    · exact card_le_two
    · simp

/-! ### The gap set and its properties modulo `l` -/

/-- The gap set `W`: non-elements `w < l` with neither `w` nor `w + l` a restricted sum. -/
def Wset (A : Finset ℕ) (l : ℕ) : Finset ℕ :=
  (range l).filter (fun w => w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)

/-- `A` reduced modulo `l`. -/
def Pmod (A : Finset ℕ) (l : ℕ) : Finset (ZMod l) := A.image (fun a : ℕ => (a : ZMod l))

section
variable {A : Finset ℕ} {l : ℕ}

lemma mem_Wset {w : ℕ} : w ∈ Wset A l ↔ w < l ∧ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A := by
  simp [Wset]

/-- (Lemma 2.2, half 1) Two elements of `A` mod `l` adding to a gap are equal halves. -/
theorem gap_AI [NeZero l] (hA : ∀ a ∈ A, a ≤ l) {w : ℕ} (hw : w ∈ Wset A l) :
    ∀ x : ZMod l, x ∈ Pmod A l → (w : ZMod l) - x ∈ Pmod A l → x + x = w := by
  obtain ⟨hwl, hwA, hwR, hwR'⟩ := mem_Wset.mp hw
  intro x hx hy
  simp only [Pmod, mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, hbw⟩ := hy
  have hsum : ((a + b : ℕ) : ZMod l) = (w : ZMod l) := by push_cast; rw [hbw]; ring
  by_cases hab : a = b
  · subst hab; rw [← hsum]; push_cast; ring
  · exfalso
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hwl] at hsum
    have hal := hA a ha; have hbl := hA b hb
    have hlt : a + b < 2 * l := by omega
    have hq : (a + b) / l < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by have := NeZero.ne l; omega)]; omega
    have hdm := Nat.div_add_mod (a + b) l
    have hR : a + b ∈ R A := mem_R.mpr ⟨a, ha, b, hb, hab, rfl⟩
    interval_cases hqv : (a + b) / l
    · apply hwR; rw [show w = a + b by rw [hsum] at hdm; omega]; exact hR
    · apply hwR'; rw [show w + l = a + b by rw [hsum] at hdm; omega]; exact hR

/-- `A` mod `l` has at least `|A| - 1` elements (only `0` and `l` collide). -/
lemma card_Pmod_ge [NeZero l] (hA : ∀ a ∈ A, a ≤ l) : A.card - 1 ≤ (Pmod A l).card := by
  have hsub : (A.erase l).image (fun a : ℕ => (a : ZMod l)) ⊆ Pmod A l :=
    image_subset_image (erase_subset _ _)
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod l)) ↑(A.erase l) := by
    intro a ha b hb h
    simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at ha hb
    have ha' : a < l := lt_of_le_of_ne (hA a ha.1) ha.2
    have hb' : b < l := lt_of_le_of_ne (hA b hb.1) hb.2
    simp only at h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h
    exact h
  have := card_le_card hsub
  rw [card_image_of_injOn hinj] at this
  have := card_erase_le (s := A) (a := l)
  have h2 : (A.erase l).card ≥ A.card - 1 := by
    rw [card_erase_eq_ite]; split_ifs <;> omega
  omega

/-- (Lemmas 2.1, 2.2) For a gap `w` and `l ≤ 2|A| - 3`: `A` mod `l` meets every pair
`{x, w - x}`, and `w` has a half in `A` mod `l`. -/
theorem gap_CV_half [NeZero l] (hA : ∀ a ∈ A, a ≤ l) (hl : l + 3 ≤ 2 * A.card)
    {w : ℕ} (hw : w ∈ Wset A l) :
    (∀ x : ZMod l, x ∈ Pmod A l ∨ (w : ZMod l) - x ∈ Pmod A l) ∧
      ∃ c ∈ Pmod A l, c + c = (w : ZMod l) := by
  set P := Pmod A l
  set Q := P.image (fun x => (w : ZMod l) - x)
  set F := univ.filter (fun x : ZMod l => x + x = (w : ZMod l))
  have hQ : Q.card = P.card := card_image_of_injective _ (fun x y h => by simpa using h)
  have hPQ : P ∩ Q ⊆ F := by
    intro x hx
    rw [mem_inter] at hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hx.2
    rw [mem_filter]
    refine ⟨mem_univ _, gap_AI hA hw x hx.1 ?_⟩
    rw [← hyx, sub_sub_cancel]; exact hy
  have hU : (P ∪ Q).card ≤ l := by
    have := card_le_univ (P ∪ Q); rwa [ZMod.card] at this
  have hIE := card_union_add_card_inter P Q
  have hF : F.card ≤ (if l % 2 = 0 then 2 else 1) := card_halves_le (w : ZMod l)
  have hPc : A.card - 1 ≤ P.card := card_Pmod_ge hA
  have hFc := card_le_card hPQ
  have hcov : (P ∪ Q).card = l := by
    clear_value P Q F
    split_ifs at hF with hpar <;> omega
  refine ⟨?_, ?_⟩
  · intro x
    have hfull : P ∪ Q = univ := by
      apply eq_univ_of_card; rw [hcov, ZMod.card]
    have hx : x ∈ P ∪ Q := by rw [hfull]; exact mem_univ x
    rcases mem_union.mp hx with h | h
    · exact Or.inl h
    · right
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rwa [sub_sub_cancel]
  · have hne : (P ∩ Q).Nonempty := by
      rw [← card_pos]; clear_value P Q F; split_ifs at hF <;> omega
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (mem_inter.mp hx).1, (mem_filter.mp (hPQ hx)).2⟩

/-- **Theorem 1.1** (Wang–Tang): for `l ≤ 2|A| - 3`, there are at most two gaps. -/
theorem Wset_card_le_two (hA : ∀ a ∈ A, a ≤ l) (hl0 : 0 < l) (hl : l + 3 ≤ 2 * A.card) :
    (Wset A l).card ≤ 2 := by
  have : NeZero l := ⟨by omega⟩
  by_contra hc
  push Not at hc
  obtain ⟨w₁, w₂, w₃, h1, h2, h3, h12, h13, h23⟩ := two_lt_card_iff.mp hc
  have cast_ne : ∀ {u v : ℕ}, u ∈ Wset A l → v ∈ Wset A l → u ≠ v → (u : ZMod l) ≠ v := by
    intro u v hu hv huv h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_Wset.mp hu).1,
      Nat.mod_eq_of_lt (mem_Wset.mp hv).1] at h
    exact huv h
  obtain ⟨cv1, c1, -, hc1⟩ := gap_CV_half hA hl h1
  obtain ⟨cv2, c2, -, hc2⟩ := gap_CV_half hA hl h2
  obtain ⟨cv3, -⟩ := gap_CV_half hA hl h3
  exact three_gaps_false (↑(Pmod A l) : Set (ZMod l)) (cast_ne h1 h2 h12) (cast_ne h1 h3 h13)
    (cast_ne h2 h3 h23) (gap_AI hA h1) (gap_AI hA h2) (gap_AI hA h3) cv1 cv2 cv3 hc1 hc2

end

end OMA.FL.B2

-- ===== B2_Count.lean =====
/-!
B2 part 2: the counting `|R A| ≥ l + |A| - 2 - |W| + |D|` (Wang–Tang CDM 2025, start of §4),
where `D` is any set of non-elements `x < l` with both `x` and `x + l` restricted sums.
Consequences: the critical bound for `l = 2k - 3`, and for `l = 2k - 4` when `|W| ≤ 1`
or when one doubly-covered non-element exists.
-/

namespace OMA.FL.B2
open Finset OMA.FL

section
variable {A : Finset ℕ} {l : ℕ}

/-- The general counting bound. -/
theorem card_R_ge_count (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A) (hl0 : 0 < l)
    (D : Finset ℕ) (hD : ∀ x ∈ D, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A) :
    l + A.card + D.card ≤ (R A).card + 2 + (Wset A l).card := by
  classical
  set B := (range l) \ A with hB
  set W := Wset A l
  let s : ℕ → ℕ := fun x => if x ∈ R A then x else x + l
  set T1 := (A.erase 0).erase l
  set T2 := (A.erase l).image (· + l)
  set T3 := (B \ W).image s
  set T4 := D.image (· + l)
  -- membership facts
  have hT1 : ∀ x ∈ T1, x ∈ A ∧ 0 < x ∧ x < l := by
    intro x hx
    simp only [T1, mem_erase] at hx
    exact ⟨hx.2.2, Nat.pos_of_ne_zero hx.2.1, lt_of_le_of_ne (hA x hx.2.2) hx.1⟩
  have hT2 : ∀ y ∈ T2, ∃ a ∈ A, a < l ∧ y = a + l := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    rw [mem_erase] at ha
    exact ⟨a, ha.2, lt_of_le_of_ne (hA a ha.2) ha.1, rfl⟩
  have hBW : ∀ x ∈ B \ W, x < l ∧ x ∉ A ∧ (x ∈ R A ∨ x + l ∈ R A) := by
    intro x hx
    simp only [hB, W, mem_sdiff, mem_range, mem_Wset] at hx
    refine ⟨hx.1.1, hx.1.2, ?_⟩
    by_contra hc
    push Not at hc
    exact hx.2 ⟨hx.1.1, hx.1.2, hc.1, hc.2⟩
  have hs : ∀ x, s x = x ∨ s x = x + l := by
    intro x; by_cases h : x ∈ R A <;> simp [s, h]
  -- subsets of R
  have sub1 : T1 ⊆ R A := fun x hx => mem_R.mpr ⟨0, h0, x, (hT1 x hx).1,
    by have := (hT1 x hx).2.1; omega, by omega⟩
  have sub2 : T2 ⊆ R A := by
    intro y hy
    obtain ⟨a, ha, hal, rfl⟩ := hT2 y hy
    exact mem_R.mpr ⟨a, ha, l, hl, by omega, rfl⟩
  have sub3 : T3 ⊆ R A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    by_cases h : x ∈ R A
    · simp [s, h]
    · simp only [s, h, if_false]
      exact ((hBW x hx).2.2).resolve_left h
  have sub4 : T4 ⊆ R A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (hD x hx).2.2.2
  -- disjointness
  have d12 : Disjoint T1 T2 := by
    rw [disjoint_left]; intro x hx1 hx2
    obtain ⟨a, -, -, rfl⟩ := hT2 x hx2
    have := (hT1 _ hx1).2.2; omega
  have d123 : Disjoint (T1 ∪ T2) T3 := by
    rw [disjoint_left]; intro y hy hy3
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy3
    obtain ⟨hxl, hxA, -⟩ := hBW x hx
    rcases mem_union.mp hy with h1 | h2
    · rcases hs x with e | e
      · rw [e] at h1; exact hxA (hT1 _ h1).1
      · rw [e] at h1; have := (hT1 _ h1).2.2; omega
    · obtain ⟨a, ha, hal, hae⟩ := hT2 _ h2
      rcases hs x with e | e
      · rw [e] at hae; omega
      · rw [e] at hae; exact hxA (by rw [show x = a by omega]; exact ha)
  have d1234 : Disjoint (T1 ∪ T2 ∪ T3) T4 := by
    rw [disjoint_left]; intro y hy hy4
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy4
    obtain ⟨hzl, hzA, hzR, -⟩ := hD z hz
    rcases mem_union.mp hy with h | h3
    · rcases mem_union.mp h with h1 | h2
      · have := (hT1 _ h1).2.2; omega
      · obtain ⟨a, ha, hal, hae⟩ := hT2 _ h2
        exact hzA (by rw [show z = a by omega]; exact ha)
    · obtain ⟨x, hx, hxe⟩ := mem_image.mp h3
      have hxl := (hBW x hx).1
      rcases hs x with e | e
      · rw [e] at hxe; omega
      · rw [e] at hxe
        have hxz : x = z := by omega
        subst hxz
        simp only [s, hzR, if_true] at e
        omega
  -- cardinalities
  have c1 : T1.card + 2 = A.card := by
    have h0l : (0 : ℕ) ≠ l := by omega
    rw [card_erase_of_mem (mem_erase.mpr ⟨h0l.symm, hl⟩), card_erase_of_mem h0]
    have : 2 ≤ A.card := by
      have : ({0, l} : Finset ℕ) ⊆ A := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have := card_le_card this; rw [card_pair h0l] at this; exact this
    omega
  have c2 : T2.card + 1 = A.card := by
    rw [card_image_of_injective _ (add_left_injective l), card_erase_of_mem hl]
    have := card_pos.mpr ⟨l, hl⟩; omega
  have c3 : T3.card = (B \ W).card := by
    apply card_image_of_injOn
    intro x hx y hy h
    have hxl := (hBW x hx).1; have hyl := (hBW y hy).1
    rcases hs x with e1 | e1 <;> rcases hs y with e2 | e2 <;> rw [e1, e2] at h <;> omega
  have c4 : T4.card = D.card := card_image_of_injective _ (add_left_injective l)
  have cB : B.card + A.card = l + 1 := by
    have hsub : A.erase l ⊆ range l := by
      intro x hx; rw [mem_erase] at hx; rw [mem_range]; exact lt_of_le_of_ne (hA x hx.2) hx.1
    have hBeq : B = range l \ A.erase l := by
      ext x; simp only [hB, mem_sdiff, mem_range, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨by omega, h⟩⟩
    rw [hBeq, card_sdiff_of_subset hsub, card_range, card_erase_of_mem hl]
    have h1 := card_le_card hsub
    rw [card_range, card_erase_of_mem hl] at h1
    have h2 := card_pos.mpr ⟨l, hl⟩
    omega
  have cBW : (B \ W).card + W.card = B.card := by
    have hWB : W ⊆ B := by
      intro w hw; have := mem_Wset.mp hw
      simp only [hB, mem_sdiff, mem_range]; exact ⟨this.1, this.2.1⟩
    rw [card_sdiff_of_subset hWB]; have := card_le_card hWB; omega
  have hall : T1 ∪ T2 ∪ T3 ∪ T4 ⊆ R A :=
    union_subset (union_subset (union_subset sub1 sub2) sub3) sub4
  have hcard := card_le_card hall
  rw [card_union_of_disjoint d1234, card_union_of_disjoint d123, card_union_of_disjoint d12]
    at hcard
  omega

/-- **Critical bound, `l = 2k - 3`** (Theorem 1.5, odd case; no gcd needed). -/
theorem critical_bound_odd (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A) (hk : 3 ≤ A.card)
    (hlk : l + 3 = 2 * A.card) : 3 * A.card - 7 ≤ (R A).card := by
  have hl0 : 0 < l := by omega
  have hW := Wset_card_le_two hA hl0 (by omega)
  have := card_R_ge_count hA h0 hl hl0 ∅ (by simp)
  simp only [card_empty] at this
  omega

/-- **Critical bound, `l = 2k - 4`, at most one gap.** -/
theorem critical_bound_even_of_W_le_one (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hk : 3 ≤ A.card) (hlk : l + 4 = 2 * A.card) (hW : (Wset A l).card ≤ 1) :
    3 * A.card - 7 ≤ (R A).card := by
  have hl0 : 0 < l := by omega
  have := card_R_ge_count hA h0 hl hl0 ∅ (by simp)
  simp only [card_empty] at this
  omega

/-- **Critical bound, `l = 2k - 4`, from one doubly-covered non-element.** This is what each
two-gap case of Theorem 1.5 produces. -/
theorem critical_bound_even_of_double (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hk : 3 ≤ A.card) (hlk : l + 4 = 2 * A.card) {x : ℕ} (hxl : x < l) (hxA : x ∉ A)
    (hxR : x ∈ R A) (hxR' : x + l ∈ R A) : 3 * A.card - 7 ≤ (R A).card := by
  have hl0 : 0 < l := by omega
  have hW := Wset_card_le_two hA hl0 (by omega)
  have := card_R_ge_count hA h0 hl hl0 {x} (by simpa using ⟨hxl, hxA, hxR, hxR'⟩)
  simp only [card_singleton] at this
  omega

end

end OMA.FL.B2

-- ===== B2_Orbit.lean =====
/-!
B2 part 3: the two-gap orbit structure (Wang–Tang CDM 2025, Lemma 3.1, Props 1.2–1.4),
proved for an abstract set `P` in an additive group from the gap properties `AI`, `CV`.
Membership in `P` changes along `x ↦ x + d` (`d = w₂ - w₁`) only at halves, so `P` is a union
of arcs from the halves of `w₂` to the halves of `w₁`, of length `(n+1)/2` with `n = ord d`
odd, plus full cosets of `⟨d⟩`.
-/

namespace OMA.FL.B2
open Finset

section Abstract
variable {G : Type*} [AddCommGroup G] (P : Set G) {w₁ w₂ : G}
  (AI₁ : ∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
  (AI₂ : ∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
  (CV₁ : ∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂ : ∀ x, x ∈ P ∨ w₂ - x ∈ P)

include AI₁ CV₂ in
/-- (S1) A member that is not a half of `w₁` steps to a member. -/
lemma step_in {x : G} (hx : x ∈ P) (hne : x + x ≠ w₁) : x + (w₂ - w₁) ∈ P := by
  have h1 : w₁ - x ∉ P := fun h => hne (AI₁ x hx h)
  rcases CV₂ (w₁ - x) with h | h
  · exact absurd h h1
  · rwa [show w₂ - (w₁ - x) = x + (w₂ - w₁) by abel] at h

include AI₂ CV₁ in
/-- (S2) A non-member steps to a non-member unless `w₁ - x` is a half of `w₂`. -/
lemma step_out {x : G} (hx : x ∉ P) (hne : (w₁ - x) + (w₁ - x) ≠ w₂) :
    x + (w₂ - w₁) ∉ P := by
  intro h
  have h1 : w₁ - x ∈ P := (CV₁ x).resolve_left hx
  exact hne (AI₂ _ h1 (by rwa [show w₂ - (w₁ - x) = x + (w₂ - w₁) by abel]))

lemma half_mem_of_CV {c w : G} (hc : c + c = w) (CV : ∀ x, x ∈ P ∨ w - x ∈ P) : c ∈ P := by
  rcases CV c with h | h
  · exact h
  · rwa [show w - c = c by rw [← hc]; abel] at h

include AI₂ CV₁ in
/-- (S3) The successor of a half of `w₁` is not a member. -/
lemma end_out (h12 : w₁ ≠ w₂) {c : G} (hc : c + c = w₁) : c + (w₂ - w₁) ∉ P := by
  intro h
  have hcP := half_mem_of_CV P hc CV₁
  exact h12 (by rw [← hc]; exact AI₂ c hcP (by rwa [show w₂ - c = c + (w₂ - w₁) by rw [← hc]; abel]))

include AI₁ CV₂ in
/-- (S4) The predecessor of a half of `w₂` is not a member. -/
lemma start_out (h12 : w₁ ≠ w₂) {v : G} (hv : v + v = w₂) : v - (w₂ - w₁) ∉ P := by
  intro h
  have hvP := half_mem_of_CV P hv CV₂
  exact h12 (by rw [← hv]; exact (AI₁ v hvP (by rwa [show w₁ - v = v - (w₂ - w₁) by rw [← hv]; abel])).symm)

/-- `v + t•d` is a half of `w₁` iff `(2t+1)•d = 0`, when `v` is a half of `w₂`. -/
lemma half_iff {v : G} (hv : v + v = w₂) (t : ℕ) :
    (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) = w₁ ↔ (2 * t + 1) • (w₂ - w₁) = 0 := by
  constructor
  · intro h
    have : (2 * t + 1) • (w₂ - w₁) = (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) - w₁ - (v + v - w₂) := by
      rw [add_smul, mul_smul, two_smul, one_smul]; abel
    rw [this, h, hv]; abel
  · intro h
    have : (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) = w₁ + (v + v - w₂) + (2 * t + 1) • (w₂ - w₁) := by
      rw [add_smul, mul_smul, two_smul, one_smul]; abel
    rw [this, h, hv]; abel

end Abstract

section Arcs
variable {G : Type*} [AddCommGroup G] (P : Set G) {w₁ w₂ : G}
  (AI₁ : ∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
  (AI₂ : ∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
  (CV₁ : ∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂ : ∀ x, x ∈ P ∨ w₂ - x ∈ P)
  (h12 : w₁ ≠ w₂) (hn : 0 < addOrderOf (w₂ - w₁))


lemma nsmul_d_eq_zero_iff (k : ℕ) : k • (w₂ - w₁) = 0 ↔ (addOrderOf (w₂ - w₁)) ∣ k :=
  addOrderOf_dvd_iff_nsmul_eq_zero.symm

include AI₁ CV₂ in
/-- Forward closure from a half `v` of `w₂` while `2t+1` is not a multiple of `(addOrderOf (w₂ - w₁))`. -/
lemma arc_mem_upto {v : G} (hv : v + v = w₂) (T : ℕ)
    (hT : ∀ t < T, ¬ (addOrderOf (w₂ - w₁)) ∣ 2 * t + 1) : ∀ t ≤ T, v + t • (w₂ - w₁) ∈ P := by
  intro t ht
  induction t with
  | zero => simpa using half_mem_of_CV P hv CV₂
  | succ t ih =>
    have hmem := ih (by omega)
    have hne : (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) ≠ w₁ := by
      rw [Ne, half_iff hv t, nsmul_d_eq_zero_iff]; exact hT t (by omega)
    have := step_in P AI₁ CV₂ hmem hne
    rwa [succ_nsmul, ← add_assoc]

include AI₁ CV₂ h12 hn in
/-- **Lemma 3.1**: the order of `d = w₂ - w₁` is odd. -/
theorem order_odd {v : G} (hv : v + v = w₂) : Odd (addOrderOf (w₂ - w₁)) := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have hT : ∀ t < (addOrderOf (w₂ - w₁)) - 1, ¬ (addOrderOf (w₂ - w₁)) ∣ 2 * t + 1 := by
    intro t _ hdvd
    have := (even_iff_two_dvd.mp hodd).trans hdvd
    omega
  have hmem := arc_mem_upto P AI₁ CV₂ hv ((addOrderOf (w₂ - w₁)) - 1) hT ((addOrderOf (w₂ - w₁)) - 1) le_rfl
  have hstart := start_out P AI₁ CV₂ h12 hv
  apply hstart
  have : ((addOrderOf (w₂ - w₁)) - 1) • (w₂ - w₁) = -(w₂ - w₁) := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel hn, addOrderOf_nsmul_eq_zero]
  rwa [this, ← sub_eq_add_neg] at hmem

include AI₁ CV₂ h12 hn in
/-- **Prop 1.2(1)**: the arc `D⁻(v) = {v + t•d : t ≤ ((addOrderOf (w₂ - w₁))-1)/2}` lies in `P`. -/
theorem arc_mem {v : G} (hv : v + v = w₂) : ∀ t ≤ ((addOrderOf (w₂ - w₁)) - 1) / 2, v + t • (w₂ - w₁) ∈ P := by
  have hodd := order_odd P AI₁ CV₂ h12 hn hv
  apply arc_mem_upto P AI₁ CV₂ hv
  intro t ht hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  obtain ⟨j, hj⟩ := hodd
  omega

include AI₁ AI₂ CV₁ CV₂ h12 hn in
/-- **Prop 1.2(2)**: the rest of the orbit, `D⁺(v)`, misses `P`. -/
theorem arc_out {v : G} (hv : v + v = w₂) :
    ∀ t, ((addOrderOf (w₂ - w₁)) - 1) / 2 < t → t < (addOrderOf (w₂ - w₁)) → v + t • (w₂ - w₁) ∉ P := by
  have hodd := order_odd P AI₁ CV₂ h12 hn hv
  obtain ⟨j, hj⟩ := hodd
  intro t ht1 ht2
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hbase : t = ((addOrderOf (w₂ - w₁)) - 1) / 2
    · subst hbase
      have hc : (v + (((addOrderOf (w₂ - w₁)) - 1) / 2) • (w₂ - w₁)) + (v + (((addOrderOf (w₂ - w₁)) - 1) / 2) • (w₂ - w₁)) = w₁ := by
        rw [half_iff hv, nsmul_d_eq_zero_iff]
        rw [show 2 * (((addOrderOf (w₂ - w₁)) - 1) / 2) + 1 = (addOrderOf (w₂ - w₁)) by omega]
      have := end_out P AI₂ CV₁ h12 hc
      rw [succ_nsmul, ← add_assoc]; exact this
    · have hprev := ih (by omega) (by omega)
      have hne : (w₁ - (v + t • (w₂ - w₁))) + (w₁ - (v + t • (w₂ - w₁))) ≠ w₂ := by
        intro h
        have h2 : (2 * t + 2) • (w₂ - w₁) = 0 := by
          have : (2 * t + 2) • (w₂ - w₁) = -(((w₁ - (v + t • (w₂ - w₁))) + (w₁ - (v + t • (w₂ - w₁)))) - w₂) - ((v + v) - w₂) := by
            rw [add_smul, mul_smul, two_smul, two_smul]; abel
          rw [this, h, hv]; abel
        rw [nsmul_d_eq_zero_iff] at h2
        -- (addOrderOf (w₂ - w₁)) odd and (addOrderOf (w₂ - w₁)) ∣ 2(t+1) gives (addOrderOf (w₂ - w₁)) ∣ t+1, impossible for 0 < t+1 < (addOrderOf (w₂ - w₁))
        have hcop : Nat.Coprime (addOrderOf (w₂ - w₁)) 2 :=
          Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
        have : (addOrderOf (w₂ - w₁)) ∣ t + 1 := hcop.dvd_of_dvd_mul_right (by rw [show (t + 1) * 2 = 2 * t + 2 by ring]; exact h2)
        have := Nat.le_of_dvd (by omega) this
        omega
      have := step_out P AI₂ CV₁ hprev hne
      rwa [succ_nsmul, ← add_assoc]

include AI₁ CV₂ h12 hn in
/-- **Props 1.3/1.4**: a member off every arc lies in a full coset of `⟨d⟩` inside `P`. -/
theorem coset_mem {v₀ : G} (hv₀ : v₀ + v₀ = w₂) {x : G} (hx : x ∈ P)
    (hoff : ∀ v, v + v = w₂ → ∀ t : ℕ, x ≠ v + t • (w₂ - w₁)) :
    ∀ t : ℕ, x + t • (w₂ - w₁) ∈ P := by
  obtain ⟨j, hj⟩ := order_odd P AI₁ CV₂ h12 hn hv₀
  have hnd : (addOrderOf (w₂ - w₁)) • (w₂ - w₁) = 0 := addOrderOf_nsmul_eq_zero _
  intro t
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    have hne : (x + t • (w₂ - w₁)) + (x + t • (w₂ - w₁)) ≠ w₁ := by
      intro hc
      set c := x + t • (w₂ - w₁) with hcdef
      set s := ((addOrderOf (w₂ - w₁)) - 1) / 2
      have h2s : (2 * s + 1) • (w₂ - w₁) = 0 := by
        rw [show 2 * s + 1 = (addOrderOf (w₂ - w₁)) by omega]; exact hnd
      have hv : (c - s • (w₂ - w₁)) + (c - s • (w₂ - w₁)) = w₂ := by
        have : (c - s • (w₂ - w₁)) + (c - s • (w₂ - w₁)) = (c + c) - w₁ + w₂ - (2 * s + 1) • (w₂ - w₁) := by
          rw [add_smul, mul_smul, two_smul, one_smul]; abel
        rw [this, hc, h2s]; abel
      apply hoff _ hv (s + ((addOrderOf (w₂ - w₁)) - 1) * t)
      have hnt : ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) = 0 := by rw [mul_comm, mul_smul, hnd, smul_zero]
      have : c - s • (w₂ - w₁) + (s + ((addOrderOf (w₂ - w₁)) - 1) * t) • (w₂ - w₁) = x + ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) := by
        rw [hcdef, add_smul]
        have : ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) = (((addOrderOf (w₂ - w₁)) - 1) * t) • (w₂ - w₁) + t • (w₂ - w₁) := by
          rw [← add_smul]; congr 1
          rcases Nat.eq_zero_or_pos t with h | h
          · subst h; simp
          · have : 1 ≤ (addOrderOf (w₂ - w₁)) := hn
            nlinarith [Nat.sub_add_cancel this]
        rw [this]; abel
      rw [this, hnt, add_zero]
    have := step_in P AI₁ CV₂ ih hne
    rwa [succ_nsmul, ← add_assoc]

end Arcs

/-! ### The fixed interface (Skeleton v3): primitives for `A ⊆ [0, l]` with two gaps -/

section Interface
variable {A : Finset ℕ} {l : ℕ}

/-- Shared setup: the abstract hypotheses hold for `Pmod A l` and two distinct gaps. -/
lemma two_gap_setup (hA : ∀ a ∈ A, a ≤ l) (hlk : l + 3 ≤ 2 * A.card) (hl0 : 0 < l)
    {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l) (h12 : w₁ ≠ w₂) :
    haveI : NeZero l := ⟨by omega⟩
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) → (w₁ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l)) → x + x = w₁) ∧
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) → (w₂ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l)) → x + x = w₂) ∧
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) ∨ (w₁ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l))) ∧
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) ∨ (w₂ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l))) ∧
    (w₁ : ZMod l) ≠ w₂ ∧ 0 < addOrderOf ((w₂ : ZMod l) - w₁) ∧ ∃ v : ZMod l, v + v = w₂ := by
  haveI : NeZero l := ⟨by omega⟩
  obtain ⟨cv1, -⟩ := gap_CV_half hA hlk h1
  obtain ⟨cv2, v, -, hv⟩ := gap_CV_half hA hlk h2
  refine ⟨fun x hx hy => gap_AI hA h1 x hx hy, fun x hx hy => gap_AI hA h2 x hx hy,
    fun x => cv1 x, fun x => cv2 x, ?_, addOrderOf_pos _, v, hv⟩
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_Wset.mp h1).1,
    Nat.mod_eq_of_lt (mem_Wset.mp h2).1] at h
  exact h12 h

/-- **two_gap_order_odd** (CDM Lemma 3.1). -/
theorem two_gap_order_odd (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) : Odd (addOrderOf ((w₂ : ZMod l) - w₁)) := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, v, hv⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  exact order_odd _ AI1 CV2 hne hn hv

/-- **two_gap_arc_mem** (CDM Prop 1.2(1): `D⁻(v) ⊆ A`). -/
theorem two_gap_arc_mem (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) :
    ∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ, t ≤ (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 →
      v + t • ((w₂ : ZMod l) - w₁) ∈ Pmod A l := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, -⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  intro v hv t ht
  exact arc_mem _ AI1 CV2 hne hn hv t ht

/-- **two_gap_arc_out** (CDM Prop 1.2(2): `D⁺(v) ∩ A = ∅`). -/
theorem two_gap_arc_out (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) :
    ∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 < t → t < addOrderOf ((w₂ : ZMod l) - w₁) →
      v + t • ((w₂ : ZMod l) - w₁) ∉ Pmod A l := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, -⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  intro v hv t ht1 ht2
  exact arc_out _ AI1 AI2 CV1 CV2 hne hn hv t ht1 ht2

/-- **two_gap_coset** (CDM Props 1.3/1.4: off the arcs, full cosets of `⟨d⟩`). -/
theorem two_gap_coset (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) :
    ∀ x ∈ Pmod A l, (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      x ≠ v + t • ((w₂ : ZMod l) - w₁)) → ∀ t : ℕ, x + t • ((w₂ : ZMod l) - w₁) ∈ Pmod A l := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, v, hv⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  intro x hx hoff t
  exact coset_mem _ AI1 CV2 hne hn hv hx hoff t

end Interface

end OMA.FL.B2

-- ===== B2_Hard.lean =====
/-!
B2 part 4: the two-gap case `l = 2k - 4`, `|W| = 2` of Wang–Tang CDM Theorem 1.5. Each case
exhibits a non-element `x < l` with `x` and `x + l` restricted sums, which finishes through
`critical_bound_even_of_double`. Residue-level statements are turned into such an `x` by
`double_of_res`.
-/

namespace OMA.FL.B2
open Finset OMA.FL

section Res
variable {A : Finset ℕ} {l : ℕ} [NeZero l]

lemma val_mem_of_mem_Pmod (h0 : 0 ∈ A) (hA : ∀ a ∈ A, a ≤ l) {y : ZMod l}
    (hy : y ∈ Pmod A l) : y.val ∈ A := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  rcases lt_or_eq_of_le (hA a ha) with h | h
  · rwa [ZMod.val_natCast, Nat.mod_eq_of_lt h]
  · subst h; rw [ZMod.natCast_self, ZMod.val_zero]; exact h0

lemma natCast_mem_Pmod {a : ℕ} (ha : a ∈ A) : (a : ZMod l) ∈ Pmod A l :=
  mem_image_of_mem _ ha

/-- A doubled non-element from residues: two representations of the same residue, one with a
small and one with a large sum of representatives, the residue itself not in `A`. -/
theorem double_of_res (h0 : 0 ∈ A) (hA : ∀ a ∈ A, a ≤ l) {p q p' q' : ZMod l}
    (hp : p ∈ Pmod A l) (hq : q ∈ Pmod A l) (hp' : p' ∈ Pmod A l) (hq' : q' ∈ Pmod A l)
    (hpq : p.val ≠ q.val) (hpq' : p'.val ≠ q'.val) (hsum : p + q = p' + q')
    (hsmall : p.val + q.val < l) (hlarge : l ≤ p'.val + q'.val) (hx : p + q ∉ Pmod A l) :
    ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A := by
  have hv : (p + q).val = p.val + q.val := by rw [ZMod.val_add, Nat.mod_eq_of_lt hsmall]
  have hv' : (p' + q').val + l = p'.val + q'.val := by
    rw [ZMod.val_add]
    have h1 := ZMod.val_lt p'; have h2 := ZMod.val_lt q'
    have : (p'.val + q'.val) % l = p'.val + q'.val - l := by
      rw [Nat.mod_eq_sub_mod hlarge, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨(p + q).val, ZMod.val_lt _, ?_, ?_, ?_⟩
  · intro hmem
    apply hx
    have := natCast_mem_Pmod (l := l) hmem
    rwa [ZMod.natCast_zmod_val] at this
  · rw [hv]
    exact mem_R.mpr ⟨p.val, val_mem_of_mem_Pmod h0 hA hp, q.val, val_mem_of_mem_Pmod h0 hA hq, hpq, rfl⟩
  · rw [hsum, hv']
    exact mem_R.mpr ⟨p'.val, val_mem_of_mem_Pmod h0 hA hp', q'.val, val_mem_of_mem_Pmod h0 hA hq',
      hpq', rfl⟩

end Res

end OMA.FL.B2

-- ===== B2_Case2.lean =====
/-!
B2 part 5: Case 2 of the two-gap case (a half of `w₂` lies in `⟨d⟩`), with the corrected
Subcase 2.1. The published argument picks `m/4 ∈ U`, which is meaningless for `m ≡ 2 (mod 4)`,
and assumes a non-wrapping step of the second arc, which can fail. Here: a class-witness lemma
plus a short additive argument on the set `F` of full residue classes.
-/

namespace OMA.FL.B2
open Finset OMA.FL

/-- Combinatorial core. `F` is the set of full classes, `μ` the class `m/2` of order two;
every class outside `{0, μ}` is full exactly when its negative is not. Then some full class
`a` has `a + μ` not full, or two distinct full classes have a sum whose negative is full. -/
theorem class_choice {G : Type*} [AddCommGroup G] (F : Set G) (μ : G) (hμ : μ + μ = 0)
    (hμ0 : μ ≠ 0) (hF0 : (0 : G) ∉ F) (hFμ : μ ∉ F)
    (hpair : ∀ x, x ≠ 0 → x ≠ μ → (x ∈ F ↔ -x ∉ F))
    (hfin : ∀ a : G, ∃ N : ℕ, 0 < N ∧ N • a = 0) {a : G} (ha : a ∈ F) :
    (∃ b ∈ F, b + μ ∉ F) ∨ (∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ -(x + y) ∈ F) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hclosed, hnopair⟩ := hcon
  have ne0 : ∀ {x}, x ∈ F → x ≠ 0 := fun hx h => hF0 (h ▸ hx)
  have neμ : ∀ {x}, x ∈ F → x ≠ μ := fun hx h => hFμ (h ▸ hx)
  have negμ : -μ = μ := by rw [neg_eq_iff_add_eq_zero]; exact hμ
  -- `x ∈ F` forces `-x ≠ x`
  have hnegne : ∀ {x}, x ∈ F → x + x ≠ 0 := by
    intro x hx h
    have hx' : -x = x := by rw [neg_eq_iff_add_eq_zero]; exact h
    exact ((hpair x (ne0 hx) (neμ hx)).mp hx) (hx'.symm ▸ hx)
  -- no `q` with `q + q = μ`
  have hpar : ∀ q : G, q + q ≠ μ := by
    intro q hq
    have hq0 : q ≠ 0 := by rintro rfl; rw [add_zero] at hq; exact hμ0 hq.symm
    have hqμ : q ≠ μ := by rintro rfl; rw [hμ] at hq; exact hμ0 hq.symm
    have hnq : -q = q + μ := by
      rw [neg_eq_iff_add_eq_zero, ← add_assoc, hq, hμ]
    by_cases hqF : q ∈ F
    · have := hclosed q hqF
      rw [← hnq] at this
      exact ((hpair q hq0 hqμ).mp hqF) this
    · have hnqF : -q ∈ F := by
        by_contra h
        exact hqF ((hpair q hq0 hqμ).mpr h)
      have := hclosed (-q) hnqF
      rw [hnq, add_assoc, hμ, add_zero] at this
      exact hqF this
  -- sums of distinct full classes stay in `F ∪ {0, μ}`
  have hsum : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → x + y ∈ F ∨ x + y = 0 ∨ x + y = μ := by
    intro x hx y hy hxy
    by_cases h0 : x + y = 0
    · exact Or.inr (Or.inl h0)
    by_cases hm : x + y = μ
    · exact Or.inr (Or.inr hm)
    left
    by_contra hn
    exact hnopair x hx y hy hxy (by
      by_contra h
      exact hn ((hpair (x + y) h0 hm).mpr h))
  -- `2a ∈ F`
  have h2a : a + a ∈ F := by
    have hd : a ≠ a + μ := by
      intro h
      apply hμ0
      have := congrArg (fun z => z - a) h
      simpa using this.symm
    have e : a + (a + μ) = (a + a) + μ := by abel
    rcases hsum a ha (a + μ) (hclosed a ha) hd with h | h | h
    · have := hclosed _ h
      rwa [e, add_assoc, hμ, add_zero] at this
    · exfalso; apply hpar a
      rw [e] at h
      have := congrArg (fun z => z + μ) h
      simpa [add_assoc, hμ] using this
    · exfalso; apply hnegne ha
      rw [e] at h
      have := congrArg (fun z => z + μ) h
      simpa [add_assoc, hμ] using this
  -- all multiples of `a` stay in `F ∪ {0, μ}`
  have hmul : ∀ j : ℕ, 1 ≤ j → j • a ∈ F ∨ j • a = 0 ∨ j • a = μ := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · left; simpa using ha
      rcases ih hjpos with hF | h0 | hμj
      · by_cases hja : j • a = a
        · left; rw [succ_nsmul, hja]; exact h2a
        · rcases hsum (j • a) hF a ha hja with h | h | h
          · left; rwa [succ_nsmul]
          · right; left; rwa [succ_nsmul]
          · right; right; rwa [succ_nsmul]
      · left; rw [succ_nsmul, h0, zero_add]; exact ha
      · left; rw [succ_nsmul, hμj, add_comm]; exact hclosed a ha
  obtain ⟨N, hN, hNa⟩ := hfin a
  have hneg : (N - 1) • a = -a := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel hN, hNa]
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · have : N = 1 := by omega
    subst this
    simp at hNa
    exact ne0 ha hNa
  rcases hmul (N - 1) (by omega) with h | h | h
  · rw [hneg] at h
    exact ((hpair a (ne0 ha) (neμ ha)).mp ha) h
  · rw [hneg, neg_eq_zero] at h; exact ne0 ha h
  · rw [hneg] at h
    exact neμ ha (by rw [← neg_neg a, h, negμ])

/-- **Class-witness lemma** (the fix of Subcase 2.1). A full residue class `a` (mod `m`), two
elements `q₁ < q₂` of `A` in a class `c ≠ a`, and an empty class `a + c` give a doubled
non-element `x = a + q₁`: `x + l = (a + q₁ + l - q₂) + q₂`. No wrap condition is needed. -/
theorem class_witness {A : Finset ℕ} {l m a c : ℕ} (hm : 0 < m) (hml : m ∣ l) (hl0 : 0 < l)
    (ham : a < m) (hfull : ∀ y, y < l → y % m = a → y ∈ A)
    (hempty : ∀ y, y < l → y % m = (a + c) % m → y ∉ A)
    {q₁ q₂ : ℕ} (hq1 : q₁ ∈ A) (hq2 : q₂ ∈ A) (hq12 : q₁ < q₂) (hq2l : q₂ < l)
    (hc1 : q₁ % m = c) (hc2 : q₂ % m = c) (hac : a ≠ c) :
    ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A := by
  obtain ⟨L, hL⟩ := hml
  have hdvd : m ∣ q₂ - q₁ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by omega))
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; omega
    · exact h
  have hmt : m ≤ m * t := Nat.le_mul_of_pos_right m ht1
  have htL : t < L := by
    by_contra h; push Not at h
    have : m * L ≤ m * t := Nat.mul_le_mul_left m h
    omega
  have hml' : m ≤ l := by rw [hL]; exact Nat.le_mul_of_pos_right m (by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; omega
    · exact h)
  refine ⟨a + q₁, by omega, ?_, ?_, ?_⟩
  · apply hempty _ (by omega)
    rw [Nat.add_mod, hc1, Nat.mod_eq_of_lt ham]
  · refine mem_R.mpr ⟨a, hfull a (by omega) (Nat.mod_eq_of_lt ham), q₁, hq1, ?_, rfl⟩
    intro h; apply hac; rw [← hc1, ← h, Nat.mod_eq_of_lt ham]
  · have hp : a + q₁ + l - q₂ = a + m * (L - t) := by
      rw [Nat.mul_sub]; omega
    have hpm : (a + q₁ + l - q₂) % m = a := by
      rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ham]
    refine mem_R.mpr ⟨a + q₁ + l - q₂, hfull _ (by omega) hpm, q₂, hq2, ?_, by omega⟩
    intro h; apply hac; rw [← hpm, h, hc2]

/-! ### Residue classes modulo `m = gcd(l, d)` -/

section Classes
variable {l : ℕ} [NeZero l]

/-- Bezout in `ZMod l`: `gcd(l, d)` is a multiple of `d`. -/
lemma gcd_eq_nsmul (d : ℕ) : ∃ e : ℕ, ((Nat.gcd l d : ℕ) : ZMod l) = e • (d : ZMod l) := by
  refine ⟨((Nat.gcdB l d : ℤ) : ZMod l).val, ?_⟩
  have hb := Nat.gcd_eq_gcd_ab l d
  have : ((Nat.gcd l d : ℕ) : ZMod l) = (d : ZMod l) * ((Nat.gcdB l d : ℤ) : ZMod l) := by
    have := congrArg (fun z : ℤ => (z : ZMod l)) hb
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, zero_add] at this
    exact this
  rw [this, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- The class map to `ZMod m` has `val` the remainder mod `m`. -/
lemma castHom_val {m : ℕ} [NeZero m] (hml : m ∣ l) (z : ZMod l) :
    (ZMod.castHom hml (ZMod m) z).val = z.val % m := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

/-- Elements in the kernel of `ZMod l → ZMod m`, `m = gcd(l, d)`, are multiples of `d`. -/
lemma mem_zmultiples_of_castHom {d : ℕ} (hml : Nat.gcd l d ∣ l) [NeZero (Nat.gcd l d)]
    {z : ZMod l} (hz : ZMod.castHom hml (ZMod (Nat.gcd l d)) z = 0) :
    ∃ t : ℕ, z = t • (d : ZMod l) := by
  obtain ⟨e, he⟩ := gcd_eq_nsmul (l := l) d
  have hdvd : Nat.gcd l d ∣ z.val := by
    have := castHom_val hml z
    rw [hz, ZMod.val_zero] at this
    exact Nat.dvd_of_mod_eq_zero this.symm
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q * e, ?_⟩
  rw [← ZMod.natCast_zmod_val z, hq, mul_comm, Nat.cast_mul, he, mul_smul, nsmul_eq_mul (q : ℕ)]

/-- Two-torsion in `ZMod m` (`m` even): `0` or `m/2`. -/
lemma zmod_two_torsion' {m : ℕ} [NeZero m] {z : ZMod m} (hz : z + z = 0) :
    z = 0 ∨ z = ((m / 2 : ℕ) : ZMod m) := by
  rcases zmod_two_torsion z hz with h | h
  · left; rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero]
  · right; rw [← ZMod.natCast_zmod_val z, show z.val = m / 2 by omega]

end Classes

/-! ### Case 2, `m ≥ 4` -/

theorem case2_double_m4 {A : Finset ℕ} {l : ℕ} (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 4 = 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (hw : w₁ < w₂)
    (hcase : ∃ v : ZMod l, v + v = (w₂ : ZMod l) ∧ ∃ t : ℕ, v = t • ((w₂ : ZMod l) - w₁))
    (hm4 : 4 ≤ Nat.gcd l (w₂ - w₁)) :
    ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  haveI : NeZero l := ⟨by omega⟩
  obtain ⟨AI1, -, CV1, -, hne, -, -⟩ := two_gap_setup hA (by omega) hl0 h1 h2 (ne_of_lt hw)
  set d := w₂ - w₁ with hd
  have hdcast : (d : ZMod l) = (w₂ : ZMod l) - w₁ := by rw [hd, Nat.cast_sub hw.le]
  set m := Nat.gcd l d with hmdef
  have hml : m ∣ l := Nat.gcd_dvd_left l d
  have hmd : m ∣ d := Nat.gcd_dvd_right l d
  haveI : NeZero m := ⟨by omega⟩
  set π := ZMod.castHom hml (ZMod m) with hπ
  -- natural-number transport
  have memA : ∀ {y : ℕ}, y < l → (y ∈ A ↔ (y : ZMod l) ∈ Pmod A l) := by
    intro y hy
    constructor
    · exact natCast_mem_Pmod
    · intro h
      have := val_mem_of_mem_Pmod h0 hA h
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hy] at this
  have πnat : ∀ (y : ℕ) (γ : ZMod m), π (y : ZMod l) = γ ↔ y % m = γ.val := by
    intro y γ
    rw [map_natCast]
    constructor
    · rintro rfl; rw [ZMod.val_natCast]
    · intro h; rw [← ZMod.natCast_zmod_val γ, ← h, ZMod.natCast_mod]
  -- parity: m is even, `l / m` odd ≥ 3
  have hodd := two_gap_order_odd hA h0 hl (by omega) h1 h2 (ne_of_lt hw)
  have hord : addOrderOf ((w₂ : ZMod l) - w₁) = l / m := by
    rw [← hdcast, ZMod.addOrderOf_coe d (by omega)]
  rw [hord] at hodd
  obtain ⟨j, hj⟩ := hodd
  have hlm : l = m * (l / m) := (Nat.mul_div_cancel' hml).symm
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exfalso
      have hlm' : l = m := by rw [hlm, hj, h]; ring
      apply hne
      have : m ∣ d := hmd
      have hdl : d < l := by have := (mem_Wset.mp h2).1; omega
      have hd0 : 0 < d := by omega
      have := Nat.le_of_dvd hd0 this
      omega
    · exact h
  have hlev : 2 ∣ l := ⟨A.card - 2, by omega⟩
  have hmev : 2 ∣ m := by
    have h2 : 2 ∣ m * (2 * j + 1) := by rw [← hj, ← hlm]; exact hlev
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
    · exact h
    · omega
  have hl3m : 3 * m ≤ l := by rw [hlm, hj]; nlinarith
  set μ : ZMod m := ((m / 2 : ℕ) : ZMod m) with hμdef
  have hμval : μ.val = m / 2 := by rw [hμdef, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hμμ : μ + μ = 0 := by
    rw [hμdef, ← Nat.cast_add, show m / 2 + m / 2 = m by omega, ZMod.natCast_self]
  have hμ0 : μ ≠ 0 := by
    intro h; have := congrArg ZMod.val h; rw [hμval, ZMod.val_zero] at this; omega
  have hnegμ : -μ = μ := neg_eq_iff_add_eq_zero.mpr hμμ
  have hπh : π ((l / 2 : ℕ) : ZMod l) = μ := by
    rw [πnat, hμval]
    have : l / 2 = m * j + m / 2 := by
      obtain ⟨m', hm'⟩ := hmev
      rw [hlm, hj, hm']
      rw [show 2 * m' * (2 * j + 1) = 2 * (m' * (2 * j + 1)) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [show 2 * m' / 2 = m' by omega]; ring
    rw [this, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hπd : π (d : ZMod l) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hmd
  have hker : ∀ z, π z = 0 → ∃ t : ℕ, z = t • ((w₂ : ZMod l) - w₁) := by
    intro z hz; rw [← hdcast]; exact mem_zmultiples_of_castHom hml hz
  have hπt : ∀ (z : ZMod l) (t : ℕ), π (z + t • ((w₂ : ZMod l) - w₁)) = π z := by
    intro z t; rw [map_add, map_nsmul, ← hdcast, hπd, smul_zero, add_zero]
  obtain ⟨v₁, hv₁, t₀, ht₀⟩ := hcase
  have hπv1 : π v₁ = 0 := by rw [ht₀, map_nsmul, ← hdcast, hπd, smul_zero]
  have hπw2 : π (w₂ : ZMod l) = 0 := by rw [← hv₁, map_add, hπv1, add_zero]
  have hπw1 : π (w₁ : ZMod l) = 0 := by
    have : (w₁ : ZMod l) = w₂ - d := by rw [hdcast]; abel
    rw [this, map_sub, hπw2, hπd, sub_zero]
  have halfw2 : ∀ v, v + v = (w₂ : ZMod l) → π v = 0 ∨ π v = μ := by
    intro v hv; apply zmod_two_torsion'; rw [← map_add, hv, hπw2]
  have halfw1 : ∀ c, c + c = (w₁ : ZMod l) → π c = 0 ∨ π c = μ := by
    intro c hc; apply zmod_two_torsion'; rw [← map_add, hc, hπw1]
  -- full and empty classes
  let full : ZMod m → Prop := fun γ => ∀ z : ZMod l, π z = γ → z ∈ Pmod A l
  let empty : ZMod m → Prop := fun γ => ∀ z : ZMod l, π z = γ → z ∉ Pmod A l
  have cls_ne : ∀ γ : ZMod m, ∃ z : ZMod l, π z = γ :=
    fun γ => ⟨(γ.val : ZMod l), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have not_both : ∀ γ, full γ → empty γ → False := by
    intro γ hf he; obtain ⟨z, hz⟩ := cls_ne γ; exact he z hz (hf z hz)
  have offarc : ∀ x : ZMod l, π x ≠ 0 → π x ≠ μ → ∀ v, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      x ≠ v + t • ((w₂ : ZMod l) - w₁) := by
    intro x hx0 hxμ v hv t hx
    rcases halfw2 v hv with h | h
    · exact hx0 (by rw [hx, hπt, h])
    · exact hxμ (by rw [hx, hπt, h])
  have dich : ∀ γ, γ ≠ 0 → γ ≠ μ → full γ ∨ empty γ := by
    intro γ hγ0 hγμ
    by_cases hex : ∃ z : ZMod l, π z = γ ∧ z ∈ Pmod A l
    · left
      obtain ⟨z, hz, hzP⟩ := hex
      have hc := two_gap_coset hA h0 hl (by omega) h1 h2 (ne_of_lt hw) z hzP
        (offarc z (by rw [hz]; exact hγ0) (by rw [hz]; exact hγμ))
      intro y hy
      obtain ⟨t, ht⟩ := hker (y - z) (by rw [map_sub, hy, hz, sub_self])
      have : y = z + t • ((w₂ : ZMod l) - w₁) := by rw [← ht]; abel
      rw [this]; exact hc t
    · right; intro z hz hzP; exact hex ⟨z, hz, hzP⟩
  have full_neg : ∀ γ, γ ≠ 0 → γ ≠ μ → full γ → empty (-γ) := by
    intro γ hγ0 hγμ hf z hz hzP
    have h' : (w₁ : ZMod l) - z ∈ Pmod A l := hf _ (by rw [map_sub, hπw1, hz, zero_sub, neg_neg])
    have := AI1 z hzP h'
    rcases halfw1 z this with h | h
    · exact hγ0 (by rw [← neg_neg γ, ← hz, h, neg_zero])
    · exact hγμ (by rw [← neg_neg γ, ← hz, h, hnegμ])
  have empty_neg : ∀ γ, empty γ → full (-γ) := by
    intro γ he z hz
    rcases CV1 z with h | h
    · exact h
    · exact absurd h (he _ (by rw [map_sub, hπw1, hz, zero_sub, neg_neg]))
  -- the set of full classes
  let F : Set (ZMod m) := {γ | γ ≠ 0 ∧ γ ≠ μ ∧ full γ}
  have negne0 : ∀ {γ : ZMod m}, γ ≠ 0 → -γ ≠ 0 := fun h h' => h (neg_eq_zero.mp h')
  have negneμ : ∀ {γ : ZMod m}, γ ≠ μ → -γ ≠ μ := by
    intro γ h h'; exact h (by rw [← neg_neg γ, h', hnegμ])
  have hpair : ∀ x, x ≠ 0 → x ≠ μ → (x ∈ F ↔ -x ∉ F) := by
    intro x hx0 hxμ
    constructor
    · rintro ⟨-, -, hf⟩ ⟨-, -, hf'⟩
      exact not_both _ hf' (full_neg x hx0 hxμ hf)
    · intro hn
      refine ⟨hx0, hxμ, ?_⟩
      rcases dich (-x) (negne0 hx0) (negneμ hxμ) with h | h
      · exact absurd ⟨negne0 hx0, negneμ hxμ, h⟩ hn
      · have := empty_neg _ h; rwa [neg_neg] at this
  have hfin : ∀ a : ZMod m, ∃ N : ℕ, 0 < N ∧ N • a = 0 :=
    fun a => ⟨m, by omega, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have h10 : (1 : ZMod m) ≠ 0 := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; exact one_ne_zero this
  have h1μ : (1 : ZMod m) ≠ μ := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), hμval] at this; omega
  obtain ⟨a₀, ha₀⟩ : ∃ a, a ∈ F := by
    rcases dich 1 h10 h1μ with h | h
    · exact ⟨1, h10, h1μ, h⟩
    · exact ⟨-1, negne0 h10, negneμ h1μ, empty_neg _ h⟩
  -- the second arc supplies two elements of class μ
  set v₂ : ZMod l := v₁ + ((l / 2 : ℕ) : ZMod l) with hv₂def
  have hv₂ : v₂ + v₂ = (w₂ : ZMod l) := by
    have : v₂ + v₂ = (v₁ + v₁) + ((l / 2 + l / 2 : ℕ) : ZMod l) := by rw [hv₂def]; push_cast; ring
    rw [this, show l / 2 + l / 2 = l by omega, ZMod.natCast_self, add_zero, hv₁]
  have hπv2 : π v₂ = μ := by rw [hv₂def, map_add, hπv1, hπh, zero_add]
  have harc := two_gap_arc_mem hA h0 hl (by omega) h1 h2 (ne_of_lt hw) v₂ hv₂
  have hs1 : 1 ≤ (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 := by rw [hord, hj]; omega
  have hy1 : v₂ ∈ Pmod A l := by simpa using harc 0 (by omega)
  have hy2 : v₂ + ((w₂ : ZMod l) - w₁) ∈ Pmod A l := by simpa using harc 1 hs1
  have hdne : ((w₂ : ZMod l) - w₁) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hyne : v₂.val ≠ (v₂ + ((w₂ : ZMod l) - w₁)).val := by
    intro h; apply hdne
    have := ZMod.val_injective _ h
    have := congrArg (fun z => z - v₂) this; simpa using this.symm
  have hcls : ∀ z : ZMod l, π z = μ → z.val % m = m / 2 := by
    intro z hz; rw [← castHom_val hml z, ← hπ, hz, hμval]
  have hc1 : v₂.val % m = m / 2 := hcls _ hπv2
  have hc2 : (v₂ + ((w₂ : ZMod l) - w₁)).val % m = m / 2 := by
    have := hπt v₂ 1; rw [one_smul] at this; exact hcls _ (this.trans hπv2)
  have hq1A := val_mem_of_mem_Pmod h0 hA hy1
  have hq2A := val_mem_of_mem_Pmod h0 hA hy2
  -- membership of naturals by class
  have fullA : ∀ γ, full γ → ∀ y, y < l → y % m = γ.val → y ∈ A :=
    fun γ hf y hy hyc => (memA hy).mpr (hf _ ((πnat y γ).mpr hyc))
  have emptyA : ∀ γ, empty γ → ∀ y, y < l → y % m = γ.val → y ∉ A :=
    fun γ he y hy hyc hyA => he _ ((πnat y γ).mpr hyc) ((memA hy).mp hyA)
  rcases class_choice F μ hμμ hμ0 (fun h => h.1 rfl) (fun h => h.2.1 rfl) hpair hfin ha₀ with
    ⟨b, ⟨hb0, hbμ, hbf⟩, hbμF⟩ | ⟨x, ⟨hx0, hxμ, hxf⟩, y, ⟨hy0, hyμ, hyf⟩, hxy, hnF⟩
  · -- branch 1: `b + μ` is empty; witness with the second arc
    have hbμ0 : b + μ ≠ 0 := by
      intro h; apply hbμ
      have := eq_neg_of_add_eq_zero_left h; rwa [hnegμ] at this
    have hbμμ : b + μ ≠ μ := fun h => hb0 (by simpa using h)
    have hemp : empty (b + μ) := by
      rcases dich _ hbμ0 hbμμ with h | h
      · exact absurd ⟨hbμ0, hbμμ, h⟩ hbμF
      · exact h
    have hbval : b.val < m := ZMod.val_lt b
    have hbne : b.val ≠ m / 2 := fun h => hbμ (ZMod.val_injective _ (by rw [h, hμval]))
    rcases lt_or_gt_of_ne hyne with hlt | hgt
    · exact class_witness (by omega) hml hl0 hbval (fullA b hbf)
        (fun y hy hyc => emptyA _ hemp y hy (by rw [hyc, ZMod.val_add, hμval]))
        hq1A hq2A hlt (ZMod.val_lt _) hc1 hc2 hbne
    · exact class_witness (by omega) hml hl0 hbval (fullA b hbf)
        (fun y hy hyc => emptyA _ hemp y hy (by rw [hyc, ZMod.val_add, hμval]))
        hq2A hq1A hgt (ZMod.val_lt _) hc2 hc1 hbne
  · -- branch 2: two distinct full classes with empty sum
    have hemp : empty (x + y) := by
      obtain ⟨hn0, hnμ, hnf⟩ := hnF
      have := full_neg _ hn0 hnμ hnf; rwa [neg_neg] at this
    have hxv : x.val < m := ZMod.val_lt x
    have hyv : y.val < m := ZMod.val_lt y
    have hxyv : x.val ≠ y.val := fun h => hxy (ZMod.val_injective _ h)
    exact class_witness (by omega) hml hl0 hxv (fullA x hxf)
      (fun z hz hzc => emptyA _ hemp z hz (by rw [hzc, ZMod.val_add]))
      (fullA y hyf y.val (by omega) (Nat.mod_eq_of_lt hyv))
      (fullA y hyf (y.val + m) (by omega) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hyv]))
      (by omega) (by omega) (Nat.mod_eq_of_lt hyv) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hyv]) hxyv

end OMA.FL.B2

-- ===== B2_Main.lean =====
/-!
B2 assembly: the critical bound (Wang–Tang CDM Theorem 1.5) from the counting, Theorem 1.1,
and the two-gap cases. Case 1 (lead) and Case 2.2, `m = 2` (212016), enter as the statements
`Case1Stmt` and `Case22Stmt`; `critical_bound_of_cases` is the conditional assembly.
-/

namespace OMA.FL.B2
open Finset OMA.FL

/-- Case 1 of the two-gap case: no half of `w₂` lies in `⟨d⟩`. -/
def Case1Stmt : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), (∀ a ∈ A, a ≤ l) → 0 ∈ A → l ∈ A → l + 4 = 2 * A.card →
    7 < A.card → ∀ (w₁ w₂ : ℕ), w₁ ∈ Wset A l → w₂ ∈ Wset A l → w₁ < w₂ →
    (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ, v ≠ t • ((w₂ : ZMod l) - w₁)) →
    ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A

/-- Case 2.2: a half of `w₂` lies in `⟨d⟩` and `gcd(l, d) = 2`. -/
def Case22Stmt : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), (∀ a ∈ A, a ≤ l) → 0 ∈ A → l ∈ A → l + 4 = 2 * A.card →
    7 < A.card → ∀ (w₁ w₂ : ℕ), w₁ ∈ Wset A l → w₂ ∈ Wset A l → w₁ < w₂ →
    (∃ v : ZMod l, v + v = (w₂ : ZMod l) ∧ ∃ t : ℕ, v = t • ((w₂ : ZMod l) - w₁)) →
    Nat.gcd l (w₂ - w₁) = 2 → ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A

/-- With two gaps at `l = 2k - 4`, `gcd(l, d)` is even. -/
lemma gcd_even_of_two_gaps {A : Finset ℕ} {l : ℕ} (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A)
    (hl : l ∈ A) (hlk : l + 4 = 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l)
    (h2 : w₂ ∈ Wset A l) (hw : w₁ < w₂) : 2 ∣ Nat.gcd l (w₂ - w₁) := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  haveI : NeZero l := ⟨by omega⟩
  have hodd := two_gap_order_odd hA h0 hl (by omega) h1 h2 (ne_of_lt hw)
  have hdcast : ((w₂ - w₁ : ℕ) : ZMod l) = (w₂ : ZMod l) - w₁ := by rw [Nat.cast_sub hw.le]
  rw [← hdcast, ZMod.addOrderOf_coe _ (by omega)] at hodd
  obtain ⟨j, hj⟩ := hodd
  have hml : Nat.gcd l (w₂ - w₁) ∣ l := Nat.gcd_dvd_left _ _
  have hlm : l = Nat.gcd l (w₂ - w₁) * (l / Nat.gcd l (w₂ - w₁)) := (Nat.mul_div_cancel' hml).symm
  have hlev : 2 ∣ l := ⟨A.card - 2, by omega⟩
  have h2 : 2 ∣ Nat.gcd l (w₂ - w₁) * (2 * j + 1) := by rw [← hj, ← hlm]; exact hlev
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
  · exact h
  · omega

/-- The doubled non-element for an ordered pair of gaps. -/
lemma doubled_of_gaps (hc1 : Case1Stmt) (hc22 : Case22Stmt) {A : Finset ℕ} {l : ℕ}
    (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A) (hlk : l + 4 = 2 * A.card)
    (hk : 7 < A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l) (hw : w₁ < w₂) :
    ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A := by
  by_cases hcase : ∃ v : ZMod l, v + v = (w₂ : ZMod l) ∧ ∃ t : ℕ, v = t • ((w₂ : ZMod l) - w₁)
  · by_cases hm2 : Nat.gcd l (w₂ - w₁) = 2
    · exact hc22 A l hA h0 hl hlk hk w₁ w₂ h1 h2 hw hcase hm2
    · have hev := gcd_even_of_two_gaps hA h0 hl hlk h1 h2 hw
      have hpos : 0 < Nat.gcd l (w₂ - w₁) := Nat.gcd_pos_of_pos_left _ (by omega)
      have hm4 : 4 ≤ Nat.gcd l (w₂ - w₁) := by
        obtain ⟨c, hc⟩ := hev; omega
      exact case2_double_m4 hA h0 hl hlk h1 h2 hw hcase hm4
  · push Not at hcase
    exact hc1 A l hA h0 hl hlk hk w₁ w₂ h1 h2 hw (fun v hv t => hcase v hv t)

/-- **The critical bound** (Wang–Tang CDM Theorem 1.5), from the two delegated cases.
Same statement as the Skeleton's `critical_bound`. -/
theorem critical_bound_of_cases (hc1 : Case1Stmt) (hc22 : Case22Stmt) :
    ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (R A).card := by
  intro A l hk h0 hl hA _ hcrit
  rcases hcrit with h4 | h3
  · have hl0 : 0 < l := by omega
    by_cases hW : (Wset A l).card ≤ 1
    · exact critical_bound_even_of_W_le_one hA h0 hl (by omega) h4 hW
    · have hW2 : (Wset A l).card = 2 := by
        have := Wset_card_le_two hA hl0 (by omega); omega
      obtain ⟨u, v, huv, hset⟩ := card_eq_two.mp hW2
      have hu : u ∈ Wset A l := by rw [hset]; simp
      have hv : v ∈ Wset A l := by rw [hset]; simp
      obtain ⟨x, hxl, hxA, hxR, hxR'⟩ : ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A := by
        rcases lt_or_gt_of_ne huv with h | h
        · exact doubled_of_gaps hc1 hc22 hA h0 hl h4 hk hu hv h
        · exact doubled_of_gaps hc1 hc22 hA h0 hl h4 hk hv hu h
      exact critical_bound_even_of_double hA h0 hl (by omega) h4 hxl hxA hxR hxR'
  · exact critical_bound_odd hA h0 hl (by omega) h3

end OMA.FL.B2

-- ===== B2_Case1.lean =====
/-!
B2, Case 1 of CDM Theorem 1.5 at `l = 2k − 4` with two gaps (lead, from 211925's residue plan):
no half of `w₂` lies in `⟨d⟩`. Then `⟨d⟩ ⊆ P` and a doubled non-element exists, in three subcases
(1.1) `2d < l`, (1.3) `d + m = l`, (1.2) `2d > l`, `d + 2m ≤ l` (`m = gcd(d, l)`).
-/

namespace OMA.FL.B2
open Finset

/-- `gcd(dn, l)` is a natural multiple of `dn` in `ZMod l` (Bézout). -/
lemma gcd_nsmul_mem {l : ℕ} [NeZero l] (dn : ℕ) :
    ∃ s : ℕ, ((Nat.gcd dn l : ℕ) : ZMod l) = s • (dn : ZMod l) := by
  have hg : ((Nat.gcd dn l : ℕ) : ℤ) = dn * Nat.gcdA dn l + l * Nat.gcdB dn l :=
    Nat.gcd_eq_gcd_ab dn l
  refine ⟨(Nat.gcdA dn l : ZMod l).val, ?_⟩
  have hcast : ((Nat.gcd dn l : ℕ) : ZMod l) = (dn : ZMod l) * (Nat.gcdA dn l : ZMod l) := by
    have := congrArg (fun z : ℤ => (z : ZMod l)) hg
    push_cast at this; rw [this, ZMod.natCast_self, zero_mul, add_zero]
  rw [hcast, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- In a group where `n • x = 0`, negation is a natural multiple. -/
lemma neg_nsmul_of_order {G : Type*} [AddCommGroup G] (x : G) {n : ℕ} (hn : n • x = 0)
    (hn1 : 1 ≤ n) (t : ℕ) : -(t • x) = ((n - 1) * t) • x := by
  have h : ((n - 1) * t) • x + t • x = 0 := by
    rw [← add_nsmul, show (n - 1) * t + t = n * t by
      rw [Nat.sub_one_mul]; have := Nat.le_mul_of_pos_left t hn1; omega, mul_nsmul, hn, nsmul_zero]
  exact (eq_neg_of_add_eq_zero_left h).symm

theorem case1_double {A : Finset ℕ} {l : ℕ} (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 4 = 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (hw : w₁ < w₂)
    (hcase : ∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ, v ≠ t • ((w₂ : ZMod l) - w₁)) :
    ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A := by
  classical
  have hw₂l : w₂ < l := (mem_Wset.mp h2).1
  have hl0 : 0 < l := by omega
  have : NeZero l := ⟨by omega⟩
  have hlk' : l + 3 ≤ 2 * A.card := by omega
  obtain ⟨AI1, AI2, CV1, CV2, h12, -, -⟩ := two_gap_setup hA hlk' hl0 h1 h2 hw.ne
  set P := Pmod A l with hP
  set dn := w₂ - w₁ with hdn
  have hd : ((w₂ : ZMod l) - w₁) = (dn : ZMod l) := by rw [hdn, Nat.cast_sub hw.le]
  set n := addOrderOf ((w₂ : ZMod l) - w₁) with hn
  have hodd : Odd n := two_gap_order_odd hA h0 hl hlk' h1 h2 hw.ne
  have harc := two_gap_arc_mem hA h0 hl hlk' h1 h2 hw.ne
  have hout := two_gap_arc_out hA h0 hl hlk' h1 h2 hw.ne
  have hcos := two_gap_coset hA h0 hl hlk' h1 h2 hw.ne
  rw [← hn] at harc hout
  simp only [hd] at harc hout hcos hcase hn
  set g := Nat.gcd dn l with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hl0
  have hgl : g ∣ l := Nat.gcd_dvd_right dn l
  have hgd : g ∣ dn := Nat.gcd_dvd_left dn l
  have hn' : n = l / g := by rw [hn, ZMod.addOrderOf_coe dn (by omega), Nat.gcd_comm]
  have hlng : l = n * g := by rw [hn', Nat.div_mul_cancel hgl]
  have hn3 : 3 ≤ n := by
    obtain ⟨j, hj⟩ := hodd
    have hne1 : n ≠ 1 := by
      intro h1'
      rw [hn, AddMonoid.addOrderOf_eq_one_iff, ZMod.natCast_eq_zero_iff] at h1'
      exact absurd (Nat.le_of_dvd (by omega) h1') (by omega)
    omega
  set s := (n - 1) / 2 with hs
  have hns : n = 2 * s + 1 := by obtain ⟨j, hj⟩ := hodd; omega
  have hnd : n • (dn : ZMod l) = 0 := by rw [hn]; exact addOrderOf_nsmul_eq_zero _
  -- ⟨d⟩ ⊆ P
  have hH : ∀ t : ℕ, t • (dn : ZMod l) ∈ P := by
    have h0P : (0 : ZMod l) ∈ P := by
      have := natCast_mem_Pmod (l := l) h0; simpa using this
    have := hcos 0 h0P (by
      intro v hv t heq
      apply hcase v hv ((n - 1) * t)
      have e : v = -(t • (dn : ZMod l)) := by rw [eq_neg_iff_add_eq_zero, ← heq]
      rw [e, neg_nsmul_of_order _ hnd (by omega)])
    intro t; simpa using this t
  obtain ⟨sg, hsg⟩ := gcd_nsmul_mem (l := l) dn
  have hgmul : ∀ y : ℕ, g ∣ y → (y : ZMod l) ∈ P := by
    intro y hy
    obtain ⟨c, rfl⟩ := hy
    rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul,
      show ((g : ℕ) : ZMod l) = sg • (dn : ZMod l) from hsg, ← mul_nsmul']
    exact hH _
  -- the half of w₁, as an even natural
  have hleven : l % 2 = 0 := by omega
  obtain ⟨c, hcP, hcc⟩ := (gap_CV_half hA hlk' h1).2
  obtain ⟨c₁, hc₁, hc₁cast⟩ : ∃ c₁ : ℕ, 2 * c₁ = w₁ ∧ ((c₁ : ZMod l) + c₁ = (w₁ : ZMod l)) := by
    have hcv := ZMod.val_lt c
    have hw₁l : w₁ < l := (mem_Wset.mp h1).1
    have hsum : (c.val + c.val) % l = w₁ := by
      have := congrArg ZMod.val hcc
      rwa [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hw₁l] at this
    by_cases hsmall : c.val + c.val < l
    · rw [Nat.mod_eq_of_lt hsmall] at hsum
      exact ⟨c.val, by omega, by rw [← hcc, ZMod.natCast_zmod_val]⟩
    · have hge : l ≤ c.val + c.val := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hsum
      refine ⟨c.val - l / 2, by omega, ?_⟩
      have e : ((c.val - l / 2 : ℕ) : ZMod l) + ((c.val - l / 2 : ℕ) : ZMod l) =
          ((c.val + c.val - l : ℕ) : ZMod l) := by
        rw [← Nat.cast_add]; congr 1; omega
      rw [e, hsum]
  have hc₁P : (c₁ : ZMod l) ∈ P := half_mem_of_CV _ hc₁cast (fun x => CV1 x)
  -- the half of w₂ whose arc ends at c₁
  set v : ZMod l := (c₁ : ZMod l) - s • (dn : ZMod l) with hv
  have hvhalf : v + v = (w₂ : ZMod l) := by
    have e : (w₂ : ZMod l) = (w₁ : ZMod l) + (dn : ZMod l) := by rw [hdn, Nat.cast_sub hw.le]; ring
    rw [e, ← hc₁cast, hv]
    have : (2 * s) • (dn : ZMod l) + (dn : ZMod l) = 0 := by
      rw [← succ_nsmul, show 2 * s + 1 = n by omega, hnd]
    rw [mul_nsmul', two_nsmul] at this
    linear_combination -this
  have hcend : (c₁ : ZMod l) + (dn : ZMod l) ∉ P := by
    have := end_out (P := (↑P : Set (ZMod l))) (w₁ := (w₁ : ZMod l)) (w₂ := (w₂ : ZMod l)) AI2 CV1 h12
      hc₁cast
    rwa [hd] at this
  have hnd_ge : l ≤ n * dn := by
    have : ((n * dn : ℕ) : ZMod l) = 0 := by rw [Nat.cast_mul, ← nsmul_eq_mul, hnd]
    rw [ZMod.natCast_eq_zero_iff] at this
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) this
  -- not in ⟨d⟩: c₁ itself
  have hc₁notH : ∀ t : ℕ, (c₁ : ZMod l) ≠ t • (dn : ZMod l) := by
    intro t ht
    apply hcase v hvhalf (t + (n - 1) * s)
    rw [hv, ht, add_nsmul, ← neg_nsmul_of_order _ hnd (by omega), sub_eq_add_neg]
  have hval : ∀ y : ℕ, y < l → ((y : ℕ) : ZMod l).val = y := fun y hy => ZMod.val_cast_of_lt hy
  have hcastl : ∀ a b : ℕ, a = b + l → (a : ZMod l) = b := by
    intro a b h; subst h; push_cast; rw [ZMod.natCast_self, add_zero]
  have hcastsum : ∀ a b c d : ℕ, a + b + l = c + d → (a : ZMod l) + b = c + d := by
    intro a b c d h
    have := congrArg (fun z : ℕ => (z : ZMod l)) h
    push_cast at this; rwa [ZMod.natCast_self, add_zero] at this
  have hmod : ∀ m : ℕ, (m % n) • (dn : ZMod l) = m • (dn : ZMod l) := by
    intro m; rw [hn]; exact mod_addOrderOf_nsmul _ _
  have hhalf2 : ∀ c : ZMod l, c + c = (w₁ : ZMod l) →
      (c - s • (dn : ZMod l)) + (c - s • (dn : ZMod l)) = (w₂ : ZMod l) := by
    intro c hc
    have e : (w₂ : ZMod l) = (w₁ : ZMod l) + (dn : ZMod l) := by
      rw [hdn, Nat.cast_sub hw.le]; ring
    rw [e, ← hc]
    have : (2 * s) • (dn : ZMod l) + (dn : ZMod l) = 0 := by
      rw [← succ_nsmul, show 2 * s + 1 = n by omega, hnd]
    rw [mul_nsmul', two_nsmul] at this
    linear_combination -this
  -- members on the arc ending at a half of `w₁`
  have hhalfArc : ∀ c : ℕ, (c : ZMod l) + c = (w₁ : ZMod l) → ∀ y m : ℕ, m ≤ s →
      ((y + m * dn : ℕ) : ZMod l) = c → (y : ZMod l) ∈ P := by
    intro c hc y m hm hy
    have hyv : (y : ZMod l) = ((c : ZMod l) - s • (dn : ZMod l)) + (s - m) • (dn : ZMod l) := by
      have h1 : (y : ZMod l) + m • (dn : ZMod l) = c := by
        rw [← hy]; push_cast; rw [nsmul_eq_mul]
      have h2 : ((c : ZMod l) - s • (dn : ZMod l)) + (s - m) • (dn : ZMod l) +
          m • (dn : ZMod l) = c := by
        rw [add_assoc, ← add_nsmul, Nat.sub_add_cancel hm, sub_add_cancel]
      exact add_right_cancel (h1.trans h2.symm)
    rw [hyv]; exact harc _ (hhalf2 _ hc) (s - m) (by omega)
  have hw₁l : w₁ < l := (mem_Wset.mp h1).1
  have hdnpos : 0 < dn := by omega
  have hdnl : dn < l := by omega
  obtain ⟨a, ha⟩ := id hgd
  have hla : a < n := by
    by_contra hc; push Not at hc
    have := Nat.mul_le_mul_right g hc
    rw [← hlng, mul_comm a g] at this; omega
  have hl3g : 3 * g ≤ l := by rw [hlng]; exact Nat.mul_le_mul_right g hn3
  have hlg : l = 2 * (s * g) + g := by rw [hlng, hns]; ring
  by_cases h11 : 2 * a < n
  · ---------------- Subcase 1.1: `2d < l`
    have h2dn : 2 * dn < l := by
      have := Nat.mul_le_mul_right g (show 2 * a + 1 ≤ n by omega)
      rw [show (2 * a + 1) * g = 2 * (g * a) + g by ring, ← hlng] at this; omega
    set δ := c₁ / dn with hδ
    have hδ1 : δ * dn ≤ c₁ := Nat.div_mul_le_self c₁ dn
    have hδ2 : c₁ < δ * dn + dn := Nat.lt_div_mul_add hdnpos
    have hδs : δ + 1 ≤ s := by
      by_contra hc; push Not at hc
      have : (2 * s + 1) * dn ≤ (2 * δ + 1) * dn := Nat.mul_le_mul_right dn (by omega)
      rw [← hns, show (2 * δ + 1) * dn = 2 * (δ * dn) + dn by ring] at this; omega
    have hq'l : (δ + 2) * dn < l := by
      rcases Nat.eq_zero_or_pos δ with h0' | hpos
      · rw [h0', zero_add]; omega
      · have : dn ≤ δ * dn := Nat.le_mul_of_pos_left dn hpos
        rw [show (δ + 2) * dn = δ * dn + 2 * dn by ring]; omega
    have e1 : (δ + 1) * dn = δ * dn + dn := by ring
    have e2 : (δ + 2) * dn = (δ + 1) * dn + dn := by ring
    have e3 : (2 * δ + 3) * dn = (δ + 2) * dn + (δ + 1) * dn := by ring
    obtain ⟨p', hp'⟩ : ∃ p', p' + (δ + 1) * dn = c₁ + l :=
      ⟨c₁ + l - (δ + 1) * dn, Nat.sub_add_cancel (by omega)⟩
    have hp'l : p' < l := by omega
    refine double_of_res (p := (c₁ : ZMod l)) (q := (dn : ZMod l)) (p' := (p' : ZMod l))
      (q' := (((δ + 2) * dn : ℕ) : ZMod l)) h0 hA hc₁P (hgmul dn hgd) ?_
      (hgmul _ (Dvd.dvd.mul_left hgd _)) ?_ ?_ ?_ ?_ ?_ hcend
    · exact hhalfArc c₁ hc₁cast p' (δ + 1) hδs (by rw [hp']; exact hcastl _ _ rfl)
    · rw [hval c₁ (by omega), hval dn hdnl]
      intro h; exact hc₁notH 1 (by rw [one_nsmul, h])
    · rw [hval p' hp'l, hval _ hq'l]
      intro h; apply hc₁notH (2 * δ + 3)
      rw [← hcastl (c₁ + l) c₁ rfl, show c₁ + l = (2 * δ + 3) * dn by omega, Nat.cast_mul,
        nsmul_eq_mul]
    · exact hcastsum _ _ _ _ (by omega)
    · rw [hval c₁ (by omega), hval dn hdnl]; omega
    · rw [hval p' hp'l, hval _ hq'l]; omega
  have has : s + 1 ≤ a := by omega
  set hl2 := l / 2 with hhl2
  have h2h : 2 * hl2 = l := by omega
  have hE : ((c₁ + hl2 : ℕ) : ZMod l) + ((c₁ + hl2 : ℕ) : ZMod l) = (w₁ : ZMod l) := by
    rw [← Nat.cast_add]; exact hcastl _ _ (by omega)
  by_cases h13 : a + 1 = n
  · ---------------- Subcase 1.3: `d + m = l`
    have hdg : dn + g = l := by rw [hlng, ← h13, ha]; ring
    have hw₁g : w₁ < g := by omega
    have hs1 : 1 ≤ s := by omega
    have hql : c₁ + hl2 + g < l := by omega
    refine double_of_res (p := (c₁ : ZMod l)) (q := ((c₁ + g : ℕ) : ZMod l))
      (p' := ((c₁ + hl2 : ℕ) : ZMod l)) (q' := ((c₁ + hl2 + g : ℕ) : ZMod l)) h0 hA hc₁P
      (hhalfArc c₁ hc₁cast (c₁ + g) 1 hs1 (hcastl _ _ (by omega)))
      (hhalfArc _ hE (c₁ + hl2) 0 (by omega) (by rw [zero_mul, add_zero]))
      (hhalfArc _ hE (c₁ + hl2 + g) 1 hs1 (hcastl _ _ (by omega))) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hval _ (by omega), hval _ (by omega)]; omega
    · rw [hval _ (by omega), hval _ (by omega)]; omega
    · exact hcastsum _ _ _ _ (by omega)
    · rw [hval _ (by omega), hval _ (by omega)]; omega
    · rw [hval _ (by omega), hval _ (by omega)]; omega
    · intro hX
      rw [← Nat.cast_add] at hX
      have hneg : (w₁ : ZMod l) - ((c₁ + (c₁ + g) : ℕ) : ZMod l) ∈ P := by
        have : (w₁ : ZMod l) - ((c₁ + (c₁ + g) : ℕ) : ZMod l) = ((dn : ℕ) : ZMod l) := by
          rw [sub_eq_iff_eq_add, ← Nat.cast_add]; exact (hcastl _ _ (by omega)).symm
        rw [this]; exact hgmul dn hgd
      have hh := AI1 _ hX hneg
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hw₁l] at hh
      by_cases hX2 : c₁ + (c₁ + g) + (c₁ + (c₁ + g)) < l
      · rw [Nat.mod_eq_of_lt hX2] at hh; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hh; omega
  ---------------- Subcase 1.2: `2d > l`, `d + 2m ≤ l`
  have hd2g : dn + 2 * g ≤ l := by
    have := Nat.mul_le_mul_right g (show a + 2 ≤ n by omega)
    rw [show (a + 2) * g = g * a + 2 * g by ring, ← hlng] at this; omega
  have hEl : c₁ + hl2 < l := by omega
  set v' : ZMod l := ((c₁ + hl2 : ℕ) : ZMod l) - s • (dn : ZMod l) with hv'
  have hv'half : v' + v' = (w₂ : ZMod l) := hhalf2 _ hE
  have hRs : (v' + s • (dn : ZMod l)).val = c₁ + hl2 := by
    rw [hv', sub_add_cancel, hval _ hEl]
  have hRstep : ∀ t : ℕ, (v' + (t + 1) • (dn : ZMod l)).val =
      ((v' + t • (dn : ZMod l)).val + dn) % l := by
    intro t
    rw [succ_nsmul, ← add_assoc, ZMod.val_add, hval dn hdnl]
  have hRmem : ∀ t ≤ s, v' + t • (dn : ZMod l) ∈ P := fun t ht => harc v' hv'half t ht
  obtain ⟨t₁, ht₁s, ht₁⟩ : ∃ t, t < s ∧ (v' + t • (dn : ZMod l)).val + dn < l := by
    by_contra hc
    push Not at hc
    have key : ∀ t ≤ s, (v' + t • (dn : ZMod l)).val + t * (l - dn) =
        (v' + 0 • (dn : ZMod l)).val := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hc t (by omega)
        have h3 := hRstep t
        have hlt := ZMod.val_lt (v' + t • (dn : ZMod l))
        rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h3
        rw [add_mul, one_mul, h3]
        generalize t * (l - dn) = X at *
        omega
    have hfin := key s le_rfl
    have hR0 := ZMod.val_lt (v' + 0 • (dn : ZMod l))
    have hm : s * (2 * g) ≤ s * (l - dn) := Nat.mul_le_mul_left s (by omega)
    rw [hRs] at hfin
    rw [show s * (2 * g) = 2 * (s * g) by ring] at hm
    generalize s * (l - dn) = X at *
    omega
  set L₁ := (v' + t₁ • (dn : ZMod l)).val with hL₁
  have hL₁cast : ((L₁ : ℕ) : ZMod l) = v' + t₁ • (dn : ZMod l) := ZMod.natCast_zmod_val _
  have hL₂ : (v' + (t₁ + 1) • (dn : ZMod l)).val = L₁ + dn := by
    rw [hRstep, Nat.mod_eq_of_lt ht₁]
  have hjl : ∀ j ≤ a, L₁ + j * g < l := by
    intro j hj
    have := Nat.mul_le_mul_right g hj
    rw [mul_comm a g] at this; omega
  have hpt : ∀ j : ℕ, ∃ m : ℕ, ((L₁ + j * g : ℕ) : ZMod l) = v' + m • (dn : ZMod l) := by
    intro j
    refine ⟨t₁ + j * sg, ?_⟩
    rw [Nat.cast_add, hL₁cast, Nat.cast_mul, ← nsmul_eq_mul,
      show ((g : ℕ) : ZMod l) = sg • (dn : ZMod l) from hsg, smul_smul, add_nsmul, add_assoc]
  have hon : ∀ y : ZMod l, y ∈ P → ∀ m : ℕ, y = v' + m • (dn : ZMod l) →
      y ∈ (range (s + 1)).image (fun t => v' + t • (dn : ZMod l)) := by
    intro y hy m hm
    rw [mem_image]
    refine ⟨m % n, ?_, ?_⟩
    · rw [mem_range]
      by_contra hc
      apply hout v' hv'half (m % n) (by omega) (Nat.mod_lt _ (by omega))
      rw [hmod, ← hm]; exact hy
    · rw [hm, hmod]
  obtain ⟨j₀, hj₀a, hj₀⟩ : ∃ j, j < a + 1 ∧ ((L₁ + j * g : ℕ) : ZMod l) ∉ P := by
    by_contra hc
    push Not at hc
    have hsub : (range (a + 1)).image (fun j => ((L₁ + j * g : ℕ) : ZMod l)) ⊆
        (range (s + 1)).image (fun t => v' + t • (dn : ZMod l)) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      obtain ⟨m, hm⟩ := hpt j
      exact hon _ (hc j (mem_range.mp hj)) m hm
    have hinj : Set.InjOn (fun j => ((L₁ + j * g : ℕ) : ZMod l)) ↑(range (a + 1)) := by
      intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      have := congrArg ZMod.val hij
      simp only at this
      rw [hval _ (hjl i (by omega)), hval _ (hjl j (by omega))] at this
      exact Nat.eq_of_mul_eq_mul_right hgpos (by omega)
    have h1' := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at h1'
    have h2' := card_image_le (s := range (s + 1)) (f := fun t => v' + t • (dn : ZMod l))
    rw [card_range] at h2'
    omega
  have hj0 : j₀ ≠ 0 := by
    intro h; rw [h] at hj₀; apply hj₀
    rw [zero_mul, add_zero, hL₁cast]; exact hRmem t₁ (by omega)
  have hja : j₀ ≠ a := by
    intro h; rw [h] at hj₀; apply hj₀
    rw [show L₁ + a * g = (v' + (t₁ + 1) • (dn : ZMod l)).val by rw [hL₂, ha, mul_comm],
      ZMod.natCast_zmod_val]
    exact hRmem _ (by omega)
  have hjg : j₀ * g < dn := by
    have := Nat.mul_le_mul_right g (show j₀ + 1 ≤ a by omega)
    rw [show (j₀ + 1) * g = j₀ * g + g by ring, mul_comm a g] at this; omega
  have hL₁l : L₁ < l := ZMod.val_lt _
  refine double_of_res (p := ((L₁ : ℕ) : ZMod l)) (q := ((j₀ * g : ℕ) : ZMod l))
    (p' := ((L₁ + dn : ℕ) : ZMod l)) (q' := ((l + j₀ * g - dn : ℕ) : ZMod l)) h0 hA
    (by rw [hL₁cast]; exact hRmem t₁ (by omega)) (hgmul _ (dvd_mul_left g j₀))
    (by rw [← hL₂, ZMod.natCast_zmod_val]; exact hRmem _ (by omega))
    (hgmul _ ((Nat.dvd_add_left hgd).mp (by
      rw [Nat.sub_add_cancel (by omega)]; exact dvd_add hgl (dvd_mul_left g j₀)))) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hval _ hL₁l, hval _ (by omega)]
    intro h; apply hj₀
    rw [h]; exact hgmul _ (dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _))
  · rw [hval _ (by omega), hval _ (by omega)]
    intro h; apply hj₀
    exact hgmul _ ((Nat.dvd_add_left (dvd_mul_of_dvd_right hgd 2)).mp (by
      rw [show L₁ + j₀ * g + 2 * dn = l + 2 * (j₀ * g) by omega]
      exact dvd_add hgl (dvd_mul_of_dvd_right (dvd_mul_left g j₀) 2)))
  · exact hcastsum _ _ _ _ (by omega)
  · rw [hval _ hL₁l, hval _ (by omega)]; omega
  · rw [hval _ (by omega), hval _ (by omega)]; omega
  · rw [← Nat.cast_add]; exact hj₀

/-- `case1_double` in the argument order of `Case1Stmt` (B2_Main); `7 < |A|` is not needed. -/
theorem case1_stmt : ∀ (A : Finset ℕ) (l : ℕ), (∀ a ∈ A, a ≤ l) → 0 ∈ A → l ∈ A →
    l + 4 = 2 * A.card → 7 < A.card → ∀ w₁ w₂ : ℕ, w₁ ∈ Wset A l → w₂ ∈ Wset A l → w₁ < w₂ →
    (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ, v ≠ t • ((w₂ : ZMod l) - w₁)) →
    ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A :=
  fun _ _ hA h0 hl hlk _ _ _ h1 h2 hw hcase => case1_double hA h0 hl hlk h1 h2 hw hcase

end OMA.FL.B2

-- ===== B2_Case22.lean =====
namespace OMA.FL.B2

open Finset OMA.FL

section Translate
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shortArc (v d : G) (s : ℕ) : Finset G :=
  (range (s+1)).image (fun i => v+i•d)

theorem shortArc_mem {v d z : G} {s : ℕ} :
    z ∈ shortArc v d s ↔ ∃ i ≤ s, v+i•d=z := by
  simp [shortArc, Nat.lt_succ_iff]

theorem shortArc_card {v d : G} {s : ℕ} (hs : s < addOrderOf d) :
    (shortArc v d s).card=s+1 := by
  unfold shortArc
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  have hii : i < addOrderOf d := by
    change i ∈ range (s+1) at hi
    have := mem_range.mp hi
    omega
  have hjj : j < addOrderOf d := by
    change j ∈ range (s+1) at hj
    have := mem_range.mp hj
    omega
  exact nsmul_injOn_Iio_addOrderOf hii hjj (add_left_cancel he)

theorem odd_order_ne_half_shift {d u delta : G} (ho : Odd (addOrderOf d))
    (hδ : delta+delta=0) (hn : delta ≠ 0) (i j : ℕ) :
    u+i•d ≠ u+j•d+delta := by
  intro he
  have he' : i•d=j•d+delta := add_left_cancel (by simpa only [add_assoc] using he)
  have ht : (addOrderOf d) • delta = 0 := by
    have hh := congrArg (fun z : G => (addOrderOf d) • z) he'
    rw [nsmul_add] at hh
    have hz (a : ℕ) : (addOrderOf d) • (a • d)=0 := by
      induction a with
      | zero => simp
      | succ a ih => rw [succ_nsmul,nsmul_add,ih,addOrderOf_nsmul_eq_zero,add_zero]
    rw [hz i,hz j,zero_add] at hh
    exact hh.symm
  obtain ⟨e,heq⟩ := ho
  have ht2 : (2*e) • delta=0 := by
    rw [Nat.mul_comm,←smul_smul,two_nsmul,hδ,nsmul_zero]
  rw [heq,add_nsmul,one_nsmul,ht2,zero_add] at ht
  exact hn ht

theorem arc_sum_outside_index {u d : G} {s t : ℕ}
    (hs : 3 ≤ s) (ht : t ≤ s) (ho : addOrderOf d=2*s+1) (h0 : u+t•d=0) :
    ∃ i ≤ s, ∃ j ≤ s, i ≠ j ∧ ∃ e, s < e ∧ e < addOrderOf d ∧
      (u+i•d)+(u+j•d)=u+e•d := by
  have hu : u=-(t•d) := eq_neg_of_add_eq_zero_left h0
  by_cases h : t+2 ≤ s
  · let e := 2*s-1-t
    refine ⟨s,le_rfl,s-1,by omega,by omega,e,by dsimp [e]; omega,by dsimp [e]; omega,?_⟩
    have hE : t+e=s+(s-1) := by dsimp [e]; omega
    have he := congrArg (fun n : ℕ => n•d) hE
    simp only [add_nsmul] at he
    rw [hu]
    calc
      (-(t•d)+s•d)+(-(t•d)+(s-1)•d) =
          -(t•d) + -(t•d)+(s•d+(s-1)•d) := by abel
      _ = -(t•d)+e•d := by rw [← he]; abel
  · let e := addOrderOf d+1-t
    refine ⟨0,by omega,1,by omega,by decide,e,by dsimp [e]; omega,by dsimp [e]; omega,?_⟩
    have hE : t+e=addOrderOf d+1 := by dsimp [e]; omega
    have he := congrArg (fun n : ℕ => n•d) hE
    simp only [add_nsmul,addOrderOf_nsmul_eq_zero,one_nsmul,zero_add] at he
    rw [hu]
    simp only [zero_nsmul,one_nsmul,add_zero]
    calc
      -(t•d)+(-(t•d)+d) = -(t•d)+(-(t•d)+(t•d+e•d)) :=
        congrArg (fun z : G => -(t•d)+(-(t•d)+z)) he.symm
      _ = -(t•d)+e•d := by abel

end Translate

section Half
variable {A : Finset ℕ} {l : ℕ} [NeZero l]

theorem Pmod_card_le (hl : l ∈ A) (h0 : 0 ∈ A) :
    (Pmod A l).card ≤ A.card-1 := by
  have heq : Pmod A l = Pmod (A.erase l) l := by
    ext y
    simp only [Pmod,mem_image,mem_erase]
    constructor
    · rintro ⟨a,ha,rfl⟩
      by_cases hh : a=l
      · subst a
        exact ⟨0,⟨Ne.symm (NeZero.ne l),h0⟩,by simp⟩
      · exact ⟨a,⟨hh,ha⟩,rfl⟩
    · rintro ⟨a,⟨_,ha⟩,rfl⟩
      exact ⟨a,ha,rfl⟩
  rw [heq,←card_erase_of_mem hl]
  exact card_image_le

theorem val_add_half {h : ℕ} (hl : l=2*h) (hh : 0 < h) (y : ZMod l) :
    (y+(h : ZMod l)).val = if y.val < h then y.val+h else y.val-h := by
  have hval : (h : ZMod l).val=h := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hy := ZMod.val_lt y
  rw [ZMod.val_add,hval]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem paired_double_of_arc_sum {h : ℕ} (hl : l=2*h) (hh : 0 < h)
    (hδ : (h : ZMod l)+(h : ZMod l)=0)
    (hstable : ∀ y : ZMod l, y ∈ Pmod A l ↔ y+(h : ZMod l) ∈ Pmod A l)
    (h0 : 0 ∈ A) (hA : ∀ a ∈ A, a ≤ l)
    {p q : ZMod l} (hp : p ∈ Pmod A l) (hq : q ∈ Pmod A l)
    (hne : p ≠ q) (hneδ : p ≠ q+(h : ZMod l)) (hbad : p+q ∉ Pmod A l) :
    ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x+l ∈ R A := by
  let δ : ZMod l := h
  have hlo (z : ZMod l) (hz : z ∈ Pmod A l) :
      ∃ y : ZMod l, y ∈ Pmod A l ∧ y.val < h ∧ (y=z ∨ y=z+δ) := by
    by_cases he : z.val < h
    · exact ⟨z,hz,he,Or.inl rfl⟩
    · refine ⟨z+δ,(hstable z).mp hz,?_,Or.inr rfl⟩
      have hzz := val_add_half hl hh z
      have hzlt := ZMod.val_lt z
      rw [if_neg he] at hzz
      change (z+δ).val = z.val-h at hzz
      omega
  obtain ⟨p₀,hp₀,hpLo,hpc⟩ := hlo p hp
  obtain ⟨q₀,hq₀,hqLo,hqc⟩ := hlo q hq
  have hδ' : δ+δ=0 := hδ
  have heq : p₀+q₀=p+q ∨ p₀+q₀=p+q+δ := by
    rcases hpc with rfl | rfl <;> rcases hqc with rfl | rfl
    · exact Or.inl rfl
    · right
      abel
    · right
      abel
    · left
      calc
        (p+δ)+(q+δ)=(p+q)+(δ+δ) := by abel
        _=p+q := by rw [hδ',add_zero]
  have hsum : p₀+q₀ ∉ Pmod A l := by
    rcases heq with hh | hh
    · rwa [hh]
    · rw [hh]
      exact fun hm => hbad ((hstable _).mpr hm)
  have hne₀ : p₀ ≠ q₀ := by
    intro he
    rcases hpc with e | e <;> rcases hqc with f | f <;> rw [e,f] at he
    · exact hne he
    · exact hneδ he
    · apply hneδ
      rw [← he,add_assoc,hδ',add_zero]
    · exact hne (add_right_cancel he)
  have hvp : (p₀+δ).val=p₀.val+h := by simpa [δ,hpLo] using val_add_half hl hh p₀
  have hvq : (q₀+δ).val=q₀.val+h := by simpa [δ,hqLo] using val_add_half hl hh q₀
  have hinj : p₀.val ≠ q₀.val := fun h => hne₀ (ZMod.val_injective _ h)
  apply double_of_res h0 hA hp₀ hq₀ ((hstable _).mp hp₀) ((hstable _).mp hq₀)
    hinj (by rw [hvp,hvq]; omega) ?_ (by omega) (by rw [hvp,hvq]; omega) hsum
  calc
    p₀+q₀=(p₀+q₀)+(δ+δ) := by rw [hδ',add_zero]
    _=(p₀+δ)+(q₀+δ) := by abel

end Half

theorem case2_double_m2 {A : Finset ℕ} {l : ℕ}
    (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlarge : 7 < A.card) (hlk : l + 4 = 2 * A.card)
    {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l) (hw : w₁ < w₂)
    (hcase : ∃ v : ZMod l, v+v=(w₂ : ZMod l) ∧
      ∃ t : ℕ, v=t • ((w₂ : ZMod l)-w₁))
    (hm2 : Nat.gcd l (w₂-w₁)=2) :
    ∃ x, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A := by
  have hlpos : 0 < l := by omega
  letI : NeZero l := ⟨by omega⟩
  let h := l/2
  have hℓ : l=2*h := by dsimp [h]; omega
  have hh : 0 < h := by omega
  let d : ZMod l := (w₂ : ZMod l)-w₁
  have hcast : d=((w₂-w₁ : ℕ) : ZMod l) := (Nat.cast_sub hw.le).symm
  have hord : addOrderOf d=h := by
    rw [hcast,ZMod.addOrderOf_coe _ (NeZero.ne l),hm2]
  have hod : Odd (addOrderOf d) := two_gap_order_odd hA h0 hl (by omega) h1 h2 hw.ne
  obtain ⟨s,hsord⟩ := hod
  have hs : 3 ≤ s := by omega
  have hidx : (addOrderOf d-1)/2=s := by omega
  have ho : Odd (addOrderOf d) := ⟨s,hsord⟩
  let δ : ZMod l := h
  have hδ : δ+δ=0 := by
    change (h : ZMod l)+(h : ZMod l)=0
    rw [←Nat.cast_add,show h+h=l by omega,ZMod.natCast_self]
  have hδne : δ ≠ 0 := by
    intro he
    have hval : δ.val=h := by
      change (h : ZMod l).val=h
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    rw [he,ZMod.val_zero] at hval
    omega
  obtain ⟨v,hv,_⟩ := hcase
  have hv' : (v+δ)+(v+δ)=(w₂ : ZMod l) := by
    calc
      (v+δ)+(v+δ)=(v+v)+(δ+δ) := by abel
      _=_ := by rw [hδ,add_zero,hv]
  have harc (a : ZMod l) (ha : a+a=(w₂ : ZMod l)) :
      shortArc a d s ⊆ Pmod A l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := shortArc_mem.mp hz
    exact two_gap_arc_mem hA h0 hl (by omega) h1 h2 hw.ne a ha i (by
      change i ≤ (addOrderOf d-1)/2
      rwa [hidx])
  have hdis : Disjoint (shortArc v d s) (shortArc (v+δ) d s) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,_,hi⟩ := shortArc_mem.mp hz
    obtain ⟨j,_,hj⟩ := shortArc_mem.mp hz'
    apply odd_order_ne_half_shift ho hδ hδne (u := v) i j
    calc
      v+i•d=z := hi
      _=(v+δ)+j•d := hj.symm
      _=v+j•d+δ := by abel
  have hcover : shortArc v d s ∪ shortArc (v+δ) d s=Pmod A l := by
    apply eq_of_subset_of_card_le (union_subset (harc v hv) (harc (v+δ) hv'))
    rw [card_union_of_disjoint hdis,shortArc_card (by omega),shortArc_card (by omega)]
    have hcard := Pmod_card_le hl h0
    omega
  have hforward : ∀ z ∈ Pmod A l, z+δ ∈ Pmod A l := by
    intro z hz
    rw [←hcover] at hz ⊢
    rcases mem_union.mp hz with hz | hz
    · apply mem_union_right
      obtain ⟨i,hi,he⟩ := shortArc_mem.mp hz
      exact shortArc_mem.mpr ⟨i,hi,by rw [←he]; abel⟩
    · apply mem_union_left
      obtain ⟨i,hi,he⟩ := shortArc_mem.mp hz
      refine shortArc_mem.mpr ⟨i,hi,?_⟩
      rw [←he]
      calc
        v+i•d=(v+i•d)+(δ+δ) := by rw [hδ,add_zero]
        _=((v+δ)+i•d)+δ := by abel
  have hstable (z : ZMod l) : z ∈ Pmod A l ↔ z+δ ∈ Pmod A l := by
    refine ⟨hforward z,?_⟩
    intro hz
    have hh := hforward (z+δ) hz
    rwa [add_assoc,hδ,add_zero] at hh
  have hzero : (0 : ZMod l) ∈ Pmod A l := by
    simpa using natCast_mem_Pmod (l := l) h0
  have huv : ∃ u : ZMod l, u+u=(w₂ : ZMod l) ∧ ∃ t ≤ s, u+t•d=0 := by
    rw [←hcover] at hzero
    rcases mem_union.mp hzero with h | h
    · exact ⟨v,hv,shortArc_mem.mp h⟩
    · exact ⟨v+δ,hv',shortArc_mem.mp h⟩
  obtain ⟨u,hu,t,ht,hu0⟩ := huv
  have hform : addOrderOf d=2*s+1 := by omega
  obtain ⟨i,hi,j,hj,hij,e,hei,heo,heq⟩ := arc_sum_outside_index hs ht hform hu0
  let p := u+i•d
  let q := u+j•d
  have hp : p ∈ Pmod A l := harc u hu (shortArc_mem.mpr ⟨i,hi,rfl⟩)
  have hq : q ∈ Pmod A l := harc u hu (shortArc_mem.mpr ⟨j,hj,rfl⟩)
  have hne : p ≠ q := by
    intro h
    exact hij (nsmul_injOn_Iio_addOrderOf (by change i < addOrderOf d; omega)
      (by change j < addOrderOf d; omega) (add_left_cancel h))
  have hbad : p+q ∉ Pmod A l := by
    change (u+i•d)+(u+j•d) ∉ Pmod A l
    rw [heq]
    exact two_gap_arc_out hA h0 hl (by omega) h1 h2 hw.ne u hu e (by
      change (addOrderOf d-1)/2 < e
      rwa [hidx]) heo
  exact paired_double_of_arc_sum hℓ hh hδ hstable h0 hA hp hq hne
    (odd_order_ne_half_shift ho hδ hδne i j) hbad

end OMA.FL.B2

-- ===== B2_Final.lean =====
/-!
B2 final: the critical bound (Wang–Tang, Contrib. Discrete Math. 20 (2025), Theorem 1.5) with the
Skeleton's exact statement. Case 1 is the lead's `case1_double`, Case 2.2 (`m = 2`) is 212016's
`case2_double_m2`, and Case 2.1 (`m ≥ 4`, corrected) is `case2_double_m4`.
-/

namespace OMA.FL.B2
open Finset OMA.FL

theorem case1_ok : Case1Stmt :=
  fun _ _ hA h0 hl hlk _ _ _ h1 h2 hw hcase => case1_double hA h0 hl hlk h1 h2 hw hcase

theorem case22_ok : Case22Stmt :=
  fun _ _ hA h0 hl hlk hk _ _ h1 h2 hw hcase hm2 =>
    case2_double_m2 hA h0 hl hk hlk h1 h2 hw hcase hm2

/-- **Critical bound** (CDM Theorem 1.5): `k > 7`, `0, l ∈ A ⊆ [0, l]`, `l ∈ {2k-4, 2k-3}`
imply `|2^A| ≥ 3k - 7`. Exactly the Skeleton's `critical_bound`. -/
theorem critical_bound_proved : ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (R A).card :=
  critical_bound_of_cases case1_ok case22_ok

end OMA.FL.B2

/-- Step arxiv-2608.04760.R2.H1.R1.H1: the critical diameters l = 2k-4, 2k-3 (Wang-Tang, CDM Thm 1.5), from B2. -/
theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H1_R1.H1 := OMA.FL.B2.critical_bound_proved
