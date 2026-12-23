import OMAReductions.R_Green14_W_3_17_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Palindromic and central-agreement decomposition of the blue-extension upper-bound
step `Green14.W_3_17.R1.H2` for `W(3, 17) = 279`:
- `H1` and `H2` exclude reflection-symmetric avoiding colorings at the odd and even
  palindromic breakpoints `257` and `280` of Ahmed, Kullmann, and Snevily.
- `H3` classifies the first central reflection agreement among `(138 - i, 139 + i)`
  for `i < 5`, eliminating red first agreements at `i ∈ {2, 3, 4}` and restricting
  blue first agreements at `i = 3` and `i = 4` to `16` total central patterns.
- `H4` closes the blue-endpoint coloring `c 278 = false` equipped with the central
  reflection normal form, canonical union/intersection progression witnesses on every
  `257`-window, and crossing folded progression witnesses on every `129`-site and
  `140`-site window.

The palindromic window and canonical folding arguments adapt Apache-2.0 repository
reductions by @KoaOkano (`Green14.W_3_16.R2`, `Green14.W_3_17.R2`).
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2

/-- No reflection-symmetric 2-coloring of `{0, ..., 256}` avoids both red 3-term
progressions and blue 17-term progressions. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ x : ℕ, x < 257 → c (256 - x) = c x) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 257 →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true)) →
    (∀ a d : ℕ, 0 < d → a + 16 * d < 257 →
      ∃ t : Fin 17, c (a + t.val * d) = true) →
    False

/-- No reflection-symmetric 2-coloring of `{0, ..., 279}` avoids both red 3-term
progressions and blue 17-term progressions. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ x : ℕ, x < 280 → c (279 - x) = c x) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 280 →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true)) →
    (∀ a d : ℕ, 0 < d → a + 16 * d < 280 →
      ∃ t : Fin 17, c (a + t.val * d) = true) →
    False

/-- In any red-3-AP-free coloring of `{0, ..., 277}`, the first agreement among
the central pairs `(138 - i, 139 + i)` occurs at `i < 5`, satisfies `i < 2`
when red, and restricts `i = 3` and `i = 4` when blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 278 →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true)) →
    ∃ i : ℕ, i < 5 ∧ c (138 - i) = c (139 + i) ∧
      (∀ j : ℕ, j < i → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - i) = true → i < 2) ∧
      (c (138 - i) = false → i = 3 → c 138 ≠ c 136) ∧
      (c (138 - i) = false → i = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)

/-- Residual blue-endpoint upper-bound search (`c 278 = false`) equipped with the
classified central agreement, canonical union/intersection witnesses on every
`257`-window, and crossing folded witnesses on all `129`- and `140`-site windows. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (i : Fin 5),
    c 278 = false →
    c (138 - i.val) = c (139 + i.val) →
    (∀ j : ℕ, j < i.val → c (138 - j) ≠ c (139 + j)) →
    (c (138 - i.val) = true → i.val < 2) →
    (c (138 - i.val) = false → i.val = 3 → c 138 ≠ c 136) →
    (c (138 - i.val) = false → i.val = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ (b : Bool) (o : ℕ), o + 257 ≤ 279 →
      ∃ a d : ℕ, 0 < d ∧ 2 * a + (if b then 2 else 16) * d < 257 ∧
        ∀ t : ℕ, t ≤ (if b then 2 else 16) →
          c (o + (a + t * d)) = b ∨ c (o + (256 - (a + t * d))) = b) →
    (∀ n h o : ℕ, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : ℕ, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) →
    False

section Helpers

private lemma fold_witness {p : ℕ → Prop} {n m a d : ℕ}
    (he : a + m * d < n)
    (hp : ∀ t : ℕ, t ≤ m → p (a + t * d) ∨ p (n - 1 - (a + t * d))) :
    ∃ a' : ℕ, 2 * a' + m * d < n ∧
      ∀ t : ℕ, t ≤ m → p (a' + t * d) ∨ p (n - 1 - (a' + t * d)) := by
  by_cases h : 2 * a + m * d < n
  · exact ⟨a, h, hp⟩
  · let a' : ℕ := n - 1 - (a + m * d)
    have hb : a' + (a + m * d) = n - 1 := by dsimp [a']; omega
    refine ⟨a', by omega, ?_⟩
    intro t ht
    have ht' := hp (m - t) (by omega)
    have hmul : (m - t) * d + t * d = m * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ht]
    have hx : n - 1 - (a' + t * d) = a + (m - t) * d := by omega
    have hy : n - 1 - (a + (m - t) * d) = a' + t * d := by omega
    rw [hy] at ht'
    rw [hx]
    exact ht'.symm

private lemma pal_has_mono (h1 : H1) (h2 : H2) {n : ℕ} (hn : n = 257 ∨ n = 280)
    (p : ℕ → Bool) (hpal : ∀ x : ℕ, x < n → p (n - 1 - x) = p x) :
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 16) * d < n ∧
      ∀ t : ℕ, t ≤ (if b then 2 else 16) → p (a + t * d) = b := by
  classical
  by_contra hno
  have hred : ∀ a d : ℕ, 0 < d → a + 2 * d < n →
      ¬ (p a = true ∧ p (a + d) = true ∧ p (a + 2 * d) = true) := by
    intro a d hd hb ⟨h0, h1', h2'⟩
    apply hno
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t ≤ 2 at ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simpa using h0
    · simpa using h1'
    · exact h2'
  have hblue : ∀ a d : ℕ, 0 < d → a + 16 * d < n →
      ∃ t : Fin 17, p (a + t.val * d) = true := by
    intro a d hd hb
    by_contra hnb
    apply hno
    refine ⟨false, a, d, hd, hb, ?_⟩
    intro t ht
    change t ≤ 16 at ht
    cases hp : p (a + t * d)
    · rfl
    · exfalso
      exact hnb ⟨⟨t, by omega⟩, hp⟩
  rcases hn with rfl | rfl
  · exact h1 p hpal hred hblue
  · exact h2 p hpal hred hblue

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1.H2 := by
  classical
  intro h1 h2 h3 h4 r hred hblue
  by_contra hno_ext
  let c : ℕ → Bool := fun n => if n < 278 then r (Fin.ofNat 278 n) else false
  have hc278 : c 278 = false := by simp [c]
  have hc_noMono : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b := by
    intro b a d hd hb hm
    cases b with
    | true =>
      simp only [↓reduceIte] at hb hm
      by_cases heq : a + 2 * d = 278
      · have hlast := hm 2 (by omega)
        rw [heq, hc278] at hlast
        exact Bool.false_ne_true hlast
      · have hlt : a + 2 * d < 278 := by omega
        apply hred ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
        intro t
        have hmul : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
        have ht_lt : a + t.val * d < 278 := by omega
        have hmt := hm t.val (by omega)
        simpa only [c, if_pos ht_lt] using hmt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb hm
      by_cases heq : a + 16 * d = 278
      · apply hno_ext
        refine ⟨⟨d, by omega⟩, hd, ?_⟩
        intro t
        have hmul : (16 - t.val) * d + t.val * d = 16 * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hpos_mul : 0 < (16 - t.val) * d := Nat.mul_pos (by omega) hd
        have hidx : 278 - (16 - t.val) * d = a + t.val * d := by omega
        have ht_lt : a + t.val * d < 278 := by omega
        have hmt := hm t.val (by omega)
        dsimp only
        rw [hidx]
        simpa only [c, if_pos ht_lt] using hmt
      · have hlt : a + 16 * d < 278 := by omega
        apply hblue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
        intro t
        have hmul : t.val * d ≤ 16 * d := Nat.mul_le_mul_right d (by omega)
        have ht_lt : a + t.val * d < 278 := by omega
        have hmt := hm t.val (by omega)
        simpa only [c, if_pos ht_lt] using hmt
  have hc_red278 : ∀ a d : ℕ, 0 < d → a + 2 * d < 278 →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true) := by
    intro a d hd hb ⟨h0, h1', h2'⟩
    apply hc_noMono true a d hd (by simp; omega)
    intro t ht
    simp only [↓reduceIte] at ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simpa using h0
    · simpa using h1'
    · exact h2'
  have hwindows257 : ∀ (b : Bool) (o : ℕ), o + 257 ≤ 279 →
      ∃ a d : ℕ, 0 < d ∧ 2 * a + (if b then 2 else 16) * d < 257 ∧
        ∀ t : ℕ, t ≤ (if b then 2 else 16) →
          c (o + (a + t * d)) = b ∨ c (o + (256 - (a + t * d))) = b := by
    intro b o ho
    cases b with
    | true =>
      let cover : ℕ → Bool := fun x => c (o + x) || c (o + (256 - x))
      have hsymm : ∀ x : ℕ, x < 257 → cover (256 - x) = cover x := by
        intro x hx
        simp only [cover, show 256 - (256 - x) = x by omega, Bool.or_comm]
      obtain ⟨b', a, d, hd, he, hm⟩ := pal_has_mono h1 h2 (Or.inl rfl) cover hsymm
      cases b' with
      | false =>
        exfalso
        simp only [Bool.false_eq_true, ↓reduceIte] at he hm
        apply hc_noMono false (o + a) d hd (by simp; omega)
        intro t ht
        simp only [Bool.false_eq_true, ↓reduceIte] at ht
        have hmt := Bool.or_eq_false_iff.mp (hm t ht)
        simpa only [Nat.add_assoc] using hmt.1
      | true =>
        simp only [↓reduceIte] at he hm ⊢
        have hraw : ∀ t : ℕ, t ≤ 2 →
            c (o + (a + t * d)) = true ∨ c (o + (256 - (a + t * d))) = true := by
          intro t ht
          simpa only [cover, Bool.or_eq_true] using hm t ht
        obtain ⟨a', ha', hmono⟩ := fold_witness (p := fun x => c (o + x) = true) he hraw
        exact ⟨a', d, hd, ha', hmono⟩
    | false =>
      let core : ℕ → Bool := fun x => c (o + x) && c (o + (256 - x))
      have hsymm : ∀ x : ℕ, x < 257 → core (256 - x) = core x := by
        intro x hx
        simp only [core, show 256 - (256 - x) = x by omega, Bool.and_comm]
      obtain ⟨b', a, d, hd, he, hm⟩ := pal_has_mono h1 h2 (Or.inl rfl) core hsymm
      cases b' with
      | true =>
        exfalso
        simp only [↓reduceIte] at he hm
        apply hc_noMono true (o + a) d hd (by simp; omega)
        intro t ht
        simp only [↓reduceIte] at ht
        have hmt := Bool.and_eq_true_iff.mp (hm t ht)
        simpa only [Nat.add_assoc] using hmt.1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at he hm ⊢
        have hraw : ∀ t : ℕ, t ≤ 16 →
            c (o + (a + t * d)) = false ∨ c (o + (256 - (a + t * d))) = false := by
          intro t ht
          simpa only [core, Bool.and_eq_false_iff] using hm t ht
        obtain ⟨a', ha', hmono⟩ := fold_witness (p := fun x => c (o + x) = false) he hraw
        exact ⟨a', d, hd, ha', hmono⟩
  have hfolded : ∀ n h o : ℕ, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : ℕ, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b := by
    intro n h o hsizes hroom
    have hlen : n = 257 ∨ n = 280 := hsizes.imp And.left And.left
    have hshape : 2 * h - 1 ≤ n ∧ n ≤ 2 * h ∧ 0 < h := by
      rcases hsizes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    let p : ℕ → Bool := fun x => c (o + min x (n - 1 - x))
    have hpal : ∀ x : ℕ, x < n → p (n - 1 - x) = p x := by
      intro x hx
      dsimp only [p]
      rw [show n - 1 - (n - 1 - x) = x by omega, min_comm]
    obtain ⟨b, a, d, hd, hbound, hmono⟩ := pal_has_mono h1 h2 hlen p hpal
    let L : ℕ := if b then 2 else 16
    change a + L * d < n at hbound
    change ∀ t : ℕ, t ≤ L → c (o + min (a + t * d) (n - 1 - (a + t * d))) = b at hmono
    have hinside : ∀ s : ℕ, s + L * d < h →
        (∀ t : ℕ, t ≤ L → c (o + (s + t * d)) = b) → False := by
      intro s hfits hall
      apply hc_noMono b (o + s) d hd (by change o + s + L * d < 279; omega)
      intro t ht
      simpa only [Nat.add_assoc] using hall t ht
    have hstart : a < h := by
      by_contra hrev
      let s : ℕ := n - 1 - (a + L * d)
      apply hinside s (by dsimp [s]; omega)
      intro t ht
      have hmd := Nat.mul_le_mul_right d ht
      have hm' := hmono (L - t) (Nat.sub_le _ _)
      have hmirror : min (a + (L - t) * d) (n - 1 - (a + (L - t) * d)) = s + t * d := by
        rw [Nat.sub_mul]
        dsimp only [s]
        omega
      rwa [hmirror] at hm'
    have hstop : h ≤ a + L * d := by
      by_contra hfits
      apply hinside a (by omega)
      intro t ht
      have hmd := Nat.mul_le_mul_right d ht
      have hmirror : min (a + t * d) (n - 1 - (a + t * d)) = a + t * d := by omega
      simpa only [hmirror] using hmono t ht
    exact ⟨b, a, d, hd, hstart, hstop, hbound, hmono⟩
  obtain ⟨i, hi5, hsame, hearlier, hred_i, hblue3, hblue4⟩ := h3 c hc_red278
  exact h4 c ⟨i, hi5⟩ hc278 hsame hearlier hred_i hblue3 hblue4 hc_noMono hwindows257 hfolded

end OMA.R_Green14_W_3_17_R1_H2_R2
