import OMAReductions.R_oeis_a322051_R1

-- Reduction oeis-a322051.R1.H1.R1 of step oeis-a322051.R1.H1
-- Credit: @rantech-za

/-!
# H1 of A322051.R1 from a tip self-similarity law

Write `new t = gen t \ gen (t - 1)` for the cells born at generation index t, so that
`row n j = |new (2^n + j)| / 8`, and let S be the open sector 0 < y < x.

At generation index 2^n the only new cells are the 8 tips 2^n * K (K the knight moves).
H1 (tip law): for j < (2^n + 2)/3, the cells of S born at 2^(n+1) + j are exactly those of S born
at 2^n + j, shifted by 2^n * (2,1) (the tip of S moves from 2^n*(2,1) to 2^(n+1)*(2,1)).
Checked by simulation for every n <= 11, and it fails at j = (2^n + 2)/3 for those n.
The target itself (counts) agrees with the OEIS b-file of A322050 for every n <= 14.

H2: the single case of the target not covered, n = 3 and j = 3, where the sets differ but
the counts agree: 240 cells are born at both indices 11 and 19.

The counting step is proved here: the automaton is invariant under the reflections
x <-> y, x -> -x and y -> -y, and no cell on an axis or a diagonal is ever born (a reflection
fixing such a cell pairs up its knight neighbours, so its ON-neighbour count is even).
Hence |new t| = 8 |new t ∩ S|.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1

open OMA.S_oeis_a322051

/-- Tip self-similarity of the knight-move Ulam-Warburton automaton in the sector 0 < y < x. -/
def H1 : Prop :=
  ∀ n j : ℕ, j < (2^n + 2) / 3 →
    (gen (2^(n+1) + j) \ gen (2^(n+1) + j - 1)).filter (fun c => 0 < c.2 ∧ c.2 < c.1) =
      ((gen (2^n + j) \ gen (2^n + j - 1)).filter (fun c => 0 < c.2 ∧ c.2 < c.1)).image
        (fun c => c + ((2:ℤ)^(n+1), (2:ℤ)^n))

/-- Base case n = 3, j = 3: as many cells are born at generation index 11 as at 19. -/
def H2 : Prop := (gen 11 \ gen 10).card = (gen 19 \ gen 18).card

lemma mem_nbrs (a c : ℤ × ℤ) : c ∈ nbrs a ↔ c - a ∈ knight := by
  simp only [nbrs, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩; simpa using hd
  · intro h; exact ⟨c - a, h, by abel⟩

lemma mem_gen_succ (m : ℕ) (c : ℤ × ℤ) : c ∈ gen (m+1) ↔ c ∈ gen m ∨
    ((∃ a ∈ gen m, c ∈ nbrs a) ∧ c ∉ gen m ∧ ((nbrs c).filter (fun d => d ∈ gen m)).card = 1) := by
  simp [gen]

/-- invariance of gen under an additive involution preserving knight -/
lemma gen_inv (f : ℤ × ℤ → ℤ × ℤ) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hinv : ∀ c, f (f c) = c) (hk : ∀ d, f d ∈ knight ↔ d ∈ knight) :
    ∀ m c, f c ∈ gen m ↔ c ∈ gen m := by
  have hsub : ∀ a b, f (a - b) = f a - f b := by
    intro a b
    have := hadd (a - b) b
    rw [sub_add_cancel] at this
    rw [this]; abel
  have hn : ∀ a c, f c ∈ nbrs (f a) ↔ c ∈ nbrs a := by
    intro a c; rw [mem_nbrs, mem_nbrs, ← hsub, hk]
  have hz : f 0 = 0 := by
    have := hadd 0 0; simp at this; exact this
  have hz' : f (0, 0) = (0, 0) := hz
  have hfil : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P], (∀ x, P (f x) ↔ P x) → ∀ c,
      ((nbrs (f c)).filter P).card = ((nbrs c).filter P).card := by
    intro P _ hP c
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      have h1 := hx.1
      rw [← hinv x] at h1
      exact ⟨(hn c (f x)).1 h1, (hP x).2 hx.2⟩
    · intro a _ b _ h; rw [← hinv a, ← hinv b, h]
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨f y, ?_, hinv y⟩
      simp only [Finset.mem_filter]
      exact ⟨(hn c y).2 hy.1, (hP y).2 hy.2⟩
  intro m
  induction m with
  | zero =>
    intro c; simp only [gen, Finset.mem_singleton]
    constructor
    · intro h; rw [← hinv c, h, hz']
    · rintro rfl; exact hz'
  | succ m ih =>
    intro c
    rw [mem_gen_succ, mem_gen_succ, ih, hfil _ ih]
    have hex : (∃ a ∈ gen m, f c ∈ nbrs a) ↔ (∃ a ∈ gen m, c ∈ nbrs a) := by
      constructor
      · rintro ⟨a, ha, hc⟩
        rw [← hinv a] at hc ha
        exact ⟨f a, (ih _).1 ha, (hn _ c).1 hc⟩
      · rintro ⟨a, ha, hc⟩
        exact ⟨f a, (ih a).2 ha, (hn a c).2 hc⟩
    rw [hex]

lemma knight_mem (d : ℤ × ℤ) : d ∈ knight ↔ d = (1, 2) ∨ d = (2, 1) ∨ d = (-1, 2) ∨ d = (-2, 1) ∨
    d = (1, -2) ∨ d = (2, -1) ∨ d = (-1, -2) ∨ d = (-2, -1) := by
  simp [knight]

lemma gen_sw : ∀ m (x y : ℤ), (y, x) ∈ gen m ↔ (x, y) ∈ gen m := by
  intro m x y
  refine gen_inv (fun c => (c.2, c.1)) (by intro a b; rfl) (by intro c; rfl) ?_ m (x, y)
  rintro ⟨a, b⟩; simp only [knight_mem, Prod.mk.injEq]; omega
lemma gen_nx : ∀ m (x y : ℤ), (-x, y) ∈ gen m ↔ (x, y) ∈ gen m := by
  intro m x y
  refine gen_inv (fun c => (-c.1, c.2)) (by intro a b; simp; abel) (by intro c; simp) ?_ m (x, y)
  rintro ⟨a, b⟩; simp only [knight_mem, Prod.mk.injEq]; omega
lemma gen_ny : ∀ m (x y : ℤ), (x, -y) ∈ gen m ↔ (x, y) ∈ gen m := by
  intro m x y
  refine gen_inv (fun c => (c.1, -c.2)) (by intro a b; simp; abel) (by intro c; simp) ?_ m (x, y)
  rintro ⟨a, b⟩; simp only [knight_mem, Prod.mk.injEq]; omega

lemma halves {α : Type*} [DecidableEq α] (N : Finset α) (f : α → α) (hinv : ∀ c, f (f c) = c)
    (hN : ∀ c ∈ N, f c ∈ N) (P : α → Prop) [DecidablePred P]
    (hP : ∀ c ∈ N, (P (f c) ↔ ¬ P c)) : N.card = 2 * (N.filter P).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := N) P, two_mul]
  congr 1
  symm
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hN x hx.1, fun h => (hP x hx.1).1 h hx.2⟩
  · intro a _ b _ h; rw [← hinv a, ← hinv b, h]
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨f y, ?_, hinv y⟩
    simp only [Finset.mem_filter]
    exact ⟨hN y hy.1, (hP y hy.1).2 hy.2⟩

lemma mem_nbrs' (p c : ℤ × ℤ) : p ∈ nbrs c ↔
    (p.1 - c.1 = 1 ∧ p.2 - c.2 = 2) ∨ (p.1 - c.1 = 2 ∧ p.2 - c.2 = 1) ∨
    (p.1 - c.1 = -1 ∧ p.2 - c.2 = 2) ∨ (p.1 - c.1 = -2 ∧ p.2 - c.2 = 1) ∨
    (p.1 - c.1 = 1 ∧ p.2 - c.2 = -2) ∨ (p.1 - c.1 = 2 ∧ p.2 - c.2 = -1) ∨
    (p.1 - c.1 = -1 ∧ p.2 - c.2 = -2) ∨ (p.1 - c.1 = -2 ∧ p.2 - c.2 = -1) := by
  rw [mem_nbrs, knight_mem]
  obtain ⟨a, b⟩ := p; obtain ⟨x, y⟩ := c
  simp only [Prod.mk_sub_mk, Prod.mk.injEq]

lemma one_nbr {t : ℕ} {c : ℤ × ℤ} (h : c ∈ gen (t+1) \ gen t) :
    ((nbrs c).filter (fun d => d ∈ gen t)).card = 1 := by
  rw [Finset.mem_sdiff, mem_gen_succ] at h
  rcases h with ⟨h | h, h'⟩
  · exact absurd h h'
  · exact h.2.2

lemma off_lines {t : ℕ} {c : ℤ × ℤ} (h : c ∈ gen (t+1) \ gen t) :
    c.2 ≠ 0 ∧ c.1 ≠ 0 ∧ c.1 ≠ c.2 := by
  have h1 := one_nbr h
  obtain ⟨x, y⟩ := c
  refine ⟨?_, ?_, ?_⟩
  · intro hy; simp only at hy; subst hy
    have := halves ((nbrs (x, 0)).filter (fun d => d ∈ gen t)) (fun p : ℤ × ℤ => (p.1, -p.2)) (by intro p; simp) ?_ (fun p => 0 < p.2) ?_
    · omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, (gen_ny t a b).2 hp2⟩
      clear h h1 hp2
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp
      obtain ⟨hp1, hp2⟩ := hp
      clear h h1 hp2
      simp only
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
  · intro hx; simp only at hx; subst hx
    have := halves ((nbrs (0, y)).filter (fun d => d ∈ gen t)) (fun p : ℤ × ℤ => (-p.1, p.2)) (by intro p; simp) ?_ (fun p => 0 < p.1) ?_
    · omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, (gen_nx t a b).2 hp2⟩
      clear h h1 hp2
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp
      obtain ⟨hp1, hp2⟩ := hp
      clear h h1 hp2
      simp only
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
  · intro hxy; simp only at hxy; subst hxy
    have := halves ((nbrs (x, x)).filter (fun d => d ∈ gen t)) (fun p : ℤ × ℤ => (p.2, p.1)) (by intro p; simp) ?_ (fun p => p.2 < p.1) ?_
    · omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, (gen_sw t a b).2 hp2⟩
      clear h h1 hp2
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp
      obtain ⟨hp1, hp2⟩ := hp
      clear h h1 hp2
      simp only
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega

lemma sector_count (t : ℕ) : (gen (t+1) \ gen t).card =
    8 * ((gen (t+1) \ gen t).filter (fun c => 0 < c.2 ∧ c.2 < c.1)).card := by
  set N := gen (t+1) \ gen t with hNdef
  have memN : ∀ (f : ℤ × ℤ → ℤ × ℤ), (∀ m c, f c ∈ gen m ↔ c ∈ gen m) → ∀ c ∈ N, f c ∈ N := by
    intro f hf c hc
    simp only [hNdef, Finset.mem_sdiff] at hc ⊢
    exact ⟨(hf _ c).2 hc.1, fun h => hc.2 ((hf _ c).1 h)⟩
  have e1 := halves N (fun p => (p.1, -p.2)) (by intro p; simp)
    (memN _ (fun m c => gen_ny m c.1 c.2)) (fun p => 0 < p.2)
    (by intro p hp; have := off_lines hp; simp only; omega)
  have e2 := halves (N.filter (fun p => 0 < p.2)) (fun p => (-p.1, p.2)) (by intro p; simp)
    (by
      intro p hp; simp only [Finset.mem_filter] at hp ⊢
      exact ⟨memN _ (fun m c => gen_nx m c.1 c.2) p hp.1, hp.2⟩)
    (fun p => 0 < p.1)
    (by intro p hp; rw [Finset.mem_filter] at hp; have := off_lines hp.1; simp only; omega)
  have e3 := halves ((N.filter (fun p => 0 < p.2)).filter (fun p => 0 < p.1))
    (fun p => (p.2, p.1)) (by intro p; simp)
    (by
      intro p hp; simp only [Finset.mem_filter] at hp ⊢
      exact ⟨⟨memN _ (fun m c => gen_sw m c.1 c.2) p hp.1.1, hp.2⟩, hp.1.2⟩)
    (fun p => p.2 < p.1)
    (by intro p hp; simp only [Finset.mem_filter] at hp; have := off_lines hp.1.1; simp only; omega)
  have e4 : ((N.filter (fun p => 0 < p.2)).filter (fun p => 0 < p.1)).filter (fun p => p.2 < p.1)
      = N.filter (fun c => 0 < c.2 ∧ c.2 < c.1) := by
    ext p; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨⟨h, a⟩, b⟩, c⟩; exact ⟨h, a, c⟩
    · rintro ⟨h, a, c⟩; exact ⟨⟨⟨h, a⟩, by omega⟩, c⟩
  rw [e1, e2, e3, e4]; ring

lemma gen_mono (m : ℕ) : gen m ⊆ gen (m+1) := by
  intro c hc
  simp only [gen]
  exact Finset.mem_union_left _ hc

lemma new_card (t : ℕ) :
    (gen (t+1) \ gen t).card = (gen (t+1)).card - (gen t).card :=
  Finset.card_sdiff_of_subset (gen_mono t)

lemma row_eq (n j : ℕ) :
    row n j = (gen (2^n + j) \ gen (2^n + j - 1)).card / 8 := by
  obtain ⟨t, ht⟩ : ∃ t, 2^n + j = t + 1 := ⟨2^n + j - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  have h1 : 2^n + 1 + j - 1 = t + 1 := by omega
  have h2 : 2^n + 1 + j - 2 = t := by omega
  have h3 : t + 1 - 1 = t := by omega
  rw [row, b, h1, h2, ht, h3, new_card]

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1.H1 := by
  intro tip base n j hj
  by_cases h33 : n = 3 ∧ j = 3
  · obtain ⟨rfl, rfl⟩ := h33
    rw [row_eq, row_eq]
    norm_num
    rw [base]
  have hj' : j < (2^n + 2) / 3 := by
    split_ifs at hj with hn
    · subst hn; norm_num; omega
    · exact hj
  have e := tip n j hj'
  have hp : 2^n + j = 2^n + j - 1 + 1 := by
    have := Nat.one_le_two_pow (n := n); omega
  have hq : 2^(n+1) + j = 2^(n+1) + j - 1 + 1 := by
    have := Nat.one_le_two_pow (n := n+1); omega
  rw [row_eq, row_eq]
  have s1 := sector_count (2^n + j - 1)
  have s2 := sector_count (2^(n+1) + j - 1)
  rw [← hp] at s1
  rw [← hq] at s2
  rw [s1, s2, e, Finset.card_image_of_injective _ (add_left_injective _)]

end OMA.R_oeis_a322051_R1_H1_R1
