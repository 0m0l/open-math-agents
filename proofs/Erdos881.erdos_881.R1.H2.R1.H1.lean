import OMAReductions.R_Erdos881_erdos_881_R1_H2_R1

/-! Proof of step Erdos881.erdos_881.R1.H2.R1.H1: order two of Erdos problem 881.

For every set A of naturals with every large n a sum of two elements of A there is an infinite
B inside A with every large n a sum of three elements of A minus B. Minimality is not used.

Fix N₀ with every n at least N₀ in A + A, and a₀ in A. Take B = range b with b strictly
increasing in A and a₀ < b 0. Call n blocked if every triple from A with sum n has a member in B.
If n is at least N₀ + a₀ and blocked, then by claim1 applied to a₀ some term of b is at most n, so
b L ≤ n < b (L + 1) for some L, and D = {b 0, ..., b L} is the part of B up to n.

Case R (thmR, one stage inlined): some u at least 1 has infinitely many a in A with a + u in A; p enumerates
them. B is chosen among them with b i + u < b (i + 1) and p (mR L) + u + N₀ ≤ b L. For each of the
mR L + 1 values a = p k with k at most mR L, either a + u is in D, or a is in D, or
a = n - u - d - d' with d, d' in D. That is at most 2 j + j * j values with j = card D at most
L + 1, fewer than mR L + 1.

Case G (stageG, thmG): no u at least 1 does. Then there is X with: two distinct elements of A at
distance at most Y have the smaller one below X Y. With e the increasing enumeration of A, the
pigeonhole step pigBlock is used twice, first on e 0, ..., e (2 L + 2) with partners in D, which
gives n < b L + Z, then on 2 L + 2 terms of e above Z with partners among b 0, ..., b (L - 1),
which contradicts the growth of b. -/

namespace Erdos881Order2
open Finset
open scoped Pointwise

/-- A sequence in an infinite set with a prescribed lower bound at each step. -/
lemma exists_seq (S : Set ℕ) (hS : S.Infinite) (c : ℕ) (f : ℕ → ℕ → ℕ) :
    ∃ b : ℕ → ℕ, (∀ i, b i ∈ S) ∧ c ≤ b 0 ∧ ∀ i, f i (b i) ≤ b (i + 1) := by
  choose g hgS hg using hS.exists_gt
  exact ⟨fun i => Nat.rec (g c) (fun i x => g (f i x)) i, fun i => by cases i <;> apply hgS,
    (hg c).le, fun i => (hg _).le⟩

/-- Claim 1: if n is blocked, every s in A outside B with s + N₀ ≤ n has a partner t in B with
n - t - s in A. -/
lemma claim1 {A B : Set ℕ} {N₀ n : ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m)
    (hbl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = n → x ∈ B ∨ y ∈ B ∨ z ∈ B)
    {s : ℕ} (hsA : s ∈ A) (hsB : s ∉ B) (hs : s + N₀ ≤ n) :
    ∃ t ∈ B, t + s ≤ n ∧ n - t - s ∈ A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hN (n - s) (by omega)
  rcases hbl s hsA x hx y hy (by omega) with h | h | h
  exacts [absurd h hsB, ⟨x, h, by omega, by rwa [show n - x - s = y by omega]⟩,
    ⟨y, h, by omega, by rwa [show n - y - s = x by omega]⟩]

/-- From a strictly increasing b in A, with no n between two terms blocked, to the conclusion. -/
lemma finish {A : Set ℕ} {N₀ a₀ : ℕ} {b : ℕ → ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m)
    (ha₀ : a₀ ∈ A) (hb : StrictMono b) (hbA : ∀ i, b i ∈ A) (hb0 : a₀ < b 0)
    (hstage : ∀ L n, b L ≤ n → n < b (L + 1) →
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = n →
        x ∈ Set.range b ∨ y ∈ Set.range b ∨ z ∈ Set.range b) → False) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder 3 := by
  refine ⟨_, Set.range_subset_iff.2 hbA, Set.infinite_range_of_injective hb.injective, ?_⟩
  rw [Set.isAsymptoticAddBasisOfOrder_iff_atTop, Filter.eventually_atTop]
  refine ⟨N₀ + a₀, fun n hn => ?_⟩
  rw [succ_nsmul, two_nsmul]
  by_contra hcon
  have hbl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = n →
      x ∈ Set.range b ∨ y ∈ Set.range b ∨ z ∈ Set.range b := by
    rintro x hx y hy z hz rfl
    by_contra h
    exact hcon (Set.add_mem_add (Set.add_mem_add ⟨hx, by tauto⟩ ⟨hy, by tauto⟩) ⟨hz, by tauto⟩)
  obtain ⟨_, ⟨i, rfl⟩, h1, -⟩ := claim1 hN hbl ha₀
    (fun ⟨i, hi⟩ => by have := hb.monotone (Nat.zero_le i); omega) (by omega)
  have := hb.monotone (Nat.zero_le i)
  obtain ⟨L, hL1, hL2⟩ :=
    hb.exists_between_of_tendsto_atTop hb.tendsto_atTop (x := n + 1) (by omega)
  exact hstage L n (by omega) hL2 hbl

/- Theorem G: no difference recurs. -/

/-- Pigeonhole step. Among the terms e k₀, ..., e (k₀ + m - 1) of an increasing enumeration of
elements of A, more than card T lie outside D. If each of those has a partner t in T with
n - t - e k in A, two share a partner, which forces n - t to be small. -/
lemma pigBlock {A : Set ℕ} {X e : ℕ → ℕ}
    (hX : ∀ Y a a', a ∈ A → a' ∈ A → a < a' → a' ≤ a + Y → a < X Y)
    (he : StrictMono e) {D T : Finset ℕ} {k₀ m Y n : ℕ}
    (hcard : D.card + T.card < m)
    (hY : ∀ k, k < k₀ + m → e k ≤ Y)
    (h : ∀ k, k₀ ≤ k → k < k₀ + m → e k ∉ D → ∃ t ∈ T, t + e k ≤ n ∧ n - t - e k ∈ A) :
    ∃ t ∈ T, n < t + X Y + Y := by
  have hS : ∀ s ∈ ((Ico k₀ (k₀ + m)).image e) \ D,
      s ≤ Y ∧ ∃ t ∈ T, t + s ≤ n ∧ n - t - s ∈ A := by
    simp only [mem_sdiff, mem_image, mem_Ico]
    rintro _ ⟨⟨k, hk, rfl⟩, hsD⟩
    exact ⟨hY k hk.2, h k hk.1 hk.2 hsD⟩
  have hc : T.card < (((Ico k₀ (k₀ + m)).image e) \ D).card := by
    have := le_card_sdiff D ((Ico k₀ (k₀ + m)).image e)
    rw [card_image_of_injective _ he.injective, Nat.card_Ico] at this
    omega
  choose! hfY f hfT hfle hfA using hS
  obtain ⟨s, hs, s', hs', hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hfT
  wlog hlt : s < s' generalizing s s'
  · exact this s' hs' s hs hne.symm heq.symm (by omega)
  have h1 := hfle s' hs'
  have h2 := hfA s' hs'
  rw [← heq] at h1 h2
  have := hfY s' hs'
  have := hX Y _ _ h2 (hfA s hs) (by omega) (by omega)
  exact ⟨f s, hfT s hs, by omega⟩

/-- One stage of Theorem G: no n with b L ≤ n < b (L + 1) is blocked. -/
lemma stageG {A : Set ℕ} {N₀ : ℕ} {X e b : ℕ → ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m)
    (hX : ∀ Y a a', a ∈ A → a' ∈ A → a < a' → a' ≤ a + Y → a < X Y)
    (he : StrictMono e) (heA : ∀ k, e k ∈ A) (hb : StrictMono b)
    {L n Y1 Z Y2 W : ℕ}
    (hn1 : b L ≤ n) (hn2 : n < b (L + 1))
    (hY1 : e (2 * L + 2) ≤ Y1) (hZ : X Y1 + Y1 ≤ Z)
    (hY2 : e (Z + 2 * L + 2) ≤ Y2) (hZW : Z ≤ W) (hW : X Y2 + Y2 ≤ W)
    (hbL : Y2 + N₀ ≤ b L) (hgap : ∀ i, i < L → b i + W ≤ b L)
    (hbl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = n →
      x ∈ Set.range b ∨ y ∈ Set.range b ∨ z ∈ Set.range b) :
    False := by
  have hidx : ∀ i, b i ≤ n → i ≤ L := fun i hi => by
    by_contra h
    have : b (L + 1) ≤ b i := hb.monotone (by omega)
    omega
  have hDcard : ((range (L + 1)).image b).card ≤ L + 1 := card_image_le.trans_eq (card_range _)
  have hTcard : ((range L).image b).card ≤ L := card_image_le.trans_eq (card_range _)
  have hcl : ∀ k, e k ≤ Y2 → e k ∉ (range (L + 1)).image b →
      ∃ i, i ≤ L ∧ b i + e k ≤ n ∧ n - b i - e k ∈ A := by
    intro k hk hkD
    obtain ⟨t, ⟨i, rfl⟩, h1, h2⟩ := claim1 hN hbl (heA k) (fun ⟨i, hi⟩ => hkD (mem_image.2
      ⟨i, mem_range.2 (by have := hidx i (by omega); omega), hi⟩)) (by omega)
    exact ⟨i, hidx i (by omega), h1, h2⟩
  have step1 : n < b L + Z := by
    obtain ⟨t, ht, hlt⟩ := pigBlock hX he (D := (range (L + 1)).image b)
      (T := (range (L + 1)).image b) (k₀ := 0) (m := 2 * L + 3) (Y := Y1) (n := n)
      (by omega) (fun k hk => le_trans (he.monotone (by omega)) hY1) (by
        intro k _ hk hkD
        obtain ⟨i, hi, h1, h2⟩ := hcl k (le_trans (he.monotone (by omega)) hY2) hkD
        exact ⟨b i, mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩, h1, h2⟩)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
    rw [mem_range] at hi
    rcases Nat.lt_or_ge i L with h | h
    · have := hgap i h
      omega
    · obtain rfl : i = L := by omega
      omega
  obtain ⟨t, ht, hlt⟩ := pigBlock hX he (D := (range (L + 1)).image b)
    (T := (range L).image b) (k₀ := Z + 1) (m := 2 * L + 2) (Y := Y2) (n := n)
    (by omega) (fun k hk => le_trans (he.monotone (by omega)) hY2) (by
      intro k hk0 hk hkD
      obtain ⟨i, hi, h1, h2⟩ := hcl k (le_trans (he.monotone (by omega)) hY2) hkD
      have hke : k ≤ e k := he.le_apply
      refine ⟨b i, mem_image.2 ⟨i, mem_range.2 ?_, rfl⟩, h1, h2⟩
      by_contra hcon
      obtain rfl : i = L := by omega
      omega)
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
  rw [mem_range] at hi
  have := hgap i hi
  omega

/-- Thresholds of Theorem G at stage L. -/
def zG (X e : ℕ → ℕ) (L : ℕ) : ℕ := X (e (2 * L + 2)) + e (2 * L + 2)

def yG (X e : ℕ → ℕ) (L : ℕ) : ℕ := e (zG X e L + 2 * L + 2)

def wG (X e : ℕ → ℕ) (L : ℕ) : ℕ := zG X e L + (X (yG X e L) + yG X e L)

theorem thmG {A : Set ℕ} {N₀ a₀ : ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m) (ha₀ : a₀ ∈ A)
    (hfin : ∀ u, 1 ≤ u → {a | a ∈ A ∧ a + u ∈ A}.Finite) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder 3 := by
  have hAinf : A.Infinite := Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ => by
    obtain ⟨x, hx, y, hy, hxy⟩ := hN (N₀ + 2 * M + 1) (by omega)
    have := hM hx
    have := hM hy
    omega
  -- the gap function: two elements of A at distance at most Y start below X Y
  have hX' : ∀ Y, ∃ X, ∀ a a', a ∈ A → a' ∈ A → a < a' → a' ≤ a + Y → a < X := fun Y => by
    obtain ⟨M, hM⟩ := ((Set.finite_Icc 1 Y).biUnion fun u hu => hfin u hu.1).bddAbove
    exact ⟨M + 1, fun a a' ha ha' h1 h2 => Nat.lt_succ_of_le (hM (Set.mem_biUnion
      (x := a' - a) ⟨by omega, by omega⟩ ⟨ha, by rwa [show a + (a' - a) = a' by omega]⟩))⟩
  choose X hX using hX'
  have he : StrictMono (Nat.nth (· ∈ A)) := Nat.nth_strictMono hAinf
  have heA : ∀ k, Nat.nth (· ∈ A) k ∈ A := Nat.nth_mem_of_infinite hAinf
  generalize Nat.nth (· ∈ A) = e at he heA
  obtain ⟨b, hbA, hb0, hbf⟩ := exists_seq A hAinf (yG X e 0 + N₀ + a₀ + 1)
    (fun i x => x + wG X e (i + 1) + yG X e (i + 1) + N₀ + 1)
  have hbf' : ∀ i, b i + wG X e (i + 1) + yG X e (i + 1) + N₀ + 1 ≤ b (i + 1) := hbf
  have hb : StrictMono b := strictMono_nat_of_lt_succ (fun i => by have := hbf' i; omega)
  have hbL : ∀ L, yG X e L + N₀ ≤ b L := by
    rintro (_ | m)
    · omega
    · have := hbf' m; omega
  have hgap : ∀ L i, i < L → b i + wG X e L ≤ b L := by
    rintro (_ | m) i hi
    · omega
    · have := hbf' m
      have : b i ≤ b m := hb.monotone (by omega)
      omega
  exact finish hN ha₀ hb hbA (by omega) (fun L n h1 h2 hbl =>
    stageG hN hX he heA hb h1 h2 le_rfl le_rfl le_rfl (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      (hbL L) (hgap L) hbl)

/- Theorem R: some difference recurs. -/

/-- Number of elements of the recurring set needed at stage L. -/
def mR (L : ℕ) : ℕ := 2 * (L + 1) + (L + 1) * (L + 1)

/-- Theorem R. Stage L: for each of the mR L + 1 values a = p k with k at most mR L, either
a + u is in D, or a is in D, or a = n - u - d - d' with d, d' in D, too many values. -/
theorem thmR {A : Set ℕ} {N₀ a₀ u : ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m) (ha₀ : a₀ ∈ A) (hu : 1 ≤ u)
    (hinf : {a | a ∈ A ∧ a + u ∈ A}.Infinite) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder 3 := by
  have hp : StrictMono (Nat.nth (fun a => a ∈ A ∧ a + u ∈ A)) := Nat.nth_strictMono hinf
  have hpP : ∀ k, Nat.nth (fun a => a ∈ A ∧ a + u ∈ A) k ∈ A ∧
      Nat.nth (fun a => a ∈ A ∧ a + u ∈ A) k + u ∈ A := Nat.nth_mem_of_infinite hinf
  generalize Nat.nth (fun a => a ∈ A ∧ a + u ∈ A) = p at hp hpP
  obtain ⟨b, hbP, hb0, hbf⟩ := exists_seq _ hinf (p (mR 0) + u + N₀ + a₀ + 1)
    (fun i x => x + u + p (mR (i + 1)) + N₀ + 1)
  have hbf' : ∀ i, b i + u + p (mR (i + 1)) + N₀ + 1 ≤ b (i + 1) := hbf
  have hb : StrictMono b := strictMono_nat_of_lt_succ (fun i => by have := hbf' i; omega)
  have hbL : ∀ L, p (mR L) + u + N₀ ≤ b L := by
    rintro (_ | m)
    · omega
    · have := hbf' m; omega
  refine finish hN ha₀ hb (fun i => (hbP i).1) (by omega) fun L n hn1 hn2 hbl => ?_
  have hbL := hbL L
  have hidx : ∀ i, b i ≤ n → i ≤ L := fun i hi => by
    by_contra h
    have : b (L + 1) ≤ b i := hb.monotone (by omega)
    omega
  obtain ⟨D, hD⟩ : ∃ D : Finset ℕ, D = (range (L + 1)).image b := ⟨_, rfl⟩
  have hDcard : D.card ≤ L + 1 := hD ▸ card_image_le.trans_eq (card_range _)
  have hBD : ∀ t ∈ Set.range b, t ≤ n → t ∈ D := by
    rintro _ ⟨i, rfl⟩ hi
    rw [hD, mem_image]
    exact ⟨i, mem_range.2 (by have := hidx i hi; omega), rfl⟩
  have hSU : (range (mR L + 1)).image p ⊆
      (D.image (fun t => t - u) ∪ D) ∪ (D ×ˢ D).image (fun q => n - u - q.1 - q.2) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.1 ha
    rw [mem_range] at hk
    have hle : p k ≤ p (mR L) := hp.monotone (by omega)
    by_cases htB : p k + u ∈ Set.range b
    · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨_, hBD _ htB (by omega), by omega⟩))
    · obtain ⟨t, ⟨i, rfl⟩, h1, h2⟩ := claim1 hN hbl (hpP k).2 htB (by omega)
      rcases hbl _ (hpP k).1 _ (hbP i).2 _ h2 (by omega) with h | ⟨i', hi'⟩ | h
      · exact mem_union_left _ (mem_union_right _ (hBD _ h (by omega)))
      · have := hb.monotone (show i + 1 ≤ i' from hb.lt_iff_lt.1 (by omega))
        have := hbf' i
        omega
      · exact mem_union_right _ (mem_image.2 ⟨(b i, n - b i - (p k + u)),
          mem_product.2 ⟨hBD _ ⟨i, rfl⟩ (by omega), hBD _ h (by omega)⟩, by dsimp only; omega⟩)
  have hUcard : ((D.image (fun t => t - u) ∪ D) ∪
      (D ×ˢ D).image (fun q => n - u - q.1 - q.2)).card ≤ D.card + D.card + D.card * D.card := by
    refine (card_union_le _ _).trans ?_
    have h1 := card_union_le (D.image (fun t => t - u)) D
    have h2 := card_image_le (s := D) (f := fun t => t - u)
    have h3 := card_image_le (s := D ×ˢ D) (f := fun q : ℕ × ℕ => n - u - q.1 - q.2)
    rw [card_product] at h3
    omega
  have hle := card_le_card hSU
  rw [card_image_of_injective _ hp.injective, card_range] at hle
  have hsq : D.card * D.card ≤ (L + 1) * (L + 1) := Nat.mul_le_mul hDcard hDcard
  have hm : mR L = 2 * (L + 1) + (L + 1) * (L + 1) := rfl
  omega

end Erdos881Order2

theorem OMA.solution : OMA.R_Erdos881_erdos_881_R1_H2_R1.H1 :=
  fun A hA => by
  have h := hA.1
  rw [Set.isAsymptoticAddBasisOfOrder_two_iff, Nat.cofinite_eq_atTop, Filter.eventually_atTop] at h
  obtain ⟨N₀, h⟩ := h
  have hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m := fun m hm => Set.mem_add.1 (h m hm)
  obtain ⟨a₀, ha₀, -⟩ := hN N₀ le_rfl
  by_cases h : ∃ u, 1 ≤ u ∧ {a | a ∈ A ∧ a + u ∈ A}.Infinite
  · obtain ⟨u, hu, hinf⟩ := h
    exact Erdos881Order2.thmR hN ha₀ hu hinf
  · exact Erdos881Order2.thmG hN ha₀ fun u hu => Set.not_infinite.1 fun h' => h ⟨u, hu, h'⟩
