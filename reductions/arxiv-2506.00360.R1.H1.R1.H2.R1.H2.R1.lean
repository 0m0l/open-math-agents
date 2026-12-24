import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1
import Mathlib

/-!
# Fang–Xia partition-transitivity divisibility and strengthened Rothaus–Thompson

We give an elementary, representation-theory-free proof of Fang–Xia (arXiv:2506.00360v3)
Corollary 1.5 and Corollary 3.4 for any tiling `(insert 1 (transpositions n), Y)` of `S_n`:

1. **`dvd_prod_fact` (Corollary 1.5)**: for any `ℓ : ℕ` and `sizes : Fin ℓ → ℕ` with
   `∑ j, sizes j = n` and `2 * ∑ j, j.val * sizes j ≤ ∑ j, sizes j * (sizes j - 1)`
   (equivalently, nonnegativity of the Young diagram content sum
   `∑_{j=0}^{ℓ-1} sizes j * (sizes j - 2j - 1) ≥ 0`),
   the tile size `d = n * (n - 1) / 2 + 1` divides `∏ j, (sizes j)!`.

   The proof replaces Specht modules with an elementary down-up positivity identity on
   `sizes`-tabloids (colorings `s : Fin n → Fin ℓ` with fiber sizes `sizes`):
   for each `i < j` with `0 < sizes j`, let `E_{j→i} f` sum `f` over all ways to move
   one element from part `i` back to part `j`. Double counting gives

   `∑_{i<j} ∑_t (E_{j→i} f t)^2 = (∑_j j * sizes j) * ∑_s f s^2 + ∑_s f s * (L f) s`,

   where `L` sums over all swaps between distinct parts. Combining with the tiling equation
   `(1 + ∑_j C(sizes j, 2)) f + L f = 0` forces `f = 0` whenever the content sum is `≥ 0`.

2. **`no_large_prime_divisor` (Corollary 3.4, strengthened Rothaus–Thompson)**:
   if `(insert 1 (transpositions n), Y)` tiles `S_n`, then every prime `p ∣ d` satisfies
   `(p - 1)^2 < n` (i.e. `p < √n + 1`), obtained by applying `dvd_prod_fact` to the
   nearly-rectangular partition `((p - 1)^q, r)` with `n = (p - 1) * q + r`, `r < p - 1`.

3. **Explicit elimination below `n = 91` (odd) and `n = 109` (`n ≡ 1 mod 4`)**:
   among odd `n ∈ [13, 135]`, every value except `n = 91` (`d = 4096 = 2^12`) has a prime
   divisor `p ∣ d` with `n ≤ (p - 1)^2`, eliminating 24 of the 26 odd survivors in `[13, 500]`
   (including `n = 27, 83, 95, 109`, leaving only `n = 91` and `n = 137`).

We split the remaining odd cases by `n % 4`:
- **`H1`**: `n ≥ 137`, `n % 4 = 1` (where `d` is odd), `d ∣ (n - 2)!`, and every prime `p ∣ d` has `(p - 1)^2 < n`.
- **`H2`**: `n ≥ 91`, `n % 4 = 3` (where `d` is even), `d ∣ (n - 2)!`, and every prime `p ∣ d` has `(p - 1)^2 < n`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1

open OMA.S_arxiv_2506_00360 Finset
open scoped BigOperators

/-- Remaining odd cases with `n ≡ 1 (mod 4)` (so `d = n(n-1)/2 + 1` is odd), starting at `n = 137`. -/
def H1 : Prop :=
  ∀ n : ℕ, 137 ≤ n → n % 4 = 1 →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (n * (n - 1) / 2 + 1) → (p - 1) ^ 2 < n) →
    ¬ ∃ Y : Set (SymmetricGroup n),
      (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (n * (n - 1) / 2 + 1) *
          {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (n - 2))

/-- Remaining odd cases with `n ≡ 3 (mod 4)` (so `d = n(n-1)/2 + 1` is even), starting at `n = 91`. -/
def H2 : Prop :=
  ∀ n : ℕ, 91 ≤ n → n % 4 = 3 →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (n * (n - 1) / 2 + 1) → (p - 1) ^ 2 < n) →
    ¬ ∃ Y : Set (SymmetricGroup n),
      (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (n * (n - 1) / 2 + 1) *
          {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (n - 2))

section Tabloids

open Classical

private abbrev Tabloid (n ℓ : ℕ) (sizes : Fin ℓ → ℕ) :=
  { s : Fin n → Fin ℓ // ∀ i : Fin ℓ, (univ.filter (fun x : Fin n => s x = i)).card = sizes i }

private def shiftSizes {ℓ : ℕ} (sizes : Fin ℓ → ℕ) (i j : Fin ℓ) : Fin ℓ → ℕ :=
  Function.update (Function.update sizes i (sizes i + 1)) j (sizes j - 1)

private lemma move_card_eq {n ℓ : ℕ} {s : Fin n → Fin ℓ} {i j : Fin ℓ} (hij : i ≠ j)
    {a : Fin n} (ha : s a = i) (k : Fin ℓ) :
    (univ.filter (fun x : Fin n => Function.update s a j x = k)).card =
      if k = j then (univ.filter (fun x : Fin n => s x = j)).card + 1
      else if k = i then (univ.filter (fun x : Fin n => s x = i)).card - 1
      else (univ.filter (fun x : Fin n => s x = k)).card := by
  by_cases hkj : k = j
  · subst hkj
    have hset : univ.filter (fun x : Fin n => Function.update s a k x = k) =
        insert a (univ.filter (fun x : Fin n => s x = k)) := by
      ext x; by_cases hx : x = a <;> simp [Function.update, hx, ha, hij]
    rw [if_pos rfl, hset, card_insert_of_notMem]
    simp [ha, hij]
  · rw [if_neg hkj]
    by_cases hki : k = i
    · subst hki
      have hset : univ.filter (fun x : Fin n => Function.update s a j x = k) =
          (univ.filter (fun x : Fin n => s x = k)).erase a := by
        ext x; by_cases hx : x = a <;> simp [Function.update, hx, ha, Ne.symm hij]
      rw [if_pos rfl, hset, card_erase_of_mem (by simp [ha])]
    · rw [if_neg hki]
      congr 1; ext x; by_cases hx : x = a <;> simp [Function.update, hx, ha, Ne.symm hki, Ne.symm hkj]

private def moveTab {n ℓ : ℕ} {sizes : Fin ℓ → ℕ} {i j : Fin ℓ} (hij : i ≠ j) (hj : 0 < sizes j)
    (t : Tabloid n ℓ (shiftSizes sizes i j)) (a : Fin n) (ha : t.1 a = i) : Tabloid n ℓ sizes :=
  ⟨Function.update t.1 a j, fun k => by
    rw [move_card_eq hij ha k, t.2 i, t.2 j, t.2 k]
    dsimp [shiftSizes]
    by_cases hkj : k = j
    · subst hkj; simp; omega
    · by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hkj, hki]⟩

private def moveBack {n ℓ : ℕ} {sizes : Fin ℓ → ℕ} {i j : Fin ℓ} (hij : i ≠ j)
    (s : Tabloid n ℓ sizes) (b : Fin n) (hb : s.1 b = j) : Tabloid n ℓ (shiftSizes sizes i j) :=
  ⟨Function.update s.1 b i, fun k => by
    rw [move_card_eq hij.symm hb k, s.2 i, s.2 j, s.2 k]
    dsimp [shiftSizes]
    by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hkj, hki]⟩

private def swapTab {n ℓ : ℕ} {sizes : Fin ℓ → ℕ} (s : Tabloid n ℓ sizes) (a b : Fin n) :
    Tabloid n ℓ sizes :=
  ⟨fun x => s.1 (Equiv.swap a b x), fun k => by
    have hcard : (univ.filter (fun x : Fin n => s.1 (Equiv.swap a b x) = k)).card =
        (univ.filter (fun x : Fin n => s.1 x = k)).card := by
      refine Finset.card_bij (fun x _ => Equiv.swap a b x) ?_ ?_ ?_
      · intro x hx; simpa using hx
      · intro x₁ _ x₂ _ h; exact (Equiv.swap a b).injective h
      · intro y hy
        refine ⟨Equiv.swap a b y, ?_, by simp⟩
        simpa using hy
    exact hcard.trans (s.2 k)⟩

private lemma exists_tabloid {n ℓ : ℕ} (sizes : Fin ℓ → ℕ) (hsum : ∑ i : Fin ℓ, sizes i = n) :
    Nonempty (Tabloid n ℓ sizes) := by
  let L : List (Fin ℓ) := (List.finRange ℓ).flatMap (fun i => List.replicate (sizes i) i)
  have hlen : L.length = n := by
    simp only [L, List.length_flatMap, List.length_replicate]
    have h1 : ((List.finRange ℓ).map (fun i => sizes i)).sum = ∑ i : Fin ℓ, sizes i := by
      rw [← Fin.sum_univ_def]
    simpa [h1] using hsum
  refine ⟨⟨fun x => L.get (x.cast hlen.symm), fun i => ?_⟩⟩
  have hcount : (univ.filter (fun x : Fin n => L.get (x.cast hlen.symm) = i)).card = L.count i := by
    have hfin : (univ.filter (fun x : Fin L.length => L.get x = i)).card = L.count i := by
      rw [List.count_eq_length_filter]
      have : (univ.filter (fun x : Fin L.length => L.get x = i)).card =
          (L.filter (· == i)).length := by
        induction L with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.length_cons, List.filter_cons]
          have hsplit : (univ.filter (fun x : Fin (tl.length + 1) => (hd :: tl).get x = i)).card =
              (if hd = i then 1 else 0) + (univ.filter (fun x : Fin tl.length => tl.get x = i)).card := by
            rw [Fin.univ_succ, cons_eq_insert, filter_insert]
            have htail : (filter (fun x : Fin (tl.length + 1) => (hd :: tl).get x = i)
                (univ.map ⟨Fin.succ, Fin.succ_injective _⟩)).card =
                (univ.filter (fun x : Fin tl.length => tl.get x = i)).card := by
              rw [filter_map, card_map]
              rfl
            by_cases hh : hd = i
            · rw [if_pos hh, if_pos (by simpa using hh), card_insert_of_notMem]
              · omega
              · simp
            · rw [if_neg hh, if_neg (by simpa using hh), zero_add]
              exact htail
          rw [hsplit, ih]
          by_cases hh : hd = i <;> simp [hh, Nat.add_comm]
      exact this
    have hcast : (univ.filter (fun x : Fin n => L.get (x.cast hlen.symm) = i)).card =
        (univ.filter (fun x : Fin L.length => L.get x = i)).card := by
      refine Finset.card_bij (fun x _ => x.cast hlen.symm) ?_ ?_ ?_
      · intro x hx; simpa using hx
      · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro y hy; exact ⟨y.cast hlen, by simpa using hy, by ext; rfl⟩
    exact hcast.trans hfin
  rw [hcount]
  simp only [L, List.count_flatMap]
  have hmap : ((List.finRange ℓ).map (fun j => (List.replicate (sizes j) j).count i)).sum =
      ∑ j : Fin ℓ, (List.replicate (sizes j) j).count i := by
    rw [← Fin.sum_univ_def]
  change ((List.finRange ℓ).map (fun j => (List.replicate (sizes j) j).count i)).sum = sizes i
  rw [hmap]
  simp [List.count_replicate, beq_iff_eq]

private lemma card_perm_stab {n ℓ : ℕ} (sizes : Fin ℓ → ℕ) (s₀ : Tabloid n ℓ sizes) :
    ((univ : Finset (SymmetricGroup n)).filter (fun g => ∀ x : Fin n, s₀.1 (g x) = s₀.1 x)).card =
      ∏ i : Fin ℓ, (sizes i).factorial := by
  have heq : ((univ : Finset (SymmetricGroup n)).filter (fun g => ∀ x, s₀.1 (g x) = s₀.1 x)).card =
      Fintype.card {g : SymmetricGroup n // ∀ x, s₀.1 (g x) = s₀.1 x} :=
    (Fintype.card_subtype _).symm
  rw [heq]
  let e : {g : SymmetricGroup n // ∀ x, s₀.1 (g x) = s₀.1 x} ≃
      ∀ i : Fin ℓ, Equiv.Perm {x : Fin n // s₀.1 x = i} :=
    { toFun := fun g i =>
        { toFun := fun ⟨x, hx⟩ => ⟨g.1 x, (g.2 x).trans hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨g.1⁻¹ x, by
            have := g.2 (g.1⁻¹ x)
            simp at this
            exact this.symm.trans hx⟩
          left_inv := fun ⟨x, _⟩ => by ext; simp
          right_inv := fun ⟨x, _⟩ => by ext; simp }
      invFun := fun f =>
        ⟨{ toFun := fun x => (f (s₀.1 x) ⟨x, rfl⟩).1
           invFun := fun x => ((f (s₀.1 x)).symm ⟨x, rfl⟩).1
           left_inv := fun x => by
             dsimp
             have hp : s₀.1 (f (s₀.1 x) ⟨x, rfl⟩).1 = s₀.1 x := (f (s₀.1 x) ⟨x, rfl⟩).2
             have hsub : (⟨(f (s₀.1 x) ⟨x, rfl⟩).1, hp⟩ : {y // s₀.1 y = s₀.1 x}) =
                 f (s₀.1 x) ⟨x, rfl⟩ := rfl
             have : ∀ (i : Fin ℓ) (h : s₀.1 (f (s₀.1 x) ⟨x, rfl⟩).1 = i),
                 ((f i).symm ⟨(f (s₀.1 x) ⟨x, rfl⟩).1, h⟩).1 = x := by
               intro i hi
               have hij : s₀.1 x = i := hp.symm.trans hi
               subst hij
               exact congrArg Subtype.val ((f (s₀.1 x)).symm_apply_apply ⟨x, rfl⟩)
             exact this _ rfl
           right_inv := fun x => by
             dsimp
             have hp : s₀.1 ((f (s₀.1 x)).symm ⟨x, rfl⟩).1 = s₀.1 x :=
               ((f (s₀.1 x)).symm ⟨x, rfl⟩).2
             have : ∀ (i : Fin ℓ) (h : s₀.1 ((f (s₀.1 x)).symm ⟨x, rfl⟩).1 = i),
                 (f i ⟨((f (s₀.1 x)).symm ⟨x, rfl⟩).1, h⟩).1 = x := by
               intro i hi
               have hij : s₀.1 x = i := hp.symm.trans hi
               subst hij
               exact congrArg Subtype.val ((f (s₀.1 x)).apply_symm_apply ⟨x, rfl⟩)
             exact this _ rfl },
         fun x => (f (s₀.1 x) ⟨x, rfl⟩).2⟩
      left_inv := fun g => by
        ext x; rfl
      right_inv := fun f => by
        funext i; ext ⟨x, hx⟩
        dsimp
        subst hx; rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype]
  exact s₀.2 i

private lemma exists_perm_map_tabloid {n ℓ : ℕ} {sizes : Fin ℓ → ℕ}
    (s₀ s : Tabloid n ℓ sizes) : ∃ g : SymmetricGroup n, ∀ x : Fin n, s₀.1 (g⁻¹ x) = s.1 x := by
  have hcard : ∀ i : Fin ℓ, Fintype.card {x : Fin n // s.1 x = i} =
      Fintype.card {x : Fin n // s₀.1 x = i} := fun i => by
    simp only [Fintype.card_subtype, s.2 i, s₀.2 i]
  let f : ∀ i : Fin ℓ, {x : Fin n // s.1 x = i} ≃ {x : Fin n // s₀.1 x = i} :=
    fun i => Fintype.equivOfCardEq (hcard i)
  let h : SymmetricGroup n :=
    { toFun := fun x => (f (s.1 x) ⟨x, rfl⟩).1
      invFun := fun x => ((f (s₀.1 x)).symm ⟨x, rfl⟩).1
      left_inv := fun x => by
        dsimp
        have hp : s₀.1 (f (s.1 x) ⟨x, rfl⟩).1 = s.1 x := (f (s.1 x) ⟨x, rfl⟩).2
        have : ∀ (i : Fin ℓ) (hi : s₀.1 (f (s.1 x) ⟨x, rfl⟩).1 = i),
            ((f i).symm ⟨(f (s.1 x) ⟨x, rfl⟩).1, hi⟩).1 = x := by
          intro i hi
          have hij : s.1 x = i := hp.symm.trans hi
          subst hij
          exact congrArg Subtype.val ((f (s.1 x)).symm_apply_apply ⟨x, rfl⟩)
        exact this _ rfl
      right_inv := fun x => by
        dsimp
        have hp : s.1 ((f (s₀.1 x)).symm ⟨x, rfl⟩).1 = s₀.1 x :=
          ((f (s₀.1 x)).symm ⟨x, rfl⟩).2
        have : ∀ (i : Fin ℓ) (hi : s.1 ((f (s₀.1 x)).symm ⟨x, rfl⟩).1 = i),
            (f i ⟨((f (s₀.1 x)).symm ⟨x, rfl⟩).1, hi⟩).1 = x := by
          intro i hi
          have hij : s₀.1 x = i := hp.symm.trans hi
          subst hij
          exact congrArg Subtype.val ((f (s₀.1 x)).apply_symm_apply ⟨x, rfl⟩)
        exact this _ rfl }
  refine ⟨h⁻¹, fun x => ?_⟩
  simp only [inv_inv]
  exact (f (s.1 x) ⟨x, rfl⟩).2

private lemma card_perm_map_tabloid {n ℓ : ℕ} {sizes : Fin ℓ → ℕ}
    (s₀ s : Tabloid n ℓ sizes) :
    ((univ : Finset (SymmetricGroup n)).filter (fun g => (fun x => s₀.1 (g⁻¹ x)) = s.1)).card =
      ∏ i : Fin ℓ, (sizes i).factorial := by
  obtain ⟨g₀, hg₀⟩ := exists_perm_map_tabloid s₀ s
  have hbij : ((univ : Finset (SymmetricGroup n)).filter (fun g => (fun x => s₀.1 (g⁻¹ x)) = s.1)).card =
      ((univ : Finset (SymmetricGroup n)).filter (fun g => ∀ x, s₀.1 (g x) = s₀.1 x)).card := by
    refine Finset.card_bij (fun g _ => g⁻¹ * g₀) ?_ ?_ ?_
    · intro g hg
      have hg' : ∀ x, s₀.1 (g⁻¹ x) = s.1 x := congrFun (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, fun x => ?_⟩
      change s₀.1 (g⁻¹ (g₀ x)) = s₀.1 x
      rw [hg' (g₀ x)]
      have := hg₀ (g₀ x)
      simpa using this.symm
    · intro g₁ _ g₂ _ h
      have h1 : g₁⁻¹ = g₂⁻¹ := mul_right_cancel h
      exact inv_injective h1
    · intro h hh
      have hh' : ∀ x, s₀.1 (h x) = s₀.1 x := (mem_filter.mp hh).2
      refine ⟨g₀ * h⁻¹, mem_filter.mpr ⟨mem_univ _, ?_⟩, by group⟩
      funext x
      change s₀.1 (h (g₀⁻¹ x)) = s.1 x
      rw [hh' (g₀⁻¹ x), hg₀ x]
  exact hbij.trans (card_perm_stab sizes s₀)

private lemma move_energy_pair {n ℓ : ℕ} {sizes : Fin ℓ → ℕ} {i j : Fin ℓ}
    (hij : i ≠ j) (hj : 0 < sizes j) (f : Tabloid n ℓ sizes → ℝ) :
    ∑ t : Tabloid n ℓ (shiftSizes sizes i j),
      (∑ a ∈ univ.filter (fun x : Fin n => t.1 x = i),
        if h : t.1 a = i then f (moveTab hij hj t a h) else 0) ^ 2 =
    (sizes j : ℝ) * ∑ s : Tabloid n ℓ sizes, f s ^ 2 +
    ∑ s : Tabloid n ℓ sizes, f s *
      ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = j),
        ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = i), f (swapTab s a a') := by
  have hexp : ∀ t : Tabloid n ℓ (shiftSizes sizes i j),
      (∑ a ∈ univ.filter (fun x : Fin n => t.1 x = i),
        if h : t.1 a = i then f (moveTab hij hj t a h) else 0) ^ 2 =
      ∑ a ∈ univ.filter (fun x : Fin n => t.1 x = i),
        (if h : t.1 a = i then f (moveTab hij hj t a h) ^ 2 else 0) +
      ∑ a ∈ univ.filter (fun x : Fin n => t.1 x = i),
        ∑ a' ∈ (univ.filter (fun x : Fin n => t.1 x = i)).erase a,
          if h : t.1 a = i then
            if h' : t.1 a' = i then f (moveTab hij hj t a h) * f (moveTab hij hj t a' h') else 0
          else 0 := by
    intro t
    rw [sq, sum_mul_sum]
    have hsplit : ∀ a ∈ univ.filter (fun x : Fin n => t.1 x = i),
        ∑ a' ∈ univ.filter (fun x : Fin n => t.1 x = i),
          (if h : t.1 a = i then f (moveTab hij hj t a h) else 0) *
          (if h' : t.1 a' = i then f (moveTab hij hj t a' h') else 0) =
        (if h : t.1 a = i then f (moveTab hij hj t a h) ^ 2 else 0) +
        ∑ a' ∈ (univ.filter (fun x : Fin n => t.1 x = i)).erase a,
          if h : t.1 a = i then
            if h' : t.1 a' = i then f (moveTab hij hj t a h) * f (moveTab hij hj t a' h') else 0
          else 0 := by
      intro a ha
      rw [← add_sum_erase _ _ ha]
      congr 1
      · have ha' : t.1 a = i := (mem_filter.mp ha).2
        simp [ha', sq]
      · refine sum_congr rfl fun a' ha' => ?_
        have h1 : t.1 a = i := (mem_filter.mp ha).2
        have h2 : t.1 a' = i := (mem_filter.mp (mem_of_mem_erase ha')).2
        simp [h1, h2]
    rw [sum_congr rfl hsplit, sum_add_distrib]
  simp_rw [hexp, sum_add_distrib]
  congr 1
  · -- Diagonal term
    rw [show (sizes j : ℝ) * ∑ s : Tabloid n ℓ sizes, f s ^ 2 =
        ∑ s : Tabloid n ℓ sizes, ∑ _b ∈ univ.filter (fun x : Fin n => s.1 x = j), f s ^ 2 by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_const, nsmul_eq_mul, s.2 j]]
    have hL :
        ∑ t : Tabloid n ℓ (shiftSizes sizes i j),
          ∑ a ∈ univ.filter (fun x : Fin n => t.1 x = i),
            (if h : t.1 a = i then f (moveTab hij hj t a h) ^ 2 else 0) =
        ∑ p ∈ (univ : Finset (Tabloid n ℓ (shiftSizes sizes i j))).sigma
            (fun t => univ.filter (fun x : Fin n => t.1 x = i)),
          if h : p.1.1 p.2 = i then f (moveTab hij hj p.1 p.2 h) ^ 2 else 0 :=
      (sum_sigma' (univ : Finset (Tabloid n ℓ (shiftSizes sizes i j)))
        (fun t => univ.filter (fun x : Fin n => t.1 x = i))
        (fun t a => if h : t.1 a = i then f (moveTab hij hj t a h) ^ 2 else 0))
    have hR :
        ∑ s : Tabloid n ℓ sizes, ∑ _b ∈ univ.filter (fun x : Fin n => s.1 x = j), f s ^ 2 =
        ∑ q ∈ (univ : Finset (Tabloid n ℓ sizes)).sigma
            (fun s => univ.filter (fun x : Fin n => s.1 x = j)),
          f q.1 ^ 2 :=
      (sum_sigma' (univ : Finset (Tabloid n ℓ sizes))
        (fun s => univ.filter (fun x : Fin n => s.1 x = j))
        (fun s _ => f s ^ 2))
    rw [hL, hR]
    refine Finset.sum_bij (fun p hp => ⟨moveTab hij hj p.1 p.2 (mem_filter.mp (mem_sigma.mp hp).2).2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
      change Function.update p.1.1 p.2 j p.2 = j
      simp
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨t₁, a₁⟩
      rcases p₂ with ⟨t₂, a₂⟩
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp₁ hp₂
      have ha : a₁ = a₂ := congrArg Sigma.snd heq
      subst ha
      have ht : t₁ = t₂ := by
        apply Subtype.ext; funext x
        have hfun : ∀ y, Function.update t₁.1 a₁ j y = Function.update t₂.1 a₁ j y :=
          fun y => congrFun (congrArg Subtype.val (congrArg Sigma.fst heq)) y
        by_cases hx : x = a₁
        · subst hx; exact hp₁.trans hp₂.symm
        · simpa [Function.update, hx] using hfun x
      subst ht; rfl
    · intro q hq
      have hb : q.1.1 q.2 = j := (mem_filter.mp (mem_sigma.mp hq).2).2
      refine ⟨⟨moveBack hij q.1 q.2 hb, q.2⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_univ, mem_filter, true_and]
        change Function.update q.1.1 q.2 i q.2 = i
        simp
      · apply Sigma.ext
        · apply Subtype.ext; funext x
          change Function.update (Function.update q.1.1 q.2 i) q.2 j x = q.1.1 x
          by_cases hx : x = q.2 <;> simp [Function.update, hx, hb]
        · rfl
    · intro p hp
      have ha : p.1.1 p.2 = i := (mem_filter.mp (mem_sigma.mp hp).2).2
      simp [ha]
  · -- Off-diagonal term
    have hlhs :
        ∑ t : Tabloid n ℓ (shiftSizes sizes i j),
          ∑ a ∈ univ.filter (fun x : Fin n => t.1 x = i),
            ∑ a' ∈ (univ.filter (fun x : Fin n => t.1 x = i)).erase a,
              (if h : t.1 a = i then
                if h' : t.1 a' = i then f (moveTab hij hj t a h) * f (moveTab hij hj t a' h') else 0
              else 0) =
        ∑ p ∈ (univ : Finset (Tabloid n ℓ (shiftSizes sizes i j))).sigma
            (fun t => ((univ.filter (fun x : Fin n => t.1 x = i)).offDiag)),
          if h : p.1.1 p.2.1 = i then
            if h' : p.1.1 p.2.2 = i then
              f (moveTab hij hj p.1 p.2.1 h) * f (moveTab hij hj p.1 p.2.2 h')
            else 0
          else 0 := by
      trans ∑ t : Tabloid n ℓ (shiftSizes sizes i j),
          ∑ q ∈ (univ.filter (fun x : Fin n => t.1 x = i)).offDiag,
            (if h : t.1 q.1 = i then if h' : t.1 q.2 = i then f (moveTab hij hj t q.1 h) * f (moveTab hij hj t q.2 h') else 0 else 0)
      swap
      · exact (Finset.sum_sigma' (univ : Finset (Tabloid n ℓ (shiftSizes sizes i j)))
          (fun t => (univ.filter (fun x : Fin n => t.1 x = i)).offDiag)
          (fun t q => if h : t.1 q.1 = i then if h' : t.1 q.2 = i then f (moveTab hij hj t q.1 h) * f (moveTab hij hj t q.2 h') else 0 else 0))
      refine sum_congr rfl fun t _ => ?_
      have hoff : (univ.filter (fun x : Fin n => t.1 x = i)).offDiag =
          (univ.filter (fun x : Fin n => t.1 x = i)).biUnion
            (fun a => ((univ.filter (fun x : Fin n => t.1 x = i)).erase a).image (fun a' => (a, a'))) := by
        ext ⟨a, a'⟩
        simp only [mem_offDiag, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨ha, ha', hne⟩
          exact ⟨a, ha, a', ⟨hne.symm, ha'⟩, rfl, rfl⟩
        · rintro ⟨a₀, ha₀, b, ⟨hba, hb⟩, rfl, rfl⟩
          exact ⟨ha₀, hb, hba.symm⟩
      rw [hoff, sum_biUnion]
      · refine sum_congr rfl fun a _ => ?_
        rw [sum_image]
        intro x _ y _ h; exact congrArg Prod.snd h
      · intro a₁ _ a₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        simp only [mem_image, mem_erase] at hz₁ hz₂
        obtain ⟨_, _, rfl⟩ := hz₁
        obtain ⟨_, _, heq⟩ := hz₂
        exact hne (congrArg Prod.fst heq).symm
    have hrhs :
        ∑ s : Tabloid n ℓ sizes, f s *
          ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = j),
            ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = i), f (swapTab s a a') =
        ∑ q ∈ (univ : Finset (Tabloid n ℓ sizes)).sigma
            (fun s => (univ.filter (fun x : Fin n => s.1 x = j)) ×ˢ
              (univ.filter (fun x : Fin n => s.1 x = i))),
          f q.1 * f (swapTab q.1 q.2.1 q.2.2) := by
      trans ∑ s : Tabloid n ℓ sizes,
          ∑ q ∈ (univ.filter (fun x : Fin n => s.1 x = j)) ×ˢ (univ.filter (fun x : Fin n => s.1 x = i)),
            f s * f (swapTab s q.1 q.2)
      swap
      · exact (Finset.sum_sigma' (univ : Finset (Tabloid n ℓ sizes))
          (fun s => (univ.filter (fun x : Fin n => s.1 x = j)) ×ˢ (univ.filter (fun x : Fin n => s.1 x = i)))
          (fun s q => f s * f (swapTab s q.1 q.2)))
      refine sum_congr rfl fun s _ => ?_
      rw [sum_product, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p hp => by
      have hp' := mem_offDiag.mp (mem_sigma.mp hp).2
      have ha : p.1.1 p.2.1 = i := (mem_filter.mp hp'.1).2
      exact ⟨moveTab hij hj p.1 p.2.1 ha, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := mem_offDiag.mp (mem_sigma.mp hp).2
      have ha : p.1.1 p.2.1 = i := (mem_filter.mp hp'.1).2
      have ha' : p.1.1 p.2.2 = i := (mem_filter.mp hp'.2.1).2
      have hne : p.2.1 ≠ p.2.2 := hp'.2.2
      simp only [mem_sigma, mem_univ, mem_product, mem_filter, true_and]
      refine ⟨?_, ?_⟩
      · change Function.update p.1.1 p.2.1 j p.2.1 = j; simp
      · change Function.update p.1.1 p.2.1 j p.2.2 = i
        simp [Function.update, hne.symm, ha']
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := mem_offDiag.mp (mem_sigma.mp hp₁).2
      have hp₂' := mem_offDiag.mp (mem_sigma.mp hp₂).2
      have ha₁ : p₁.1.1 p₁.2.1 = i := (mem_filter.mp hp₁'.1).2
      have ha₂ : p₂.1.1 p₂.2.1 = i := (mem_filter.mp hp₂'.1).2
      rcases p₁ with ⟨t₁, a₁, b₁⟩
      rcases p₂ with ⟨t₂, a₂, b₂⟩
      dsimp only at heq ha₁ ha₂
      have hab : (a₁, b₁) = (a₂, b₂) := congrArg Sigma.snd heq
      have hae : a₁ = a₂ := congrArg Prod.fst hab
      have hbe : b₁ = b₂ := congrArg Prod.snd hab
      subst hae; subst hbe
      have ht : t₁ = t₂ := by
        apply Subtype.ext; funext x
        have hfun : ∀ y, Function.update t₁.1 a₁ j y = Function.update t₂.1 a₁ j y :=
          fun y => congrFun (congrArg Subtype.val (congrArg Sigma.fst heq)) y
        by_cases hx : x = a₁
        · subst hx; exact ha₁.trans ha₂.symm
        · simpa [Function.update, hx] using hfun x
      subst ht; rfl
    · intro q hq
      simp only [mem_sigma, mem_univ, mem_product, mem_filter, true_and] at hq
      obtain ⟨hb, ha'⟩ := hq
      have hne : q.2.1 ≠ q.2.2 := fun h => hij (ha'.symm.trans (h ▸ hb))
      refine ⟨⟨moveBack hij q.1 q.2.1 hb, q.2⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_univ, mem_offDiag, mem_filter, true_and]
        refine ⟨?_, ?_, hne⟩
        · change Function.update q.1.1 q.2.1 i q.2.1 = i; simp
        · change Function.update q.1.1 q.2.1 i q.2.2 = i
          simp [Function.update, hne.symm, ha']
      · apply Sigma.ext
        · apply Subtype.ext; funext x
          change Function.update (Function.update q.1.1 q.2.1 i) q.2.1 j x = q.1.1 x
          by_cases hx : x = q.2.1 <;> simp [Function.update, hx, hb]
        · rfl
    · intro p hp
      have hp' := mem_offDiag.mp (mem_sigma.mp hp).2
      have ha : p.1.1 p.2.1 = i := (mem_filter.mp hp'.1).2
      have ha' : p.1.1 p.2.2 = i := (mem_filter.mp hp'.2.1).2
      have hne : p.2.1 ≠ p.2.2 := hp'.2.2
      simp only [ha, ha', ↓reduceDIte]
      congr 1; congr 1
      apply Subtype.ext; funext x
      change Function.update p.1.1 p.2.2 j x = Function.update p.1.1 p.2.1 j (Equiv.swap p.2.1 p.2.2 x)
      by_cases hx1 : x = p.2.1
      · subst hx1
        rw [Equiv.swap_apply_left, Function.update_of_ne hne, Function.update_of_ne hne.symm, ha, ha']
      · by_cases hx2 : x = p.2.2
        · subst hx2
          rw [Equiv.swap_apply_right, Function.update_self, Function.update_self]
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Function.update_of_ne hx2, Function.update_of_ne hx1]

private lemma tabloid_tiling_eq {n ℓ : ℕ} {sizes : Fin ℓ → ℕ}
    (s₀ s : Tabloid n ℓ sizes) (Y : Finset (SymmetricGroup n))
    (huniq : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) :
    let ν : Tabloid n ℓ sizes → ℕ :=
      fun u => (Y.filter (fun y => (fun x => s₀.1 (y⁻¹ x)) = u.1)).card
    (1 + ∑ i : Fin ℓ, sizes i * (sizes i - 1) / 2) * ν s +
      ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 < p.2),
        ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
          ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), ν (swapTab s a a') =
    ∏ i : Fin ℓ, (sizes i).factorial := by
  intro ν
  set T : Finset (SymmetricGroup n) :=
    univ.filter (fun t => t ∈ insert (1 : SymmetricGroup n) (transpositions n))
  have hcard_g :
      ((univ : Finset (SymmetricGroup n)).filter (fun g => (fun x => s₀.1 (g⁻¹ x)) = s.1)).card =
      ∑ t ∈ T, (Y.filter (fun y => (fun x => s₀.1 ((t * y)⁻¹ x)) = s.1)).card := by
    have hbij : ((univ : Finset (SymmetricGroup n)).filter (fun g => (fun x => s₀.1 (g⁻¹ x)) = s.1)).card =
        ((T ×ˢ Y).filter (fun ty => (fun x => s₀.1 ((ty.1 * ty.2)⁻¹ x)) = s.1)).card := by
      refine Finset.card_bij (fun g _ => (huniq g).choose) ?_ ?_ ?_
      · intro g hg
        have hs := (huniq g).choose_spec.1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs.1⟩, hs.2.1⟩, ?_⟩
        rw [hs.2.2]
        exact (mem_filter.mp hg).2
      · intro g₁ _ g₂ _ heq
        have h1 := (huniq g₁).choose_spec.1.2.2
        have h2 := (huniq g₂).choose_spec.1.2.2
        rw [← h1, ← h2, heq]
      · intro ty hty
        have hmem := mem_filter.mp hty
        have hprod := mem_product.mp hmem.1
        refine ⟨ty.1 * ty.2, mem_filter.mpr ⟨mem_univ _, hmem.2⟩, ?_⟩
        exact ((huniq (ty.1 * ty.2)).choose_spec.2 ty
          ⟨(mem_filter.mp hprod.1).2, hprod.2, rfl⟩).symm
    rw [hbij]
    have : ((T ×ˢ Y).filter (fun ty => (fun x => s₀.1 ((ty.1 * ty.2)⁻¹ x)) = s.1)).card =
        ∑ t ∈ T, (Y.filter (fun y => (fun x => s₀.1 ((t * y)⁻¹ x)) = s.1)).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun t _ => by rw [card_filter]
    exact this
  rw [card_perm_map_tabloid s₀ s] at hcard_g
  rw [hcard_g]
  -- Split T into {1} and transpositions
  have h1mem : (1 : SymmetricGroup n) ∈ T := mem_filter.mpr ⟨mem_univ _, Set.mem_insert _ _⟩
  rw [← add_sum_erase _ _ h1mem]
  have h1term : (Y.filter (fun y => (fun x => s₀.1 (((1 : SymmetricGroup n) * y)⁻¹ x)) = s.1)).card = ν s := by
    simp [ν]
  rw [h1term]
  -- Express T.erase 1 as image of ordered pairs a < b under Equiv.swap
  set P : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)
  have hTerase : T.erase 1 = P.image (fun p => Equiv.swap p.1 p.2) := by
    ext t
    simp only [mem_erase, T, mem_filter, mem_univ, true_and, Set.mem_insert_iff,
      mem_image, P]
    constructor
    · rintro ⟨hne, rfl | ⟨i, j, hij, rfl⟩⟩
      · exact absurd rfl hne
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨(i, j), hlt, rfl⟩
        · exact ⟨(j, i), hgt, Equiv.swap_comm j i⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨?_, Or.inr ⟨a, b, ne_of_lt hab, rfl⟩⟩
      intro h
      have := congrArg (fun p : SymmetricGroup n => p a) h
      simp at this
      exact (ne_of_lt hab) this.symm
  have hinj : Set.InjOn (fun p : Fin n × Fin n => Equiv.swap p.1 p.2) (P : Set (Fin n × Fin n)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 < p₁.2 := (mem_filter.mp hp₁).2
    have h2 : p₂.1 < p₂.2 := (mem_filter.mp hp₂).2
    have ha := congrArg (fun f : SymmetricGroup n => f p₁.1) heq
    have hb := congrArg (fun f : SymmetricGroup n => f p₁.2) heq
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at ha hb
    by_cases h11 : p₁.1 = p₂.1
    · by_cases h22 : p₁.2 = p₂.2
      · exact Prod.ext h11 h22
      · exfalso
        have hne1 : p₁.2 ≠ p₂.1 := h11 ▸ ne_of_gt h1
        rw [Equiv.swap_apply_of_ne_of_ne hne1 h22] at hb
        exact ne_of_lt h1 hb
    · by_cases h12 : p₁.1 = p₂.2
      · exfalso
        rw [h12, Equiv.swap_apply_right] at ha
        omega
      · exfalso
        rw [Equiv.swap_apply_of_ne_of_ne h11 h12] at ha
        exact ne_of_lt h1 ha.symm
  rw [hTerase, sum_image hinj]
  have hswap_term : ∀ p : Fin n × Fin n,
      (Y.filter (fun y => (fun x => s₀.1 ((Equiv.swap p.1 p.2 * y)⁻¹ x)) = s.1)).card =
      ν (swapTab s p.1 p.2) := by
    intro p
    congr 1; ext y; simp only [mem_filter]
    constructor <;> rintro ⟨hy, h⟩ <;> refine ⟨hy, ?_⟩
    · funext x
      have := congrFun h (Equiv.swap p.1 p.2 x)
      simpa [swapTab, mul_inv_rev, Equiv.Perm.mul_apply] using this
    · funext x
      have := congrFun h (Equiv.swap p.1 p.2 x)
      simpa [swapTab, mul_inv_rev, Equiv.Perm.mul_apply] using this
  simp_rw [hswap_term]
  -- Split P into same-color pairs and different-color pairs
  have hPsplit :
      ∑ p ∈ P, ν (swapTab s p.1 p.2) =
      ∑ p ∈ P.filter (fun p => s.1 p.1 = s.1 p.2), ν (swapTab s p.1 p.2) +
      ∑ p ∈ P.filter (fun p => s.1 p.1 ≠ s.1 p.2), ν (swapTab s p.1 p.2) :=
    (sum_filter_add_sum_filter_not P (fun p => s.1 p.1 = s.1 p.2) _).symm
  rw [hPsplit]
  -- Same-color pairs give (∑ i, C(sizes i, 2)) * ν s
  have hsame :
      ∑ p ∈ P.filter (fun p => s.1 p.1 = s.1 p.2), ν (swapTab s p.1 p.2) =
      (∑ i : Fin ℓ, sizes i * (sizes i - 1) / 2) * ν s := by
    have hfix : ∀ p ∈ P.filter (fun p => s.1 p.1 = s.1 p.2), swapTab s p.1 p.2 = s := by
      intro p hp
      have he : s.1 p.1 = s.1 p.2 := (mem_filter.mp hp).2
      apply Subtype.ext; funext x
      change s.1 (Equiv.swap p.1 p.2 x) = s.1 x
      by_cases hx1 : x = p.1
      · subst hx1; simp [he]
      · by_cases hx2 : x = p.2
        · subst hx2; simp [he]
        · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    rw [sum_congr rfl (fun p hp => by rw [hfix p hp]), sum_const, smul_eq_mul]
    congr 1
    -- Count same-color ordered pairs a < b
    have hpart : (P.filter (fun p => s.1 p.1 = s.1 p.2)).card =
        ∑ i : Fin ℓ, ((univ.filter (fun x : Fin n => s.1 x = i)).powersetCard 2).card := by
      rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n => s.1 p.1)
        (t := (univ : Finset (Fin ℓ))) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun i _ => ?_
      rw [← card_eq_sum_ones]
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hp' := mem_filter.mp hp
        have h1 := mem_filter.mp hp'.1
        have hlt := (mem_filter.mp h1.1).2
        refine mem_powersetCard.mpr ⟨?_, card_pair (ne_of_lt hlt)⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hp'.2⟩
        · exact mem_filter.mpr ⟨mem_univ _, h1.2.symm.trans hp'.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt1 : p₁.1 < p₁.2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp₁).1).1).2
        have hlt2 : p₂.1 < p₂.2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).2
        have ha : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← heq]; simp
        have hb : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2
        · exfalso; exact ne_of_lt hlt1 (h1.trans h2.symm)
        · exact Prod.ext h1 h2
        · exfalso; omega
        · exfalso; exact ne_of_lt hlt1 (h1.trans h2.symm)
      · intro S hS
        obtain ⟨hsub, hcard2⟩ := mem_powersetCard.mp hS
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard2
        have hx : s.1 x = i := (mem_filter.mp (hsub (by simp))).2
        have hy : s.1 y = i := (mem_filter.mp (hsub (by simp))).2
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt⟩,
            hx.trans hy.symm⟩, hx⟩, rfl⟩
        · exact ⟨(y, x), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgt⟩,
            hy.trans hx.symm⟩, hy⟩, pair_comm y x⟩
    rw [hpart]
    refine sum_congr rfl fun i _ => ?_
    rw [card_powersetCard, s.2 i, Nat.choose_two_right]
  -- Different-color pairs match ∑_{i<j} ∑_{s a = j} ∑_{s a' = i} ν (swapTab s a a')
  have hdiff :
      ∑ p ∈ P.filter (fun p => s.1 p.1 ≠ s.1 p.2), ν (swapTab s p.1 p.2) =
      ∑ c ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun c => c.1 < c.2),
        ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = c.2),
          ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = c.1), ν (swapTab s a a') := by
    have hrhs :
        ∑ c ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun c => c.1 < c.2),
          ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = c.2),
            ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = c.1), ν (swapTab s a a') =
        ∑ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => s.1 q.1 < s.1 q.2),
          ν (swapTab s q.1 q.2) := by
      have h1 :
          ∑ c ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun c => c.1 < c.2),
            ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = c.2),
              ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = c.1), ν (swapTab s a a') =
          ∑ c ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun c => c.1 < c.2),
            ∑ q ∈ (univ.filter (fun x : Fin n => s.1 x = c.1)) ×ˢ
              (univ.filter (fun x : Fin n => s.1 x = c.2)), ν (swapTab s q.1 q.2) := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_product_right]
        refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
        congr 1; apply Subtype.ext; funext x; change s.1 (Equiv.swap a a' x) = s.1 (Equiv.swap a' a x)
        rw [Equiv.swap_comm]
      rw [h1, sum_sigma']
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hc := (mem_filter.mp (mem_sigma.mp hp).1).2
        have hq := mem_product.mp (mem_sigma.mp hp).2
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq.1).2.symm ▸ (mem_filter.mp hq.2).2.symm ▸ hc⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases p₁ with ⟨c₁, q₁⟩
        rcases p₂ with ⟨c₂, q₂⟩
        dsimp only at heq; subst heq
        have hq₁ := mem_product.mp (mem_sigma.mp hp₁).2
        have hq₂ := mem_product.mp (mem_sigma.mp hp₂).2
        have hc : c₁ = c₂ := Prod.ext
          ((mem_filter.mp hq₁.1).2.symm.trans (mem_filter.mp hq₂.1).2)
          ((mem_filter.mp hq₁.2).2.symm.trans (mem_filter.mp hq₂.2).2)
        subst hc; rfl
      · intro q hq
        have hlt := (mem_filter.mp hq).2
        exact ⟨⟨(s.1 q.1, s.1 q.2), q⟩,
          mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt⟩,
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩,
          rfl⟩
      · intro _ _; rfl
    rw [hrhs]
    refine Finset.sum_bij (fun p _ => if s.1 p.1 < s.1 p.2 then p else (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      have hne : s.1 p.1 ≠ s.1 p.2 := (mem_filter.mp hp).2
      by_cases hlt : s.1 p.1 < s.1 p.2
      · simp [hlt]
      · have hgt : s.1 p.2 < s.1 p.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        simp [hlt, hgt]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := mem_filter.mp hp₁
      have hp₂' := mem_filter.mp hp₂
      have h1 : p₁.1 < p₁.2 := (mem_filter.mp hp₁'.1).2
      have h2 : p₂.1 < p₂.2 := (mem_filter.mp hp₂'.1).2
      by_cases c1 : s.1 p₁.1 < s.1 p₁.2 <;> by_cases c2 : s.1 p₂.1 < s.1 p₂.2
      · simpa [c1, c2] using heq
      · simp only [c1, c2, ↓reduceIte] at heq
        have ha : p₁.1 = p₂.2 := congrArg Prod.fst heq
        have hb : p₁.2 = p₂.1 := congrArg Prod.snd heq
        exfalso; exact not_lt_of_gt h2 (by rw [← ha, ← hb]; exact h1)
      · simp only [c1, c2, ↓reduceIte] at heq
        have ha : p₁.2 = p₂.1 := congrArg Prod.fst heq
        have hb : p₁.1 = p₂.2 := congrArg Prod.snd heq
        exfalso; exact not_lt_of_gt h2 (by rw [← ha, ← hb]; exact h1)
      · simp only [c1, c2, ↓reduceIte] at heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq
      have hlt : s.1 q.1 < s.1 q.2 := (mem_filter.mp hq).2
      have hne : q.1 ≠ q.2 := fun h => ne_of_lt hlt (by rw [h])
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hab⟩, ne_of_lt hlt⟩, by simp [hlt]⟩
      · exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hba⟩, ne_of_gt hlt⟩,
          by simp [not_lt_of_gt hlt]⟩
    · intro p _
      by_cases hlt : s.1 p.1 < s.1 p.2
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        congr 1; apply Subtype.ext; funext x; change s.1 (Equiv.swap p.1 p.2 x) = s.1 (Equiv.swap p.2 p.1 x)
        rw [Equiv.swap_comm]
  rw [hsame, hdiff]
  ring

private lemma sizes_sum_eq_d {n ℓ : ℕ} (sizes : Fin ℓ → ℕ) (hsum : ∑ i : Fin ℓ, sizes i = n) :
    (1 + ∑ i : Fin ℓ, sizes i * (sizes i - 1) / 2) +
      ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 < p.2),
        sizes p.2 * sizes p.1 =
    n * (n - 1) / 2 + 1 := by
  have hsq : ∑ i : Fin ℓ, sizes i * sizes i +
      2 * ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 < p.2),
        sizes p.2 * sizes p.1 = n * n := by
    have hmul : (∑ i : Fin ℓ, sizes i) * (∑ j : Fin ℓ, sizes j) = n * n := by rw [hsum]
    rw [← hmul, sum_mul_sum, ← sum_product', univ_product_univ]
    have hsplit :
        ∑ p : Fin ℓ × Fin ℓ, sizes p.1 * sizes p.2 =
        ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 = p.2), sizes p.1 * sizes p.2 +
        ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 < p.2), sizes p.1 * sizes p.2 +
        ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.2 < p.1), sizes p.1 * sizes p.2 := by
      have h1 := (sum_filter_add_sum_filter_not (univ : Finset (Fin ℓ × Fin ℓ))
        (fun p => p.1 = p.2) (fun p => sizes p.1 * sizes p.2)).symm
      rw [h1, add_assoc]
      congr 1
      have h2 := (sum_filter_add_sum_filter_not
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => ¬ p.1 = p.2))
        (fun p => p.1 < p.2) (fun p => sizes p.1 * sizes p.2)).symm
      rw [h2, filter_filter, filter_filter]
      congr 1
      · refine sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
      · refine sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hne, hnlt⟩; exact lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne)
        · intro hgt; exact ⟨ne_of_gt hgt, not_lt_of_gt hgt⟩
    rw [hsplit]
    have hdiag : ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 = p.2),
        sizes p.1 * sizes p.2 = ∑ i : Fin ℓ, sizes i * sizes i := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq (((mem_filter.mp hp₁).2.symm.trans heq).trans (mem_filter.mp hp₂).2)
      · intro i _; exact ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      · intro p hp; rw [(mem_filter.mp hp).2]
    have hsym : ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.2 < p.1),
        sizes p.1 * sizes p.2 =
        ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 < p.2),
          sizes p.2 * sizes p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro q hq; exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩, rfl⟩
      · intro _ _; rfl
    have hcomm : ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 < p.2),
        sizes p.1 * sizes p.2 =
        ∑ p ∈ (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 < p.2),
          sizes p.2 * sizes p.1 :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hdiag, hsym, hcomm]; ring
  have h2eq : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1) := fun m => by
    have hev : Even (m * (m - 1)) := Nat.even_mul_pred_self m
    exact Nat.two_mul_div_two_of_even hev
  have hsum_pair : 2 * ∑ i : Fin ℓ, sizes i * (sizes i - 1) / 2 =
      ∑ i : Fin ℓ, sizes i * sizes i - n := by
    rw [mul_sum]
    have hsub : ∀ i : Fin ℓ, sizes i * (sizes i - 1) + sizes i = sizes i * sizes i := fun i => by
      rcases Nat.eq_zero_or_pos (sizes i) with h | h
      · simp [h]
      · rw [Nat.mul_sub_left_distrib, mul_one]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ h)
    have htot : ∑ i : Fin ℓ, 2 * (sizes i * (sizes i - 1) / 2) + n =
        ∑ i : Fin ℓ, sizes i * sizes i := by
      rw [← hsum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => by rw [h2eq (sizes i), hsub i]
    omega
  have hn_eq : n * (n - 1) = n * n - n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [Nat.mul_sub_left_distrib, mul_one]
  have hn2 := h2eq n
  have hn_le : n ≤ n * n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  have hs_le : n ≤ ∑ i : Fin ℓ, sizes i * sizes i := by
    rw [← hsum]
    refine sum_le_sum fun i _ => ?_
    rcases Nat.eq_zero_or_pos (sizes i) with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  omega

/-- **Fang–Xia Corollary 1.5**: for any tiling `(insert 1 (transpositions n), Y)` of `S_n`
and any tuple `sizes : Fin ℓ → ℕ` summing to `n` with nonnegative content sum
`∑ j, sizes j * (sizes j - 2j - 1) ≥ 0` (written without subtraction on `ℕ`),
`n * (n - 1) / 2 + 1` divides `∏ j, (sizes j)!`. -/
private theorem dvd_prod_fact {n ℓ : ℕ} (sizes : Fin ℓ → ℕ) (hsum : ∑ i : Fin ℓ, sizes i = n)
    (hcontent : 2 * ∑ j : Fin ℓ, j.val * sizes j ≤ ∑ i : Fin ℓ, sizes i * (sizes i - 1))
    (Y : Set (SymmetricGroup n))
    (huniq : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) :
    (n * (n - 1) / 2 + 1) ∣ ∏ i : Fin ℓ, (sizes i).factorial := by
  let Yf : Finset (SymmetricGroup n) := univ.filter (fun y => y ∈ Y)
  have huniq' : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Yf ∧ ty.1 * ty.2 = g := by
    intro g; simpa [Yf] using huniq g
  obtain ⟨s₀⟩ := exists_tabloid sizes hsum
  let d : ℕ := n * (n - 1) / 2 + 1
  let c : ℕ := ∏ i : Fin ℓ, (sizes i).factorial
  let α : ℕ := 1 + ∑ i : Fin ℓ, sizes i * (sizes i - 1) / 2
  let ν : Tabloid n ℓ sizes → ℕ :=
    fun u => (Yf.filter (fun y => (fun x => s₀.1 (y⁻¹ x)) = u.1)).card
  let f : Tabloid n ℓ sizes → ℝ := fun u => (d : ℝ) * (ν u : ℝ) - (c : ℝ)
  set Pℓ : Finset (Fin ℓ × Fin ℓ) := univ.filter (fun p => p.1 < p.2)
  have hd_eq : α + ∑ p ∈ Pℓ, sizes p.2 * sizes p.1 = d := sizes_sum_eq_d sizes hsum
  have hf_eq : ∀ s : Tabloid n ℓ sizes,
      (α : ℝ) * f s +
        ∑ p ∈ Pℓ, ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
          ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), f (swapTab s a a') = 0 := by
    intro s
    have ht := tabloid_tiling_eq s₀ s Yf huniq'
    have htR : (α : ℝ) * (ν s : ℝ) +
        ∑ p ∈ Pℓ, ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
          ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), (ν (swapTab s a a') : ℝ) =
        (c : ℝ) := by exact_mod_cast ht
    have hconst : ∑ p ∈ Pℓ, ∑ _a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
        ∑ _a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), (c : ℝ) =
        (∑ p ∈ Pℓ, (sizes p.2 * sizes p.1 : ℝ)) * (c : ℝ) := by
      rw [sum_mul]
      refine sum_congr rfl fun p _ => ?_
      simp [sum_const, nsmul_eq_mul, s.2 p.1, s.2 p.2, mul_assoc]
    have hdR : (α : ℝ) + ∑ p ∈ Pℓ, (sizes p.2 * sizes p.1 : ℝ) = (d : ℝ) := by
      exact_mod_cast hd_eq
    dsimp [f]
    simp_rw [mul_sub, sum_sub_distrib, ← mul_sum]
    have hmul_d : (α : ℝ) * ((d : ℝ) * (ν s : ℝ)) +
        (d : ℝ) * ∑ p ∈ Pℓ, ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
          ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), (ν (swapTab s a a') : ℝ) =
        (d : ℝ) * (c : ℝ) := by
      have := congrArg (fun x : ℝ => (d : ℝ) * x) htR
      ring_nf at this ⊢; linarith
    have hconst_d : (α : ℝ) * (c : ℝ) +
        (∑ p ∈ Pℓ, (sizes p.2 * sizes p.1 : ℝ)) * (c : ℝ) = (d : ℝ) * (c : ℝ) := by
      nlinarith [hdR]
    linarith [hmul_d, hconst, hconst_d]
  have hzero_sum : ∑ s : Tabloid n ℓ sizes, f s *
      ((α : ℝ) * f s +
        ∑ p ∈ Pℓ, ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
          ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), f (swapTab s a a')) = 0 :=
    sum_eq_zero fun s _ => by rw [hf_eq s, mul_zero]
  have henergy : ∑ p ∈ Pℓ,
      (if hj : 0 < sizes p.2 then
        if hlt : p.1 < p.2 then
          ∑ t : Tabloid n ℓ (shiftSizes sizes p.1 p.2),
            (∑ a ∈ univ.filter (fun x : Fin n => t.1 x = p.1),
              if h : t.1 a = p.1 then f (moveTab (ne_of_lt hlt) hj t a h) else 0) ^ 2
        else 0
       else 0) =
      (∑ j : Fin ℓ, (j.val : ℝ) * (sizes j : ℝ)) * ∑ s : Tabloid n ℓ sizes, f s ^ 2 +
      ∑ s : Tabloid n ℓ sizes, f s *
        ∑ p ∈ Pℓ, ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
          ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), f (swapTab s a a') := by
    -- Avoid dependent proof inside if by rewriting with sum_congr on Pℓ
    calc ∑ p ∈ Pℓ, _
        = ∑ p ∈ Pℓ, ((sizes p.2 : ℝ) * ∑ s : Tabloid n ℓ sizes, f s ^ 2 +
            ∑ s : Tabloid n ℓ sizes, f s *
              ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
                ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), f (swapTab s a a')) := by
          refine sum_congr rfl fun p hp => ?_
          have hlt : p.1 < p.2 := (mem_filter.mp hp).2
          by_cases hj : 0 < sizes p.2
          · rw [dif_pos hj, dif_pos hlt]
            exact move_energy_pair (ne_of_lt hlt) hj f
          · rw [dif_neg hj]
            have hz : sizes p.2 = 0 := by omega
            have hemp : ∀ s : Tabloid n ℓ sizes, univ.filter (fun x : Fin n => s.1 x = p.2) = ∅ :=
              fun s => card_eq_zero.mp (by rw [s.2 p.2, hz])
            simp [hz, hemp]
      _ = (∑ p ∈ Pℓ, (sizes p.2 : ℝ)) * ∑ s : Tabloid n ℓ sizes, f s ^ 2 +
          ∑ s : Tabloid n ℓ sizes, f s *
            ∑ p ∈ Pℓ, ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
              ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), f (swapTab s a a') := by
          rw [sum_add_distrib, ← sum_mul, sum_comm]
          congr 1
          refine sum_congr rfl fun s _ => by rw [mul_sum]
      _ = _ := by
          congr 2
          rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := (univ : Finset (Fin ℓ)))
            (fun _ _ => mem_univ _)]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul]
          congr 1
          have hcnt : (Pℓ.filter (fun p => p.2 = j)).card = j.val := by
            have hbij : (Pℓ.filter (fun p => p.2 = j)).card = (Finset.range j.val).card := by
              refine Finset.card_bij (fun p _ => p.1.val) ?_ ?_ ?_
              · intro p hp
                have h1 := mem_filter.mp hp
                have hlt := (mem_filter.mp h1.1).2
                rw [h1.2] at hlt
                exact mem_range.mpr hlt
              · intro p₁ hp₁ p₂ hp₂ heq
                exact Prod.ext (Fin.ext heq) ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm)
              · intro k hk
                have hk' := mem_range.mp hk
                exact ⟨(⟨k, lt_trans hk' j.2⟩, j),
                  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩, rfl⟩
            rw [hbij, card_range]
          exact_mod_cast hcnt
  have hE_nn : 0 ≤ ∑ p ∈ Pℓ,
      (if hj : 0 < sizes p.2 then
        if hlt : p.1 < p.2 then
          ∑ t : Tabloid n ℓ (shiftSizes sizes p.1 p.2),
            (∑ a ∈ univ.filter (fun x : Fin n => t.1 x = p.1),
              if h : t.1 a = p.1 then f (moveTab (ne_of_lt hlt) hj t a h) else 0) ^ 2
        else 0
       else 0) := by
    refine sum_nonneg fun p _ => ?_
    split_ifs
    · exact sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
    · exact le_rfl
  have hexpand : ∑ s : Tabloid n ℓ sizes, f s *
      ((α : ℝ) * f s +
        ∑ p ∈ Pℓ, ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
          ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), f (swapTab s a a')) =
      (α : ℝ) * ∑ s : Tabloid n ℓ sizes, f s ^ 2 +
      ∑ s : Tabloid n ℓ sizes, f s *
        ∑ p ∈ Pℓ, ∑ a ∈ univ.filter (fun x : Fin n => s.1 x = p.2),
          ∑ a' ∈ univ.filter (fun x : Fin n => s.1 x = p.1), f (swapTab s a a') := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => by ring
  have hpos_id :
      ((α : ℝ) - ∑ j : Fin ℓ, (j.val : ℝ) * (sizes j : ℝ)) *
        ∑ s : Tabloid n ℓ sizes, f s ^ 2 +
      ∑ p ∈ Pℓ,
        (if hj : 0 < sizes p.2 then
          if hlt : p.1 < p.2 then
            ∑ t : Tabloid n ℓ (shiftSizes sizes p.1 p.2),
              (∑ a ∈ univ.filter (fun x : Fin n => t.1 x = p.1),
                if h : t.1 a = p.1 then f (moveTab (ne_of_lt hlt) hj t a h) else 0) ^ 2
          else 0
         else 0) = 0 := by
    linarith [hzero_sum, hexpand, henergy]
  have hS_nn : 0 ≤ ∑ s : Tabloid n ℓ sizes, f s ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcoeff_pos : 0 < (α : ℝ) - ∑ j : Fin ℓ, (j.val : ℝ) * (sizes j : ℝ) := by
    have hα : ∑ i : Fin ℓ, sizes i * (sizes i - 1) =
        2 * ∑ i : Fin ℓ, sizes i * (sizes i - 1) / 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => (Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self _)).symm
    have hle : ∑ j : Fin ℓ, j.val * sizes j ≤ ∑ i : Fin ℓ, sizes i * (sizes i - 1) / 2 := by
      omega
    have hleR : ((∑ j : Fin ℓ, j.val * sizes j : ℕ) : ℝ) ≤
        ((∑ i : Fin ℓ, sizes i * (sizes i - 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    dsimp [α]; push_cast at hleR ⊢; linarith
  have hS_zero : ∑ s : Tabloid n ℓ sizes, f s ^ 2 = 0 := by nlinarith
  have hfs₀_sq : f s₀ ^ 2 = 0 := by
    have hle := single_le_sum (fun s _ => sq_nonneg (f s)) (mem_univ s₀)
    linarith [sq_nonneg (f s₀), hS_zero, hle]
  have hfs₀ : f s₀ = 0 := eq_zero_of_pow_eq_zero hfs₀_sq
  have hdvdR : (d : ℝ) * (ν s₀ : ℝ) = (c : ℝ) := by dsimp [f] at hfs₀; linarith
  have hdvdN : d * ν s₀ = c := by exact_mod_cast hdvdR
  exact ⟨ν s₀, hdvdN.symm⟩

/-- **Fang–Xia Corollary 3.4 (strengthened Rothaus–Thompson)**:
if `(insert 1 (transpositions n), Y)` tiles `S_n`, then every prime divisor `p` of
`n * (n - 1) / 2 + 1` satisfies `(p - 1)^2 < n`. -/
private theorem no_large_prime_divisor {n : ℕ}
    (Y : Set (SymmetricGroup n))
    (huniq : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g)
    {p : ℕ} (hp : p.Prime) (hpd : p ∣ n * (n - 1) / 2 + 1) :
    (p - 1) ^ 2 < n := by
  by_contra hle
  push Not at hle
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : 0 < p - 1 := by omega
  let q : ℕ := n / (p - 1)
  let r : ℕ := n % (p - 1)
  have hqr : (p - 1) * q + r = n := Nat.div_add_mod n (p - 1)
  have hr_lt : r < p - 1 := Nat.mod_lt n hp1_pos
  have hq_le : q ≤ p - 1 := by
    have : (p - 1) * q ≤ (p - 1) * (p - 1) := by
      rw [← sq]; omega
    exact Nat.le_of_mul_le_mul_left this hp1_pos
  let sizes : Fin (q + 1) → ℕ := fun i => if i.val < q then p - 1 else r
  have hsum : ∑ i : Fin (q + 1), sizes i = n := by
    rw [Fin.sum_univ_castSucc]
    have hfirst : ∑ i : Fin q, sizes i.castSucc = q * (p - 1) := by
      have : ∀ i : Fin q, sizes i.castSucc = p - 1 := fun i => by simp [sizes, i.2]
      simp [this]
    have hlast : sizes (Fin.last q) = r := by simp [sizes]
    rw [hfirst, hlast]; linarith
  have hcontent : 2 * ∑ j : Fin (q + 1), j.val * sizes j ≤ ∑ i : Fin (q + 1), sizes i * (sizes i - 1) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hf1 : ∑ j : Fin q, (j.castSucc : Fin (q + 1)).val * sizes j.castSucc =
        (p - 1) * (q * (q - 1) / 2) := by
      have hsub : ∀ j : Fin q, (j.castSucc : Fin (q + 1)).val * sizes j.castSucc = j.val * (p - 1) :=
        fun j => by simp [sizes, j.2]
      simp_rw [hsub, ← sum_mul, Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id]
      ring
    have hf2 : ∑ i : Fin q, sizes i.castSucc * (sizes i.castSucc - 1) =
        q * ((p - 1) * (p - 2)) := by
      have hsub : ∀ i : Fin q, sizes i.castSucc * (sizes i.castSucc - 1) = (p - 1) * (p - 2) :=
        fun i => by simp [sizes, i.2]; omega
      simp [hsub]
    have hl1 : (Fin.last q).val * sizes (Fin.last q) = q * r := by simp [sizes]
    have hl2 : sizes (Fin.last q) * (sizes (Fin.last q) - 1) = r * (r - 1) := by simp [sizes]
    rw [hf1, hf2, hl1, hl2]
    have hq2 : 2 * (q * (q - 1) / 2) = q * (q - 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self q)
    have hq2Z : (2 * (q * (q - 1) / 2) : ℕ) = q * (q - 1) := hq2
    have hq_sub : ((q * (q - 1) : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqp
      · simp [hq0]
      · rw [Nat.cast_mul, Nat.cast_sub hqp]; push_cast; rfl
    have hr_sub : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrp
      · simp [hr0]
      · rw [Nat.cast_mul, Nat.cast_sub hrp]; push_cast; rfl
    have hp1Z : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega)
    have hp2Z : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := Nat.cast_sub (by omega)
    have h1_c : ((2 * ((p - 1) * (q * (q - 1) / 2) + q * r) : ℕ) : ℤ) =
        ((p : ℤ) - 1) * (q : ℤ) * ((q : ℤ) - 1) + 2 * (q : ℤ) * (r : ℤ) := by
      have hnat : 2 * ((p - 1) * (q * (q - 1) / 2) + q * r) =
          (p - 1) * (q * (q - 1)) + 2 * q * r := by
        calc 2 * ((p - 1) * (q * (q - 1) / 2) + q * r)
            = (p - 1) * (2 * (q * (q - 1) / 2)) + 2 * q * r := by ring
          _ = (p - 1) * (q * (q - 1)) + 2 * q * r := by rw [hq2Z]
      rw [hnat, Nat.cast_add, Nat.cast_mul, hp1Z, hq_sub]; push_cast; ring
    have h2_c : ((q * ((p - 1) * (p - 2)) + r * (r - 1) : ℕ) : ℤ) =
        (q : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 2) + (r : ℤ) * ((r : ℤ) - 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hp1Z, hp2Z, hr_sub]; ring
    suffices hZ : (0 : ℤ) ≤
        ((q : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 1 - (q : ℤ)) +
          ((r : ℤ) * ((r : ℤ) - 2 * (q : ℤ) - 1))) by
      have hcast : ((2 * ((p - 1) * (q * (q - 1) / 2) + q * r) : ℕ) : ℤ) ≤
          ((q * ((p - 1) * (p - 2)) + r * (r - 1) : ℕ) : ℤ) := by
        rw [h1_c, h2_c]; linarith
      exact Int.ofNat_le.mp hcast
    by_cases hqeq : q = p - 1
    · have hqsq : (p - 1) * q = (p - 1) ^ 2 := by rw [hqeq, sq]
      have hr0 : r = 0 := by omega
      have hqZ : (q : ℤ) = (p : ℤ) - 1 := by rw [hqeq, hp1Z]
      rw [hr0, hqZ]; ring_nf; exact le_rfl
    · have hqp : (q : ℤ) + 1 ≤ (p : ℤ) - 1 := by omega
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      have hrr : (0 : ℤ) ≤ ((r : ℤ) - (q : ℤ)) * ((r : ℤ) - (q : ℤ) - 1) := by
        rcases le_or_gt ((r : ℤ) - (q : ℤ)) 0 with hx | hx
        · exact mul_nonneg_of_nonpos_of_nonpos hx (by linarith)
        · exact mul_nonneg (le_of_lt hx) (by linarith)
      have hterm1 : (q : ℤ) * ((q : ℤ) + 1) ≤ (q : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 1 - (q : ℤ)) := by
        have hA : (1 : ℤ) ≤ (p : ℤ) - 1 - (q : ℤ) := by linarith
        have hB : (q : ℤ) + 1 ≤ (p : ℤ) - 1 := hqp
        have hC : (q : ℤ) + 1 ≤ ((p : ℤ) - 1) * ((p : ℤ) - 1 - (q : ℤ)) := by
          calc (q : ℤ) + 1 = ((q : ℤ) + 1) * 1 := by ring
            _ ≤ ((p : ℤ) - 1) * ((p : ℤ) - 1 - (q : ℤ)) :=
                mul_le_mul hB hA (by norm_num) (by linarith)
        calc (q : ℤ) * ((q : ℤ) + 1)
            ≤ (q : ℤ) * (((p : ℤ) - 1) * ((p : ℤ) - 1 - (q : ℤ))) :=
                mul_le_mul_of_nonneg_left hC hq0
          _ = (q : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 1 - (q : ℤ)) := by ring
      linarith
  have hdvd : (n * (n - 1) / 2 + 1) ∣ ∏ i : Fin (q + 1), (sizes i).factorial :=
    dvd_prod_fact sizes hsum hcontent Y huniq
  have hp_prod : p ∣ ∏ i : Fin (q + 1), (sizes i).factorial := hpd.trans hdvd
  obtain ⟨i, _, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun i => (sizes i).factorial)).mp hp_prod
  have hle_i : p ≤ sizes i := hp.dvd_factorial.mp hpi
  dsimp [sizes] at hle_i
  split_ifs at hle_i <;> omega

end Tabloids

/-- Among odd integers `n ∈ [13, 135]`, every value except `n = 91` admits a prime divisor
`p ∣ n * (n - 1) / 2 + 1` with `n ≤ (p - 1)^2`. -/
private lemma odd_lt_137_witness {n : ℕ} (hn13 : 13 ≤ n) (hnlt : n < 137) (hodd : Odd n)
    (hne91 : n ≠ 91) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n * (n - 1) / 2 + 1 ∧ n ≤ (p - 1) ^ 2 := by
  have hm : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hcases : n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨
      n = 29 ∨ n = 31 ∨ n = 33 ∨ n = 35 ∨ n = 37 ∨ n = 39 ∨ n = 41 ∨ n = 43 ∨ n = 45 ∨
      n = 47 ∨ n = 49 ∨ n = 51 ∨ n = 53 ∨ n = 55 ∨ n = 57 ∨ n = 59 ∨ n = 61 ∨ n = 63 ∨
      n = 65 ∨ n = 67 ∨ n = 69 ∨ n = 71 ∨ n = 73 ∨ n = 75 ∨ n = 77 ∨ n = 79 ∨ n = 81 ∨
      n = 83 ∨ n = 85 ∨ n = 87 ∨ n = 89 ∨ n = 93 ∨ n = 95 ∨ n = 97 ∨ n = 99 ∨ n = 101 ∨
      n = 103 ∨ n = 105 ∨ n = 107 ∨ n = 109 ∨ n = 111 ∨ n = 113 ∨ n = 115 ∨ n = 117 ∨
      n = 119 ∨ n = 121 ∨ n = 123 ∨ n = 125 ∨ n = 127 ∨ n = 129 ∨ n = 131 ∨ n = 133 ∨
      n = 135 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2927, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3917, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6329, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4001, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8779, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4523, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn13 hodd hdvd2 _ ⟨Y, huniq, heq2⟩
  have hsmooth : ∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n :=
    fun p hp hpd => no_large_prime_divisor Y huniq hp hpd
  by_cases hn137 : 137 ≤ n
  · have hmod : n % 4 = 1 ∨ n % 4 = 3 := by
      have := Nat.odd_iff.mp hodd; omega
    rcases hmod with hm1 | hm3
    · exact h1 n hn137 hm1 hdvd2 hsmooth ⟨Y, huniq, heq2⟩
    · exact h2 n (by omega) hm3 hdvd2 hsmooth ⟨Y, huniq, heq2⟩
  · by_cases h91 : n = 91
    · subst h91
      exact h2 91 (by omega) (by norm_num) hdvd2 hsmooth ⟨Y, huniq, heq2⟩
    · obtain ⟨p, hp, hpd, hge⟩ := odd_lt_137_witness hn13 (by omega) hodd h91
      have := hsmooth p hp hpd
      omega

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1
