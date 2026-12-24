import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Odd `n ≡ 1 (mod 4)` elimination up to `n = 9049` (`n ≡ 5 (mod 8)` up to `n = 19541`)

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1.H1` (which assumes `n ≥ 137`,
`n % 4 = 1`, `d ∣ (n - 2)!`, and the strengthened Rothaus–Thompson smoothness bound
`∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

1. **`n = 137` (`d = 9317 = 7 · 11^3`)** is eliminated directly by Fang–Xia Corollary 1.5
   (`dvd_prod_fact`) applied to the partition `[32, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5]`
   (content sum `1912 - 1210 = 702 ≥ 0`), since `v_11(32! · 10!^10 · 5!) = 2 < 3 = v_11(9317)`,
   so `9317 ∤ 32! · 10!^10 · 5!`.

2. **All `2,227` values `n ∈ [141, 9048]` with `n % 4 = 1`** and **all `1,311` values
   `n ∈ [9049, 19540]` with `n % 8 = 5`** fail the smoothness bound: for each interval
   `[lo, hi]` with prime cutoff `P` satisfying `hi ≤ (P - 1)^2`, stripping factors of the
   odd primorial `Q = ∏_{2 < p < P, p prime} p` leaves a cofactor `c > 1` coprime to `Q`,
   so `c.minFac ≥ P` is a prime divisor of `d` with `(p - 1)^2 ≥ n`.

Splitting the survivors by `n % 8` yields:
- `H1`: `n ≥ 9049`, `n % 8 = 1` (first survivor: `n = 9049`, `d = 11·23·43·53·71`).
- `H2`: `n ≥ 19541`, `n % 8 = 5` (first survivor: `n = 19541`, `d = 7·11·23^2·43·109`).
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators
open OMA.S_arxiv_2506_00360 Finset

def H1 : Prop := ∀ n : ℕ, 9049 ≤ n → n % 8 = 1 →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (n * (n - 1) / 2 + 1) → (p - 1) ^ 2 < n) →
    ¬ ∃ Y : Set (SymmetricGroup n),
      (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (n * (n - 1) / 2 + 1) *
          {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (n - 2))

def H2 : Prop := ∀ n : ℕ, 19541 ≤ n → n % 8 = 5 →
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

private theorem not_exists_137 :
    ¬ ∃ Y : Set (SymmetricGroup 137),
      (∀ g : SymmetricGroup 137, ∃! ty : SymmetricGroup 137 × SymmetricGroup 137,
        ty.1 ∈ insert 1 (transpositions 137) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 137, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (137 * (137 - 1) / 2 + 1) *
          {y : SymmetricGroup 137 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (137 - 2)) := by
  rintro ⟨Y, huniq, _⟩
  let sizes : Fin 12 → ℕ := ![32, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5]
  have hsum : ∑ i : Fin 12, sizes i = 137 := by decide
  have hcontent : 2 * ∑ j : Fin 12, j.val * sizes j ≤ ∑ i : Fin 12, sizes i * (sizes i - 1) := by decide
  have hdvd : (137 * (137 - 1) / 2 + 1) ∣ ∏ i : Fin 12, (sizes i).factorial :=
    dvd_prod_fact sizes hsum hcontent Y huniq
  -- v_11(9317) = 3, while v_11(32! * 10!^10 * 5!) = 2, so 11^3 ∤ ∏ sizes_i!
  have h11 : 11 ^ 3 ∣ 137 * (137 - 1) / 2 + 1 := by norm_num
  have hdiv : 11 ^ 3 ∣ ∏ i : Fin 12, (sizes i).factorial := dvd_trans h11 hdvd
  have hprod : ∏ i : Fin 12, (sizes i).factorial = (32).factorial * (10).factorial ^ 10 * (5).factorial := by
    simp [Fin.prod_univ_succ, sizes]; ring
  rw [hprod] at hdiv
  have hmod : ¬ (11 ^ 3 ∣ (32).factorial * (10).factorial ^ 10 * (5).factorial) := by
    have hcop10 : Nat.Coprime 11 ((10).factorial) :=
      (by norm_num : Nat.Prime 11).coprime_iff_not_dvd.mpr (by
        intro h; have := (Nat.Prime.dvd_factorial (by norm_num : Nat.Prime 11)).mp h; omega)
    have hcop5 : Nat.Coprime 11 ((5).factorial) :=
      (by norm_num : Nat.Prime 11).coprime_iff_not_dvd.mpr (by
        intro h; have := (Nat.Prime.dvd_factorial (by norm_num : Nat.Prime 11)).mp h; omega)
    have hcop : Nat.Coprime (11 ^ 3) ((10).factorial ^ 10 * (5).factorial) :=
      (hcop10.pow_right 10 |>.mul_right hcop5).pow_left 3
    intro h
    have h32 : 11 ^ 3 ∣ (32).factorial := by
      rw [mul_assoc] at h
      exact hcop.dvd_of_dvd_mul_right h
    have hv : ¬ (11 ^ 3 ∣ (32).factorial) := by decide
    exact hv h32
  exact hmod hdiv

section SmoothElim

private def stripGcd (Q : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | k + 1, d =>
    let g := Nat.gcd d Q
    if g = 1 then d else stripGcd Q k (d / g)

private lemma stripGcd_dvd (Q k d : ℕ) : stripGcd Q k d ∣ d := by
  induction k generalizing d with
  | zero => exact dvd_refl d
  | succ k ih =>
    simp only [stripGcd]
    split_ifs
    · exact dvd_refl d
    · exact dvd_trans (ih (d / Nat.gcd d Q)) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d Q))

private def isPrimeB (p : ℕ) : Bool :=
  2 ≤ p && (List.range p).all (fun k => k < 2 || p < k * k || p % k != 0)

private lemma prime_imp_isPrimeB {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, ?_⟩
  intro k hk
  by_cases h2 : k < 2
  · left; left; exact h2
  · by_cases hsq : p < k * k
    · left; right; exact hsq
    · right
      intro hmod
      have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | hs
      · omega
      · omega

private def checkQRange (Q : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 => (p ≤ 2 || !isPrimeB p || Q % p == 0) && checkQRange Q (p + 1) k

private lemma dvd_of_checkQRange {Q lo count p : ℕ} (hQ : checkQRange Q lo count = true)
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p < lo + count) (hgt2 : 2 < p) : p ∣ Q := by
  induction count generalizing lo with
  | zero => simp at hhi; omega
  | succ k ih =>
    simp only [checkQRange, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', beq_iff_eq] at hQ
    by_cases heq : p = lo
    · subst heq
      rcases hQ.1 with (h | h) | h
      · omega
      · have := prime_imp_isPrimeB hp; simp [h] at this
      · exact Nat.dvd_of_mod_eq_zero h
    · exact ih hQ.2 (by omega) (by omega)

private def checkQ (P Q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < P → 2 < p → p ∣ Q

private def checkOne (Q n : ℕ) : Bool :=
  let c := stripGcd Q 4 (n * (n - 1) / 2 + 1)
  1 < c && Nat.gcd c Q == 1

private def checkStep (Q step : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k + 1 => checkOne Q n && checkStep Q step (n + step) k

private lemma checkOne_of_checkStep {Q step lo count n : ℕ}
    (h : checkStep Q step lo count = true)
    (hlo : lo ≤ n) (hhi : n < lo + count * step) (hmod : (n - lo) % step = 0) :
    checkOne Q n = true := by
  induction count generalizing lo with
  | zero => simp at hhi; omega
  | succ k ih =>
    simp only [checkStep, Bool.and_eq_true] at h
    by_cases heq : n = lo
    · subst heq; exact h.1
    · have hpos : 0 < n - lo := by omega
      have hstep : step ≤ n - lo := by
        have := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
        exact this
      have hlo' : lo + step ≤ n := by omega
      have hmod' : (n - (lo + step)) % step = 0 := by
        have hsub : n - lo = (n - (lo + step)) + step := by omega
        rw [hsub, Nat.add_mod_right] at hmod
        exact hmod
      have hhi' : n < lo + step + k * step := by
        rw [Nat.succ_mul] at hhi; omega
      exact ih h.2 hlo' hhi' hmod'

private lemma not_smooth_of_checkOne {n P Q : ℕ}
    (hQ : checkQ P Q)
    (hP : n ≤ (P - 1) ^ 2)
    (hmod4 : n % 4 = 1)
    (hc : checkOne Q n = true) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  intro hsmooth
  set d := n * (n - 1) / 2 + 1
  set c := stripGcd Q 4 d
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hgt1, hgcd1⟩ := hc
  have hqprime : c.minFac.Prime := Nat.minFac_prime (Nat.ne_of_gt hgt1)
  have hqdvdc : c.minFac ∣ c := Nat.minFac_dvd c
  have hqdvdd : c.minFac ∣ d := dvd_trans hqdvdc (stripGcd_dvd Q 4 d)
  have hd_odd : d % 2 = 1 := by
    set m := n / 4 with hm
    have hn : n = 4 * m + 1 := by have := Nat.div_add_mod n 4; omega
    have hd_eq : d = 2 * (m * (4 * m + 1)) + 1 := by
      have hsub : n - 1 = 4 * m := by omega
      have hmul : n * (n - 1) = 2 * (2 * (m * (4 * m + 1))) := by rw [hsub, hn]; ring
      change n * (n - 1) / 2 + 1 = 2 * (m * (4 * m + 1)) + 1
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    rw [hd_eq]; omega
  have hqgt2 : 2 < c.minFac := by
    have h2 : 2 ≤ c.minFac := hqprime.two_le
    by_contra hle
    have hq2 : c.minFac = 2 := by omega
    rw [hq2] at hqdvdd
    omega
  have hqgeP : P ≤ c.minFac := by
    by_contra hlt
    have hlt' : c.minFac < P := by omega
    have hqQ : c.minFac ∣ Q := hQ c.minFac hqprime hlt' hqgt2
    have hqg : c.minFac ∣ Nat.gcd c Q := Nat.dvd_gcd hqdvdc hqQ
    rw [hgcd1] at hqg
    have := Nat.le_of_dvd (by omega) hqg
    have := hqprime.two_le
    omega
  have hsq : (P - 1) ^ 2 ≤ (c.minFac - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have := hsmooth c.minFac hqprime hqdvdd
  omega

private lemma checkQ_13 : checkQ 13 1155 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact dvd_of_checkQRange (by decide : checkQRange 1155 3 10 = true) hp (by omega) h_3 hgt2
  omega
private lemma checkQ_17 : checkQ 17 15015 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 17
  · exact dvd_of_checkQRange (by decide : checkQRange 15015 3 14 = true) hp (by omega) h_3 hgt2
  omega
private lemma checkQ_19 : checkQ 19 255255 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 19
  · exact dvd_of_checkQRange (by decide : checkQRange 255255 3 16 = true) hp (by omega) h_3 hgt2
  omega
private lemma checkQ_23 : checkQ 23 4849845 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact dvd_of_checkQRange (by decide : checkQRange 4849845 3 20 = true) hp (by omega) h_3 hgt2
  omega
private lemma checkQ_29 : checkQ 29 111546435 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 111546435 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 29
  · exact dvd_of_checkQRange (by decide : checkQRange 111546435 28 1 = true) hp (by omega) h_28 hgt2
  omega
private lemma checkQ_31 : checkQ 31 3234846615 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 3234846615 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 31
  · exact dvd_of_checkQRange (by decide : checkQRange 3234846615 28 3 = true) hp (by omega) h_28 hgt2
  omega
private lemma checkQ_37 : checkQ 37 100280245065 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 100280245065 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 37
  · exact dvd_of_checkQRange (by decide : checkQRange 100280245065 28 9 = true) hp (by omega) h_28 hgt2
  omega
private lemma checkQ_41 : checkQ 41 3710369067405 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 3710369067405 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 41
  · exact dvd_of_checkQRange (by decide : checkQRange 3710369067405 28 13 = true) hp (by omega) h_28 hgt2
  omega
private lemma checkQ_43 : checkQ 43 152125131763605 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 152125131763605 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 43
  · exact dvd_of_checkQRange (by decide : checkQRange 152125131763605 28 15 = true) hp (by omega) h_28 hgt2
  omega
private lemma checkQ_47 : checkQ 47 6541380665835015 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 6541380665835015 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 47
  · exact dvd_of_checkQRange (by decide : checkQRange 6541380665835015 28 19 = true) hp (by omega) h_28 hgt2
  omega
private lemma checkQ_53 : checkQ 53 307444891294245705 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 307444891294245705 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 307444891294245705 28 25 = true) hp (by omega) h_28 hgt2
  omega
private lemma checkQ_59 : checkQ 59 16294579238595022365 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 16294579238595022365 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 16294579238595022365 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 59
  · exact dvd_of_checkQRange (by decide : checkQRange 16294579238595022365 53 6 = true) hp (by omega) h_53 hgt2
  omega
private lemma checkQ_61 : checkQ 61 961380175077106319535 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 961380175077106319535 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 961380175077106319535 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 61
  · exact dvd_of_checkQRange (by decide : checkQRange 961380175077106319535 53 8 = true) hp (by omega) h_53 hgt2
  omega
private lemma checkQ_67 : checkQ 67 58644190679703485491635 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 58644190679703485491635 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 58644190679703485491635 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 67
  · exact dvd_of_checkQRange (by decide : checkQRange 58644190679703485491635 53 14 = true) hp (by omega) h_53 hgt2
  omega
private lemma checkQ_71 : checkQ 71 3929160775540133527939545 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 3929160775540133527939545 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 3929160775540133527939545 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 71
  · exact dvd_of_checkQRange (by decide : checkQRange 3929160775540133527939545 53 18 = true) hp (by omega) h_53 hgt2
  omega
private lemma checkQ_73 : checkQ 73 278970415063349480483707695 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 278970415063349480483707695 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 278970415063349480483707695 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 73
  · exact dvd_of_checkQRange (by decide : checkQRange 278970415063349480483707695 53 20 = true) hp (by omega) h_53 hgt2
  omega
private lemma checkQ_79 : checkQ 79 20364840299624512075310661735 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 20364840299624512075310661735 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 20364840299624512075310661735 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 20364840299624512075310661735 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 79
  · exact dvd_of_checkQRange (by decide : checkQRange 20364840299624512075310661735 78 1 = true) hp (by omega) h_78 hgt2
  omega
private lemma checkQ_83 : checkQ 83 1608822383670336453949542277065 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 1608822383670336453949542277065 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 1608822383670336453949542277065 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 1608822383670336453949542277065 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 83
  · exact dvd_of_checkQRange (by decide : checkQRange 1608822383670336453949542277065 78 5 = true) hp (by omega) h_78 hgt2
  omega
private lemma checkQ_89 : checkQ 89 133532257844637925677812008996395 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 133532257844637925677812008996395 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 133532257844637925677812008996395 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 133532257844637925677812008996395 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 89
  · exact dvd_of_checkQRange (by decide : checkQRange 133532257844637925677812008996395 78 11 = true) hp (by omega) h_78 hgt2
  omega
private lemma checkQ_97 : checkQ 97 11884370948172775385325268800679155 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 11884370948172775385325268800679155 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 11884370948172775385325268800679155 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 11884370948172775385325268800679155 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 97
  · exact dvd_of_checkQRange (by decide : checkQRange 11884370948172775385325268800679155 78 19 = true) hp (by omega) h_78 hgt2
  omega
private lemma checkQ_101 : checkQ 101 1152783981972759212376551073665878035 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 1152783981972759212376551073665878035 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 1152783981972759212376551073665878035 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 1152783981972759212376551073665878035 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 101
  · exact dvd_of_checkQRange (by decide : checkQRange 1152783981972759212376551073665878035 78 23 = true) hp (by omega) h_78 hgt2
  omega
private lemma checkQ_103 : checkQ 103 116431182179248680450031658440253681535 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 116431182179248680450031658440253681535 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 116431182179248680450031658440253681535 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 116431182179248680450031658440253681535 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 103
  · exact dvd_of_checkQRange (by decide : checkQRange 116431182179248680450031658440253681535 78 25 = true) hp (by omega) h_78 hgt2
  omega
private lemma checkQ_107 : checkQ 107 11992411764462614086353260819346129198105 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 11992411764462614086353260819346129198105 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 11992411764462614086353260819346129198105 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 11992411764462614086353260819346129198105 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 103
  · exact dvd_of_checkQRange (by decide : checkQRange 11992411764462614086353260819346129198105 78 25 = true) hp (by omega) h_78 hgt2
  by_cases h_103 : p < 107
  · exact dvd_of_checkQRange (by decide : checkQRange 11992411764462614086353260819346129198105 103 4 = true) hp (by omega) h_103 hgt2
  omega
private lemma checkQ_109 : checkQ 109 1283188058797499707239798907670035824197235 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 1283188058797499707239798907670035824197235 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 1283188058797499707239798907670035824197235 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 1283188058797499707239798907670035824197235 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 103
  · exact dvd_of_checkQRange (by decide : checkQRange 1283188058797499707239798907670035824197235 78 25 = true) hp (by omega) h_78 hgt2
  by_cases h_103 : p < 109
  · exact dvd_of_checkQRange (by decide : checkQRange 1283188058797499707239798907670035824197235 103 6 = true) hp (by omega) h_103 hgt2
  omega
private lemma checkQ_113 : checkQ 113 139867498408927468089138080936033904837498615 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 139867498408927468089138080936033904837498615 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 139867498408927468089138080936033904837498615 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 139867498408927468089138080936033904837498615 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 103
  · exact dvd_of_checkQRange (by decide : checkQRange 139867498408927468089138080936033904837498615 78 25 = true) hp (by omega) h_78 hgt2
  by_cases h_103 : p < 113
  · exact dvd_of_checkQRange (by decide : checkQRange 139867498408927468089138080936033904837498615 103 10 = true) hp (by omega) h_103 hgt2
  omega
private lemma checkQ_127 : checkQ 127 15805027320208803894072603145771831246637343495 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 15805027320208803894072603145771831246637343495 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 15805027320208803894072603145771831246637343495 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 15805027320208803894072603145771831246637343495 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 103
  · exact dvd_of_checkQRange (by decide : checkQRange 15805027320208803894072603145771831246637343495 78 25 = true) hp (by omega) h_78 hgt2
  by_cases h_103 : p < 127
  · exact dvd_of_checkQRange (by decide : checkQRange 15805027320208803894072603145771831246637343495 103 24 = true) hp (by omega) h_103 hgt2
  omega
private lemma checkQ_131 : checkQ 131 2007238469666518094547220599513022568322942623865 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 2007238469666518094547220599513022568322942623865 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 2007238469666518094547220599513022568322942623865 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 2007238469666518094547220599513022568322942623865 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 103
  · exact dvd_of_checkQRange (by decide : checkQRange 2007238469666518094547220599513022568322942623865 78 25 = true) hp (by omega) h_78 hgt2
  by_cases h_103 : p < 128
  · exact dvd_of_checkQRange (by decide : checkQRange 2007238469666518094547220599513022568322942623865 103 25 = true) hp (by omega) h_103 hgt2
  by_cases h_128 : p < 131
  · exact dvd_of_checkQRange (by decide : checkQRange 2007238469666518094547220599513022568322942623865 128 3 = true) hp (by omega) h_128 hgt2
  omega
private lemma checkQ_137 : checkQ 137 262948239526313870385685898536205956450305483726315 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 262948239526313870385685898536205956450305483726315 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 262948239526313870385685898536205956450305483726315 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 262948239526313870385685898536205956450305483726315 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 103
  · exact dvd_of_checkQRange (by decide : checkQRange 262948239526313870385685898536205956450305483726315 78 25 = true) hp (by omega) h_78 hgt2
  by_cases h_103 : p < 128
  · exact dvd_of_checkQRange (by decide : checkQRange 262948239526313870385685898536205956450305483726315 103 25 = true) hp (by omega) h_103 hgt2
  by_cases h_128 : p < 137
  · exact dvd_of_checkQRange (by decide : checkQRange 262948239526313870385685898536205956450305483726315 128 9 = true) hp (by omega) h_128 hgt2
  omega
private lemma checkQ_139 : checkQ 139 36023908815105000242838968099460216033691851270505155 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 36023908815105000242838968099460216033691851270505155 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 36023908815105000242838968099460216033691851270505155 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 36023908815105000242838968099460216033691851270505155 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 103
  · exact dvd_of_checkQRange (by decide : checkQRange 36023908815105000242838968099460216033691851270505155 78 25 = true) hp (by omega) h_78 hgt2
  by_cases h_103 : p < 128
  · exact dvd_of_checkQRange (by decide : checkQRange 36023908815105000242838968099460216033691851270505155 103 25 = true) hp (by omega) h_103 hgt2
  by_cases h_128 : p < 139
  · exact dvd_of_checkQRange (by decide : checkQRange 36023908815105000242838968099460216033691851270505155 128 11 = true) hp (by omega) h_128 hgt2
  omega
private lemma checkQ_149 : checkQ 149 5007323325299595033754616565824970028683167326600216545 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 28
  · exact dvd_of_checkQRange (by decide : checkQRange 5007323325299595033754616565824970028683167326600216545 3 25 = true) hp (by omega) h_3 hgt2
  by_cases h_28 : p < 53
  · exact dvd_of_checkQRange (by decide : checkQRange 5007323325299595033754616565824970028683167326600216545 28 25 = true) hp (by omega) h_28 hgt2
  by_cases h_53 : p < 78
  · exact dvd_of_checkQRange (by decide : checkQRange 5007323325299595033754616565824970028683167326600216545 53 25 = true) hp (by omega) h_53 hgt2
  by_cases h_78 : p < 103
  · exact dvd_of_checkQRange (by decide : checkQRange 5007323325299595033754616565824970028683167326600216545 78 25 = true) hp (by omega) h_78 hgt2
  by_cases h_103 : p < 128
  · exact dvd_of_checkQRange (by decide : checkQRange 5007323325299595033754616565824970028683167326600216545 103 25 = true) hp (by omega) h_103 hgt2
  by_cases h_128 : p < 149
  · exact dvd_of_checkQRange (by decide : checkQRange 5007323325299595033754616565824970028683167326600216545 128 21 = true) hp (by omega) h_128 hgt2
  omega

private lemma elim_0 {n : ℕ} (hlo : 141 ≤ n) (hhi : n ≤ 141) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_13 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 1155 4 141 1 = true) hlo (by omega) (by omega))

private lemma elim_1 {n : ℕ} (hlo : 145 ≤ n) (hhi : n ≤ 253) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_17 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 15015 4 145 28 = true) hlo (by omega) (by omega))

private lemma elim_2 {n : ℕ} (hlo : 257 ≤ n) (hhi : n ≤ 321) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_19 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 255255 4 257 17 = true) hlo (by omega) (by omega))

private lemma elim_3 {n : ℕ} (hlo : 325 ≤ n) (hhi : n ≤ 481) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_23 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 4849845 4 325 40 = true) hlo (by omega) (by omega))

private lemma elim_4 {n : ℕ} (hlo : 485 ≤ n) (hhi : n ≤ 781) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_29 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 111546435 4 485 75 = true) hlo (by omega) (by omega))

private lemma elim_5 {n : ℕ} (hlo : 785 ≤ n) (hhi : n ≤ 897) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_31 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 3234846615 4 785 29 = true) hlo (by omega) (by omega))

private lemma elim_6 {n : ℕ} (hlo : 901 ≤ n) (hhi : n ≤ 1293) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_37 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 100280245065 4 901 99 = true) hlo (by omega) (by omega))

private lemma elim_7 {n : ℕ} (hlo : 1297 ≤ n) (hhi : n ≤ 1597) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_41 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 3710369067405 4 1297 76 = true) hlo (by omega) (by omega))

private lemma elim_8 {n : ℕ} (hlo : 1601 ≤ n) (hhi : n ≤ 1761) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_43 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 152125131763605 4 1601 41 = true) hlo (by omega) (by omega))

private lemma elim_9 {n : ℕ} (hlo : 1765 ≤ n) (hhi : n ≤ 2113) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_47 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 6541380665835015 4 1765 88 = true) hlo (by omega) (by omega))

private lemma elim_10 {n : ℕ} (hlo : 2117 ≤ n) (hhi : n ≤ 2701) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_53 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 307444891294245705 4 2117 147 = true) hlo (by omega) (by omega))

private lemma elim_11 {n : ℕ} (hlo : 2705 ≤ n) (hhi : n ≤ 3301) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_59 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 16294579238595022365 4 2705 150 = true) hlo (by omega) (by omega))

private lemma elim_12 {n : ℕ} (hlo : 3305 ≤ n) (hhi : n ≤ 3361) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_59 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 16294579238595022365 4 3305 15 = true) hlo (by omega) (by omega))

private lemma elim_13 {n : ℕ} (hlo : 3365 ≤ n) (hhi : n ≤ 3597) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_61 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 961380175077106319535 4 3365 59 = true) hlo (by omega) (by omega))

private lemma elim_14 {n : ℕ} (hlo : 3601 ≤ n) (hhi : n ≤ 4197) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_67 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 58644190679703485491635 4 3601 150 = true) hlo (by omega) (by omega))

private lemma elim_15 {n : ℕ} (hlo : 4201 ≤ n) (hhi : n ≤ 4353) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_67 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 58644190679703485491635 4 4201 39 = true) hlo (by omega) (by omega))

private lemma elim_16 {n : ℕ} (hlo : 4357 ≤ n) (hhi : n ≤ 4897) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_71 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 3929160775540133527939545 4 4357 136 = true) hlo (by omega) (by omega))

private lemma elim_17 {n : ℕ} (hlo : 4901 ≤ n) (hhi : n ≤ 5181) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_73 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 278970415063349480483707695 4 4901 71 = true) hlo (by omega) (by omega))

private lemma elim_18 {n : ℕ} (hlo : 5185 ≤ n) (hhi : n ≤ 5781) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_79 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 20364840299624512075310661735 4 5185 150 = true) hlo (by omega) (by omega))

private lemma elim_19 {n : ℕ} (hlo : 5785 ≤ n) (hhi : n ≤ 6081) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_79 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 20364840299624512075310661735 4 5785 75 = true) hlo (by omega) (by omega))

private lemma elim_20 {n : ℕ} (hlo : 6085 ≤ n) (hhi : n ≤ 6681) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_83 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 1608822383670336453949542277065 4 6085 150 = true) hlo (by omega) (by omega))

private lemma elim_21 {n : ℕ} (hlo : 6685 ≤ n) (hhi : n ≤ 6721) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_83 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 1608822383670336453949542277065 4 6685 10 = true) hlo (by omega) (by omega))

private lemma elim_22 {n : ℕ} (hlo : 6725 ≤ n) (hhi : n ≤ 7321) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_89 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 133532257844637925677812008996395 4 6725 150 = true) hlo (by omega) (by omega))

private lemma elim_23 {n : ℕ} (hlo : 7325 ≤ n) (hhi : n ≤ 7741) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_89 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 133532257844637925677812008996395 4 7325 105 = true) hlo (by omega) (by omega))

private lemma elim_24 {n : ℕ} (hlo : 7745 ≤ n) (hhi : n ≤ 8341) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_97 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 11884370948172775385325268800679155 4 7745 150 = true) hlo (by omega) (by omega))

private lemma elim_25 {n : ℕ} (hlo : 8345 ≤ n) (hhi : n ≤ 8941) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_97 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 11884370948172775385325268800679155 4 8345 150 = true) hlo (by omega) (by omega))

private lemma elim_26 {n : ℕ} (hlo : 8945 ≤ n) (hhi : n ≤ 9045) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_97 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 11884370948172775385325268800679155 4 8945 26 = true) hlo (by omega) (by omega))

private lemma elim_27 {n : ℕ} (hlo : 9053 ≤ n) (hhi : n ≤ 9213) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_97 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 11884370948172775385325268800679155 8 9053 21 = true) hlo (by omega) (by omega))

private lemma elim_28 {n : ℕ} (hlo : 9221 ≤ n) (hhi : n ≤ 9997) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_101 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 1152783981972759212376551073665878035 8 9221 98 = true) hlo (by omega) (by omega))

private lemma elim_29 {n : ℕ} (hlo : 10005 ≤ n) (hhi : n ≤ 10397) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_103 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 116431182179248680450031658440253681535 8 10005 50 = true) hlo (by omega) (by omega))

private lemma elim_30 {n : ℕ} (hlo : 10405 ≤ n) (hhi : n ≤ 11229) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_107 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 11992411764462614086353260819346129198105 8 10405 104 = true) hlo (by omega) (by omega))

private lemma elim_31 {n : ℕ} (hlo : 11237 ≤ n) (hhi : n ≤ 11661) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_109 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 1283188058797499707239798907670035824197235 8 11237 54 = true) hlo (by omega) (by omega))

private lemma elim_32 {n : ℕ} (hlo : 11669 ≤ n) (hhi : n ≤ 12541) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_113 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 139867498408927468089138080936033904837498615 8 11669 110 = true) hlo (by omega) (by omega))

private lemma elim_33 {n : ℕ} (hlo : 12549 ≤ n) (hhi : n ≤ 13741) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_127 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 15805027320208803894072603145771831246637343495 8 12549 150 = true) hlo (by omega) (by omega))

private lemma elim_34 {n : ℕ} (hlo : 13749 ≤ n) (hhi : n ≤ 14941) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_127 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 15805027320208803894072603145771831246637343495 8 13749 150 = true) hlo (by omega) (by omega))

private lemma elim_35 {n : ℕ} (hlo : 14949 ≤ n) (hhi : n ≤ 15869) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_127 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 15805027320208803894072603145771831246637343495 8 14949 116 = true) hlo (by omega) (by omega))

private lemma elim_36 {n : ℕ} (hlo : 15877 ≤ n) (hhi : n ≤ 16893) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_131 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 2007238469666518094547220599513022568322942623865 8 15877 128 = true) hlo (by omega) (by omega))

private lemma elim_37 {n : ℕ} (hlo : 16901 ≤ n) (hhi : n ≤ 18093) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_137 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 262948239526313870385685898536205956450305483726315 8 16901 150 = true) hlo (by omega) (by omega))

private lemma elim_38 {n : ℕ} (hlo : 18101 ≤ n) (hhi : n ≤ 18493) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_137 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 262948239526313870385685898536205956450305483726315 8 18101 50 = true) hlo (by omega) (by omega))

private lemma elim_39 {n : ℕ} (hlo : 18501 ≤ n) (hhi : n ≤ 19037) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_139 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 36023908815105000242838968099460216033691851270505155 8 18501 68 = true) hlo (by omega) (by omega))

private lemma elim_40 {n : ℕ} (hlo : 19045 ≤ n) (hhi : n ≤ 19533) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_149 (by omega) (by omega)
    (checkOne_of_checkStep (by decide : checkStep 5007323325299595033754616565824970028683167326600216545 8 19045 62 = true) hlo (by omega) (by omega))

private lemma not_smooth_mod4_lt_9049 {n : ℕ} (hlo : 141 ≤ n) (hhi : n < 9049) (hmod : n % 4 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 141
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 253
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 321
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 481
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 781
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 897
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 1293
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 1597
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 1761
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 2113
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 2701
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 3301
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 3361
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 3597
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 4197
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 4353
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 4897
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 5181
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 5781
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 6081
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 6681
  · exact elim_20 (by omega) h20 hmod
  by_cases h21 : n ≤ 6721
  · exact elim_21 (by omega) h21 hmod
  by_cases h22 : n ≤ 7321
  · exact elim_22 (by omega) h22 hmod
  by_cases h23 : n ≤ 7741
  · exact elim_23 (by omega) h23 hmod
  by_cases h24 : n ≤ 8341
  · exact elim_24 (by omega) h24 hmod
  by_cases h25 : n ≤ 8941
  · exact elim_25 (by omega) h25 hmod
  by_cases h26 : n ≤ 9045
  · exact elim_26 (by omega) h26 hmod
  omega

private lemma not_smooth_mod8_5_lt_19541 {n : ℕ} (hlo : 9049 ≤ n) (hhi : n < 19541) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h27 : n ≤ 9213
  · exact elim_27 (by omega) h27 hmod
  by_cases h28 : n ≤ 9997
  · exact elim_28 (by omega) h28 hmod
  by_cases h29 : n ≤ 10397
  · exact elim_29 (by omega) h29 hmod
  by_cases h30 : n ≤ 11229
  · exact elim_30 (by omega) h30 hmod
  by_cases h31 : n ≤ 11661
  · exact elim_31 (by omega) h31 hmod
  by_cases h32 : n ≤ 12541
  · exact elim_32 (by omega) h32 hmod
  by_cases h33 : n ≤ 13741
  · exact elim_33 (by omega) h33 hmod
  by_cases h34 : n ≤ 14941
  · exact elim_34 (by omega) h34 hmod
  by_cases h35 : n ≤ 15869
  · exact elim_35 (by omega) h35 hmod
  by_cases h36 : n ≤ 16893
  · exact elim_36 (by omega) h36 hmod
  by_cases h37 : n ≤ 18093
  · exact elim_37 (by omega) h37 hmod
  by_cases h38 : n ≤ 18493
  · exact elim_38 (by omega) h38 hmod
  by_cases h39 : n ≤ 19037
  · exact elim_39 (by omega) h39 hmod
  by_cases h40 : n ≤ 19533
  · exact elim_40 (by omega) h40 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn137 hmod4 hdvd2 hsmooth hex
  by_cases h137 : n = 137
  · subst h137; exact not_exists_137 hex
  · by_cases h9049 : 9049 ≤ n
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 5 := by omega
      rcases hmod8 with hm1 | hm5
      · exact h1 n h9049 hm1 hdvd2 hsmooth hex
      · by_cases h19541 : 19541 ≤ n
        · exact h2 n h19541 hm5 hdvd2 hsmooth hex
        · exact not_smooth_mod8_5_lt_19541 h9049 (by omega) hm5 hsmooth
    · exact not_smooth_mod4_lt_9049 (by omega) (by omega) hmod4 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1
