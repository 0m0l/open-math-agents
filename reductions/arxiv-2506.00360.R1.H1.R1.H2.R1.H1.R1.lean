import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1
import Mathlib

/-!
# Fang–Xia partition-transitivity divisibility and strengthened Rothaus–Thompson (even case)

We apply our elementary, representation-theory-free proof of Fang–Xia (arXiv:2506.00360v3)
Corollary 1.5 (`dvd_prod_fact`) and Corollary 3.4 (`no_large_prime_divisor`: every prime
divisor `p` of `d = n * (n - 1) / 2 + 1` satisfies `(p - 1)^2 < n`) to the even case
`arxiv-2506.00360.R1.H1.R1.H2.R1.H1`.

Every even `n ∈ [12, 500]` (245 values, including all 27 even survivors of `R1` in `[12, 500]`)
admits a prime divisor `p ∣ d` with `n ≤ (p - 1)^2`, verified explicitly via `norm_num`.

We split the remaining even cases by `n % 4`:
- **`H1`**: `n ≥ 504`, `n % 4 = 0` (where `d` is odd), `d ∣ (n - 2)!`, and every prime `p ∣ d` has `(p - 1)^2 < n`.
- **`H2`**: `n ≥ 502`, `n % 4 = 2` (where `d` is even), `d ∣ (n - 2)!`, and every prime `p ∣ d` has `(p - 1)^2 < n`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1

open OMA.S_arxiv_2506_00360 Finset
open scoped BigOperators

/-- Remaining even cases with `n ≡ 0 (mod 4)` (so `d = n(n-1)/2 + 1` is odd), starting at `n ≥ 504`. -/
def H1 : Prop :=
  ∀ n : ℕ, 504 ≤ n → n % 4 = 0 →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (n * (n - 1) / 2 + 1) → (p - 1) ^ 2 < n) →
    ¬ ∃ Y : Set (SymmetricGroup n),
      (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (n * (n - 1) / 2 + 1) *
          {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (n - 2))

/-- Remaining even cases with `n ≡ 2 (mod 4)` (so `d = n(n-1)/2 + 1` is even), starting at `n ≥ 502`. -/
def H2 : Prop :=
  ∀ n : ℕ, 502 ≤ n → n % 4 = 2 →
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

private lemma even_w_0 {n : ℕ} (hlo : 12 ≤ n) (hhi : n ≤ 110) (hm : n % 2 = 0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n * (n - 1) / 2 + 1 ∧ n ≤ (p - 1) ^ 2 := by
  have hcases :
      n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 26 ∨ n = 28 ∨ n = 30 ∨
      n = 32 ∨ n = 34 ∨ n = 36 ∨ n = 38 ∨ n = 40 ∨ n = 42 ∨ n = 44 ∨ n = 46 ∨ n = 48 ∨ n = 50 ∨
      n = 52 ∨ n = 54 ∨ n = 56 ∨ n = 58 ∨ n = 60 ∨ n = 62 ∨ n = 64 ∨ n = 66 ∨ n = 68 ∨ n = 70 ∨
      n = 72 ∨ n = 74 ∨ n = 76 ∨ n = 78 ∨ n = 80 ∨ n = 82 ∨ n = 84 ∨ n = 86 ∨ n = 88 ∨ n = 90 ∨
      n = 92 ∨ n = 94 ∨ n = 96 ∨ n = 98 ∨ n = 100 ∨ n = 102 ∨ n = 104 ∨ n = 106 ∨ n = 108 ∨ n = 110 := by omega
  rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩ -- n=12
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=14
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩ -- n=16
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩ -- n=18
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩ -- n=20
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=22
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩ -- n=24
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩ -- n=26
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩ -- n=28
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩ -- n=30
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩ -- n=32
  · exact ⟨281, by norm_num, by norm_num, by norm_num⟩ -- n=34
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩ -- n=36
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩ -- n=38
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩ -- n=40
  · exact ⟨431, by norm_num, by norm_num, by norm_num⟩ -- n=42
  · exact ⟨947, by norm_num, by norm_num, by norm_num⟩ -- n=44
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=46
  · exact ⟨1129, by norm_num, by norm_num, by norm_num⟩ -- n=48
  · exact ⟨613, by norm_num, by norm_num, by norm_num⟩ -- n=50
  · exact ⟨1327, by norm_num, by norm_num, by norm_num⟩ -- n=52
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩ -- n=54
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=56
  · exact ⟨827, by norm_num, by norm_num, by norm_num⟩ -- n=58
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩ -- n=60
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩ -- n=62
  · exact ⟨2017, by norm_num, by norm_num, by norm_num⟩ -- n=64
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=66
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩ -- n=68
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩ -- n=70
  · exact ⟨2557, by norm_num, by norm_num, by norm_num⟩ -- n=72
  · exact ⟨193, by norm_num, by norm_num, by norm_num⟩ -- n=74
  · exact ⟨2851, by norm_num, by norm_num, by norm_num⟩ -- n=76
  · exact ⟨751, by norm_num, by norm_num, by norm_num⟩ -- n=78
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=80
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩ -- n=82
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩ -- n=84
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩ -- n=86
  · exact ⟨547, by norm_num, by norm_num, by norm_num⟩ -- n=88
  · exact ⟨2003, by norm_num, by norm_num, by norm_num⟩ -- n=90
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩ -- n=92
  · exact ⟨1093, by norm_num, by norm_num, by norm_num⟩ -- n=94
  · exact ⟨4561, by norm_num, by norm_num, by norm_num⟩ -- n=96
  · exact ⟨2377, by norm_num, by norm_num, by norm_num⟩ -- n=98
  · exact ⟨4951, by norm_num, by norm_num, by norm_num⟩ -- n=100
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=102
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩ -- n=104
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=106
  · exact ⟨5779, by norm_num, by norm_num, by norm_num⟩ -- n=108
  · exact ⟨1499, by norm_num, by norm_num, by norm_num⟩ -- n=110

private lemma even_w_1 {n : ℕ} (hlo : 112 ≤ n) (hhi : n ≤ 210) (hm : n % 2 = 0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n * (n - 1) / 2 + 1 ∧ n ≤ (p - 1) ^ 2 := by
  have hcases :
      n = 112 ∨ n = 114 ∨ n = 116 ∨ n = 118 ∨ n = 120 ∨ n = 122 ∨ n = 124 ∨ n = 126 ∨ n = 128 ∨ n = 130 ∨
      n = 132 ∨ n = 134 ∨ n = 136 ∨ n = 138 ∨ n = 140 ∨ n = 142 ∨ n = 144 ∨ n = 146 ∨ n = 148 ∨ n = 150 ∨
      n = 152 ∨ n = 154 ∨ n = 156 ∨ n = 158 ∨ n = 160 ∨ n = 162 ∨ n = 164 ∨ n = 166 ∨ n = 168 ∨ n = 170 ∨
      n = 172 ∨ n = 174 ∨ n = 176 ∨ n = 178 ∨ n = 180 ∨ n = 182 ∨ n = 184 ∨ n = 186 ∨ n = 188 ∨ n = 190 ∨
      n = 192 ∨ n = 194 ∨ n = 196 ∨ n = 198 ∨ n = 200 ∨ n = 202 ∨ n = 204 ∨ n = 206 ∨ n = 208 ∨ n = 210 := by omega
  rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact ⟨6217, by norm_num, by norm_num, by norm_num⟩ -- n=112
  · exact ⟨3221, by norm_num, by norm_num, by norm_num⟩ -- n=114
  · exact ⟨953, by norm_num, by norm_num, by norm_num⟩ -- n=116
  · exact ⟨863, by norm_num, by norm_num, by norm_num⟩ -- n=118
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=120
  · exact ⟨3691, by norm_num, by norm_num, by norm_num⟩ -- n=122
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=124
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩ -- n=126
  · exact ⟨739, by norm_num, by norm_num, by norm_num⟩ -- n=128
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩ -- n=130
  · exact ⟨8647, by norm_num, by norm_num, by norm_num⟩ -- n=132
  · exact ⟨557, by norm_num, by norm_num, by norm_num⟩ -- n=134
  · exact ⟨9181, by norm_num, by norm_num, by norm_num⟩ -- n=136
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=138
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=140
  · exact ⟨2503, by norm_num, by norm_num, by norm_num⟩ -- n=142
  · exact ⟨1471, by norm_num, by norm_num, by norm_num⟩ -- n=144
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩ -- n=146
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=148
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩ -- n=150
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=152
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩ -- n=154
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩ -- n=156
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩ -- n=158
  · exact ⟨12721, by norm_num, by norm_num, by norm_num⟩ -- n=160
  · exact ⟨6521, by norm_num, by norm_num, by norm_num⟩ -- n=162
  · exact ⟨13367, by norm_num, by norm_num, by norm_num⟩ -- n=164
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩ -- n=166
  · exact ⟨14029, by norm_num, by norm_num, by norm_num⟩ -- n=168
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩ -- n=170
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩ -- n=172
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩ -- n=174
  · exact ⟨15401, by norm_num, by norm_num, by norm_num⟩ -- n=176
  · exact ⟨7877, by norm_num, by norm_num, by norm_num⟩ -- n=178
  · exact ⟨16111, by norm_num, by norm_num, by norm_num⟩ -- n=180
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=182
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩ -- n=184
  · exact ⟨1229, by norm_num, by norm_num, by norm_num⟩ -- n=186
  · exact ⟨17579, by norm_num, by norm_num, by norm_num⟩ -- n=188
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩ -- n=190
  · exact ⟨1667, by norm_num, by norm_num, by norm_num⟩ -- n=192
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=194
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=196
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=198
  · exact ⟨2843, by norm_num, by norm_num, by norm_num⟩ -- n=200
  · exact ⟨10151, by norm_num, by norm_num, by norm_num⟩ -- n=202
  · exact ⟨20707, by norm_num, by norm_num, by norm_num⟩ -- n=204
  · exact ⟨5279, by norm_num, by norm_num, by norm_num⟩ -- n=206
  · exact ⟨21529, by norm_num, by norm_num, by norm_num⟩ -- n=208
  · exact ⟨10973, by norm_num, by norm_num, by norm_num⟩ -- n=210

private lemma even_w_2 {n : ℕ} (hlo : 212 ≤ n) (hhi : n ≤ 310) (hm : n % 2 = 0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n * (n - 1) / 2 + 1 ∧ n ≤ (p - 1) ^ 2 := by
  have hcases :
      n = 212 ∨ n = 214 ∨ n = 216 ∨ n = 218 ∨ n = 220 ∨ n = 222 ∨ n = 224 ∨ n = 226 ∨ n = 228 ∨ n = 230 ∨
      n = 232 ∨ n = 234 ∨ n = 236 ∨ n = 238 ∨ n = 240 ∨ n = 242 ∨ n = 244 ∨ n = 246 ∨ n = 248 ∨ n = 250 ∨
      n = 252 ∨ n = 254 ∨ n = 256 ∨ n = 258 ∨ n = 260 ∨ n = 262 ∨ n = 264 ∨ n = 266 ∨ n = 268 ∨ n = 270 ∨
      n = 272 ∨ n = 274 ∨ n = 276 ∨ n = 278 ∨ n = 280 ∨ n = 282 ∨ n = 284 ∨ n = 286 ∨ n = 288 ∨ n = 290 ∨
      n = 292 ∨ n = 294 ∨ n = 296 ∨ n = 298 ∨ n = 300 ∨ n = 302 ∨ n = 304 ∨ n = 306 ∨ n = 308 ∨ n = 310 := by omega
  rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact ⟨22367, by norm_num, by norm_num, by norm_num⟩ -- n=212
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=214
  · exact ⟨2111, by norm_num, by norm_num, by norm_num⟩ -- n=216
  · exact ⟨11827, by norm_num, by norm_num, by norm_num⟩ -- n=218
  · exact ⟨24091, by norm_num, by norm_num, by norm_num⟩ -- n=220
  · exact ⟨6133, by norm_num, by norm_num, by norm_num⟩ -- n=222
  · exact ⟨24977, by norm_num, by norm_num, by norm_num⟩ -- n=224
  · exact ⟨12713, by norm_num, by norm_num, by norm_num⟩ -- n=226
  · exact ⟨3697, by norm_num, by norm_num, by norm_num⟩ -- n=228
  · exact ⟨823, by norm_num, by norm_num, by norm_num⟩ -- n=230
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩ -- n=232
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩ -- n=234
  · exact ⟨2521, by norm_num, by norm_num, by norm_num⟩ -- n=236
  · exact ⟨641, by norm_num, by norm_num, by norm_num⟩ -- n=238
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=240
  · exact ⟨2083, by norm_num, by norm_num, by norm_num⟩ -- n=242
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=244
  · exact ⟨3767, by norm_num, by norm_num, by norm_num⟩ -- n=246
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩ -- n=248
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩ -- n=250
  · exact ⟨31627, by norm_num, by norm_num, by norm_num⟩ -- n=252
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=254
  · exact ⟨4663, by norm_num, by norm_num, by norm_num⟩ -- n=256
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩ -- n=258
  · exact ⟨3061, by norm_num, by norm_num, by norm_num⟩ -- n=260
  · exact ⟨2137, by norm_num, by norm_num, by norm_num⟩ -- n=262
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩ -- n=264
  · exact ⟨17623, by norm_num, by norm_num, by norm_num⟩ -- n=266
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=268
  · exact ⟨1297, by norm_num, by norm_num, by norm_num⟩ -- n=270
  · exact ⟨36857, by norm_num, by norm_num, by norm_num⟩ -- n=272
  · exact ⟨18701, by norm_num, by norm_num, by norm_num⟩ -- n=274
  · exact ⟨37951, by norm_num, by norm_num, by norm_num⟩ -- n=276
  · exact ⟨4813, by norm_num, by norm_num, by norm_num⟩ -- n=278
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩ -- n=280
  · exact ⟨1801, by norm_num, by norm_num, by norm_num⟩ -- n=282
  · exact ⟨5741, by norm_num, by norm_num, by norm_num⟩ -- n=284
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=286
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=288
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=290
  · exact ⟨42487, by norm_num, by norm_num, by norm_num⟩ -- n=292
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩ -- n=294
  · exact ⟨43661, by norm_num, by norm_num, by norm_num⟩ -- n=296
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=298
  · exact ⟨44851, by norm_num, by norm_num, by norm_num⟩ -- n=300
  · exact ⟨1033, by norm_num, by norm_num, by norm_num⟩ -- n=302
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩ -- n=304
  · exact ⟨23333, by norm_num, by norm_num, by norm_num⟩ -- n=306
  · exact ⟨47279, by norm_num, by norm_num, by norm_num⟩ -- n=308
  · exact ⟨5987, by norm_num, by norm_num, by norm_num⟩ -- n=310

private lemma even_w_3 {n : ℕ} (hlo : 312 ≤ n) (hhi : n ≤ 410) (hm : n % 2 = 0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n * (n - 1) / 2 + 1 ∧ n ≤ (p - 1) ^ 2 := by
  have hcases :
      n = 312 ∨ n = 314 ∨ n = 316 ∨ n = 318 ∨ n = 320 ∨ n = 322 ∨ n = 324 ∨ n = 326 ∨ n = 328 ∨ n = 330 ∨
      n = 332 ∨ n = 334 ∨ n = 336 ∨ n = 338 ∨ n = 340 ∨ n = 342 ∨ n = 344 ∨ n = 346 ∨ n = 348 ∨ n = 350 ∨
      n = 352 ∨ n = 354 ∨ n = 356 ∨ n = 358 ∨ n = 360 ∨ n = 362 ∨ n = 364 ∨ n = 366 ∨ n = 368 ∨ n = 370 ∨
      n = 372 ∨ n = 374 ∨ n = 376 ∨ n = 378 ∨ n = 380 ∨ n = 382 ∨ n = 384 ∨ n = 386 ∨ n = 388 ∨ n = 390 ∨
      n = 392 ∨ n = 394 ∨ n = 396 ∨ n = 398 ∨ n = 400 ∨ n = 402 ∨ n = 404 ∨ n = 406 ∨ n = 408 ∨ n = 410 := by omega
  rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=312
  · exact ⟨24571, by norm_num, by norm_num, by norm_num⟩ -- n=314
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩ -- n=316
  · exact ⟨12601, by norm_num, by norm_num, by norm_num⟩ -- n=318
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩ -- n=320
  · exact ⟨25841, by norm_num, by norm_num, by norm_num⟩ -- n=322
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩ -- n=324
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩ -- n=326
  · exact ⟨53629, by norm_num, by norm_num, by norm_num⟩ -- n=328
  · exact ⟨27143, by norm_num, by norm_num, by norm_num⟩ -- n=330
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=332
  · exact ⟨13903, by norm_num, by norm_num, by norm_num⟩ -- n=334
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=336
  · exact ⟨28477, by norm_num, by norm_num, by norm_num⟩ -- n=338
  · exact ⟨8233, by norm_num, by norm_num, by norm_num⟩ -- n=340
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=342
  · exact ⟨58997, by norm_num, by norm_num, by norm_num⟩ -- n=344
  · exact ⟨2713, by norm_num, by norm_num, by norm_num⟩ -- n=346
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩ -- n=348
  · exact ⟨15269, by norm_num, by norm_num, by norm_num⟩ -- n=350
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩ -- n=352
  · exact ⟨4463, by norm_num, by norm_num, by norm_num⟩ -- n=354
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=356
  · exact ⟨1997, by norm_num, by norm_num, by norm_num⟩ -- n=358
  · exact ⟨64621, by norm_num, by norm_num, by norm_num⟩ -- n=360
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=362
  · exact ⟨66067, by norm_num, by norm_num, by norm_num⟩ -- n=364
  · exact ⟨16699, by norm_num, by norm_num, by norm_num⟩ -- n=366
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩ -- n=368
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=370
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩ -- n=372
  · exact ⟨8719, by norm_num, by norm_num, by norm_num⟩ -- n=374
  · exact ⟨70501, by norm_num, by norm_num, by norm_num⟩ -- n=376
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=378
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩ -- n=380
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=382
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩ -- n=384
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩ -- n=386
  · exact ⟨75079, by norm_num, by norm_num, by norm_num⟩ -- n=388
  · exact ⟨431, by norm_num, by norm_num, by norm_num⟩ -- n=390
  · exact ⟨6967, by norm_num, by norm_num, by norm_num⟩ -- n=392
  · exact ⟨38711, by norm_num, by norm_num, by norm_num⟩ -- n=394
  · exact ⟨11173, by norm_num, by norm_num, by norm_num⟩ -- n=396
  · exact ⟨19751, by norm_num, by norm_num, by norm_num⟩ -- n=398
  · exact ⟨79801, by norm_num, by norm_num, by norm_num⟩ -- n=400
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩ -- n=402
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩ -- n=404
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩ -- n=406
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩ -- n=408
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩ -- n=410

private lemma even_w_4 {n : ℕ} (hlo : 412 ≤ n) (hhi : n ≤ 500) (hm : n % 2 = 0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n * (n - 1) / 2 + 1 ∧ n ≤ (p - 1) ^ 2 := by
  have hcases :
      n = 412 ∨ n = 414 ∨ n = 416 ∨ n = 418 ∨ n = 420 ∨ n = 422 ∨ n = 424 ∨ n = 426 ∨ n = 428 ∨ n = 430 ∨
      n = 432 ∨ n = 434 ∨ n = 436 ∨ n = 438 ∨ n = 440 ∨ n = 442 ∨ n = 444 ∨ n = 446 ∨ n = 448 ∨ n = 450 ∨
      n = 452 ∨ n = 454 ∨ n = 456 ∨ n = 458 ∨ n = 460 ∨ n = 462 ∨ n = 464 ∨ n = 466 ∨ n = 468 ∨ n = 470 ∨
      n = 472 ∨ n = 474 ∨ n = 476 ∨ n = 478 ∨ n = 480 ∨ n = 482 ∨ n = 484 ∨ n = 486 ∨ n = 488 ∨ n = 490 ∨
      n = 492 ∨ n = 494 ∨ n = 496 ∨ n = 498 ∨ n = 500 := by omega
  rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩ -- n=412
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=414
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=416
  · exact ⟨43577, by norm_num, by norm_num, by norm_num⟩ -- n=418
  · exact ⟨87991, by norm_num, by norm_num, by norm_num⟩ -- n=420
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩ -- n=422
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=424
  · exact ⟨45263, by norm_num, by norm_num, by norm_num⟩ -- n=426
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=428
  · exact ⟨23059, by norm_num, by norm_num, by norm_num⟩ -- n=430
  · exact ⟨93097, by norm_num, by norm_num, by norm_num⟩ -- n=432
  · exact ⟨4271, by norm_num, by norm_num, by norm_num⟩ -- n=434
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=436
  · exact ⟨1709, by norm_num, by norm_num, by norm_num⟩ -- n=438
  · exact ⟨96581, by norm_num, by norm_num, by norm_num⟩ -- n=440
  · exact ⟨48731, by norm_num, by norm_num, by norm_num⟩ -- n=442
  · exact ⟨98347, by norm_num, by norm_num, by norm_num⟩ -- n=444
  · exact ⟨24809, by norm_num, by norm_num, by norm_num⟩ -- n=446
  · exact ⟨100129, by norm_num, by norm_num, by norm_num⟩ -- n=448
  · exact ⟨50513, by norm_num, by norm_num, by norm_num⟩ -- n=450
  · exact ⟨14561, by norm_num, by norm_num, by norm_num⟩ -- n=452
  · exact ⟨6427, by norm_num, by norm_num, by norm_num⟩ -- n=454
  · exact ⟨9431, by norm_num, by norm_num, by norm_num⟩ -- n=456
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩ -- n=458
  · exact ⟨193, by norm_num, by norm_num, by norm_num⟩ -- n=460
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩ -- n=462
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩ -- n=464
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩ -- n=466
  · exact ⟨109279, by norm_num, by norm_num, by norm_num⟩ -- n=468
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=470
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=472
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩ -- n=474
  · exact ⟨113051, by norm_num, by norm_num, by norm_num⟩ -- n=476
  · exact ⟨2591, by norm_num, by norm_num, by norm_num⟩ -- n=478
  · exact ⟨1493, by norm_num, by norm_num, by norm_num⟩ -- n=480
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩ -- n=482
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩ -- n=484
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩ -- n=486
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩ -- n=488
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩ -- n=490
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩ -- n=492
  · exact ⟨4349, by norm_num, by norm_num, by norm_num⟩ -- n=494
  · exact ⟨122761, by norm_num, by norm_num, by norm_num⟩ -- n=496
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩ -- n=498
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩ -- n=500

/-- Every even integer `n ∈ [12, 500]` admits a prime divisor `p ∣ n * (n - 1) / 2 + 1`
with `n ≤ (p - 1)^2`. -/
private lemma even_le_500_witness {n : ℕ} (hn12 : 12 ≤ n) (hnle : n ≤ 500) (hev : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n * (n - 1) / 2 + 1 ∧ n ≤ (p - 1) ^ 2 := by
  have hm : n % 2 = 0 := Nat.even_iff.mp hev
  by_cases h0 : n ≤ 110
  · exact even_w_0 hn12 h0 hm
  · by_cases h1 : n ≤ 210
    · exact even_w_1 (by omega) h1 hm
    · by_cases h2 : n ≤ 310
      · exact even_w_2 (by omega) h2 hm
      · by_cases h3 : n ≤ 410
        · exact even_w_3 (by omega) h3 hm
        · exact even_w_4 (by omega) hnle hm

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn12 hev hdvd2 _ ⟨Y, huniq, heq2⟩
  have hsmooth : ∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n :=
    fun p hp hpd => no_large_prime_divisor Y huniq hp hpd
  by_cases hn502 : 502 ≤ n
  · have hmod : n % 4 = 0 ∨ n % 4 = 2 := by
      have h2 := Nat.even_iff.mp hev; omega
    rcases hmod with hm0 | hm2
    · exact h1 n (by omega) hm0 hdvd2 hsmooth ⟨Y, huniq, heq2⟩
    · exact h2 n hn502 hm2 hdvd2 hsmooth ⟨Y, huniq, heq2⟩
  · obtain ⟨p, hp, hpd, hge⟩ := even_le_500_witness hn12 (by have := Nat.even_iff.mp hev; omega) hev
    exact not_lt_of_ge hge (hsmooth p hp hpd)

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1
