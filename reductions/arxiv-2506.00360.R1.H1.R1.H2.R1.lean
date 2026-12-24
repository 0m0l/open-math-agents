import OMAReductions.R_arxiv_2506_00360_R1_H1_R1
import Mathlib

/-!
# Johnson-scheme divisibility obstruction for `arxiv-2506.00360.R1.H1.R1.H2`

For any tiling `(insert 1 (transpositions n), Y)` of `S_n` (`n ≥ 11`) and `k = n / 2`,
we prove unconditionally—with an elementary down-up (`UᵀU`) positivity argument on
`k`-subsets, avoiding representation theory—that:

  `(n * (n - 1) / 2 + 1) ∣ k! * (n - k)!`.

### Proof sketch
Fix a `k`-subset `I₀ : Finset (Fin n)` and set
`ν(J) = |{y ∈ Y | y(I₀) = J}|` for each `J` of cardinality `k`.
Unique tiling by `T = {1} ∪ transpositions n` gives, for every `k`-subset `J`,

  `(1 + C(k,2) + C(n-k,2)) ν(J) + ∑_{a ∈ J, b ∉ J} ν((J \ {a}) ∪ {b}) = k! (n-k)!`.

Setting `d = n(n-1)/2 + 1 = 1 + C(k,2) + C(n-k,2) + k(n-k)`, `c = k!(n-k)!`, and
`f(J) = d ν(J) - c`, we get `(1 + C(k,2) + C(n-k,2)) f(J) + (L f)(J) = 0`, where `L` is the
adjacency operator of the Johnson graph `J(n, k)`.
For the up operator `(U f)(K) = ∑_{x ∈ K} f(K \ {x}) (|K| = k + 1)`, double counting yields

  `∑_{|K|=k+1} (U f)(K)² = (n - k) ∑_{|J|=k} f(J)² + ∑_{|J|=k} f(J) (L f)(J)`.

Hence

  `0 = (1 + C(k,2) + C(n-k,2) - (n - k)) ∑ f(J)² + ∑ (U f)(K)²`.

For `n ≥ 11` and `k = n / 2`, `1 + C(k,2) + C(n-k,2) > n - k`, forcing `f(J) = 0`
for all `J`, and thus `d ∣ k! (n - k)!`.

This immediately eliminates 48 of the 101 values of `n ∈ [11, 500]` satisfying
`d ∣ (n - 2)!`, including `n = 11 (d = 56, 7 ∤ 5!6!)`, `n = 18 (d = 154, 11 ∤ 9!²)`,
`n = 37 (d = 667)`, `n = 46 (d = 1036)`, `n = 51 (d = 1276)`, `n = 62, 66, 68, ...`.

The remaining cases are split by parity of `n` into `H1` (even `n`) and `H2` (odd `n`).
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1

open OMA.S_arxiv_2506_00360 Finset

/-- Remaining even `n ≥ 12` passing both `d ∣ (n-2)!` and `d ∣ (n/2)! * (n - n/2)!`. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → Even n →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n / 2) * Nat.factorial (n - n / 2) →
    ¬ ∃ Y : Set (SymmetricGroup n),
      (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (n * (n - 1) / 2 + 1) *
          {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (n - 2))

/-- Remaining odd `n ≥ 13` passing both `d ∣ (n-2)!` and `d ∣ (n/2)! * (n - n/2)!`. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → Odd n →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n / 2) * Nat.factorial (n - n / 2) →
    ¬ ∃ Y : Set (SymmetricGroup n),
      (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (n * (n - 1) / 2 + 1) *
          {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (n - 2))

/-- Count of permutations in `S_n` mapping a fixed `k`-subset `I₀` onto a `k`-subset `J`. -/
lemma card_perm_image_eq {n k : ℕ} (I₀ J : Finset (Fin n))
    (hI : I₀.card = k) (hJ : J.card = k) :
    (Finset.univ.filter fun g : SymmetricGroup n => I₀.image (⇑g) = J).card =
      k.factorial * (n - k).factorial := by
  classical
  have hIc : I₀ᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hI]
  have hJc : Jᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hJ]
  have e : {g : SymmetricGroup n // I₀.image (⇑g) = J} ≃
      (I₀ ≃ J) × ((I₀ᶜ : Finset (Fin n)) ≃ (Jᶜ : Finset (Fin n))) :=
    { toFun := fun ⟨g, hg⟩ =>
        ( { toFun := fun ⟨x, hx⟩ => ⟨g x, by rw [← hg]; exact mem_image_of_mem g hx⟩
            invFun := fun ⟨y, hy⟩ => ⟨g.symm y, by
              rw [← hg, mem_image] at hy
              obtain ⟨x, hx, rfl⟩ := hy
              simpa using hx⟩
            left_inv := fun ⟨x, _⟩ => by ext; simp
            right_inv := fun ⟨y, _⟩ => by ext; simp },
          { toFun := fun ⟨x, hx⟩ => ⟨g x, by
              rw [mem_compl] at hx ⊢
              intro hmem
              rw [← hg, mem_image] at hmem
              obtain ⟨x', hx', hxx'⟩ := hmem
              exact hx (g.injective hxx' ▸ hx')⟩
            invFun := fun ⟨y, hy⟩ => ⟨g.symm y, by
              rw [mem_compl] at hy ⊢
              intro hmem
              exact hy (by rw [← hg, mem_image]; exact ⟨g.symm y, hmem, by simp⟩)⟩
            left_inv := fun ⟨x, _⟩ => by ext; simp
            right_inv := fun ⟨y, _⟩ => by ext; simp } )
      invFun := fun ⟨e₁, e₂⟩ =>
        ⟨ { toFun := fun x =>
              if hx : x ∈ I₀ then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, mem_compl.mpr hx⟩).1
            invFun := fun y =>
              if hy : y ∈ J then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, mem_compl.mpr hy⟩).1
            left_inv := fun x => by
              by_cases hx : x ∈ I₀
              · have hy : (e₁ ⟨x, hx⟩).1 ∈ J := (e₁ ⟨x, hx⟩).2
                simp [hx, hy]
              · have hy : (e₂ ⟨x, mem_compl.mpr hx⟩).1 ∉ J :=
                  mem_compl.mp (e₂ ⟨x, mem_compl.mpr hx⟩).2
                simp [hx, hy]
            right_inv := fun y => by
              by_cases hy : y ∈ J
              · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ I₀ := (e₁.symm ⟨y, hy⟩).2
                simp [hy, hx]
              · have hx : (e₂.symm ⟨y, mem_compl.mpr hy⟩).1 ∉ I₀ :=
                  mem_compl.mp (e₂.symm ⟨y, mem_compl.mpr hy⟩).2
                simp [hy, hx] },
          by
            ext y
            simp only [mem_image, Equiv.coe_fn_mk]
            constructor
            · rintro ⟨x, hx, rfl⟩
              simp [hx]
            · intro hy
              exact ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, by simp⟩ ⟩
      left_inv := fun ⟨g, _⟩ => by
        ext x
        by_cases hx : x ∈ I₀ <;> simp
      right_inv := fun ⟨e₁, e₂⟩ => by
        ext x
        · simp
        · have hx : x.1 ∉ I₀ := mem_compl.mp x.2
          simp [hx] }
  have hcard : Fintype.card {g : SymmetricGroup n // I₀.image (⇑g) = J} =
      Fintype.card ((I₀ ≃ J) × ((I₀ᶜ : Finset (Fin n)) ≃ (Jᶜ : Finset (Fin n)))) :=
    Fintype.card_congr e
  rw [Fintype.card_subtype] at hcard
  rw [hcard, Fintype.card_prod]
  have eI : I₀ ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI])
  have eJ : J ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ])
  have eIc : (I₀ᶜ : Finset (Fin n)) ≃ Fin (n - k) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIc])
  have eJc : (Jᶜ : Finset (Fin n)) ≃ Fin (n - k) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJc])
  rw [Fintype.card_congr (Equiv.equivCongr eI eJ),
      Fintype.card_congr (Equiv.equivCongr eIc eJc),
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- Johnson graph up-down identity:
`∑_{|K|=k+1} (∑_{x ∈ K} f (K.erase x))² = (n - k) ∑_{|J|=k} f(J)² + ∑_{|J|=k} f(J) ∑_{a ∈ J, b ∉ J} f((J.erase a).insert b)`. -/
lemma johnson_down_up (n k : ℕ) (f : Finset (Fin n) → ℝ) :
    let Jset := (Finset.univ : Finset (Fin n)).powersetCard k
    let Kset := (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
    ∑ K ∈ Kset, (∑ x ∈ K, f (K.erase x)) ^ 2 =
      ((n - k : ℕ) : ℝ) * ∑ J ∈ Jset, f J ^ 2 +
        ∑ J ∈ Jset, f J * ∑ a ∈ J, ∑ b ∈ Jᶜ, f (insert b (J.erase a)) := by
  classical
  intro Jset Kset
  have hexpand : ∑ K ∈ Kset, (∑ x ∈ K, f (K.erase x)) ^ 2 =
      ∑ K ∈ Kset, ∑ y ∈ K, f (K.erase y) ^ 2 +
      ∑ K ∈ Kset, ∑ y ∈ K, ∑ x ∈ K.erase y, f (K.erase y) * f (K.erase x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun K _ => ?_
    rw [sq, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [mul_sum, ← sum_erase_add K (fun x => f (K.erase y) * f (K.erase x)) hy, add_comm, sq]
  rw [hexpand]
  congr 1
  · -- Diagonal term: reindex (K, y) ↦ (J = K.erase y, y ∈ Jᶜ)
    rw [mul_sum]
    have h1 : ∑ K ∈ Kset, ∑ y ∈ K, f (K.erase y) ^ 2 =
        ∑ p ∈ Kset.sigma (fun K => K), f (p.1.erase p.2) ^ 2 := by
      rw [sum_sigma]
    have h2 : ∑ J ∈ Jset, ((n - k : ℕ) : ℝ) * f J ^ 2 =
        ∑ q ∈ Jset.sigma (fun J => Jᶜ), f q.1 ^ 2 := by
      rw [sum_sigma]
      refine sum_congr rfl fun J hJ => ?_
      dsimp only
      rw [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, (mem_powersetCard.mp hJ).2]
    rw [h1, h2]
    refine sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨K, y⟩ hp
      simp only [mem_sigma] at hp ⊢
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_erase_of_mem hp.2, (mem_powersetCard.mp hp.1).2]; omega
      · exact mem_compl.mpr (notMem_erase y K)
    · intro ⟨K₁, y₁⟩ hp₁ ⟨K₂, y₂⟩ hp₂ heq
      simp only [mem_sigma] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      obtain ⟨hJ, hy⟩ := heq
      subst hy
      have : K₁ = K₂ := by
        rw [← insert_erase hp₁.2, ← insert_erase hp₂.2, hJ]
      exact Sigma.ext this (by simp)
    · intro ⟨J, y⟩ hq
      simp only [mem_sigma, mem_compl] at hq
      refine ⟨⟨insert y J, y⟩, ?_, ?_⟩
      · simp only [mem_sigma]
        refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self y J⟩
        rw [card_insert_of_notMem hq.2, (mem_powersetCard.mp hq.1).2]
      · simp [erase_insert hq.2]
    · intro _ _; rfl
  · -- Off-diagonal term: reindex (K, y, x) ↦ (J = K.erase y, a = x ∈ J, b = y ∈ Jᶜ)
    have h1 : ∑ K ∈ Kset, ∑ y ∈ K, ∑ x ∈ K.erase y, f (K.erase y) * f (K.erase x) =
        ∑ p ∈ (Kset.sigma fun K => K).sigma (fun q => q.1.erase q.2),
          f (p.1.1.erase p.1.2) * f (p.1.1.erase p.2) := by
      simp only [sum_sigma]
    have h2 : ∑ J ∈ Jset, f J * ∑ a ∈ J, ∑ b ∈ Jᶜ, f (insert b (J.erase a)) =
        ∑ q ∈ (Jset.sigma fun J => J).sigma (fun p => p.1ᶜ),
          f q.1.1 * f (insert q.2 (q.1.1.erase q.1.2)) := by
      simp only [sum_sigma, mul_sum]
    rw [h1, h2]
    refine sum_bij (fun p _ => ⟨⟨p.1.1.erase p.1.2, p.2⟩, p.1.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨⟨K, y⟩, x⟩ hp
      simp only [mem_sigma] at hp ⊢
      refine ⟨⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, hp.2⟩, mem_compl.mpr (notMem_erase y K)⟩
      rw [card_erase_of_mem hp.1.2, (mem_powersetCard.mp hp.1.1).2]; omega
    · intro ⟨⟨K₁, y₁⟩, x₁⟩ hp₁ ⟨⟨K₂, y₂⟩, x₂⟩ hp₂ heq
      simp only [mem_sigma] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      obtain ⟨⟨hJ, hx⟩, hy⟩ := heq
      subst hx; subst hy
      have hK : K₁ = K₂ := by rw [← insert_erase hp₁.1.2, ← insert_erase hp₂.1.2, hJ]
      subst hK; rfl
    · intro ⟨⟨J, a⟩, b⟩ hq
      simp only [mem_sigma, mem_compl] at hq
      refine ⟨⟨⟨insert b J, b⟩, a⟩, ?_, ?_⟩
      · simp only [mem_sigma]
        refine ⟨⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self b J⟩, ?_⟩
        · rw [card_insert_of_notMem hq.2, (mem_powersetCard.mp hq.1.1).2]
        · rw [erase_insert hq.2]; exact hq.1.2
      · simp [erase_insert hq.2]
    · intro ⟨⟨K, y⟩, x⟩ hp
      simp only [mem_sigma] at hp
      have hxy : x ≠ y := (mem_erase.mp hp.2).1
      have heq : insert y ((K.erase y).erase x) = K.erase x := by
        rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨hxy.symm, hp.1.2⟩)]
      dsimp only
      rw [heq]

/-- Row-sum identity for `T = {1} ∪ transpositions n` acting on `k`-subsets. -/
lemma johnson_tile_eq {n k : ℕ} (Y : Set (SymmetricGroup n))
    (huniq : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g)
    (I₀ J : Finset (Fin n)) (hI : I₀.card = k) (hJ : J.card = k) :
    let ν : Finset (Fin n) → ℕ := fun S => {y : SymmetricGroup n | y ∈ Y ∧ I₀.image (⇑y) = S}.ncard
    (1 + k * (k - 1) / 2 + (n - k) * (n - k - 1) / 2) * ν J +
      ∑ a ∈ J, ∑ b ∈ Jᶜ, ν (insert b (J.erase a)) =
      k.factorial * (n - k).factorial := by
  classical
  intro ν
  let Tfin : Finset (SymmetricGroup n) := Finset.univ.filter fun t => t ∈ insert 1 (transpositions n)
  let Yfin : Finset (SymmetricGroup n) := Finset.univ.filter fun y => y ∈ Y
  have hLHS : ∑ t ∈ Tfin, (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(t * y)) = J).card =
      k.factorial * (n - k).factorial := by
    have h1 : ∑ t ∈ Tfin, (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(t * y)) = J).card =
        (Tfin.sigma fun t => Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(t * y)) = J).card :=
      (card_sigma _ _).symm
    rw [h1, ← card_perm_image_eq I₀ J hI hJ]
    refine card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
    · intro ⟨t, y⟩ hp
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp ⊢
      exact hp.2.2
    · intro ⟨t₁, y₁⟩ hp₁ ⟨t₂, y₂⟩ hp₂ heq
      dsimp only at heq
      have ht₁ : t₁ ∈ insert 1 (transpositions n) := (mem_filter.mp (mem_sigma.mp hp₁).1).2
      have hy₁ : y₁ ∈ Y := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hp₁).2).1).2
      have ht₂ : t₂ ∈ insert 1 (transpositions n) := (mem_filter.mp (mem_sigma.mp hp₂).1).2
      have hy₂ : y₂ ∈ Y := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hp₂).2).1).2
      have hu := (huniq (t₁ * y₁)).unique (y₁ := (t₁, y₁)) (y₂ := (t₂, y₂))
        ⟨ht₁, hy₁, rfl⟩ ⟨ht₂, hy₂, heq.symm⟩
      simp only [Prod.mk.injEq] at hu
      exact Sigma.ext hu.1 (by simp [hu.2])
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      obtain ⟨⟨t, y⟩, ⟨ht, hy, hmul⟩, _⟩ := huniq g
      refine ⟨⟨t, y⟩, ?_, hmul⟩
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, hmul.symm ▸ hg⟩⟩
  have hnu_eq : ∀ S : Finset (Fin n), (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑y) = S).card = ν S := by
    intro S
    have hset : {y : SymmetricGroup n | y ∈ Y ∧ I₀.image (⇑y) = S} =
        ((Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑y) = S) : Set (SymmetricGroup n)) := by
      ext y; simp [Yfin]
    change (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑y) = S).card =
      {y : SymmetricGroup n | y ∈ Y ∧ I₀.image (⇑y) = S}.ncard
    rw [hset, Set.ncard_coe_finset]
  have hswap_img : ∀ (a b : Fin n) (y : SymmetricGroup n),
      I₀.image (⇑(Equiv.swap a b * y)) = J ↔ I₀.image (⇑y) = J.image (Equiv.swap a b) := by
    intro a b y
    constructor
    · intro h
      ext x
      simp only [mem_image, ← h, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Equiv.swap a b (y i), ⟨i, hi, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, by simp⟩
    · intro h
      ext x
      simp only [mem_image, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hyi : y i ∈ J.image (Equiv.swap a b) := h ▸ mem_image_of_mem y hi
        obtain ⟨z, hz, hzy⟩ := mem_image.mp hyi
        rw [← hzy, Equiv.swap_apply_self]
        exact hz
      · intro hx
        have hx' : Equiv.swap a b x ∈ I₀.image (⇑y) := h.symm ▸ mem_image_of_mem _ hx
        obtain ⟨i, hi, hix⟩ := mem_image.mp hx'
        exact ⟨i, hi, by rw [hix, Equiv.swap_apply_self]⟩
  have hswap_preserve : ∀ (a b : Fin n),
      (a ∈ J ∧ b ∈ J) ∨ (a ∉ J ∧ b ∉ J) → J.image (Equiv.swap a b) = J := by
    intro a b hab
    ext x
    simp only [mem_image]
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases hza : z = a
        · subst hza; simpa using hb
        · by_cases hzb : z = b
          · subst hzb; simpa using ha
          · rwa [Equiv.swap_apply_of_ne_of_ne hza hzb]
      · intro hx
        refine ⟨Equiv.swap a b x, ?_, by simp⟩
        by_cases hxa : x = a
        · subst hxa; simpa using hb
        · by_cases hxb : x = b
          · subst hxb; simpa using ha
          · rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]
    · constructor
      · rintro ⟨z, hz, rfl⟩
        rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact ha hz) (by rintro rfl; exact hb hz)]
        exact hz
      · intro hx
        exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact ha hx) (by rintro rfl; exact hb hx)⟩
  have hswap_cross : ∀ (a b : Fin n), a ∈ J → b ∉ J →
      J.image (Equiv.swap a b) = insert b (J.erase a) := by
    intro a b ha hb
    ext x
    simp only [mem_image, mem_insert, mem_erase]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hza : z = a
      · left; subst hza; simp
      · right
        have hzb : z ≠ b := fun h => hb (h ▸ hz)
        rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
        exact ⟨hza, hz⟩
    · rintro (rfl | ⟨hxa, hx⟩)
      · exact ⟨a, ha, by simp⟩
      · have hxb : x ≠ b := fun h => hb (h ▸ hx)
        exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
  have hswap_eq_iff : ∀ {a b c d : Fin n}, a ≠ b → c ≠ d →
      (Equiv.swap a b = Equiv.swap c d ↔ ({a, b} : Finset (Fin n)) = {c, d}) :=
    fun hab hcd => OMA.R_arxiv_2506_00360_R1_H1_R1.swap_eq_swap_iff hab hcd
  let f_pair : Finset (Fin n) → SymmetricGroup n := fun s =>
    if hs : s.card = 2 then
      Equiv.swap (Finset.card_eq_two.mp hs).choose (Finset.card_eq_two.mp hs).choose_spec.choose
    else 1
  have hfp_mem : ∀ s : Finset (Fin n), s.card = 2 →
      f_pair s ∈ transpositions n := by
    intro s hs
    simp only [f_pair, dif_pos hs]
    exact ⟨_, _, (Finset.card_eq_two.mp hs).choose_spec.choose_spec.1, rfl⟩
  have hfp_eq : ∀ {a b : Fin n}, a ≠ b → f_pair {a, b} = Equiv.swap a b := by
    intro a b hab
    have hs : ({a, b} : Finset (Fin n)).card = 2 := card_pair hab
    simp only [f_pair, dif_pos hs]
    have spec := (Finset.card_eq_two.mp hs).choose_spec.choose_spec
    exact (hswap_eq_iff spec.1 hab).mpr spec.2.symm
  have hfp_inj : ∀ s₁ s₂ : Finset (Fin n), s₁.card = 2 → s₂.card = 2 →
      f_pair s₁ = f_pair s₂ → s₁ = s₂ := by
    intro s₁ s₂ h1 h2 heq
    simp only [f_pair, dif_pos h1, dif_pos h2] at heq
    have sp1 := (Finset.card_eq_two.mp h1).choose_spec.choose_spec
    have sp2 := (Finset.card_eq_two.mp h2).choose_spec.choose_spec
    rw [sp1.2, sp2.2]
    exact (hswap_eq_iff sp1.1 sp2.1).mp heq
  let T_in : Finset (SymmetricGroup n) := (J.powersetCard 2).image f_pair
  let T_out : Finset (SymmetricGroup n) := (Jᶜ.powersetCard 2).image f_pair
  let T_cross : Finset (SymmetricGroup n) := (J ×ˢ Jᶜ).image fun ab => Equiv.swap ab.1 ab.2
  have h1_not : (1 : SymmetricGroup n) ∉ transpositions n :=
    OMA.R_arxiv_2506_00360_R1_H1_R1.one_not_mem_transpositions n
  have hT_eq : Tfin = insert 1 (T_in ∪ T_out ∪ T_cross) := by
    ext t
    simp only [Tfin, mem_filter, mem_univ, true_and, Set.mem_insert_iff, mem_insert, mem_union]
    constructor
    · rintro (rfl | ⟨a, b, hab, rfl⟩)
      · left; rfl
      · right
        by_cases ha : a ∈ J
        · by_cases hb : b ∈ J
          · left; left
            refine mem_image.mpr ⟨{a, b}, mem_powersetCard.mpr ⟨?_, card_pair hab⟩, hfp_eq hab⟩
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · right
            exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, mem_compl.mpr hb⟩, rfl⟩
        · by_cases hb : b ∈ J
          · right
            exact mem_image.mpr ⟨(b, a), mem_product.mpr ⟨hb, mem_compl.mpr ha⟩, Equiv.swap_comm b a⟩
          · left; right
            refine mem_image.mpr ⟨{a, b}, mem_powersetCard.mpr ⟨?_, card_pair hab⟩, hfp_eq hab⟩
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_compl.mpr ha
            · exact mem_compl.mpr hb
    · rintro (rfl | ((ht | ht) | ht))
      · left; rfl
      · right
        obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
        exact hfp_mem s (mem_powersetCard.mp hs).2
      · right
        obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
        exact hfp_mem s (mem_powersetCard.mp hs).2
      · right
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp ht
        have ⟨ha, hb⟩ := mem_product.mp hab
        exact ⟨a, b, fun h => (mem_compl.mp hb) (h ▸ ha), rfl⟩
  have hd_in_out : Disjoint T_in T_out := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    obtain ⟨s₁, hs₁, rfl⟩ := mem_image.mp ht₁
    obtain ⟨s₂, hs₂, heq⟩ := mem_image.mp ht₂
    have hs := hfp_inj s₂ s₁ (mem_powersetCard.mp hs₂).2 (mem_powersetCard.mp hs₁).2 heq
    subst hs
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [(mem_powersetCard.mp hs₁).2]; decide)
    exact (mem_compl.mp ((mem_powersetCard.mp hs₂).1 hx)) ((mem_powersetCard.mp hs₁).1 hx)
  have hd_inout_cross : Disjoint (T_in ∪ T_out) T_cross := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp ht₂
    have ⟨ha, hb⟩ := mem_product.mp hab
    have hne : a ≠ b := fun h => (mem_compl.mp hb) (h ▸ ha)
    rcases mem_union.mp ht₁ with h | h
    · obtain ⟨s, hs, heq⟩ := mem_image.mp h
      have : s = {a, b} := hfp_inj s {a, b} (mem_powersetCard.mp hs).2 (card_pair hne)
        (heq.trans (hfp_eq hne).symm)
      subst this
      exact (mem_compl.mp hb) ((mem_powersetCard.mp hs).1 (by simp))
    · obtain ⟨s, hs, heq⟩ := mem_image.mp h
      have : s = {a, b} := hfp_inj s {a, b} (mem_powersetCard.mp hs).2 (card_pair hne)
        (heq.trans (hfp_eq hne).symm)
      subst this
      exact (mem_compl.mp ((mem_powersetCard.mp hs).1 (by simp))) ha
  have h1_not_union : (1 : SymmetricGroup n) ∉ T_in ∪ T_out ∪ T_cross := by
    intro h
    apply h1_not
    rcases mem_union.mp h with h' | h'
    · rcases mem_union.mp h' with h'' | h''
      · obtain ⟨s, hs, heq⟩ := mem_image.mp h''
        exact heq ▸ hfp_mem s (mem_powersetCard.mp hs).2
      · obtain ⟨s, hs, heq⟩ := mem_image.mp h''
        exact heq ▸ hfp_mem s (mem_powersetCard.mp hs).2
    · obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_image.mp h'
      have ⟨ha, hb⟩ := mem_product.mp hab
      exact ⟨a, b, fun h => (mem_compl.mp hb) (h ▸ ha), heq⟩
  rw [← hLHS, hT_eq, sum_insert h1_not_union, sum_union hd_inout_cross, sum_union hd_in_out]
  have hsum1 : (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑((1 : SymmetricGroup n) * y)) = J).card = ν J := by
    simp only [one_mul]; exact hnu_eq J
  have hsum_in : ∑ t ∈ T_in, (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(t * y)) = J).card =
      k * (k - 1) / 2 * ν J := by
    have hconst : ∀ t ∈ T_in, (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(t * y)) = J).card = ν J := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      have hsc := (mem_powersetCard.mp hs).2
      obtain ⟨a, b, hab, hseq⟩ := Finset.card_eq_two.mp hsc
      rw [hseq, hfp_eq hab]
      have ha : a ∈ J := (mem_powersetCard.mp hs).1 (by rw [hseq]; simp)
      have hb : b ∈ J := (mem_powersetCard.mp hs).1 (by rw [hseq]; simp)
      have heq_f : (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(Equiv.swap a b * y)) = J) =
          (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑y) = J) := by
        ext y; simp only [mem_filter]; rw [hswap_img, hswap_preserve a b (Or.inl ⟨ha, hb⟩)]
      rw [heq_f, hnu_eq]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
    have hcard_in : T_in.card = k * (k - 1) / 2 := by
      rw [card_image_of_injOn (fun s₁ hs₁ s₂ hs₂ heq =>
        hfp_inj s₁ s₂ (mem_powersetCard.mp hs₁).2 (mem_powersetCard.mp hs₂).2 heq),
        card_powersetCard, hJ, Nat.choose_two_right]
    rw [hcard_in]
  have hsum_out : ∑ t ∈ T_out, (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(t * y)) = J).card =
      (n - k) * (n - k - 1) / 2 * ν J := by
    have hconst : ∀ t ∈ T_out, (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(t * y)) = J).card = ν J := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      have hsc := (mem_powersetCard.mp hs).2
      obtain ⟨a, b, hab, hseq⟩ := Finset.card_eq_two.mp hsc
      rw [hseq, hfp_eq hab]
      have ha : a ∉ J := mem_compl.mp ((mem_powersetCard.mp hs).1 (by rw [hseq]; simp))
      have hb : b ∉ J := mem_compl.mp ((mem_powersetCard.mp hs).1 (by rw [hseq]; simp))
      have heq_f : (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(Equiv.swap a b * y)) = J) =
          (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑y) = J) := by
        ext y; simp only [mem_filter]; rw [hswap_img, hswap_preserve a b (Or.inr ⟨ha, hb⟩)]
      rw [heq_f, hnu_eq]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
    have hcard_out : T_out.card = (n - k) * (n - k - 1) / 2 := by
      rw [card_image_of_injOn (fun s₁ hs₁ s₂ hs₂ heq =>
        hfp_inj s₁ s₂ (mem_powersetCard.mp hs₁).2 (mem_powersetCard.mp hs₂).2 heq),
        card_powersetCard, card_compl, Fintype.card_fin, hJ, Nat.choose_two_right]
    rw [hcard_out]
  have hsum_cross : ∑ t ∈ T_cross, (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(t * y)) = J).card =
      ∑ a ∈ J, ∑ b ∈ Jᶜ, ν (insert b (J.erase a)) := by
    rw [sum_image]
    · rw [sum_product]
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have heq_f : (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑(Equiv.swap a b * y)) = J) =
          (Yfin.filter fun (y : SymmetricGroup n) => I₀.image (⇑y) = insert b (J.erase a)) := by
        ext y; simp only [mem_filter]; rw [hswap_img, hswap_cross a b ha (mem_compl.mp hb)]
      rw [heq_f, hnu_eq]
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      have ⟨ha₁, hb₁⟩ := mem_product.mp h₁
      have ⟨ha₂, hb₂⟩ := mem_product.mp h₂
      have hne₁ : a₁ ≠ b₁ := fun h => (mem_compl.mp hb₁) (h ▸ ha₁)
      have hne₂ : a₂ ≠ b₂ := fun h => (mem_compl.mp hb₂) (h ▸ ha₂)
      have hpair := (hswap_eq_iff hne₁ hne₂).mp heq
      have ha_mem : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← hpair]; simp
      have hb_mem : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← hpair]; simp
      simp only [mem_insert, mem_singleton] at ha_mem hb_mem
      have haeq : a₁ = a₂ := ha_mem.resolve_right (fun h => (mem_compl.mp hb₂) (h ▸ ha₁))
      have hbeq : b₁ = b₂ := hb_mem.resolve_left (fun h => (mem_compl.mp hb₁) (h ▸ ha₂))
      exact Prod.ext haeq hbeq
  rw [hsum1, hsum_in, hsum_out, hsum_cross]
  ring

/-- Main divisibility theorem: any tiling of `S_n` (`n ≥ 11`) by `{1} ∪ transpositions n`
satisfies `(n * (n - 1) / 2 + 1) ∣ (n / 2)! * (n - n / 2)!`. -/
lemma dvd_half_fact {n : ℕ} (hn : 11 ≤ n) (Y : Set (SymmetricGroup n))
    (huniq : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) :
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n / 2) * Nat.factorial (n - n / 2) := by
  classical
  set k := n / 2 with hk_def
  set d := n * (n - 1) / 2 + 1 with hd_def
  set c := k.factorial * (n - k).factorial with hc_def
  set α := 1 + k * (k - 1) / 2 + (n - k) * (n - k - 1) / 2 with hα_def
  have hk_le : k ≤ n := by omega
  have hrow : α + k * (n - k) = d := by
    have hev1 : 2 ∣ k * (k - 1) := by
      cases h : k with
        | zero => simp
        | succ m => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hev2 : 2 ∣ (n - k) * (n - k - 1) := by
      cases h : n - k with
      | zero => simp
      | succ m => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hev3 : 2 ∣ n * (n - 1) := by
      cases h : n with
      | zero => simp
      | succ m => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hmul : k * (k - 1) + (n - k) * (n - k - 1) + 2 * (k * (n - k)) = n * (n - 1) := by
      have hn_eq : k + (n - k) = n := Nat.add_sub_of_le hk_le
      have hk1 : 1 ≤ k := by omega
      have hnk1 : 1 ≤ n - k := by omega
      zify [hk1, hnk1, (by omega : 1 ≤ n)] at hn_eq ⊢
      nlinarith
    obtain ⟨q1, hq1⟩ := hev1
    obtain ⟨q2, hq2⟩ := hev2
    obtain ⟨q3, hq3⟩ := hev3
    rw [hα_def, hd_def, hq1, hq2, hq3]
    rw [hq1, hq2, hq3] at hmul
    omega
  let I₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
  have hI₀ : I₀.card = k := by
    have hbij : I₀.card = (Finset.univ : Finset (Fin k)).card := by
      refine card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩,
          mem_filter.mpr ⟨mem_univ _, j.isLt⟩, by ext; rfl⟩
    rw [hbij, card_univ, Fintype.card_fin]
  let ν : Finset (Fin n) → ℕ := fun S => {y : SymmetricGroup n | y ∈ Y ∧ I₀.image (⇑y) = S}.ncard
  let f : Finset (Fin n) → ℝ := fun S => (d : ℝ) * (ν S : ℝ) - (c : ℝ)
  let Jset := (Finset.univ : Finset (Fin n)).powersetCard k
  let Kset := (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
  have hf_eq : ∀ J ∈ Jset,
      (α : ℝ) * f J + ∑ a ∈ J, ∑ b ∈ Jᶜ, f (insert b (J.erase a)) = 0 := by
    intro J hJ
    have hJc : J.card = k := (mem_powersetCard.mp hJ).2
    have ht := johnson_tile_eq Y huniq I₀ J hI₀ hJc
    have htR : (α : ℝ) * (ν J : ℝ) + ∑ a ∈ J, ∑ b ∈ Jᶜ, (ν (insert b (J.erase a)) : ℝ) = (c : ℝ) := by
      exact_mod_cast ht
    have hrowR : (α : ℝ) + ((k * (n - k) : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hrow
    have hsum_f : ∑ a ∈ J, ∑ b ∈ Jᶜ, f (insert b (J.erase a)) =
        (d : ℝ) * (∑ a ∈ J, ∑ b ∈ Jᶜ, (ν (insert b (J.erase a)) : ℝ)) -
          ((k * (n - k) : ℕ) : ℝ) * (c : ℝ) := by
      simp only [f, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_compl,
        Fintype.card_fin, hJc]
      push_cast; ring
    simp only [f]
    rw [hsum_f]
    nlinarith [htR, hrowR]
  have hzero_sum : ∑ J ∈ Jset, f J * ((α : ℝ) * f J + ∑ a ∈ J, ∑ b ∈ Jᶜ, f (insert b (J.erase a))) = 0 :=
    sum_eq_zero fun J hJ => by rw [hf_eq J hJ, mul_zero]
  have hdu := johnson_down_up n k f
  dsimp only at hdu
  have hpos_id : ((α : ℝ) - ((n - k : ℕ) : ℝ)) * ∑ J ∈ Jset, f J ^ 2 +
      ∑ K ∈ Kset, (∑ x ∈ K, f (K.erase x)) ^ 2 = 0 := by
    have heq : ∑ J ∈ Jset, f J * ((α : ℝ) * f J + ∑ a ∈ J, ∑ b ∈ Jᶜ, f (insert b (J.erase a))) =
        (α : ℝ) * ∑ J ∈ Jset, f J ^ 2 + ∑ J ∈ Jset, f J * ∑ a ∈ J, ∑ b ∈ Jᶜ, f (insert b (J.erase a)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun J _ => by ring
    linarith [hzero_sum, heq, hdu]
  have hcoeff_pos : 0 < (α : ℝ) - ((n - k : ℕ) : ℝ) := by
    have hgt : n - k < α := by
      have h2 : (n - k) * (n - k - 1) / 2 ≥ n - k := by
        have hnk : 6 ≤ n - k := by omega
        have : 2 * (n - k) ≤ (n - k) * (n - k - 1) := by
          have hle : 2 ≤ n - k - 1 := by omega
          calc 2 * (n - k) = (n - k) * 2 := by ring
            _ ≤ (n - k) * (n - k - 1) := Nat.mul_le_mul_left _ hle
        omega
      omega
    have : ((n - k : ℕ) : ℝ) < (α : ℝ) := by exact_mod_cast hgt
    linarith
  have hS1_nn : 0 ≤ ∑ J ∈ Jset, f J ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hS2_nn : 0 ≤ ∑ K ∈ Kset, (∑ x ∈ K, f (K.erase x)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hS1_zero : ∑ J ∈ Jset, f J ^ 2 = 0 := by nlinarith
  have hI₀_mem : I₀ ∈ Jset := mem_powersetCard.mpr ⟨subset_univ _, hI₀⟩
  have hfI₀_sq : f I₀ ^ 2 = 0 := by
    have hle : f I₀ ^ 2 ≤ ∑ J ∈ Jset, f J ^ 2 :=
      single_le_sum (fun J _ => sq_nonneg (f J)) hI₀_mem
    linarith [sq_nonneg (f I₀), hS1_zero, hle]
  have hfI₀ : f I₀ = 0 := eq_zero_of_pow_eq_zero hfI₀_sq
  have hdvdR : (d : ℝ) * (ν I₀ : ℝ) = (c : ℝ) := by dsimp [f] at hfI₀; linarith
  have hdvdN : d * ν I₀ = c := by exact_mod_cast hdvdR
  exact ⟨ν I₀, hdvdN.symm⟩

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1_H1_R1.H2 := by
  intro h1 h2 n hn hdvd2 ⟨Y, huniq, heq2⟩
  have hdvd_half := dvd_half_fact hn Y huniq
  rcases Nat.even_or_odd n with hev | hodd
  · have hn12 : 12 ≤ n := by
      have hmod : n % 2 = 0 := Nat.even_iff.mp hev
      omega
    exact h1 n hn12 hev hdvd2 hdvd_half ⟨Y, huniq, heq2⟩
  · by_cases h11 : n = 11
    · subst h11
      norm_num [Nat.factorial] at hdvd_half
    · have hn13 : 13 ≤ n := by
        have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
        omega
      exact h2 n hn13 hodd hdvd2 hdvd_half ⟨Y, huniq, heq2⟩

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1
