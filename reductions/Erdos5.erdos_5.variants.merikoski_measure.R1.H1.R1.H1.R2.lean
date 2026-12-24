import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2

open Filter Real Set Erdos5
open scoped Topology BigOperators

/-- Merikoski four-block second-moment sieve inequality at small modulus exponent ε,
with small primes and shift-difference prime factors (except at most one possible
Landau-Page exceptional prime p₀) absorbed into the squarefree modulus W. -/
def H1 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 / 100 ∧ 0 < c ∧
    ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
      (p₀ = 1 ∨ (p₀.Prime ∧ c * Real.log (Real.log (X : ℝ)) ≤ (p₀ : ℝ))) ∧
      ∀ (W b : ℕ) (h : Fin (4 * K) → ℕ),
        1 ≤ W → Squarefree W → (W : ℝ) ≤ (X : ℝ) ^ ε →
        (p₀.Prime → ¬ p₀ ∣ W) →
        (∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.log (Real.log (X : ℝ)) → p ≠ p₀ → p ∣ W) →
        StrictMono h → (∀ l : Fin (4 * K), (h l : ℝ) ≤ (Real.log (X : ℝ)) ^ 2) →
        (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ l : Fin (4 * K), h l % p ≠ r % p) →
        (∀ i j : Fin (4 * K), i < j → ∀ p : ℕ, p.Prime → p ≠ p₀ → p ∣ h j - h i → p ∣ W) →
        (∀ l : Fin (4 * K), Nat.Coprime (b + h l) W) →
        ∃ (r : ℕ) (w : ℕ → ℝ), 1 ≤ r ∧
          (∀ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = b % W), 0 ≤ w n) ∧
          (r : ℝ) * ((r : ℝ) + 1) *
            (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = b % W), w n) +
          2 * (∑ pr ∈ (Finset.univ ×ˢ Finset.univ).filter
                  (fun pr : Fin (4 * K) × Fin (4 * K) =>
                    pr.1 < pr.2 ∧ pr.1.val / K = pr.2.val / K),
                ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = b % W)).filter
                  (fun n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime), w n) <
          2 * (r : ℝ) *
            (∑ l : Fin (4 * K),
              ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = b % W)).filter
                (fun n => (n + h l).Prime), w n)

/-- Erdős-Rankin prime covering at arbitrary positive modulus exponent ε_W,
producing an admissible k-tuple h approximating β_i log X with h_i ≤ (log X)^2
and covering all intermediate offsets by primes dividing W ≤ X ^ ε_W avoiding p₀. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (ε_W : ℝ), 0 < ε_W →
    ∀ (β : Fin k → ℝ), (∀ i, 0 ≤ β i) → StrictMono β →
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in Filter.atTop, ∀ p₀ : ℕ,
      ∃ (W b : ℕ) (h : Fin k → ℕ),
        1 ≤ W ∧ Squarefree W ∧ (W : ℝ) ≤ (X : ℝ) ^ ε_W ∧
        (p₀.Prime → ¬ p₀ ∣ W) ∧
        StrictMono h ∧ (∀ i : Fin k, (h i : ℝ) ≤ (Real.log (X : ℝ)) ^ 2) ∧
        (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i : Fin k, h i % p ≠ r % p) ∧
        (∀ i : Fin k, Nat.Coprime (b + h i) W) ∧
        (∀ i : Fin k, |(h i : ℝ) - β i * Real.log (X : ℝ)| ≤ η * Real.log (X : ℝ)) ∧
        (∀ i j : Fin k, ∀ t : ℕ, h i ≤ t → t ≤ h j →
          (∀ r : Fin k, t ≠ h r) → ∃ p : ℕ, p.Prime ∧ p ∣ W ∧ p ∣ b + t)

/-- Modular radical extension: any squarefree modulus W₁ ≤ X ^ (ε_W / 2) avoiding p₀
can be extended via CRT to a squarefree multiple W ≤ X ^ ε_W avoiding p₀ that also
absorbs all primes ≤ log log X and all prime factors of h j - h i while preserving
b % W₁ = b₁ % W₁ and coprimality of b + h l with W. -/
def H3 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (ε_W : ℝ), 0 < ε_W →
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (p₀ W₁ b₁ : ℕ) (h : Fin k → ℕ),
      1 ≤ W₁ → Squarefree W₁ → (W₁ : ℝ) ≤ (X : ℝ) ^ (ε_W / 2) →
      (p₀.Prime → ¬ p₀ ∣ W₁) →
      StrictMono h → (∀ l : Fin k, (h l : ℝ) ≤ (Real.log (X : ℝ)) ^ 2) →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ l : Fin k, h l % p ≠ r % p) →
      (∀ l : Fin k, Nat.Coprime (b₁ + h l) W₁) →
      ∃ W b : ℕ,
        W₁ ∣ W ∧ b % W₁ = b₁ % W₁ ∧
        1 ≤ W ∧ Squarefree W ∧ (W : ℝ) ≤ (X : ℝ) ^ ε_W ∧
        (p₀.Prime → ¬ p₀ ∣ W) ∧
        (∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.log (Real.log (X : ℝ)) → p ≠ p₀ → p ∣ W) ∧
        (∀ i j : Fin k, i < j → ∀ p : ℕ, p.Prime → p ≠ p₀ → p ∣ h j - h i → p ∣ W) ∧
        (∀ l : Fin k, Nat.Coprime (b + h l) W)

/-- Asymptotic equivalence of prime logarithm and index logarithm normalizations. -/
def H4 : Prop :=
  Tendsto (fun n : ℕ => Real.log (Nat.nth Nat.Prime n) / Real.log n) atTop (𝓝 1)

lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hc : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    rw [hc, Nat.choose_one_right]
    nlinarith

lemma quad_bonferroni_real (r m : ℕ) :
    2 * (r : ℝ) * (m : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) + 2 * (m.choose 2 : ℝ) := by
  have hchooseZ : (2 : ℤ) * (m.choose 2 : ℤ) + (m : ℤ) = (m : ℤ) * (m : ℤ) := by
    exact_mod_cast two_mul_choose_two_add m
  have hsqZ : (0 : ℤ) ≤ ((m : ℤ) - (r : ℤ)) * ((m : ℤ) - (r : ℤ) - 1) := by
    by_cases hmr : (m : ℤ) ≤ (r : ℤ)
    · nlinarith
    · have hrm : (r : ℤ) + 1 ≤ (m : ℤ) := by omega
      nlinarith
  have hineqZ : 2 * (r : ℤ) * (m : ℤ) ≤ (r : ℤ) * ((r : ℤ) + 1) + 2 * (m.choose 2 : ℤ) := by
    nlinarith
  have hineqN : 2 * r * m ≤ r * (r + 1) + 2 * m.choose 2 := by
    exact_mod_cast hineqZ
  have hineqR : ((2 * r * m : ℕ) : ℝ) ≤ ((r * (r + 1) + 2 * m.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hineqN
  push_cast at hineqR
  linarith

lemma sum_double_filter {ι : Type*} (t : Finset ι) (S : Finset ℕ)
    (P : ι → ℕ → Prop) [∀ i, DecidablePred (P i)] (w : ℕ → ℝ) :
    (∑ i ∈ t, ∑ n ∈ S.filter (P i), w n) =
      ∑ n ∈ S, ((t.filter (fun i => P i n)).card : ℝ) * w n := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma bonferroni_four_blocks {K X W b r : ℕ} {h : Fin (4 * K) → ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = b % W), 0 ≤ w n)
    (hsieve :
      (r : ℝ) * ((r : ℝ) + 1) *
        (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = b % W), w n) +
      2 * (∑ pr ∈ (Finset.univ ×ˢ Finset.univ).filter
              (fun pr : Fin (4 * K) × Fin (4 * K) =>
                pr.1 < pr.2 ∧ pr.1.val / K = pr.2.val / K),
            ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = b % W)).filter
              (fun n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime), w n) <
      2 * (r : ℝ) *
        (∑ l : Fin (4 * K),
          ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = b % W)).filter
            (fun n => (n + h l).Prime), w n)) :
    ∃ n : ℕ, X ≤ n ∧ n ≤ 2 * X ∧ n % W = b % W ∧
      ∃ i j : Fin (4 * K), i.val / K ≠ j.val / K ∧ (n + h i).Prime ∧ (n + h j).Prime := by
  set S : Finset ℕ := (Finset.Icc X (2 * X)).filter (fun n => n % W = b % W)
  set pairs : Finset (Fin (4 * K) × Fin (4 * K)) :=
    (Finset.univ ×ˢ Finset.univ).filter
      (fun pr : Fin (4 * K) × Fin (4 * K) => pr.1 < pr.2 ∧ pr.1.val / K = pr.2.val / K)
  by_contra hno
  have hpoint : ∀ n ∈ S,
      2 * (r : ℝ) *
        (((Finset.univ.filter (fun l : Fin (4 * K) => (n + h l).Prime)).card : ℝ) * w n) ≤
      (r : ℝ) * ((r : ℝ) + 1) * w n +
        2 * (((pairs.filter (fun pr => (n + h pr.1).Prime ∧ (n + h pr.2).Prime)).card : ℝ) *
          w n) := by
    intro n hnS
    have hnIcc : X ≤ n ∧ n ≤ 2 * X := Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1
    have hnMod : n % W = b % W := (Finset.mem_filter.mp hnS).2
    have hsingle : ∀ i j : Fin (4 * K), (n + h i).Prime → (n + h j).Prime →
        i.val / K = j.val / K := by
      intro i j hpi hpj
      by_contra hne
      exact hno ⟨n, hnIcc.1, hnIcc.2, hnMod, i, j, hne, hpi, hpj⟩
    set Pn : Finset (Fin (4 * K)) := Finset.univ.filter (fun l => (n + h l).Prime)
    have hpair_eq :
        pairs.filter (fun pr => (n + h pr.1).Prime ∧ (n + h pr.2).Prime) =
          (Pn ×ˢ Pn).filter (fun pr => pr.1 < pr.2) := by
      ext ⟨i, j⟩
      simp only [pairs, Pn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hij, _⟩, hpi, hpj⟩
        exact ⟨⟨hpi, hpj⟩, hij⟩
      · rintro ⟨⟨hpi, hpj⟩, hij⟩
        exact ⟨⟨hij, hsingle i j hpi hpj⟩, hpi, hpj⟩
    have hpair_card :
        (pairs.filter (fun pr => (n + h pr.1).Prime ∧ (n + h pr.2).Prime)).card =
          Pn.card.choose 2 := by
      rw [hpair_eq, Finset.card_product_filter_lt]
    rw [hpair_card]
    have hqb := mul_le_mul_of_nonneg_right (quad_bonferroni_real r Pn.card) (hw n hnS)
    linarith
  have hsum := Finset.sum_le_sum hpoint
  have hlin_rw :
      (∑ l : Fin (4 * K), ∑ n ∈ S.filter (fun n => (n + h l).Prime), w n) =
        ∑ n ∈ S, ((Finset.univ.filter (fun l : Fin (4 * K) => (n + h l).Prime)).card : ℝ) *
          w n :=
    sum_double_filter Finset.univ S (fun l n => (n + h l).Prime) w
  have hpair_rw :
      (∑ pr ∈ pairs, ∑ n ∈ S.filter (fun n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime), w n) =
        ∑ n ∈ S,
          ((pairs.filter (fun pr => (n + h pr.1).Prime ∧ (n + h pr.2).Prime)).card : ℝ) * w n :=
    sum_double_filter pairs S (fun pr n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime) w
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hlin_rw, ← hpair_rw] at hsum
  linarith

lemma exists_step {Q : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : Q a) (hb : ¬ Q b) :
    ∃ r, a ≤ r ∧ r < b ∧ Q r ∧ ¬ Q (r + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd ha hb
  | succ m hm ih =>
    by_cases hQ : Q m
    · exact ⟨m, hm, Nat.lt_succ_self m, hQ, hb⟩
    · obtain ⟨r, h1, h2, h3, h4⟩ := ih hQ
      exact ⟨r, h1, by omega, h3, h4⟩

lemma micro_shifts (K : ℕ) (hK : 1 ≤ K) (β : Fin 4 → ℝ)
    (hβ0 : ∀ a, 0 ≤ β a) (hβ : StrictMono β) (η : ℝ) (hη : 0 < η) :
    ∃ β' : Fin (4 * K) → ℝ, (∀ l, 0 ≤ β' l) ∧ StrictMono β' ∧
      ∀ l : Fin (4 * K),
        |β' l - β ⟨l.val / K, Nat.div_lt_of_lt_mul (by linarith [l.isLt])⟩| ≤ η := by
  let pairs : Finset (Fin 4 × Fin 4) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun pr => pr.1 < pr.2)
  have hpairs_ne : pairs.Nonempty := ⟨(0, 1), by decide⟩
  let gmin : ℝ := pairs.inf' hpairs_ne (fun pr => β pr.2 - β pr.1)
  have hgmin_pos : 0 < gmin :=
    (Finset.lt_inf'_iff hpairs_ne).mpr fun pr hpr => sub_pos.mpr (hβ (Finset.mem_filter.mp hpr).2)
  have hgmin_le : ∀ a b : Fin 4, a < b → gmin ≤ β b - β a := fun a b hab => by
    have hmem : (a, b) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩, hab⟩
    exact Finset.inf'_le (fun pr => β pr.2 - β pr.1) hmem
  set η₀ : ℝ := min η (gmin / 2)
  have hη₀_pos : 0 < η₀ := lt_min hη (half_pos hgmin_pos)
  have hη₀_le_η : η₀ ≤ η := min_le_left _ _
  have hη₀_gap : 2 * η₀ ≤ gmin := by
    have := min_le_right η (gmin / 2)
    linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let β' : Fin (4 * K) → ℝ := fun l =>
    β ⟨l.val / K, Nat.div_lt_of_lt_mul (by linarith [l.isLt])⟩ +
      ((l.val % K : ℕ) : ℝ) / (K : ℝ) * η₀
  refine ⟨β', ?_, ?_, ?_⟩
  · intro l
    dsimp [β']
    have h1 := hβ0 ⟨l.val / K, Nat.div_lt_of_lt_mul (by linarith [l.isLt])⟩
    have h2 : 0 ≤ ((l.val % K : ℕ) : ℝ) / (K : ℝ) * η₀ := by positivity
    linarith
  · intro l₁ l₂ hl
    dsimp [β']
    have hlt_val : l₁.val < l₂.val := hl
    have hdiv_le : l₁.val / K ≤ l₂.val / K := Nat.div_le_div_right hlt_val.le
    by_cases hdiv_eq : l₁.val / K = l₂.val / K
    · have hd1 := Nat.div_add_mod l₁.val K
      have hd2 := Nat.div_add_mod l₂.val K
      rw [hdiv_eq] at hd1
      have hmod_lt : l₁.val % K < l₂.val % K := by omega
      have hmod_r : ((l₁.val % K : ℕ) : ℝ) < ((l₂.val % K : ℕ) : ℝ) := by exact_mod_cast hmod_lt
      have hblk_eq :
          (⟨l₁.val / K, Nat.div_lt_of_lt_mul (by linarith [l₁.isLt])⟩ : Fin 4) =
          ⟨l₂.val / K, Nat.div_lt_of_lt_mul (by linarith [l₂.isLt])⟩ := by
        ext; exact hdiv_eq
      rw [hblk_eq]
      have hfrac : ((l₁.val % K : ℕ) : ℝ) / (K : ℝ) < ((l₂.val % K : ℕ) : ℝ) / (K : ℝ) :=
        div_lt_div_of_pos_right hmod_r hKpos
      have hmul : ((l₁.val % K : ℕ) : ℝ) / (K : ℝ) * η₀ <
          ((l₂.val % K : ℕ) : ℝ) / (K : ℝ) * η₀ :=
        mul_lt_mul_of_pos_right hfrac hη₀_pos
      linarith
    · have hdiv_lt : l₁.val / K < l₂.val / K := lt_of_le_of_ne hdiv_le hdiv_eq
      have hblk_lt :
          (⟨l₁.val / K, Nat.div_lt_of_lt_mul (by linarith [l₁.isLt])⟩ : Fin 4) <
          ⟨l₂.val / K, Nat.div_lt_of_lt_mul (by linarith [l₂.isLt])⟩ := hdiv_lt
      have hgap := hgmin_le _ _ hblk_lt
      have hmod1 : l₁.val % K < K := Nat.mod_lt _ (by omega)
      have hmod1_r : ((l₁.val % K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmod1.le
      have hfrac1 : ((l₁.val % K : ℕ) : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr hmod1_r
      have hterm1 : ((l₁.val % K : ℕ) : ℝ) / (K : ℝ) * η₀ ≤ η₀ := by nlinarith
      have hterm2 : 0 ≤ ((l₂.val % K : ℕ) : ℝ) / (K : ℝ) * η₀ := by positivity
      linarith
  · intro l
    dsimp [β']
    rw [add_sub_cancel_left]
    have hnn : 0 ≤ ((l.val % K : ℕ) : ℝ) / (K : ℝ) * η₀ := by positivity
    rw [abs_of_nonneg hnn]
    have hmod : l.val % K < K := Nat.mod_lt _ (by omega)
    have hmod_r : ((l.val % K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmod.le
    have hfrac : ((l.val % K : ℕ) : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr hmod_r
    nlinarith

lemma finite_scale_core (h1 : H1) (h2 : H2) (h3 : H3)
    (β : Fin 4 → ℝ) (hβ0 : ∀ a, 0 ≤ β a) (hβ : StrictMono β) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∃ a b : Fin 4, a ≠ b ∧ ∃ r : ℕ,
      N < Nat.nth Nat.Prime r ∧
      |(primeGap r : ℝ) / Real.log (Nat.nth Nat.Prime r) - (β b - β a)| < δ := by
  obtain ⟨K, hK1, ε, c, hε_pos, hε_le, hc_pos, h1_ev⟩ := h1
  intro δ hδ
  obtain ⟨β', hβ'0, hβ'mono, hβ'close⟩ :=
    micro_shifts K hK1 β hβ0 hβ (δ / 8) (by positivity)
  have hk2 : 2 ≤ 4 * K := by omega
  have h2_ev := h2 (4 * K) hk2 (ε / 2) (half_pos hε_pos) β' hβ'0 hβ'mono (δ / 8) (by positivity)
  have h3_ev := h3 (4 * K) hk2 ε hε_pos
  have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_sq_ev : ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_ge_atTop 3] with X hX hX3
    have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    have h1' : ‖Real.log (X : ℝ) ^ (2 : ℝ)‖ ≤ 1 * ‖(X : ℝ) ^ (1 : ℝ)‖ := hX
    rw [Real.rpow_two, Real.rpow_one, one_mul,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)] at h1'
    exact h1'
  have herr_ev : ∀ᶠ X : ℕ in atTop,
      (β 3 + 1) * Real.log 3 < (δ / 2) * Real.log (X : ℝ) :=
    (hlog_top.const_mul_atTop (half_pos hδ)).eventually_gt_atTop _
  have hall_X : ∀ᶠ X : ℕ in atTop, _ :=
    h1_ev.and (h2_ev.and (h3_ev.and (hlog_sq_ev.and (herr_ev.and (eventually_ge_atTop 16)))))
  have hshift : Tendsto (fun N : ℕ => N + 1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hshift.eventually hall_X] with N hX_all
  set X : ℕ := N + 1
  obtain ⟨⟨p₀, hp₀_cond, h1_X⟩, h2_X, h3_X, hlog_sq, herr_X, hX16⟩ := hX_all
  obtain ⟨W₁, b₁, h, hW₁1, hW₁sq, hW₁_le, hp₀_W₁, hh_mono, hh_le, hh_adm, hh_cop₁, hh_approx, hcov⟩ :=
    h2_X p₀
  obtain ⟨W, b, hW₁_dvd, hb_mod, hW1, hWsq, hW_le, hp₀_W, hW_small, hW_diff, hh_cop⟩ :=
    h3_X p₀ W₁ b₁ h hW₁1 hW₁sq hW₁_le hp₀_W₁ hh_mono hh_le hh_adm hh_cop₁
  obtain ⟨r_sieve, w_sieve, _, hw_nonneg, hsieve_lt⟩ :=
    h1_X W b h hW1 hWsq hW_le hp₀_W hW_small hh_mono hh_le hh_adm hW_diff hh_cop
  obtain ⟨n, hn_lo, hn_hi, hn_mod, i₀, j₀, hblk_ne, hpi₀, hpj₀⟩ :=
    bonferroni_four_blocks hw_nonneg hsieve_lt
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have hW₁_lt_X : W₁ < X := by
    have hε2_lt : ε / 2 < 1 := by linarith
    have hrpow : (X : ℝ) ^ (ε / 2) < (X : ℝ) := by
      calc (X : ℝ) ^ (ε / 2) < (X : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hX1 hε2_lt
        _ = (X : ℝ) := Real.rpow_one _
    have hltR : (W₁ : ℝ) < (X : ℝ) := hW₁_le.trans_lt hrpow
    exact_mod_cast hltR
  have hn_mod_W₁ : n ≡ b₁ [MOD W₁] := by
    have h1m : n ≡ b [MOD W] := hn_mod
    have h2m : n ≡ b [MOD W₁] := h1m.of_dvd hW₁_dvd
    have h3m : b ≡ b₁ [MOD W₁] := hb_mod
    exact h2m.trans h3m
  have hno_extra : ∀ (i j : Fin (4 * K)) (P : ℕ),
      P.Prime → n + h i ≤ P → P ≤ n + h j → ∃ l : Fin (4 * K), P = n + h l := by
    intro i j P hP hPlo hPhi
    set t : ℕ := P - n
    have hPt : P = n + t := by omega
    have hti : h i ≤ t := by omega
    have htj : t ≤ h j := by omega
    by_contra hno
    have hne : ∀ r : Fin (4 * K), t ≠ h r := fun r hr => hno ⟨r, by omega⟩
    obtain ⟨p, hpP, hpW₁, hpbt⟩ := hcov i j t hti htj hne
    have hnt_mod : n + t ≡ b₁ + t [MOD p] := (hn_mod_W₁.of_dvd hpW₁).add_right t
    have hpdvdP : p ∣ P := by
      rw [hPt]
      exact (hnt_mod.dvd_iff (dvd_refl p)).mpr hpbt
    have hpeq : p = P := (Nat.prime_dvd_prime_iff_eq hpP hP).mp hpdvdP
    have hp_le_W₁ : p ≤ W₁ := Nat.le_of_dvd (by omega) hpW₁
    omega
  have hex_ord : ∃ i j : Fin (4 * K), i < j ∧ i.val / K ≠ j.val / K ∧
      (n + h i).Prime ∧ (n + h j).Prime := by
    have hij_ne : i₀ ≠ j₀ := fun heq => hblk_ne (by rw [heq])
    rcases lt_or_gt_of_ne hij_ne with hlt | hlt
    · exact ⟨i₀, j₀, hlt, hblk_ne, hpi₀, hpj₀⟩
    · exact ⟨j₀, i₀, hlt, hblk_ne.symm, hpj₀, hpi₀⟩
  obtain ⟨i, j, hij, hblk, hpi, hpj⟩ := hex_ord
  have hhi_lt_hj : h i < h j := hh_mono hij
  have hinf := Nat.infinite_setOfPred_prime
  have hri : Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h i)) = n + h i := Nat.nth_count hpi
  have hrj : Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h j)) = n + h j := Nat.nth_count hpj
  have hrij : Nat.count Nat.Prime (n + h i) ≤ Nat.count Nat.Prime (n + h j) :=
    Nat.count_monotone _ (by omega)
  obtain ⟨r, hr1, hr2, ⟨l, hl, hcl⟩, hnQ⟩ := exists_step
    (Q := fun r => ∃ l : Fin (4 * K), Nat.nth Nat.Prime r = n + h l ∧ l.val / K = i.val / K)
    hrij ⟨i, hri, rfl⟩
    (fun ⟨l, hl, hcl⟩ => by
      rw [hrj] at hl
      have hjeq : j = l := hh_mono.injective (Nat.add_left_cancel hl)
      exact hblk (by rw [hjeq, hcl]))
  have hr_ge : n + h i ≤ Nat.nth Nat.Prime r := by
    rw [← hri]
    exact (Nat.nth_strictMono hinf).monotone hr1
  have hr1_gt : Nat.nth Nat.Prime r < Nat.nth Nat.Prime (r + 1) :=
    (Nat.nth_lt_nth hinf).mpr (Nat.lt_succ_self r)
  have hr1_le : Nat.nth Nat.Prime (r + 1) ≤ n + h j := by
    rw [← hrj]
    exact (Nat.nth_strictMono hinf).monotone (by omega)
  obtain ⟨l', hl'⟩ := hno_extra i j (Nat.nth Nat.Prime (r + 1)) (Nat.prime_nth_prime (r + 1))
    (by omega) hr1_le
  have hcl' : l'.val / K ≠ l.val / K := fun hh => hnQ ⟨l', hl', hh.trans hcl⟩
  let a : Fin 4 := ⟨l.val / K, Nat.div_lt_of_lt_mul (by linarith [l.isLt])⟩
  let b_blk : Fin 4 := ⟨l'.val / K, Nat.div_lt_of_lt_mul (by linarith [l'.isLt])⟩
  have hab_ne : a ≠ b_blk := fun heq => hcl' (congrArg Fin.val heq).symm
  have hNr : N < Nat.nth Nat.Prime r := by omega
  refine ⟨a, b_blk, hab_ne, r, hNr, ?_⟩
  have hhl_lt : h l < h l' := by omega
  have hgap : (primeGap r : ℝ) = (h l' : ℝ) - (h l : ℝ) := by
    have hgapN : primeGap r = h l' - h l := by
      unfold primeGap
      rw [hl', hl]
      omega
    rw [hgapN, Nat.cast_sub hhl_lt.le]
  set L : ℝ := Real.log (X : ℝ)
  set pR : ℝ := (Nat.nth Nat.Prime r : ℝ)
  have hhl_le_X : h l ≤ X := by
    have h1r : (h l : ℝ) ≤ (X : ℝ) := (hh_le l).trans hlog_sq
    exact_mod_cast h1r
  have hpR_lo : (X : ℝ) ≤ pR := by
    dsimp [pR]
    exact_mod_cast (by omega : X ≤ Nat.nth Nat.Prime r)
  have hpR_hi : pR ≤ 3 * (X : ℝ) := by
    dsimp [pR]
    exact_mod_cast (by omega : Nat.nth Nat.Prime r ≤ 3 * X)
  have hL'_lo : L ≤ Real.log pR := Real.log_le_log hXpos hpR_lo
  have hL'_hi : Real.log pR ≤ L + Real.log 3 := by
    have h1l := Real.log_le_log (lt_of_lt_of_le hXpos hpR_lo) hpR_hi
    rw [Real.log_mul (by norm_num) hXpos.ne'] at h1l
    dsimp [L]
    linarith
  have hlogp_pos : 0 < Real.log pR := lt_of_lt_of_le hLpos hL'_lo
  have happr_l : |(h l : ℝ) - β a * L| ≤ (δ / 4) * L := by
    have e1 := hh_approx l
    have e2 := hβ'close l
    have e2' : |β' l * L - β a * L| ≤ (δ / 8) * L := by
      rw [← sub_mul, abs_mul, abs_of_pos hLpos]
      exact mul_le_mul_of_nonneg_right e2 hLpos.le
    calc |(h l : ℝ) - β a * L|
        = |((h l : ℝ) - β' l * L) + (β' l * L - β a * L)| := by ring_nf
      _ ≤ |(h l : ℝ) - β' l * L| + |β' l * L - β a * L| := abs_add_le _ _
      _ ≤ (δ / 8) * L + (δ / 8) * L := add_le_add e1 e2'
      _ = (δ / 4) * L := by ring
  have happr_l' : |(h l' : ℝ) - β b_blk * L| ≤ (δ / 4) * L := by
    have e1 := hh_approx l'
    have e2 := hβ'close l'
    have e2' : |β' l' * L - β b_blk * L| ≤ (δ / 8) * L := by
      rw [← sub_mul, abs_mul, abs_of_pos hLpos]
      exact mul_le_mul_of_nonneg_right e2 hLpos.le
    calc |(h l' : ℝ) - β b_blk * L|
        = |((h l' : ℝ) - β' l' * L) + (β' l' * L - β b_blk * L)| := by ring_nf
      _ ≤ |(h l' : ℝ) - β' l' * L| + |β' l' * L - β b_blk * L| := abs_add_le _ _
      _ ≤ (δ / 8) * L + (δ / 8) * L := add_le_add e1 e2'
      _ = (δ / 4) * L := by ring
  set Δ : ℝ := β b_blk - β a
  have hGD : |((h l' : ℝ) - (h l : ℝ)) - Δ * L| ≤ (δ / 2) * L := by
    have hrew : ((h l' : ℝ) - (h l : ℝ)) - Δ * L =
        ((h l' : ℝ) - β b_blk * L) - ((h l : ℝ) - β a * L) := by
      dsimp [Δ]; ring
    rw [hrew]
    calc |((h l' : ℝ) - β b_blk * L) - ((h l : ℝ) - β a * L)|
        ≤ |(h l' : ℝ) - β b_blk * L| + |(h l : ℝ) - β a * L| := abs_sub _ _
      _ ≤ (δ / 4) * L + (δ / 4) * L := add_le_add happr_l' happr_l
      _ = (δ / 2) * L := by ring
  have hβ_le3 : ∀ x : Fin 4, β x ≤ β 3 := fun x => hβ.monotone (Fin.le_last x)
  have hΔ_abs : |Δ| ≤ β 3 := by
    dsimp [Δ]
    exact abs_le.mpr ⟨by linarith [hβ0 b_blk, hβ_le3 a], by linarith [hβ0 a, hβ_le3 b_blk]⟩
  have hβ3_nn : 0 ≤ β 3 := hβ0 3
  rw [hgap]
  change |((h l' : ℝ) - (h l : ℝ)) / Real.log pR - Δ| < δ
  rw [show ((h l' : ℝ) - (h l : ℝ)) / Real.log pR - Δ =
      (((h l' : ℝ) - (h l : ℝ) - Δ * L) - Δ * (Real.log pR - L)) / Real.log pR by
    field_simp; ring]
  rw [abs_div, abs_of_pos hlogp_pos, div_lt_iff₀ hlogp_pos]
  have hlog_diff_nn : 0 ≤ Real.log pR - L := by linarith
  have hterm2 : |Δ * (Real.log pR - L)| ≤ β 3 * Real.log 3 := by
    rw [abs_mul, abs_of_nonneg hlog_diff_nn]
    exact mul_le_mul hΔ_abs (by linarith) hlog_diff_nn hβ3_nn
  calc |((h l' : ℝ) - (h l : ℝ) - Δ * L) - Δ * (Real.log pR - L)|
      ≤ |(h l' : ℝ) - (h l : ℝ) - Δ * L| + |Δ * (Real.log pR - L)| := abs_sub _ _
    _ ≤ (δ / 2) * L + β 3 * Real.log 3 := add_le_add hGD hterm2
    _ < (δ / 2) * L + (δ / 2) * L := by linarith
    _ = δ * L := by ring
    _ ≤ δ * Real.log pR := mul_le_mul_of_nonneg_left hL'_lo hδ.le

lemma finish_strict (h1 : H1) (h2 : H2) (h3 : H3)
    (β : Fin 4 → ℝ) (hβ0 : ∀ a, 0 ≤ β a) (hβ : StrictMono β) :
    ∃ i j : Fin 4, i < j ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => (primeGap (n k) : ℝ) / Real.log (Nat.nth Nat.Prime (n k)))
        atTop (𝓝 (β j - β i)) := by
  have core := finite_scale_core h1 h2 h3 β hβ0 hβ
  set u : ℕ → ℝ := fun r => (primeGap r : ℝ) / Real.log (Nat.nth Nat.Prime r)
  have hu0 : ∀ r, 0 ≤ u r := fun r =>
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hex : ∃ a b : Fin 4, a ≠ b ∧ MapClusterPt (β b - β a) atTop u := by
    by_contra hno
    push_neg at hno
    have h1' : ∀ p : Fin 4 × Fin 4, ∃ η : ℝ, 0 < η ∧
        (p.1 ≠ p.2 → ∀ᶠ r in atTop, η ≤ |u r - (β p.2 - β p.1)|) := by
      rintro ⟨a, b⟩
      by_cases hab : a = b
      · exact ⟨1, one_pos, fun h => absurd hab h⟩
      · have hnc := hno a b hab
        rw [mapClusterPt_iff_frequently] at hnc
        simp only [not_forall, not_frequently] at hnc
        obtain ⟨s, hs, hev⟩ := hnc
        obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hs
        refine ⟨η, hη, fun _ => ?_⟩
        filter_upwards [hev] with r hr
        by_contra hlt
        exact hr (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact not_le.mp hlt))
    choose η hη hev using h1'
    obtain ⟨η0, hη0, hmin⟩ : ∃ η0 : ℝ, 0 < η0 ∧ ∀ p, η0 ≤ η p := by
      refine ⟨Finset.univ.inf' Finset.univ_nonempty η, ?_,
        fun p => Finset.inf'_le _ (Finset.mem_univ p)⟩
      rw [Finset.lt_inf'_iff]
      exact fun p _ => hη p
    have hall : ∀ᶠ r in atTop, ∀ p : Fin 4 × Fin 4, p.1 ≠ p.2 →
        η p ≤ |u r - (β p.2 - β p.1)| := by
      rw [eventually_all]
      intro p
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun r h => absurd hp h
      · filter_upwards [hev p hp] with r hr _ using hr
    obtain ⟨R, hR⟩ := eventually_atTop.mp hall
    obtain ⟨M, hM⟩ := eventually_atTop.mp (core η0 hη0)
    obtain ⟨a, b, hab, r, hNr, hlt⟩ := hM (max M (Nat.nth Nat.Prime R)) (le_max_left _ _)
    have hRr : R < r := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      (lt_of_le_of_lt (le_max_right _ _) hNr)
    have h3' := hR r hRr.le (a, b) hab
    have h4' := hmin (a, b)
    simp only at h3'
    linarith
  obtain ⟨a, b, hab, hcl⟩ := hex
  obtain ⟨ψ, hψ, hlim⟩ := hcl.tendsto_subseq
  have hnn : 0 ≤ β b - β a := ge_of_tendsto' hlim fun k => hu0 _
  have hlt : a < b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact h
    · have := hβ h
      linarith
  exact ⟨a, b, hlt, ψ, hψ, hlim⟩

lemma to_limitPointSet (h4 : H4) {x : ℝ} {n : ℕ → ℕ} (hn : StrictMono n)
    (hlim : Tendsto (fun k => (primeGap (n k) : ℝ) / Real.log (Nat.nth Nat.Prime (n k)))
      atTop (𝓝 x)) :
    x ∈ Erdos5.limitPointSet := by
  apply (Erdos5.mem_limitPointSet_iff x).2
  refine ⟨n, hn, ?_⟩
  have hmul := hlim.mul (h4.comp hn.tendsto_atTop)
  rw [mul_one] at hmul
  refine hmul.congr fun k => ?_
  have hp : 0 < Real.log (Nat.nth Nat.Prime (n k)) :=
    Real.log_pos (by exact_mod_cast (Nat.prime_nth_prime (n k)).one_lt)
  simp [Erdos5.normalizedGap, div_mul_div_cancel₀, hp.ne']

lemma zero_mem_limitPointSet (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    (0 : ℝ) ∈ Erdos5.limitPointSet := by
  rw [← Erdos5.isClosed_limitPointSet.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨i, j, hij, n, hn, hlim⟩ := finish_strict h1 h2 h3
    (fun a : Fin 4 => (a.val : ℝ) * (ε / 4))
    (fun a => by positivity)
    (fun a b hab => by
      have habR : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
      exact mul_lt_mul_of_pos_right habR hε4)
  refine ⟨(j.val : ℝ) * (ε / 4) - (i.val : ℝ) * (ε / 4),
    to_limitPointSet h4 hn hlim, ?_⟩
  have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (by omega : j.val ≤ 3)
  have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by nlinarith)]
  nlinarith

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 β hβmono
  by_cases hs : StrictMono β
  · let γ : Fin 4 → ℝ := fun a => β a - β 0
    have hγ0 : ∀ a : Fin 4, 0 ≤ γ a := fun a =>
      sub_nonneg.mpr (hβmono (Fin.zero_le a))
    have hγs : StrictMono γ := fun a b hab => sub_lt_sub_right (hs hab) (β 0)
    obtain ⟨i, j, hij, n, hn, hlim⟩ := finish_strict h1 h2 h3 γ hγ0 hγs
    refine ⟨i, j, hij, ?_⟩
    have heq : γ j - γ i = β j - β i := by dsimp [γ]; ring
    rw [heq] at hlim
    exact to_limitPointSet h4 hn hlim
  · unfold StrictMono at hs
    push_neg at hs
    obtain ⟨i, j, hij, hle⟩ := hs
    have heq : β j - β i = 0 := by linarith [hβmono hij.le]
    refine ⟨i, j, hij, ?_⟩
    rw [heq]
    exact zero_mem_limitPointSet h1 h2 h3 h4

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2
