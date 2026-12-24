import OMAStatements.S_arxiv_1903_00610
import Mathlib

open scoped TensorProduct
open OMA.S_arxiv_1903_00610

namespace Arxiv190300610Aux

private lemma sep_mono {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {𝔪 : Ideal R} {H : AddSubgroup M} {a b : ℕ} (hab : a ≤ b)
    (hb : SeparatesJets 𝔪 H b) : SeparatesJets 𝔪 H a := by
  intro m
  obtain ⟨h, hh, hmem⟩ := hb m
  refine ⟨h, hh, ?_⟩
  exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) hmem

private lemma part1_graded {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (𝔪 : Ideal R) (H : AddSubgroup M) (s : ℕ) :
    SeparatesJets 𝔪 H s ↔
      ∀ i ≤ s, ∀ m ∈ (𝔪 ^ i) • (⊤ : Submodule R M),
        ∃ h ∈ H, h ∈ (𝔪 ^ i) • (⊤ : Submodule R M) ∧
          m - h ∈ (𝔪 ^ (i + 1)) • (⊤ : Submodule R M) := by
  constructor
  · intro hsep i hi m hm
    obtain ⟨h, hh, hsub⟩ := sep_mono hi hsep m
    have hsub' : m - h ∈ (𝔪 ^ i) • (⊤ : Submodule R M) :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ i)) hsub
    have hh_mem : h ∈ (𝔪 ^ i) • (⊤ : Submodule R M) := by
      have heq : h = m - (m - h) := by abel
      rw [heq]
      exact Submodule.sub_mem _ hm hsub'
    exact ⟨h, hh, hh_mem, hsub⟩
  · intro hgr
    induction s with
    | zero =>
      intro m
      obtain ⟨h, hh, _, hsub⟩ := hgr 0 (le_refl 0) m (by simp)
      exact ⟨h, hh, hsub⟩
    | succ s ih =>
      have hprev := ih (fun i hi => hgr i (Nat.le_succ_of_le hi))
      intro m
      obtain ⟨h₁, hh₁, hsub₁⟩ := hprev m
      obtain ⟨h₂, hh₂, _, hsub₂⟩ := hgr (s + 1) (le_refl (s + 1)) (m - h₁) hsub₁
      refine ⟨h₁ + h₂, H.add_mem hh₁ hh₂, ?_⟩
      have heq : m - (h₁ + h₂) = (m - h₁) - h₂ := by abel
      rw [heq]
      exact hsub₂

private lemma tmul_mem_pow_smul {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {𝔪 : Ideal R} {p q : ℕ} {x : M} {y : N}
    (hx : x ∈ (𝔪 ^ p) • (⊤ : Submodule R M))
    (hy : y ∈ (𝔪 ^ q) • (⊤ : Submodule R N)) :
    x ⊗ₜ[R] y ∈ (𝔪 ^ (p + q)) • (⊤ : Submodule R (M ⊗[R] N)) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r₁ hr₁ m _
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r₂ hr₂ n _
      have heq : (r₁ • m) ⊗ₜ[R] (r₂ • n) = (r₁ * r₂) • (m ⊗ₜ[R] n) :=
        calc (r₁ • m) ⊗ₜ[R] (r₂ • n)
            = r₂ • ((r₁ • m) ⊗ₜ[R] n) := TensorProduct.tmul_smul r₂ (r₁ • m) n
          _ = r₂ • (r₁ • (m ⊗ₜ[R] n)) := congrArg (r₂ • ·) (TensorProduct.smul_tmul' r₁ m n).symm
          _ = (r₁ * r₂) • (m ⊗ₜ[R] n) := by rw [← mul_smul, mul_comm]
      rw [heq, pow_add]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr₁ hr₂) Submodule.mem_top
    · intro y₁ y₂ h1 h2
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ h1 h2
  · intro x₁ x₂ h1 h2
    rw [TensorProduct.add_tmul]
    exact Submodule.add_mem _ h1 h2

private lemma part2_sep {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (𝔪 : Ideal R) (H_M : AddSubgroup M) (H_N : AddSubgroup N)
    (a b : ℕ) (hM : SeparatesJets 𝔪 H_M a) (hN : SeparatesJets 𝔪 H_N b) :
    SeparatesJets 𝔪 (tensorImg (R := R) H_M H_N) (a + b) := by
  have hM_gr := (part1_graded 𝔪 H_M a).mp hM
  have hN_gr := (part1_graded 𝔪 H_N b).mp hN
  refine (part1_graded 𝔪 (tensorImg (R := R) H_M H_N) (a + b)).mpr ?_
  intro i hi z hz
  let p : ℕ := min i a
  let q : ℕ := i - p
  have hp : p ≤ a := min_le_right i a
  have hpq : p + q = i := Nat.add_sub_cancel' (min_le_left i a)
  have hq : q ≤ b := by omega
  have hpow : 𝔪 ^ i = 𝔪 ^ p * 𝔪 ^ q := by rw [← pow_add, hpq]
  have hz' : z ∈ (𝔪 ^ p * 𝔪 ^ q) • (⊤ : Submodule R (M ⊗[R] N)) := hpow ▸ hz
  refine Submodule.smul_induction_on hz' ?_ ?_
  · intro r hr w _
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro r₁ hr₁ r₂ hr₂
      induction w using TensorProduct.induction_on with
      | zero =>
        refine ⟨0, (tensorImg H_M H_N).zero_mem, Submodule.zero_mem _, ?_⟩
        simp
      | add w₁ w₂ ih₁ ih₂ =>
        obtain ⟨h₁, hh₁, h₁m, h₁s⟩ := ih₁ Submodule.mem_top
        obtain ⟨h₂, hh₂, h₂m, h₂s⟩ := ih₂ Submodule.mem_top
        refine ⟨h₁ + h₂, (tensorImg H_M H_N).add_mem hh₁ hh₂, Submodule.add_mem _ h₁m h₂m, ?_⟩
        rw [smul_add, show (r₁ * r₂) • w₁ + (r₁ * r₂) • w₂ - (h₁ + h₂) =
          ((r₁ * r₂) • w₁ - h₁) + ((r₁ * r₂) • w₂ - h₂) by abel]
        exact Submodule.add_mem _ h₁s h₂s
      | tmul m n =>
        have h1m : r₁ • m ∈ (𝔪 ^ p) • (⊤ : Submodule R M) :=
          Submodule.smul_mem_smul hr₁ Submodule.mem_top
        have h2n : r₂ • n ∈ (𝔪 ^ q) • (⊤ : Submodule R N) :=
          Submodule.smul_mem_smul hr₂ Submodule.mem_top
        obtain ⟨h₁, hh₁, hh₁m, h₁s⟩ := hM_gr p hp (r₁ • m) h1m
        obtain ⟨h₂, hh₂, hh₂m, h₂s⟩ := hN_gr q hq (r₂ • n) h2n
        have hh_mem : h₁ ⊗ₜ[R] h₂ ∈ tensorImg H_M H_N :=
          AddSubgroup.subset_closure ⟨h₁, hh₁, h₂, hh₂, rfl⟩
        have hh_pow : h₁ ⊗ₜ[R] h₂ ∈ (𝔪 ^ i) • (⊤ : Submodule R (M ⊗[R] N)) :=
          hpq ▸ tmul_mem_pow_smul hh₁m hh₂m
        have hdiff_eq : (r₁ * r₂) • (m ⊗ₜ[R] n) - h₁ ⊗ₜ[R] h₂ =
            (r₁ • m - h₁) ⊗ₜ[R] (r₂ • n) + h₁ ⊗ₜ[R] (r₂ • n - h₂) := by
          rw [show (r₁ * r₂) • (m ⊗ₜ[R] n) = (r₁ • m) ⊗ₜ[R] (r₂ • n) from
            (calc (r₁ • m) ⊗ₜ[R] (r₂ • n)
                = r₂ • ((r₁ • m) ⊗ₜ[R] n) := TensorProduct.tmul_smul r₂ (r₁ • m) n
              _ = r₂ • (r₁ • (m ⊗ₜ[R] n)) := congrArg (r₂ • ·) (TensorProduct.smul_tmul' r₁ m n).symm
              _ = (r₁ * r₂) • (m ⊗ₜ[R] n) := by rw [← mul_smul, mul_comm]).symm]
          rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          abel
        have ht1 : (r₁ • m - h₁) ⊗ₜ[R] (r₂ • n) ∈ (𝔪 ^ (i + 1)) • (⊤ : Submodule R (M ⊗[R] N)) := by
          have := tmul_mem_pow_smul h₁s h2n
          rwa [show p + 1 + q = i + 1 by omega] at this
        have ht2 : h₁ ⊗ₜ[R] (r₂ • n - h₂) ∈ (𝔪 ^ (i + 1)) • (⊤ : Submodule R (M ⊗[R] N)) := by
          have := tmul_mem_pow_smul hh₁m h₂s
          rwa [show p + (q + 1) = i + 1 by omega] at this
        exact ⟨h₁ ⊗ₜ[R] h₂, hh_mem, hh_pow, hdiff_eq ▸ Submodule.add_mem _ ht1 ht2⟩
    · intro r₁ r₂ ih₁ ih₂
      obtain ⟨h₁, hh₁, h₁m, h₁s⟩ := ih₁
      obtain ⟨h₂, hh₂, h₂m, h₂s⟩ := ih₂
      refine ⟨h₁ + h₂, (tensorImg H_M H_N).add_mem hh₁ hh₂, Submodule.add_mem _ h₁m h₂m, ?_⟩
      rw [add_smul, show r₁ • w + r₂ • w - (h₁ + h₂) = (r₁ • w - h₁) + (r₂ • w - h₂) by abel]
      exact Submodule.add_mem _ h₁s h₂s
  · intro x y ihx ihy
    obtain ⟨h₁, hh₁, h₁m, h₁s⟩ := ihx
    obtain ⟨h₂, hh₂, h₂m, h₂s⟩ := ihy
    refine ⟨h₁ + h₂, (tensorImg H_M H_N).add_mem hh₁ hh₂, Submodule.add_mem _ h₁m h₂m, ?_⟩
    rw [show x + y - (h₁ + h₂) = (x - h₁) + (y - h₂) by abel]
    exact Submodule.add_mem _ h₁s h₂s

private lemma jetOrder_add_le {R M N P : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (𝔪 : Ideal R) (H_M : AddSubgroup M) (H_N : AddSubgroup N) (H_P : AddSubgroup P)
    (hadd : ∀ a b : ℕ, SeparatesJets 𝔪 H_M a → SeparatesJets 𝔪 H_N b →
      SeparatesJets 𝔪 H_P (a + b))
    (hM0 : SeparatesJets 𝔪 H_M 0) (hN0 : SeparatesJets 𝔪 H_N 0) :
    jetOrder 𝔪 H_M + jetOrder 𝔪 H_N ≤ jetOrder 𝔪 H_P := by
  let S_M : Set ℕ∞ := {s : ℕ∞ | ∃ n : ℕ, s = (n : ℕ∞) ∧ SeparatesJets 𝔪 H_M n}
  let S_N : Set ℕ∞ := {s : ℕ∞ | ∃ n : ℕ, s = (n : ℕ∞) ∧ SeparatesJets 𝔪 H_N n}
  let S_P : Set ℕ∞ := {s : ℕ∞ | ∃ n : ℕ, s = (n : ℕ∞) ∧ SeparatesJets 𝔪 H_P n}
  have hmem_le : ∀ {s t : ℕ∞}, s ∈ S_M → t ∈ S_N → s + t ≤ jetOrder 𝔪 H_P := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    refine le_sSup ⟨a + b, ?_, hadd a b ha hb⟩
    exact_mod_cast rfl
  have hM_unbd : jetOrder 𝔪 H_M = ⊤ → ∀ k : ℕ, ∃ a : ℕ, k ≤ a ∧ SeparatesJets 𝔪 H_M a := by
    intro htop k
    by_contra hall
    push Not at hall
    have hle : jetOrder 𝔪 H_M ≤ (k : ℕ∞) := sSup_le fun s hs => by
      obtain ⟨a, rfl, ha⟩ := hs
      have hlt : a ≤ k := by
        by_contra hgt; push Not at hgt; exact hall a hgt.le ha
      exact_mod_cast hlt
    rw [htop] at hle
    exact (ENat.natCast_lt_top k).not_ge hle
  have hN_unbd : jetOrder 𝔪 H_N = ⊤ → ∀ k : ℕ, ∃ b : ℕ, k ≤ b ∧ SeparatesJets 𝔪 H_N b := by
    intro htop k
    by_contra hall
    push Not at hall
    have hle : jetOrder 𝔪 H_N ≤ (k : ℕ∞) := sSup_le fun s hs => by
      obtain ⟨b, rfl, hb⟩ := hs
      have hlt : b ≤ k := by
        by_contra hgt; push Not at hgt; exact hall b hgt.le hb
      exact_mod_cast hlt
    rw [htop] at hle
    exact (ENat.natCast_lt_top k).not_ge hle
  have hM_att : ∀ a : ℕ, jetOrder 𝔪 H_M = (a : ℕ∞) → SeparatesJets 𝔪 H_M a := by
    intro a ha
    cases a with
    | zero => exact hM0
    | succ a =>
      have hlt : (a : ℕ∞) < jetOrder 𝔪 H_M := by
        rw [ha]; exact_mod_cast Nat.lt_succ_self a
      obtain ⟨s, hs, hsa⟩ := lt_sSup_iff.mp hlt
      obtain ⟨n, rfl, hn⟩ := hs
      have hle : (n : ℕ∞) ≤ ((a + 1 : ℕ) : ℕ∞) := ha ▸ le_sSup ⟨n, rfl, hn⟩
      have hgt : a < n := by exact_mod_cast hsa
      have hle' : n ≤ a + 1 := by exact_mod_cast hle
      have heq : n = a + 1 := by omega
      exact heq ▸ hn
  have hN_att : ∀ b : ℕ, jetOrder 𝔪 H_N = (b : ℕ∞) → SeparatesJets 𝔪 H_N b := by
    intro b hb
    cases b with
    | zero => exact hN0
    | succ b =>
      have hlt : (b : ℕ∞) < jetOrder 𝔪 H_N := by
        rw [hb]; exact_mod_cast Nat.lt_succ_self b
      obtain ⟨s, hs, hsb⟩ := lt_sSup_iff.mp hlt
      obtain ⟨n, rfl, hn⟩ := hs
      have hle : (n : ℕ∞) ≤ ((b + 1 : ℕ) : ℕ∞) := hb ▸ le_sSup ⟨n, rfl, hn⟩
      have hgt : b < n := by exact_mod_cast hsb
      have hle' : n ≤ b + 1 := by exact_mod_cast hle
      have heq : n = b + 1 := by omega
      exact heq ▸ hn
  cases hM_eq : jetOrder 𝔪 H_M with
  | top =>
    have hP_top : jetOrder 𝔪 H_P = ⊤ := by
      refine eq_top_iff.mpr ?_
      by_contra hlt
      push Not at hlt
      have ⟨k, hk⟩ : ∃ k : ℕ, jetOrder 𝔪 H_P = (k : ℕ∞) := by
        cases hP : jetOrder 𝔪 H_P with
        | top => exact absurd (hP ▸ hlt) (lt_irrefl _)
        | coe k => exact ⟨k, rfl⟩
      obtain ⟨a, ha_ge, ha_sep⟩ := hM_unbd hM_eq (k + 1)
      have hle := hmem_le ⟨a, rfl, ha_sep⟩ ⟨0, rfl, hN0⟩
      rw [hk] at hle
      have : a + 0 ≤ k := by exact_mod_cast hle
      omega
    rw [hP_top]; exact le_top
  | coe a =>
    cases hN_eq : jetOrder 𝔪 H_N with
    | top =>
      have hP_top : jetOrder 𝔪 H_P = ⊤ := by
        refine eq_top_iff.mpr ?_
        by_contra hlt
        push Not at hlt
        have ⟨k, hk⟩ : ∃ k : ℕ, jetOrder 𝔪 H_P = (k : ℕ∞) := by
          cases hP : jetOrder 𝔪 H_P with
          | top => exact absurd (hP ▸ hlt) (lt_irrefl _)
          | coe k => exact ⟨k, rfl⟩
        obtain ⟨b, hb_ge, hb_sep⟩ := hN_unbd hN_eq (k + 1)
        have hle := hmem_le ⟨0, rfl, hM0⟩ ⟨b, rfl, hb_sep⟩
        rw [hk] at hle
        have : 0 + b ≤ k := by exact_mod_cast hle
        omega
      rw [hP_top]; exact le_top
    | coe b =>
      exact hmem_le ⟨a, rfl, hM_att a hM_eq⟩ ⟨b, rfl, hN_att b hN_eq⟩

private lemma part3_sep {R M N P : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (𝔪 : Ideal R) (μ : M →ₗ[R] N →ₗ[R] P)
    (H_M : AddSubgroup M) (H_N : AddSubgroup N) (H_P : AddSubgroup P)
    (hsurj : Function.Surjective (TensorProduct.lift μ))
    (hmul : ∀ h₁ ∈ H_M, ∀ h₂ ∈ H_N, μ h₁ h₂ ∈ H_P)
    (a b : ℕ) (hM : SeparatesJets 𝔪 H_M a) (hN : SeparatesJets 𝔪 H_N b) :
    SeparatesJets 𝔪 H_P (a + b) := by
  have ht := part2_sep 𝔪 H_M H_N a b hM hN
  have hmap_H : ∀ z ∈ tensorImg H_M H_N, TensorProduct.lift μ z ∈ H_P := by
    intro z hz
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      exact hmul h₁ hh₁ h₂ hh₂
    · rw [map_zero]; exact H_P.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact H_P.add_mem hx hy
    · intro x _ hx; rw [map_neg]; exact H_P.neg_mem hx
  have hmap_pow : ∀ {I : Ideal R} {z : M ⊗[R] N},
      z ∈ I • (⊤ : Submodule R (M ⊗[R] N)) →
      TensorProduct.lift μ z ∈ I • (⊤ : Submodule R P) := by
    intro I z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr w _
      rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro x y hx hy
      rw [map_add]; exact Submodule.add_mem _ hx hy
  intro p
  obtain ⟨z, rfl⟩ := hsurj p
  obtain ⟨h, hh, hsub⟩ := ht z
  refine ⟨TensorProduct.lift μ h, hmap_H h hh, ?_⟩
  rw [← map_sub]
  exact hmap_pow hsub

private lemma fekete_superadd (f : ℕ → ℕ)
    (hsup : ∀ m n : ℕ, f m + f n ≤ f (m + n))
    (hbdd : BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} => (f k.val : ℝ) / (k.val : ℝ))) :
    let L : ℝ := ⨆ k : {k : ℕ // 1 ≤ k}, (f k.val : ℝ) / (k.val : ℝ)
    Filter.Tendsto (fun k : ℕ => (f k : ℝ) / (k : ℝ)) Filter.atTop (nhds L) ∧
      (f 1 : ℝ) ≤ L := by
  intro L
  have h1_le : (f 1 : ℝ) ≤ L := by
    have := le_ciSup hbdd ⟨1, le_refl 1⟩
    simpa using this
  have hmul_le : ∀ q m : ℕ, q * f m ≤ f (q * m) := by
    intro q m
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact (Nat.add_le_add_right ih (f m)).trans (hsup (q * m) m)
  refine ⟨?_, h1_le⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_refl 1⟩⟩
  obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup (show L - ε / 2 < L by linarith)
  have hm_pos : (0 : ℝ) < (m.val : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one m.property)
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((f m.val : ℝ) * 2 / ε)
  refine ⟨max m.val (max N0 1), fun k hk => ?_⟩
  have hk_m : m.val ≤ k := (le_max_left _ _).trans hk
  have hk_N0 : N0 ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk_1 : 1 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk_1)
  have hupper : (f k : ℝ) / (k : ℝ) ≤ L := le_ciSup hbdd ⟨k, hk_1⟩
  have hdiv_mod : m.val * (k / m.val) + k % m.val = k := Nat.div_add_mod k m.val
  have hfk_ge : (k / m.val) * f m.val ≤ f k := by
    calc (k / m.val) * f m.val
        ≤ f ((k / m.val) * m.val) := hmul_le (k / m.val) m.val
      _ ≤ f ((k / m.val) * m.val + k % m.val) := by
          have := hsup ((k / m.val) * m.val) (k % m.val); omega
      _ = f k := by rw [mul_comm, hdiv_mod]
  have hq_ge : ((k : ℝ) - (m.val : ℝ)) / (m.val : ℝ) ≤ ((k / m.val : ℕ) : ℝ) := by
    have hr : k % m.val < m.val := Nat.mod_lt k (Nat.lt_of_lt_of_le Nat.zero_lt_one m.property)
    have hr_le : ((k % m.val : ℕ) : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast hr.le
    have hdm : (m.val : ℝ) * ((k / m.val : ℕ) : ℝ) + ((k % m.val : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast hdiv_mod
    rw [div_le_iff₀ hm_pos]
    linarith
  have hlower_raw : (f m.val : ℝ) / (m.val : ℝ) - (f m.val : ℝ) / (k : ℝ) ≤ (f k : ℝ) / (k : ℝ) := by
    have h1 : (((k : ℝ) - (m.val : ℝ)) / (m.val : ℝ)) * (f m.val : ℝ) ≤ (f k : ℝ) :=
      calc (((k : ℝ) - (m.val : ℝ)) / (m.val : ℝ)) * (f m.val : ℝ)
          ≤ ((k / m.val : ℕ) : ℝ) * (f m.val : ℝ) :=
            mul_le_mul_of_nonneg_right hq_ge (Nat.cast_nonneg _)
        _ ≤ (f k : ℝ) := by exact_mod_cast hfk_ge
    have h2 : (((k : ℝ) - (m.val : ℝ)) / (m.val : ℝ)) * (f m.val : ℝ) / (k : ℝ) =
        (f m.val : ℝ) / (m.val : ℝ) - (f m.val : ℝ) / (k : ℝ) := by
      field_simp [hm_pos.ne', hk_pos.ne']
    rw [← h2]
    exact div_le_div_of_nonneg_right h1 hk_pos.le
  have herr : (f m.val : ℝ) / (k : ℝ) < ε / 2 := by
    have hk_gt : (f m.val : ℝ) * 2 / ε < (k : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hk_N0)
    have hmul : (f m.val : ℝ) * 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    rw [div_lt_iff₀ hk_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Arxiv190300610Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_00610.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Graded characterization
    intro R _ M _ _ 𝔪 H s
    exact Arxiv190300610Aux.part1_graded 𝔪 H s
  · -- (2) Tensor product superadditivity
    intro R _ M _ _ N _ _ 𝔪 H_M H_N
    refine ⟨Arxiv190300610Aux.part2_sep 𝔪 H_M H_N, fun hM0 hN0 => ?_⟩
    exact Arxiv190300610Aux.jetOrder_add_le 𝔪 H_M H_N (tensorImg (R := R) H_M H_N)
      (Arxiv190300610Aux.part2_sep 𝔪 H_M H_N) hM0 hN0
  · -- (3) Multiplicative / symmetric-power superadditivity
    intro R _ M _ _ N _ _ P _ _ 𝔪 μ H_M H_N H_P hsurj hmul
    refine ⟨Arxiv190300610Aux.part3_sep 𝔪 μ H_M H_N H_P hsurj hmul, fun hM0 hN0 => ?_⟩
    exact Arxiv190300610Aux.jetOrder_add_le 𝔪 H_M H_N H_P
      (Arxiv190300610Aux.part3_sep 𝔪 μ H_M H_N H_P hsurj hmul) hM0 hN0
  · -- (3b) Graded R-algebra specialization
    intro R _ A _ _ 𝔪 S H hHS hSmul hHmul m n
    dsimp only
    let μ : S m →ₗ[R] S n →ₗ[R] S (m + n) :=
      { toFun := fun x =>
          { toFun := fun y => ⟨x.val * y.val, hSmul m n ▸ Submodule.mul_mem_mul x.property y.property⟩
            map_add' := fun a b => Subtype.ext (mul_add x.val a.val b.val)
            map_smul' := fun r a => Subtype.ext (mul_smul_comm r x.val a.val) }
        map_add' := fun a b => by apply LinearMap.ext; intro y; exact Subtype.ext (add_mul a.val b.val y.val)
        map_smul' := fun r a => by apply LinearMap.ext; intro y; exact Subtype.ext (smul_mul_assoc r a.val y.val) }
    have hsurj : Function.Surjective (TensorProduct.lift μ) := by
      intro z
      have hz : z.val ∈ S m * S n := (hSmul m n).symm ▸ z.property
      have hex : ∀ w ∈ S m * S n, ∃ t : S m ⊗[R] S n, (TensorProduct.lift μ t).val = w := by
        intro w hw
        refine Submodule.mul_induction_on hw ?_ ?_
        · intro x hx y hy
          exact ⟨⟨x, hx⟩ ⊗ₜ[R] ⟨y, hy⟩, rfl⟩
        · rintro w₁ w₂ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
          exact ⟨t₁ + t₂, by rw [map_add, Submodule.coe_add, ht₁, ht₂]⟩
      obtain ⟨t, ht⟩ := hex z.val hz
      exact ⟨t, Subtype.ext ht⟩
    let Hm : AddSubgroup (S m) := (H m).addSubgroupOf (S m).toAddSubgroup
    let Hn : AddSubgroup (S n) := (H n).addSubgroupOf (S n).toAddSubgroup
    let Hmn : AddSubgroup (S (m + n)) := (H (m + n)).addSubgroupOf (S (m + n)).toAddSubgroup
    have hmul' : ∀ h₁ ∈ Hm, ∀ h₂ ∈ Hn, μ h₁ h₂ ∈ Hmn :=
      fun h₁ hh₁ h₂ hh₂ => hHmul m n h₁.val hh₁ h₂.val hh₂
    intro hM0 hN0
    exact Arxiv190300610Aux.jetOrder_add_le 𝔪 Hm Hn Hmn
      (Arxiv190300610Aux.part3_sep 𝔪 μ Hm Hn Hmn hsurj hmul') hM0 hN0
  · -- (4) Fekete's lemma
    intro f hsup hbdd
    exact Arxiv190300610Aux.fekete_superadd f hsup hbdd
  · -- (5) Concrete Polynomial ℚ realization
    dsimp only
    let 𝔪 : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
    let H : ℕ → AddSubgroup (Polynomial ℚ) := fun m =>
      { carrier := {p | p.natDegree ≤ m}
        add_mem' := fun {a b} ha hb => (Polynomial.natDegree_add_le a b).trans (max_le ha hb)
        zero_mem' := by simp
        neg_mem' := fun {a} ha => by
          change (-a).natDegree ≤ m; rwa [Polynomial.natDegree_neg] }
    have hmem_pow : ∀ (k : ℕ) (p : Polynomial ℚ),
        p ∈ (𝔪 ^ k) • (⊤ : Submodule (Polynomial ℚ) (Polynomial ℚ)) ↔ Polynomial.X ^ k ∣ p := by
      intro k p
      rw [smul_eq_mul, Ideal.mul_top, show 𝔪 ^ k = Ideal.span {Polynomial.X ^ k} from
        Ideal.span_singleton_pow Polynomial.X k, Ideal.mem_span_singleton]
    have hsep_eq : ∀ m : ℕ, SeparatesJets 𝔪 (H m) m := by
      intro m p
      let h : Polynomial ℚ :=
        ∑ i ∈ Finset.range (m + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i
      have hdeg : h.natDegree ≤ m := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun i hi => ?_
        have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact (Polynomial.natDegree_C_mul_X_pow_le (p.coeff i) i).trans hi'
      refine ⟨h, hdeg, (hmem_pow (m + 1) (p - h)).mpr ?_⟩
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      have hsum : (∑ i ∈ Finset.range (m + 1),
          (Polynomial.C (p.coeff i) * Polynomial.X ^ i).coeff d) = p.coeff d := by
        rw [Finset.sum_eq_single d]
        · simp
        · intro i _ hid
          simp [Ne.symm hid]
        · intro hnd
          exact absurd (Finset.mem_range.mpr hd) hnd
      rw [hsum, sub_self]
    have hnot_sep : ∀ m : ℕ, ¬ SeparatesJets 𝔪 (H m) (m + 1) := by
      intro m hsep
      obtain ⟨h, hh, hmem⟩ := hsep (Polynomial.X ^ (m + 1))
      have hdvd : Polynomial.X ^ (m + 2) ∣ Polynomial.X ^ (m + 1) - h := (hmem_pow _ _).mp hmem
      have hcoeff := (Polynomial.X_pow_dvd_iff.mp hdvd) (m + 1) (Nat.lt_succ_self (m + 1))
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hh), sub_zero] at hcoeff
      exact one_ne_zero hcoeff
    have horder : ∀ m : ℕ, jetOrder 𝔪 (H m) = (m : ℕ∞) := by
      intro m
      apply le_antisymm
      · refine sSup_le fun s hs => ?_
        obtain ⟨n, rfl, hn⟩ := hs
        by_contra hgt
        push Not at hgt
        have hgt' : m + 1 ≤ n := by
          have : m < n := by exact_mod_cast hgt
          omega
        exact hnot_sep m (Arxiv190300610Aux.sep_mono hgt' hn)
      · exact le_sSup ⟨m, rfl, hsep_eq m⟩
    intro m n
    exact ⟨Arxiv190300610Aux.sep_mono (Nat.zero_le m) (hsep_eq m),
      horder m,
      by rw [horder m, horder n, horder (m + n)]; exact_mod_cast rfl⟩
