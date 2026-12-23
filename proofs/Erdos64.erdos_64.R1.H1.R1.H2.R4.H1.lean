-- Credit: @longvvy

import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R4
import Mathlib

/-! Proof of Erdos64.erdos_64.R1.H1.R1.H2.R4.H1:
Compressing a rooted bridgeless non-dyadic graph by deleting bridges outside the degree-two
root, extracting the finite-state carry automaton over terminal block path inventories, and
rewiring a bounded surviving sequence of blocks while preserving block width and non-dyadicity. -/

namespace Erdos64PartA

open Finset

def avoidsDyadic {α : Type*} [Fintype α] (c : α → ℕ) (S : α → Finset ℕ) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (f : (a : α) → Fin (c a) → ℕ),
    (∀ a j, f a j ∈ S a) → 1 + ∑ a, ∑ j, f a j ≠ 2 ^ k

/- Part 1: Single-type Schur / Frobenius Arithmetic Progression Lemma -/

def reachSet (D : Finset ℕ) (g q : ℕ) (hq : 0 < q) : ℕ → Finset (Fin q)
  | 0 => {⟨0, hq⟩}
  | k + 1 =>
    let R := reachSet D g q hq k
    R ∪ R.biUnion fun r => D.image fun x => ⟨(r.1 + x / g) % q, Nat.mod_lt _ hq⟩

lemma reachSet_mono (D : Finset ℕ) (g q : ℕ) (hq : 0 < q) {a b : ℕ} (hab : a ≤ b) :
    reachSet D g q hq a ⊆ reachSet D g q hq b := by
  induction hab with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

lemma reachSet_closed_add (D : Finset ℕ) (g q : ℕ) (hq : 0 < q) (k : ℕ) :
    ∀ n (f : Fin n → ℕ), (∀ j, f j ∈ D) →
      ∀ r ∈ reachSet D g q hq k,
      (∀ s ∈ reachSet D g q hq k, ∀ x ∈ D,
        (⟨(s.1 + x / g) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k) →
      (⟨(r.1 + ∑ j, f j / g) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k := by
  intro n f hf r hr hclosed
  induction n with
  | zero =>
    simpa [Nat.mod_eq_of_lt r.2] using hr
  | succ n ih =>
    have hprev := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
    rw [Fin.sum_univ_castSucc]
    have hstep := hclosed _ hprev (f (Fin.last n)) (hf (Fin.last n))
    have heq : (⟨(r.1 + (∑ i : Fin n, f i.castSucc / g + f (Fin.last n) / g)) % q,
        Nat.mod_lt _ hq⟩ : Fin q) =
        ⟨((r.1 + ∑ i : Fin n, f i.castSucc / g) % q + f (Fin.last n) / g) % q,
          Nat.mod_lt _ hq⟩ := by
      apply Fin.ext
      dsimp
      rw [← add_assoc, Nat.mod_add_mod]
    rw [heq]
    exact hstep

lemma reachSet_witness (D : Finset ℕ) (h0 : 0 ∈ D) (g q : ℕ) (hg_pos : 0 < g) (hq : 0 < q)
    (hg : ∀ x ∈ D, g ∣ x) (k : ℕ) :
    ∀ r ∈ reachSet D g q hq k, ∃ (f : Fin k → ℕ), (∀ j, f j ∈ D) ∧ (∑ j, f j) / g % q = r.1 := by
  induction k with
  | zero =>
    intro r hr
    simp only [reachSet, mem_singleton] at hr
    subst hr
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp [Nat.zero_mod]⟩
  | succ k ih =>
    intro r hr
    simp only [reachSet, mem_union, mem_biUnion, mem_image] at hr
    rcases hr with hr | ⟨s, hs, x, hx, hrx⟩
    · obtain ⟨f, hf, hsum⟩ := ih r hr
      refine ⟨Fin.snoc f 0, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa using h0
        · intro j'; simpa using hf j'
      · simpa [Fin.sum_univ_castSucc] using hsum
    · obtain ⟨f, hf, hsum⟩ := ih s hs
      refine ⟨Fin.snoc f x, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa using hx
        · intro j'; simpa using hf j'
      · obtain ⟨u, hu⟩ := Finset.dvd_sum fun j _ => hg _ (hf j)
        obtain ⟨v, hv⟩ := hg x hx
        have eq1 : (∑ j : Fin (k + 1), Fin.snoc f x j) = (∑ j, f j) + x := by
          simp [Fin.sum_univ_castSucc]
        have eq2 : (∑ j, f j + x) / g = (∑ j, f j) / g + x / g := by
          rw [hu, hv, ← mul_add, Nat.mul_div_cancel_left _ hg_pos,
            Nat.mul_div_cancel_left _ hg_pos, Nat.mul_div_cancel_left _ hg_pos]
        rw [eq1, eq2, Nat.add_mod, hsum, Nat.add_mod_mod]
        exact congrArg Fin.val hrx

lemma sum_div_eq_of_dvd (g : ℕ) (hg_pos : 0 < g) :
    ∀ n (f : Fin n → ℕ), (∀ j, g ∣ f j) → ∑ j, f j / g = (∑ j, f j) / g
  | 0, _, _ => by simp
  | n + 1, f, hd => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    obtain ⟨u, hu⟩ := Finset.dvd_sum fun j : Fin n => fun _ => hd j.castSucc
    obtain ⟨v, hv⟩ := hd (Fin.last n)
    rw [sum_div_eq_of_dvd g hg_pos n (fun j => f j.castSucc) (fun j => hd j.castSucc)]
    rw [hu, hv, ← mul_add, Nat.mul_div_cancel_left _ hg_pos,
      Nat.mul_div_cancel_left _ hg_pos, Nat.mul_div_cancel_left _ hg_pos]

lemma reachSet_all_of_closed (D : Finset ℕ) (h0 : 0 ∈ D) (g Δ : ℕ)
    (hg_pos : 0 < g) (hg : g = D.gcd id) (hΔ : Δ ∈ D) (hΔ_pos : 0 < Δ)
    (k : ℕ) :
    let q := Δ / g
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hΔ_pos (hg ▸ Finset.gcd_dvd hΔ)) hg_pos
    (∀ r ∈ reachSet D g q hq k, ∀ x ∈ D,
      (⟨(r.1 + x / g) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k) →
    reachSet D g q hq k = Finset.univ := by
  intro q hq hclosed
  have h0_mem : (⟨0, hq⟩ : Fin q) ∈ reachSet D g q hq k :=
    reachSet_mono D g q hq (Nat.zero_le k) (by simp [reachSet])
  have hadd : ∀ r ∈ reachSet D g q hq k, ∀ s ∈ reachSet D g q hq k,
      (⟨(r.1 + s.1) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k := by
    intro r hr s hs
    obtain ⟨f, hf, hsum⟩ :=
      reachSet_witness D h0 g q hg_pos hq (fun x hx => hg ▸ Finset.gcd_dvd hx) k s hs
    have h := reachSet_closed_add D g q hq k k f hf r hr hclosed
    have hsum_eq : ∑ j, f j / g = (∑ j, f j) / g :=
      sum_div_eq_of_dvd g hg_pos k f (fun j => hg ▸ Finset.gcd_dvd (hf j))
    have hmem_eq : (⟨(r.1 + (∑ j, f j) / g) % q, Nat.mod_lt _ hq⟩ : Fin q) =
        ⟨(r.1 + s.1) % q, Nat.mod_lt _ hq⟩ := by
      apply Fin.ext
      simp [Nat.add_mod, hsum]
    rw [hsum_eq] at h
    rwa [← hmem_eq]
  have hmul : ∀ (n : ℕ) r, r ∈ reachSet D g q hq k →
      (⟨(n * r.1) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k := by
    intro n r hr
    induction n with
    | zero => simpa using h0_mem
    | succ n ihn =>
      have h := hadd _ ihn r hr
      simpa [Nat.succ_mul, Nat.add_mod, Nat.mod_mod] using h
  by_cases hq1 : q = 1
  · ext ⟨r, hr⟩
    have : r = 0 := by omega
    subst this
    simpa [hq1] using h0_mem
  · have hq_gt : 1 < q := by omega
    have hex : ∃ n : ℕ, 0 < n ∧ (⟨n % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k :=
      ⟨q, hq, by simpa [Nat.mod_self] using h0_mem⟩
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    have hm_pos : 0 < m := hm_spec.1
    have hm_mem : (⟨m % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k := hm_spec.2
    have hm_dvd_all : ∀ n : ℕ, (⟨n % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k → m ∣ n := by
      intro n hn
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra hne
      have hlt : n % m < m := Nat.mod_lt n hm_pos
      have hpos : 0 < n % m := Nat.pos_of_ne_zero hne
      have hneg_m : (⟨((q - 1) * (n / m) * m) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k := by
        have h1 := hmul ((q - 1) * (n / m)) ⟨m % q, Nat.mod_lt _ hq⟩ hm_mem
        simpa [Nat.mul_mod, Nat.mod_mod] using h1
      have hsum_nm := hadd _ hn _ hneg_m
      have heq_mod : (n % q + ((q - 1) * (n / m) * m) % q) % q = (n % m) % q := by
        rw [← Nat.add_mod]
        have hdiv : n = n % m + m * (n / m) := (Nat.mod_add_div n m).symm
        have hsum_q : n + (q - 1) * (n / m) * m = n % m + q * ((n / m) * m) := by
          have h1 : 1 ≤ q := hq
          calc n + (q - 1) * (n / m) * m
              = (n % m + m * (n / m)) + (q - 1) * (n / m) * m := by rw [← hdiv]
            _ = n % m + (1 + (q - 1)) * ((n / m) * m) := by ring
            _ = n % m + q * ((n / m) * m) := by rw [Nat.add_sub_cancel' h1]
        rw [hsum_q, Nat.add_mul_mod_self_left]
      have hmem_nm : (⟨(n % m) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k := by
        convert hsum_nm using 2
        exact heq_mod.symm
      exact (Nat.find_min hex hlt) ⟨hpos, hmem_nm⟩
    have hm_dvd_x : ∀ x ∈ D, m ∣ x / g := by
      intro x hx
      apply hm_dvd_all (x / g)
      have h := hclosed ⟨0, hq⟩ h0_mem x hx
      simpa using h
    have hm_g_dvd : m * g ∣ D.gcd id := by
      rw [Finset.dvd_gcd_iff]
      intro x hx
      have hdx : g ∣ x := hg ▸ Finset.gcd_dvd hx
      obtain ⟨y, hy⟩ := hdx
      have hmy : m ∣ y := by
        have := hm_dvd_x x hx
        rwa [hy, Nat.mul_div_cancel_left _ hg_pos] at this
      obtain ⟨z, hz⟩ := hmy
      exact ⟨z, by rw [hy, hz]; simp [id]; ring⟩
    have hm_eq_1 : m = 1 := by
      have : m * g ∣ g := hg ▸ hm_g_dvd
      have hle : m * g ≤ g := Nat.le_of_dvd hg_pos this
      nlinarith
    have h1_mem : (⟨1 % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k := by
      simpa [hm_eq_1] using hm_mem
    ext r
    simp only [mem_univ, iff_true]
    have h := hmul r.1 ⟨1 % q, Nat.mod_lt _ hq⟩ h1_mem
    have : (r.1 * (1 % q)) % q = r.1 := by
      rw [Nat.mod_eq_of_lt hq_gt, mul_one, Nat.mod_eq_of_lt r.2]
    convert h using 2
    exact this.symm

lemma reachSet_growth (D : Finset ℕ) (h0 : 0 ∈ D) (g Δ : ℕ)
    (hg_pos : 0 < g) (hg : g = D.gcd id) (hΔ : Δ ∈ D) (hΔ_pos : 0 < Δ) (k : ℕ) :
    let q := Δ / g
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hΔ_pos (hg ▸ Finset.gcd_dvd hΔ)) hg_pos
    k + 1 ≤ (reachSet D g q hq k).card ∨ reachSet D g q hq k = Finset.univ := by
  intro q hq
  induction k with
  | zero => left; simp [reachSet]
  | succ k ih =>
    rcases ih with hk | huniv
    · by_cases hsub : reachSet D g q hq (k + 1) ⊆ reachSet D g q hq k
      · right
        have hclosed : ∀ r ∈ reachSet D g q hq k, ∀ x ∈ D,
            (⟨(r.1 + x / g) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ reachSet D g q hq k := by
          intro r hr x hx
          apply hsub
          simp only [reachSet, mem_union, mem_biUnion, mem_image]
          right; exact ⟨r, hr, x, hx, rfl⟩
        have hk_univ := reachSet_all_of_closed D h0 g Δ hg_pos hg hΔ hΔ_pos k hclosed
        exact Finset.eq_univ_iff_forall.mpr fun r =>
          reachSet_mono D g q hq (Nat.le_succ k) (hk_univ ▸ mem_univ r)
      · left
        have hlt : (reachSet D g q hq k).card < (reachSet D g q hq (k + 1)).card :=
          Finset.card_lt_card (_root_.ssubset_iff_subset_ne.mpr
            ⟨subset_union_left, fun h => hsub (h ▸ Subset.rfl)⟩)
        omega
    · right
      exact Finset.eq_univ_iff_forall.mpr fun r =>
        reachSet_mono D g q hq (Nat.le_succ k) (huniv ▸ mem_univ r)

lemma reachSet_univ (D : Finset ℕ) (h0 : 0 ∈ D) (g Δ : ℕ)
    (hg_pos : 0 < g) (hg : g = D.gcd id) (hΔ : Δ ∈ D) (hΔ_pos : 0 < Δ) :
    let q := Δ / g
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hΔ_pos (hg ▸ Finset.gcd_dvd hΔ)) hg_pos
    reachSet D g q hq (q - 1) = Finset.univ := by
  intro q hq
  rcases reachSet_growth D h0 g Δ hg_pos hg hΔ hΔ_pos (q - 1) with hcard | huniv
  · have hle : q ≤ (reachSet D g q hq (q - 1)).card := by
      dsimp [q] at hcard ⊢
      omega
    exact Finset.eq_univ_of_card _
      (le_antisymm (Finset.card_le_univ _) (by simpa [Fintype.card_fin] using hle))
  · exact huniv

lemma single_type_ap (D : Finset ℕ) (d : ℕ) (h0 : 0 ∈ D) (hsub : D ⊆ Finset.Icc 0 d)
    (Δ : ℕ) (hΔ : Δ ∈ D) (hΔ_pos : 0 < Δ)
    (N : ℕ) (hN : d ≤ N) (z : ℕ) (hz_dvd : D.gcd id ∣ z)
    (hz_lo : d ^ 2 ≤ z) (hz_hi : z ≤ N * Δ - d ^ 2) :
    ∃ (f : Fin N → ℕ), (∀ j, f j ∈ D) ∧ ∑ j, f j = z := by
  set g := D.gcd id
  have hg_dvd_Δ : g ∣ Δ := Finset.gcd_dvd hΔ
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at hg_dvd_Δ; omega
  have hΔ_le : Δ ≤ d := (Finset.mem_Icc.mp (hsub hΔ)).2
  set q := Δ / g
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hΔ_pos hg_dvd_Δ) hg_pos
  have hq_le : q ≤ d := le_trans (Nat.div_le_self _ _) hΔ_le
  have hΔ_eq : q * g = Δ := Nat.div_mul_cancel hg_dvd_Δ
  have huniv := reachSet_univ D h0 g Δ hg_pos rfl hΔ hΔ_pos
  let r : Fin q := ⟨(z / g) % q, Nat.mod_lt _ hq_pos⟩
  have hr : r ∈ reachSet D g q hq_pos (q - 1) := huniv ▸ mem_univ r
  obtain ⟨f₀, hf₀, hsum₀⟩ :=
    reachSet_witness D h0 g q hg_pos hq_pos (fun x hx => Finset.gcd_dvd hx) (q - 1) r hr
  set w₀ := ∑ j, f₀ j
  have hw₀_le : w₀ ≤ (q - 1) * d := by
    calc w₀ = ∑ j, f₀ j := rfl
      _ ≤ ∑ _j : Fin (q - 1), d := Finset.sum_le_sum fun j _ => (Finset.mem_Icc.mp (hsub (hf₀ j))).2
      _ = (q - 1) * d := by simp
  have hw₀_lt_d2 : w₀ < d ^ 2 := by
    have hd_pos : 0 < d := lt_of_lt_of_le hΔ_pos hΔ_le
    calc w₀ ≤ (q - 1) * d := hw₀_le
      _ ≤ (d - 1) * d := Nat.mul_le_mul_right d (by omega)
      _ < d * d := by
        rw [Nat.sub_mul, one_mul]
        exact Nat.sub_lt (Nat.mul_pos hd_pos hd_pos) hd_pos
      _ = d ^ 2 := by ring
  have hw₀_le_z : w₀ ≤ z := le_trans hw₀_lt_d2.le hz_lo
  have hdiv_w₀ : g ∣ w₀ := Finset.dvd_sum fun j _ => Finset.gcd_dvd (hf₀ j)
  have hΔ_dvd : Δ ∣ z - w₀ := by
    have hz_mod : z / g % q = w₀ / g % q := hsum₀.symm
    have hle_div : w₀ / g ≤ z / g := Nat.div_le_div_right hw₀_le_z
    have hq_dvd : q ∣ (z / g - w₀ / g) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 := Nat.div_add_mod (z / g) q
      have h2 := Nat.div_add_mod (w₀ / g) q
      have hle_q : q * (w₀ / g / q) ≤ q * (z / g / q) := by
        have : w₀ / g - w₀ / g % q ≤ z / g - z / g % q := by omega
        omega
      have heq_sub : z / g - w₀ / g = q * (z / g / q - w₀ / g / q) := by
        rw [Nat.mul_sub]; omega
      rw [heq_sub, Nat.mul_mod_right]
    obtain ⟨t, ht⟩ := hq_dvd
    have eq_zw : z - w₀ = Δ * t := by
      have h1 : z = g * (z / g) := (Nat.mul_div_cancel' hz_dvd).symm
      have h2 : w₀ = g * (w₀ / g) := (Nat.mul_div_cancel' hdiv_w₀).symm
      calc z - w₀ = g * (z / g) - g * (w₀ / g) := by conv_lhs => rw [h1, h2]
        _ = g * (z / g - w₀ / g) := (Nat.mul_sub g _ _).symm
        _ = g * (q * t) := by rw [ht]
        _ = (q * g) * t := by ring
        _ = Δ * t := by rw [hΔ_eq]
    exact ⟨t, eq_zw⟩
  set m := (z - w₀) / Δ
  have hm_eq : w₀ + m * Δ = z := by
    calc w₀ + m * Δ = w₀ + (z - w₀) := by rw [Nat.div_mul_cancel hΔ_dvd]
      _ = z := Nat.add_sub_cancel' hw₀_le_z
  have hm_le : m ≤ N - (q - 1) := by
    have hz_le_sub : z ≤ (N - d) * Δ := by
      have h1 : d * Δ ≤ d ^ 2 := by nlinarith
      have h2 : N * Δ - d ^ 2 ≤ N * Δ - d * Δ := Nat.sub_le_sub_left h1 _
      rw [← Nat.sub_mul] at h2
      exact le_trans hz_hi h2
    have hm_le_z : m * Δ ≤ (N - d) * Δ := by
      calc m * Δ = z - w₀ := Nat.div_mul_cancel hΔ_dvd
        _ ≤ z := Nat.sub_le _ _
        _ ≤ (N - d) * Δ := hz_le_sub
    have hm_nd : m ≤ N - d := (Nat.mul_le_mul_right_iff hΔ_pos).mp hm_le_z
    omega
  set pad := N - ((q - 1) + m)
  have hcast_eq : (q - 1) + m + pad = N := by omega
  let fn : Fin N → ℕ := fun j =>
    if h1 : j.1 < q - 1 then f₀ ⟨j.1, h1⟩
    else if h2 : j.1 < (q - 1) + m then Δ
    else 0
  refine ⟨fn, ?_, ?_⟩
  · intro j
    dsimp [fn]
    split_ifs
    · exact hf₀ _
    · exact hΔ
    · exact h0
  · rw [Fin.sum_univ_eq_sum_range (fun i =>
      if h1 : i < q - 1 then f₀ ⟨i, h1⟩ else if h2 : i < (q - 1) + m then Δ else 0) N]
    rw [← hcast_eq, Finset.sum_range_add, Finset.sum_range_add]
    have s1 : (∑ i ∈ Finset.range (q - 1),
        if h1 : i < q - 1 then f₀ ⟨i, h1⟩ else if h2 : i < (q - 1) + m then Δ else 0) = w₀ := by
      have hcon : (∑ i ∈ Finset.range (q - 1),
          if h1 : i < q - 1 then f₀ ⟨i, h1⟩ else if h2 : i < (q - 1) + m then Δ else 0) =
          ∑ i ∈ Finset.range (q - 1), if h1 : i < q - 1 then f₀ ⟨i, h1⟩ else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        simp [hi']
      rw [hcon]
      dsimp [w₀]
      rw [← Fin.sum_univ_eq_sum_range (fun i => if h1 : i < q - 1 then f₀ ⟨i, h1⟩ else 0) (q - 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    have s2 : (∑ i ∈ Finset.range m,
        if h1 : q - 1 + i < q - 1 then f₀ ⟨q - 1 + i, h1⟩
        else if h2 : q - 1 + i < (q - 1) + m then Δ else 0) = m * Δ := by
      have hcon : (∑ i ∈ Finset.range m,
          if h1 : q - 1 + i < q - 1 then f₀ ⟨q - 1 + i, h1⟩
          else if h2 : q - 1 + i < (q - 1) + m then Δ else 0) =
          ∑ _i ∈ Finset.range m, Δ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have hn1 : ¬ (q - 1 + i < q - 1) := Nat.not_lt_of_ge (Nat.le_add_right _ _)
        have hn2 : q - 1 + i < (q - 1) + m := Nat.add_lt_add_left hi' (q - 1)
        simp [hn1, hn2]
      rw [hcon, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have s3 : (∑ i ∈ Finset.range pad,
        if h1 : q - 1 + m + i < q - 1 then f₀ ⟨q - 1 + m + i, h1⟩
        else if h2 : q - 1 + m + i < (q - 1) + m then Δ else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hn1 : ¬ (q - 1 + m + i < q - 1) := by
        have : q - 1 ≤ q - 1 + m + i := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        exact Nat.not_lt_of_ge this
      have hn2 : ¬ (q - 1 + m + i < (q - 1) + m) := Nat.not_lt_of_ge (Nat.le_add_right _ _)
      simp [hn1, hn2]
    rw [s1, s2, s3, add_zero]
    exact hm_eq

/- Part 2: Multi-type AP Combination Lemma -/

def listGcd {α : Type*} (D : α → Finset ℕ) : List α → ℕ
  | [] => 0
  | a :: L => Nat.gcd ((D a).gcd id) (listGcd D L)

lemma listGcd_pos_of_ne_nil {α : Type*} (D : α → Finset ℕ) (d : ℕ)
    (hD : ∀ a, D a ⊆ Finset.Icc 0 d)
    (Δ : α → ℕ) (hΔ : ∀ a, Δ a ∈ D a) (hΔ_pos : ∀ a, 0 < Δ a) :
    ∀ L : List α, L ≠ [] → 0 < listGcd D L ∧ listGcd D L ≤ d
  | [], h => absurd rfl h
  | [a], _ => by
    simp only [listGcd, Nat.gcd_zero_right]
    have hdvd : (D a).gcd id ∣ Δ a := Finset.gcd_dvd (hΔ a)
    have hpos : 0 < (D a).gcd id := Nat.pos_of_ne_zero fun hz => by
      rw [hz, zero_dvd_iff] at hdvd; exact (hΔ_pos a).ne' hdvd
    have hle : (D a).gcd id ≤ d :=
      le_trans (Nat.le_of_dvd (hΔ_pos a) hdvd) (Finset.mem_Icc.mp (hD a (hΔ a))).2
    exact ⟨hpos, hle⟩
  | a :: b :: L, _ => by
    have ih := listGcd_pos_of_ne_nil D d hD Δ hΔ hΔ_pos (b :: L) (List.cons_ne_nil _ _)
    simp only [listGcd]
    have hdvd : Nat.gcd ((D a).gcd id) (listGcd D (b :: L)) ∣ listGcd D (b :: L) :=
      Nat.gcd_dvd_right _ _
    have hpos : 0 < Nat.gcd ((D a).gcd id) (listGcd D (b :: L)) :=
      Nat.gcd_pos_of_pos_right _ ih.1
    have hle : Nat.gcd ((D a).gcd id) (listGcd D (b :: L)) ≤ d :=
      le_trans (Nat.le_of_dvd ih.1 hdvd) ih.2
    exact ⟨hpos, hle⟩

lemma combine_ap {α : Type*} [DecidableEq α] (d : ℕ) (hd : 1 ≤ d)
    (D : α → Finset ℕ) (h0 : ∀ a, 0 ∈ D a) (hsub : ∀ a, D a ⊆ Finset.Icc 0 d)
    (Δ : α → ℕ) (hΔ : ∀ a, Δ a ∈ D a) (hΔ_pos : ∀ a, 0 < Δ a)
    (c : α → ℕ) (hc : ∀ a, 5 * d ^ 2 ≤ c a) :
    ∀ L : List α, L.Nodup → L ≠ [] →
      ∀ z : ℕ, listGcd D L ∣ z →
        2 * d ^ 2 * L.length ≤ z →
        z + 2 * d ^ 2 * L.length ≤ (L.map fun a => c a * Δ a).sum →
        ∃ f : α → ℕ → ℕ,
          (∀ a ∈ L, ∀ j < c a, f a j ∈ D a) ∧
          (L.map fun a => ∑ j ∈ Finset.range (c a), f a j).sum = z
  | [], _, hne, _, _, _, _ => absurd rfl hne
  | [a], _, _, z, hzdvd, hlo, hhi => by
    simp only [listGcd, Nat.gcd_zero_right, List.length_singleton, mul_one,
      List.map_singleton, List.sum_singleton] at hzdvd hlo hhi
    have hca : d ≤ c a := by nlinarith [hc a]
    have hlo' : d ^ 2 ≤ z := by nlinarith
    have hhi' : z ≤ c a * Δ a - d ^ 2 := by omega
    obtain ⟨fa, hfa, hsum⟩ :=
      single_type_ap (D a) d (h0 a) (hsub a) (Δ a) (hΔ a) (hΔ_pos a) (c a) hca z hzdvd hlo' hhi'
    refine ⟨fun x j => if hj : j < c a then fa ⟨j, hj⟩ else 0, ?_, ?_⟩
    · intro x hx j hj
      simp only [List.mem_singleton] at hx
      subst hx
      simp [hj, hfa ⟨j, hj⟩]
    · simp only [List.map_singleton, List.sum_singleton]
      rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun j => if hj : j < c a then fa ⟨j, hj⟩ else 0) (c a)]
      exact Finset.sum_congr rfl fun j _ => by simp [j.2]
  | a :: b :: L', hnodup, _, z, hzdvd, hlo, hhi => by
    set L := b :: L'
    have hL_nodup : L.Nodup := (List.nodup_cons.mp hnodup).2
    have ha_nmem : a ∉ L := (List.nodup_cons.mp hnodup).1
    have hL_ne : L ≠ [] := List.cons_ne_nil _ _
    set k := L.length
    have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    set M_a := c a * Δ a
    set M_L := (L.map fun x => c x * Δ x).sum
    have hM_a : 5 * d ^ 2 ≤ M_a := le_trans (hc a) (Nat.le_mul_of_pos_right _ (hΔ_pos a))
    have hM_L : 5 * d ^ 2 * k ≤ M_L := by
      clear hlo hhi hzdvd
      have hc_sum : ∀ l : List α, 5 * d ^ 2 * l.length ≤ (l.map fun x => c x * Δ x).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ihxs =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hx : 5 * d ^ 2 ≤ c x * Δ x :=
            le_trans (hc x) (Nat.le_mul_of_pos_right _ (hΔ_pos x))
          nlinarith
      exact hc_sum L
    set g₁ := (D a).gcd id
    set g₂ := listGcd D L
    have hg₁_dvd : g₁ ∣ Δ a := Finset.gcd_dvd (hΔ a)
    have hg₁_pos : 0 < g₁ := Nat.pos_of_ne_zero fun hz => by
      rw [hz, zero_dvd_iff] at hg₁_dvd; exact (hΔ_pos a).ne' hg₁_dvd
    have hg₁_le : g₁ ≤ d :=
      le_trans (Nat.le_of_dvd (hΔ_pos a) hg₁_dvd) (Finset.mem_Icc.mp (hsub a (hΔ a))).2
    obtain ⟨hg₂_pos, hg₂_le⟩ := listGcd_pos_of_ne_nil D d hsub Δ hΔ hΔ_pos L hL_ne
    set G := Nat.gcd g₁ g₂
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left _ hg₁_pos
    have hzdvd' : G ∣ z := hzdvd
    set lo := max (d ^ 2) (z + 2 * d ^ 2 * k - M_L)
    set hi := min (M_a - d ^ 2) (z - 2 * d ^ 2 * k)
    have hlen_eq : (a :: L).length = k + 1 := by simp [k]
    have hlo_hi : lo + d ^ 2 ≤ hi := by
      rw [hlen_eq] at hlo hhi
      simp only [List.map_cons, List.sum_cons] at hhi
      change z + 2 * d ^ 2 * (k + 1) ≤ M_a + M_L at hhi
      have hmul1 : 2 * d ^ 2 * (k + 1) = 2 * d ^ 2 * k + 2 * d ^ 2 := by ring
      have hmul2 : 5 * d ^ 2 * k = 4 * d ^ 2 * k + d ^ 2 * k := by ring
      have hmul3 : 4 * d ^ 2 * k = 2 * (2 * d ^ 2 * k) := by ring
      have hdk : d ^ 2 ≤ d ^ 2 * k := Nat.le_mul_of_pos_right _ hk_pos
      have h1 : d ^ 2 + d ^ 2 ≤ M_a - d ^ 2 := by omega
      have h2 : d ^ 2 + d ^ 2 ≤ z - 2 * d ^ 2 * k := by omega
      have h3 : (z + 2 * d ^ 2 * k - M_L) + d ^ 2 ≤ M_a - d ^ 2 := by omega
      have h4 : (z + 2 * d ^ 2 * k - M_L) + d ^ 2 ≤ z - 2 * d ^ 2 * k := by omega
      omega
    set L_lcm := g₁ * g₂ / G
    have hG_dvd_g₁g₂ : G ∣ g₁ * g₂ := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hL_lcm_pos : 0 < L_lcm := by
      have : G ≤ g₁ * g₂ := Nat.le_of_dvd (Nat.mul_pos hg₁_pos hg₂_pos) hG_dvd_g₁g₂
      exact Nat.div_pos this hG_pos
    have hL_lcm_le : L_lcm ≤ d ^ 2 := by
      calc L_lcm = g₁ * g₂ / G := rfl
        _ ≤ g₁ * g₂ := Nat.div_le_self _ _
        _ ≤ d * d := Nat.mul_le_mul hg₁_le hg₂_le
        _ = d ^ 2 := by ring
    have hg₁_dvd_lcm : (g₁ : ℤ) ∣ (L_lcm : ℤ) := by
      have hdvd : g₁ ∣ L_lcm := by
        obtain ⟨u, hu⟩ := Nat.gcd_dvd_right g₁ g₂
        refine ⟨u, ?_⟩
        rw [Nat.div_eq_iff_eq_mul_left hG_pos hG_dvd_g₁g₂]
        calc g₁ * g₂ = g₁ * (G * u) := by rw [← hu]
          _ = g₁ * u * G := by ring
      exact Int.natCast_dvd_natCast.mpr hdvd
    have hg₂_dvd_lcm : (g₂ : ℤ) ∣ (L_lcm : ℤ) := by
      have hdvd : g₂ ∣ L_lcm := by
        obtain ⟨u, hu⟩ := Nat.gcd_dvd_left g₁ g₂
        refine ⟨u, ?_⟩
        rw [Nat.div_eq_iff_eq_mul_left hG_pos hG_dvd_g₁g₂]
        calc g₁ * g₂ = (G * u) * g₂ := by rw [← hu]
          _ = g₂ * u * G := by ring
      exact Int.natCast_dvd_natCast.mpr hdvd
    obtain ⟨z', hz'⟩ := hzdvd'
    have hbez : (G : ℤ) = (g₁ : ℤ) * Nat.gcdA g₁ g₂ + (g₂ : ℤ) * Nat.gcdB g₁ g₂ := by
      simpa using Nat.gcd_eq_gcd_ab g₁ g₂
    let x_int : ℤ := (g₁ : ℤ) * (Nat.gcdA g₁ g₂ * (z' : ℤ))
    let rem_int : ℤ := (x_int - (lo : ℤ)) % (L_lcm : ℤ)
    have hL_lcm_int_pos : (0 : ℤ) < (L_lcm : ℤ) := Int.natCast_pos.mpr hL_lcm_pos
    have hrem_nn : 0 ≤ rem_int := Int.emod_nonneg _ hL_lcm_int_pos.ne'
    have hrem_lt : rem_int < (L_lcm : ℤ) := Int.emod_lt_of_pos _ hL_lcm_int_pos
    set x₁ := lo + rem_int.toNat
    have hx₁_ge : lo ≤ x₁ := Nat.le_add_right _ _
    have hx₁_lt : x₁ < lo + L_lcm := by
      have : rem_int.toNat < L_lcm := by omega
      omega
    have hx₁_le_hi : x₁ ≤ hi := by omega
    have hx₁_le_z : x₁ ≤ z := by
      have : hi ≤ z - 2 * d ^ 2 * k := min_le_right _ _
      omega
    have hlcm_dvd_diff : (L_lcm : ℤ) ∣ (x₁ : ℤ) - x_int := by
      have hx₁_int : (x₁ : ℤ) = (lo : ℤ) + rem_int := by
        have : ((rem_int.toNat : ℕ) : ℤ) = rem_int := Int.toNat_of_nonneg hrem_nn
        omega
      have hmod_eq : (x_int - (lo : ℤ)) = (L_lcm : ℤ) * ((x_int - (lo : ℤ)) / (L_lcm : ℤ)) + rem_int := by
        simpa [rem_int] using (Int.mul_ediv_add_emod (x_int - (lo : ℤ)) (L_lcm : ℤ)).symm
      refine ⟨-((x_int - (lo : ℤ)) / (L_lcm : ℤ)), ?_⟩
      linarith
    have hx₁_dvd_g₁ : g₁ ∣ x₁ := by
      rw [← Int.natCast_dvd_natCast]
      have hd1 : (g₁ : ℤ) ∣ x_int := ⟨Nat.gcdA g₁ g₂ * (z' : ℤ), rfl⟩
      have hd2 : (g₁ : ℤ) ∣ (x₁ : ℤ) - x_int := dvd_trans hg₁_dvd_lcm hlcm_dvd_diff
      have heq : (x₁ : ℤ) = x_int + ((x₁ : ℤ) - x_int) := by ring
      rw [heq]
      exact dvd_add hd1 hd2
    set x₂ := z - x₁
    have hx₂_dvd_g₂ : g₂ ∣ x₂ := by
      rw [← Int.natCast_dvd_natCast]
      have hz_int : (z : ℤ) = (G : ℤ) * (z' : ℤ) := by exact_mod_cast hz'
      have hzx_int : (z : ℤ) - x_int = (g₂ : ℤ) * (Nat.gcdB g₁ g₂ * (z' : ℤ)) := by
        rw [hz_int, hbez]
        dsimp [x_int]
        ring
      have hd1 : (g₂ : ℤ) ∣ (z : ℤ) - x_int := ⟨Nat.gcdB g₁ g₂ * (z' : ℤ), hzx_int⟩
      have hd2 : (g₂ : ℤ) ∣ (x₁ : ℤ) - x_int := dvd_trans hg₂_dvd_lcm hlcm_dvd_diff
      have heq : (x₂ : ℤ) = ((z : ℤ) - x_int) - ((x₁ : ℤ) - x_int) := by
        have : (x₂ : ℤ) = (z : ℤ) - (x₁ : ℤ) := by omega
        linarith
      rw [heq]
      exact dvd_sub hd1 hd2
    have hx₁_lo : d ^ 2 ≤ x₁ := le_trans (le_max_left _ _) hx₁_ge
    have hx₁_hi : x₁ ≤ M_a - d ^ 2 := le_trans hx₁_le_hi (min_le_left _ _)
    have hca : d ≤ c a := by nlinarith [hc a]
    obtain ⟨fa, hfa, hsum_a⟩ :=
      single_type_ap (D a) d (h0 a) (hsub a) (Δ a) (hΔ a) (hΔ_pos a) (c a) hca x₁ hx₁_dvd_g₁ hx₁_lo hx₁_hi
    have hx₂_lo : 2 * d ^ 2 * L.length ≤ x₂ := by
      have : x₁ ≤ z - 2 * d ^ 2 * k := le_trans hx₁_le_hi (min_le_right _ _)
      change 2 * d ^ 2 * k ≤ z - x₁
      omega
    have hx₂_hi : x₂ + 2 * d ^ 2 * L.length ≤ (L.map fun x => c x * Δ x).sum := by
      have : z + 2 * d ^ 2 * k - M_L ≤ x₁ := le_trans (le_max_right _ _) hx₁_ge
      change z - x₁ + 2 * d ^ 2 * k ≤ M_L
      omega
    obtain ⟨fL, hfL, hsum_L⟩ :=
      combine_ap d hd D h0 hsub Δ hΔ hΔ_pos c hc L hL_nodup hL_ne x₂ hx₂_dvd_g₂ hx₂_lo hx₂_hi
    refine ⟨fun x j => if x = a then (if hj : j < c a then fa ⟨j, hj⟩ else 0) else fL x j, ?_, ?_⟩
    · intro x hx j hj
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxL
      · simp [hj, hfa ⟨j, hj⟩]
      · have hne : x ≠ a := fun heq => ha_nmem (heq ▸ hxL)
        simp [hne, hfL x hxL j hj]
    · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
      have ha_sum : (∑ j ∈ Finset.range (c a), if hj : j < c a then fa ⟨j, hj⟩ else 0) = x₁ := by
        rw [← hsum_a, ← Fin.sum_univ_eq_sum_range (fun j => if hj : j < c a then fa ⟨j, hj⟩ else 0) (c a)]
        exact Finset.sum_congr rfl fun j _ => by simp [j.2]
      have hL_sum : (L.map fun x => ∑ j ∈ Finset.range (c x),
          if x = a then (if hj : j < c a then fa ⟨j, hj⟩ else 0) else fL x j) =
          L.map fun x => ∑ j ∈ Finset.range (c x), fL x j := by
        refine List.map_congr_left fun x hxL => ?_
        have hne : x ≠ a := fun heq => ha_nmem (heq ▸ hxL)
        simp [hne]
      rw [ha_sum, hL_sum, hsum_L]
      omega

/- Part 3: Exponential Growth Bounds and Singleton Case (Case A) -/

lemma four_mul_le_two_pow : ∀ d : ℕ, 4 ≤ d → 4 * d ≤ 2 ^ d
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | d + 5, _ => by
    have ih := four_mul_le_two_pow (d + 4) (by omega)
    have hpow : 2 ^ (d + 5) = 2 * 2 ^ (d + 4) := by ring
    omega

lemma sq_le_two_pow : ∀ d : ℕ, 4 ≤ d → d ^ 2 ≤ 2 ^ d
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | d + 5, _ => by
    have ih := sq_le_two_pow (d + 4) (by omega)
    have h4 := four_mul_le_two_pow (d + 4) (by omega)
    have hsq : (d + 5) ^ 2 = (d + 4) ^ 2 + 2 * (d + 4) + 1 := by ring
    have hpow : 2 ^ (d + 5) = 2 ^ (d + 4) + 2 ^ (d + 4) := by ring
    omega

lemma bound_ineqs (d : ℕ) (hd : 4 ≤ d) :
    let types := 2 ^ d
    let B_tot := 5 * d ^ 3 * types + 2 * d ^ 2 * types
    let b₀ := 4 * d + 6
    let N_states := (types + 1) * (d * types + 2) * (d * types + 2) * (B_tot + 1) * (B_tot + 1) * d * d
    let carries := 2 * (d + 1) ^ types * (d ^ 2 * types + 2)
    B_tot + 5 * d ^ 2 + 2 ^ d + 1 < 2 ^ b₀ ∧
    2 ^ (b₀ + N_states) ≤ 2 ^ (2 * 2 ^ carries) ∧
    4 * max (1 + 5 * d ^ 3 * types + d) (d * types) ≤ 2 ^ (2 * 2 ^ carries) ∧
    2 ^ d + d ^ 2 ≤ 2 ^ (2 * 2 ^ carries) ∧
    5 * d ^ 2 ≤ 2 ^ (2 * 2 ^ carries) := by
  intro types B_tot b₀ N_states carries
  have hsq : d ^ 2 ≤ 2 ^ d := sq_le_two_pow d hd
  have h4 : 4 * d ≤ 2 ^ d := four_mul_le_two_pow d hd
  have hd_le_2d : d ≤ 2 ^ d := by omega
  have hcube : d ^ 3 ≤ 2 ^ (2 * d) := by
    calc d ^ 3 ≤ d ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (d ^ 2) ^ 2 := by ring
      _ ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left hsq 2
      _ = 2 ^ (2 * d) := by ring
  have hB_le : B_tot ≤ 7 * 2 ^ (3 * d) := by
    calc B_tot = 5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d := rfl
      _ ≤ 5 * 2 ^ (2 * d) * 2 ^ d + 2 * 2 ^ (2 * d) * 2 ^ d := by
          have h1 : d ^ 2 ≤ 2 ^ (2 * d) := le_trans hsq (Nat.pow_le_pow_right (by norm_num) (by omega))
          nlinarith
      _ = 7 * (2 ^ (2 * d) * 2 ^ d) := by ring
      _ = 7 * 2 ^ (3 * d) := by rw [← pow_add]; ring_nf
  have hpow_3d_le_4d : 2 ^ (3 * d) ≤ 2 ^ (4 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb₀_bound : B_tot + 5 * d ^ 2 + 2 ^ d + 1 < 2 ^ b₀ := by
    have hpow_b₀ : 2 ^ b₀ = 64 * 2 ^ (4 * d) := by
      dsimp [b₀]; rw [pow_add]; norm_num; ring
    have h5d2 : 5 * d ^ 2 + 2 ^ d + 1 ≤ 7 * 2 ^ (3 * d) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
      have : 2 ^ d ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have : B_tot + 5 * d ^ 2 + 2 ^ d + 1 ≤ 14 * 2 ^ (4 * d) := by omega
    omega
  have htypes_pos : 1 ≤ types := Nat.one_le_pow _ _ (by norm_num)
  have hN_le : N_states ≤ 2 ^ (12 * d + 9) := by
    have h1 : types + 1 ≤ 2 * 2 ^ d := by omega
    have h2 : d * types + 2 ≤ 2 * 2 ^ (2 * d) := by
      have : d * types ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right types hd_le_2d
      have h22 : 2 ^ d * 2 ^ d = 2 ^ (2 * d) := by rw [← pow_add]; ring_nf
      have : 2 ≤ 2 ^ (2 * d) := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ 2 * d by omega)
        simpa using this
      omega
    have h3 : B_tot + 1 ≤ 8 * 2 ^ (3 * d) := by
      have : 1 ≤ 2 ^ (3 * d) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have h4' : d * d ≤ 2 ^ d := by simpa [sq] using hsq
    calc N_states
        = (types + 1) * (d * types + 2) * (d * types + 2) * (B_tot + 1) * (B_tot + 1) * (d * d) := by
            dsimp [N_states]; ring
      _ ≤ (2 * 2 ^ d) * (2 * 2 ^ (2 * d)) * (2 * 2 ^ (2 * d)) * (8 * 2 ^ (3 * d)) * (8 * 2 ^ (3 * d)) * 2 ^ d := by
            gcongr
      _ = 512 * (2 ^ d * 2 ^ (2 * d) * 2 ^ (2 * d) * 2 ^ (3 * d) * 2 ^ (3 * d) * 2 ^ d) := by ring
      _ = 2 ^ 9 * 2 ^ (12 * d) := by
            have h512 : (512 : ℕ) = 2 ^ 9 := by norm_num
            rw [h512]
            congr 1
            simp only [← pow_add]
            congr 1; ring
      _ = 2 ^ (12 * d + 9) := by rw [← pow_add]; ring_nf
  have hb₀_le : b₀ ≤ 2 ^ (12 * d + 9) := by
    have h1 : b₀ ≤ 2 ^ b₀ := Nat.lt_pow_self (a := 2) (by norm_num) |>.le
    have h2 : b₀ ≤ 12 * d + 9 := by dsimp [b₀]; omega
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have hsum_le : b₀ + N_states ≤ 2 ^ (12 * d + 10) := by
    have : 2 ^ (12 * d + 10) = 2 * 2 ^ (12 * d + 9) := by rw [pow_succ']
    omega
  have hcarries_ge : 12 * d + 10 ≤ carries := by
    have hdp1 : 2 ^ types ≤ (d + 1) ^ types := Nat.pow_le_pow_left (by omega) types
    have h2types : 2 ^ (4 * d) ≤ 2 ^ types := Nat.pow_le_pow_right (by norm_num) h4
    have h24d : 12 * d + 10 ≤ 2 ^ (4 * d) := by
      have : 2 ^ 16 = 65536 := by norm_num
      have hlin : 12 * d + 10 ≤ 4 * (4 * d) := by omega
      have h4_le : 4 * (4 * d) ≤ 4 * 2 ^ d := by omega
      have h2d_le : 4 * 2 ^ d ≤ 2 ^ (4 * d) := by
        have h1 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [h1, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hmul_ge : 1 ≤ d ^ 2 * types + 2 := by omega
    have hcarries_step : (d + 1) ^ types ≤ carries := by
      have h1 : (d + 1) ^ types ≤ (d + 1) ^ types * (d ^ 2 * types + 2) :=
        Nat.le_mul_of_pos_right _ hmul_ge
      have h2 : (d + 1) ^ types * (d ^ 2 * types + 2) ≤ 2 * ((d + 1) ^ types * (d ^ 2 * types + 2)) := by
        omega
      dsimp [carries]
      linarith
    calc 12 * d + 10 ≤ 2 ^ (4 * d) := h24d
      _ ≤ 2 ^ types := h2types
      _ ≤ (d + 1) ^ types := hdp1
      _ ≤ carries := hcarries_step
  have hpow_le_carries : b₀ + N_states ≤ 2 * 2 ^ carries := by
    have h1 : 2 ^ (12 * d + 10) ≤ 2 ^ carries := Nat.pow_le_pow_right (by norm_num) hcarries_ge
    omega
  have hfinal_big : 2 ^ (b₀ + N_states) ≤ 2 ^ (2 * 2 ^ carries) :=
    Nat.pow_le_pow_right (by norm_num) hpow_le_carries
  have h12_le_big : 2 ^ (12 * d + 10) ≤ 2 ^ (2 * 2 ^ carries) := by
    have h1 : 2 ^ (12 * d + 10) ≤ 2 ^ carries := Nat.pow_le_pow_right (by norm_num) hcarries_ge
    have h2 : carries ≤ 2 ^ carries := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have h3 : 2 ^ carries ≤ 2 ^ (2 * 2 ^ carries) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans h1 h3
  have hcaseA : 4 * max (1 + 5 * d ^ 3 * types + d) (d * types) ≤ 2 ^ (2 * 2 ^ carries) := by
    have hle1 : 1 + 5 * d ^ 3 * types + d ≤ 7 * 2 ^ (3 * d) := by
      have : d ≤ 2 ^ (3 * d) := le_trans hd_le_2d (Nat.pow_le_pow_right (by norm_num) (by omega))
      have : 1 ≤ 2 ^ (3 * d) := Nat.one_le_pow _ _ (by norm_num)
      have : 5 * d ^ 3 * types ≤ 5 * 2 ^ (3 * d) := by
        calc 5 * d ^ 3 * 2 ^ d ≤ 5 * 2 ^ (2 * d) * 2 ^ d := by gcongr
          _ = 5 * (2 ^ (2 * d) * 2 ^ d) := by ring
          _ = 5 * 2 ^ (3 * d) := by rw [← pow_add]; ring_nf
      omega
    have hle2 : d * types ≤ 7 * 2 ^ (3 * d) := by
      have hmul : d * types ≤ 2 ^ (2 * d) := by
        dsimp [types]
        have := Nat.mul_le_mul_right (2 ^ d) hd_le_2d
        rw [← pow_add] at this
        simpa [two_mul] using this
      have : 2 ^ (2 * d) ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hmax : 4 * max (1 + 5 * d ^ 3 * types + d) (d * types) ≤ 28 * 2 ^ (3 * d) := by omega
    have h28 : 28 * 2 ^ (3 * d) ≤ 2 ^ (12 * d + 10) := by
      have h1 : 28 ≤ 2 ^ 5 := by norm_num
      have h2 : 2 ^ 5 * 2 ^ (3 * d) = 2 ^ (3 * d + 5) := by rw [← pow_add]; ring_nf
      have h3 : 2 ^ (3 * d + 5) ≤ 2 ^ (12 * d + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    exact le_trans hmax (le_trans h28 h12_le_big)
  have hcaseB1 : 2 ^ d + d ^ 2 ≤ 2 ^ (2 * 2 ^ carries) := by
    have : 2 ^ d + d ^ 2 ≤ 2 ^ (12 * d + 10) := by
      have : 2 * 2 ^ d ≤ 2 ^ (12 * d + 10) := by
        have h1 : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']
        rw [h1]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans this h12_le_big
  have h5d2_le : 5 * d ^ 2 ≤ 2 ^ (2 * 2 ^ carries) := by
    have h1 : 5 * d ^ 2 ≤ 5 * d ^ 3 * types := by
      have h1' : 1 ≤ d := by omega
      have h2' : 1 ≤ types := htypes_pos
      calc 5 * d ^ 2 = 5 * d ^ 2 * 1 * 1 := by ring
        _ ≤ 5 * d ^ 2 * d * types := by gcongr
        _ = 5 * d ^ 3 * types := by ring
    have h2 : 5 * d ^ 2 ≤ 4 * max (1 + 5 * d ^ 3 * types + d) (d * types) := by
      have := le_max_left (1 + 5 * d ^ 3 * types + d) (d * types)
      omega
    exact le_trans h2 hcaseA
  exact ⟨hb₀_bound, hfinal_big, hcaseA, hcaseB1, h5d2_le⟩

lemma shrink_singletons {α : Type*} [Fintype α] [DecidableEq α]
    (Big : Finset α) (val : α → ℕ) (d T_lo T_hi : ℕ)
    (hval_pos : ∀ a ∈ Big, 1 ≤ val a ∧ val a ≤ d)
    (hT_lo : ∑ a ∈ Big, val a ≤ T_lo)
    (hgap : T_lo + d < T_hi) :
    ∀ c : α → ℕ, (∀ a ∈ Big, 1 ≤ c a) → T_hi ≤ ∑ a ∈ Big, c a * val a →
      ∃ c' : α → ℕ, (∀ a, c' a ≤ c a) ∧ (∀ a ∉ Big, c' a = c a) ∧
        (∀ a ∈ Big, 1 ≤ c' a) ∧
        T_lo < ∑ a ∈ Big, c' a * val a ∧ ∑ a ∈ Big, c' a * val a < T_hi := by
  intro c hc_ge hsum_ge
  let fuel : ℕ := ∑ a ∈ Big, (c a - 1)
  have hfuel : ∀ k (c : α → ℕ), ∑ a ∈ Big, (c a - 1) = k →
      (∀ a ∈ Big, 1 ≤ c a) → T_hi ≤ ∑ a ∈ Big, c a * val a →
      ∃ c' : α → ℕ, (∀ a, c' a ≤ c a) ∧ (∀ a ∉ Big, c' a = c a) ∧
        (∀ a ∈ Big, 1 ≤ c' a) ∧
        T_lo < ∑ a ∈ Big, c' a * val a ∧ ∑ a ∈ Big, c' a * val a < T_hi := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro c hk hc_ge hsum
      have hex_gt1 : ∃ a ∈ Big, 2 ≤ c a := by
        by_contra hnone
        push Not at hnone
        have heq1 : ∀ a ∈ Big, c a = 1 := fun a ha => by have := hnone a ha; have := hc_ge a ha; omega
        have hsum1 : ∑ a ∈ Big, c a * val a = ∑ a ∈ Big, val a := by
          refine Finset.sum_congr rfl fun a ha => by rw [heq1 a ha, one_mul]
        omega
      obtain ⟨a₁, ha₁, hc_gt⟩ := hex_gt1
      let c₁ : α → ℕ := fun a => if a = a₁ then c a - 1 else c a
      have hc₁_le : ∀ a, c₁ a ≤ c a := fun a => by dsimp [c₁]; split_ifs <;> omega
      have hc₁_out : ∀ a ∉ Big, c₁ a = c a := fun a ha => by
        dsimp [c₁]; split_ifs with heq
        · exact absurd (heq ▸ ha₁) ha
        · rfl
      have hc₁_ge : ∀ a ∈ Big, 1 ≤ c₁ a := fun a ha => by
        dsimp [c₁]
        split_ifs with heq
        · subst heq; omega
        · exact hc_ge a ha
      have hsum₁_eq : ∑ a ∈ Big, c₁ a * val a + val a₁ = ∑ a ∈ Big, c a * val a := by
        rw [← Finset.add_sum_erase Big _ ha₁, ← Finset.add_sum_erase Big _ ha₁]
        have hrest : ∑ x ∈ Big.erase a₁, c₁ x * val x = ∑ x ∈ Big.erase a₁, c x * val x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ a₁ := (Finset.mem_erase.mp hx).1
          simp [c₁, hne]
        rw [hrest]
        have hc_a₁ : c₁ a₁ = c a₁ - 1 := by simp [c₁]
        rw [hc_a₁]
        have : c a₁ * val a₁ = (c a₁ - 1) * val a₁ + val a₁ := by
          have := Nat.sub_add_cancel (by omega : 1 ≤ c a₁)
          calc c a₁ * val a₁ = ((c a₁ - 1) + 1) * val a₁ := by rw [this]
            _ = (c a₁ - 1) * val a₁ + val a₁ := by ring
        omega
      by_cases hdone : ∑ a ∈ Big, c₁ a * val a < T_hi
      · refine ⟨c₁, hc₁_le, hc₁_out, hc₁_ge, ?_, hdone⟩
        have hv : val a₁ ≤ d := (hval_pos a₁ ha₁).2
        omega
      · have hk_lt : ∑ a ∈ Big, (c₁ a - 1) < k := by
          rw [← hk, ← Finset.add_sum_erase Big _ ha₁, ← Finset.add_sum_erase Big _ ha₁]
          have hrest : ∑ x ∈ Big.erase a₁, (c₁ x - 1) = ∑ x ∈ Big.erase a₁, (c x - 1) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hne : x ≠ a₁ := (Finset.mem_erase.mp hx).1
            simp [c₁, hne]
          rw [hrest]
          have hc_a₁ : c₁ a₁ = c a₁ - 1 := by simp [c₁]
          rw [hc_a₁]
          omega
        obtain ⟨c', hc'_le, hc'_out, hc'_ge, hc'_lo, hc'_hi⟩ :=
          ih _ hk_lt c₁ rfl hc₁_ge (not_lt.mp hdone)
        exact ⟨c', fun a => le_trans (hc'_le a) (hc₁_le a),
          fun a ha => (hc'_out a ha).trans (hc₁_out a ha), hc'_ge, hc'_lo, hc'_hi⟩
  exact hfuel fuel c rfl hc_ge hsum_ge

/- Part 4: Case B1, Binary Carry Pumping (Case B2), and shrink_multiset -/

lemma sum_mod_dvd_of_dvd {α : Type*} [Fintype α] (G : ℕ) (f g : α → ℕ)
    (h : ∀ a, G ∣ (f a - g a)) (hle : ∀ a, g a ≤ f a) :
    G ∣ ((∑ a, f a) - (∑ a, g a)) := by
  have hle_sum : ∑ a, g a ≤ ∑ a, f a := Finset.sum_le_sum fun a _ => hle a
  have hdiff : (∑ a, f a) - (∑ a, g a) = ∑ a, (f a - g a) := by
    have heq : ∑ a, f a = ∑ a, (g a + (f a - g a)) :=
      Finset.sum_congr rfl fun a _ => (Nat.add_sub_cancel' (hle a)).symm
    rw [heq, Finset.sum_add_distrib]
    omega
  rw [hdiff]
  exact Finset.dvd_sum fun a _ => h a

lemma mod_eq_of_dvd_sub {a b G : ℕ} (hab : a ≤ b) (hdvd : G ∣ b - a) :
    b % G = a % G := by
  obtain ⟨k, hk⟩ := hdvd
  have : b = a + G * k := by omega
  rw [this, Nat.add_mul_mod_self_left]

lemma dvd_sub_of_mod_eq {a b G : ℕ} (hab : a ≤ b) (hmod : b % G = a % G) :
    G ∣ b - a := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h1 := Nat.div_add_mod b G
  have h2 := Nat.div_add_mod a G
  have hdiv : a / G ≤ b / G := Nat.div_le_div_right hab
  have hsub : b - a = G * (b / G - a / G) := by
    rw [Nat.mul_sub]; omega
  rw [hsub, Nat.mul_mod_right]

lemma list_sum_map_toFinset {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | a :: l, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    have ha : a ∉ l.toFinset := by simpa [List.mem_toFinset] using hnd'.1
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha]
    rw [list_sum_map_toFinset f l hnd'.2]

lemma sum_map_toList {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [list_sum_map_toFinset f s.toList (Finset.nodup_toList s)]
  congr 1
  ext x; simp

lemma listGcd_dvd_mem {α : Type*} (D : α → Finset ℕ) :
    ∀ (L : List α) {a : α}, a ∈ L → listGcd D L ∣ (D a).gcd id
  | [], _, h => absurd h List.not_mem_nil
  | b :: L, a, h => by
    simp only [List.mem_cons] at h
    simp only [listGcd]
    rcases h with rfl | ha
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (listGcd_dvd_mem D L ha)

lemma caseB_hit {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (hd : 4 ≤ d)
    (hcard : Fintype.card α ≤ 2 ^ d)
    (S : α → Finset ℕ) (hS : ∀ a, S a ⊆ Finset.Icc 2 d)
    (c : α → ℕ) (hne : ∀ a, 0 < c a → (S a).Nonempty)
    (Small Big Big2 : Finset α)
    (hPart : ∀ a, a ∈ Small ↔ c a < 5 * d ^ 2)
    (hBig : ∀ a, a ∈ Big ↔ 5 * d ^ 2 ≤ c a)
    (hBig2 : Big2 = Big.filter (fun a => 2 ≤ (S a).card))
    (hBig2_ne : Big2.Nonempty)
    (low high : α → ℕ)
    (hlow : ∀ a, low a = if h : (S a).Nonempty then (S a).min' h else 0)
    (hhigh : ∀ a, high a = if h : (S a).Nonempty then (S a).max' h else 0)
    (c' : α → ℕ) (hc'_sm : ∀ a ∈ Small, c' a = c a) (hc'_big : ∀ a ∈ Big, 5 * d ^ 2 ≤ c' a) :
    let D := fun a => (S a).image (fun x => x - low a)
    let G := listGcd D Big2.toList
    let B_tot := 5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d
    let L_val := 1 + ∑ a, c' a * low a
    let R_val := 1 + ∑ a, c' a * high a
    ∀ (f_S : (a : α) → Fin (c' a) → ℕ), (∀ a ∈ Small, ∀ j, f_S a j ∈ S a) →
      let off := ∑ a ∈ Small, ∑ j, (f_S a j - low a)
      ∀ z : ℕ, L_val + B_tot ≤ z → z ≤ R_val - B_tot → z % G = (L_val + off) % G →
        ∃ f : (a : α) → Fin (c' a) → ℕ, (∀ a j, f a j ∈ S a) ∧ 1 + ∑ a, ∑ j, f a j = z := by
  intro D G B_tot L_val R_val f_S hf_S off z hz_lo hz_hi hz_mod
  have hd2_pos : 0 < d ^ 2 := Nat.pow_pos (by omega : 0 < d)
  have hS_ne_of_pos : ∀ a, 0 < c' a → (S a).Nonempty := by
    intro a ha
    by_cases hsm : a ∈ Small
    · exact hne a (by rwa [← hc'_sm a hsm])
    · have hbig : a ∈ Big := (hBig a).mpr (by have := (hPart a).not.mp hsm; omega)
      have hca : 5 * d ^ 2 ≤ c a := (hBig a).mp hbig
      exact hne a (lt_of_lt_of_le (by omega) hca)
  have hlow_mem : ∀ a, (S a).Nonempty → low a ∈ S a := fun a h => by
    rw [hlow a, dif_pos h]; exact Finset.min'_mem _ h
  have hhigh_mem : ∀ a, (S a).Nonempty → high a ∈ S a := fun a h => by
    rw [hhigh a, dif_pos h]; exact Finset.max'_mem _ h
  have hlow_le_high : ∀ a, (S a).Nonempty → low a ≤ high a := fun a h => by
    rw [hlow a, hhigh a, dif_pos h, dif_pos h]
    exact Finset.min'_le _ _ (Finset.max'_mem _ h)
  have hhigh_le_d : ∀ a, high a ≤ d := fun a => by
    rw [hhigh a]
    split_ifs with h
    · exact (Finset.mem_Icc.mp (hS a (Finset.max'_mem _ h))).2
    · omega
  have hD_0 : ∀ a ∈ Big2, 0 ∈ D a := fun a ha => by
    have hbig : a ∈ Big := by rw [hBig2] at ha; exact (Finset.mem_filter.mp ha).1
    have hcpos : 0 < c' a := lt_of_lt_of_le (by omega) (hc'_big a hbig)
    have hsne := hS_ne_of_pos a hcpos
    rw [Finset.mem_image]
    exact ⟨low a, hlow_mem a hsne, Nat.sub_self _⟩
  let D' : α → Finset ℕ := fun a => if a ∈ Big2 then D a else {0, 1}
  let Δ' : α → ℕ := fun a => if a ∈ Big2 then high a - low a else 1
  have h0' : ∀ a, 0 ∈ D' a := fun a => by
    dsimp [D']; split_ifs with ha
    · exact hD_0 a ha
    · simp
  have hsub' : ∀ a, D' a ⊆ Finset.Icc 0 d := fun a x hx => by
    dsimp [D'] at hx
    split_ifs at hx with ha
    · rw [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hy_le := (Finset.mem_Icc.mp (hS a hy)).2
      rw [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
  have hΔ' : ∀ a, Δ' a ∈ D' a := fun a => by
    dsimp [D', Δ']
    split_ifs with ha
    · have hbig : a ∈ Big := by rw [hBig2] at ha; exact (Finset.mem_filter.mp ha).1
      have hcpos : 0 < c' a := lt_of_lt_of_le (by omega) (hc'_big a hbig)
      have hsne := hS_ne_of_pos a hcpos
      exact Finset.mem_image.mpr ⟨high a, hhigh_mem a hsne, rfl⟩
    · simp
  have hΔ'_pos : ∀ a, 0 < Δ' a := fun a => by
    dsimp [Δ']
    split_ifs with ha
    · have hcard2 : 2 ≤ (S a).card := by rw [hBig2] at ha; exact (Finset.mem_filter.mp ha).2
      have hne1 : (S a).Nonempty := Finset.card_pos.mp (by omega)
      have hlt : (S a).min' hne1 < (S a).max' hne1 := by
        by_contra hge
        have hle : (S a).max' hne1 ≤ (S a).min' hne1 := not_lt.mp hge
        have hsub_eq : ∀ x ∈ S a, x = (S a).min' hne1 := fun x hx => by
          have h1 := Finset.min'_le _ x hx
          have h2 := Finset.le_max' _ x hx
          omega
        have : S a = {(S a).min' hne1} := by
          ext x; constructor
          · intro hx; simp [hsub_eq x hx]
          · intro hx; simp at hx; subst hx; exact Finset.min'_mem _ hne1
        rw [this, Finset.card_singleton] at hcard2
        omega
      rw [hlow a, hhigh a, dif_pos hne1, dif_pos hne1]
      omega
    · omega
  have hc'_ap : ∀ a, 5 * d ^ 2 ≤ (if a ∈ Big2 then c' a else 5 * d ^ 2) := fun a => by
    split_ifs with ha
    · rw [hBig2] at ha; exact hc'_big a (Finset.mem_filter.mp ha).1
    · exact le_rfl
  let L_list := Big2.toList
  have hL_nodup : L_list.Nodup := Finset.nodup_toList Big2
  have hL_ne : L_list ≠ [] := by
    intro h
    obtain ⟨x, hx⟩ := hBig2_ne
    have : x ∈ L_list := Finset.mem_toList.mpr hx
    rw [h] at this
    exact List.not_mem_nil this
  have hG_eq : listGcd D' L_list = G := by
    change listGcd D' L_list = listGcd D L_list
    have hcon : ∀ l : List α, (∀ a ∈ l, a ∈ Big2) → listGcd D' l = listGcd D l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a xs ih =>
        simp only [listGcd]
        have ha : D' a = D a := by simp [D', hl a (List.mem_cons_self)]
        rw [ha, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    exact hcon L_list fun a ha => Finset.mem_toList.mp ha
  obtain ⟨hG_pos, hG_le⟩ :=
    listGcd_pos_of_ne_nil D' d hsub' Δ' hΔ' hΔ'_pos L_list hL_ne
  rw [hG_eq] at hG_pos hG_le
  have hoff_le : off ≤ 5 * d ^ 3 * 2 ^ d := by
    calc off = ∑ a ∈ Small, ∑ j : Fin (c' a), (f_S a j - low a) := rfl
      _ ≤ ∑ a ∈ Small, ∑ _j : Fin (c' a), d := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun j _ => ?_
          have hmem : f_S a j ∈ S a := hf_S a ha j
          have hle : f_S a j ≤ d := (Finset.mem_Icc.mp (hS a hmem)).2
          omega
      _ = ∑ a ∈ Small, c' a * d := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _a ∈ Small, 5 * d ^ 2 * d := by
          refine Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right d ?_
          rw [hc'_sm a ha]
          exact ((hPart a).mp ha).le
      _ = Small.card * (5 * d ^ 2 * d) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ d * (5 * d ^ 2 * d) := Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ _) hcard)
      _ = 5 * d ^ 3 * 2 ^ d := by ring
  set z_diff := z - (L_val + off)
  have hz_diff_dvd : listGcd D' L_list ∣ z_diff := by
    rw [hG_eq]
    have hle : L_val + off ≤ z := by dsimp [B_tot] at *; omega
    exact dvd_sub_of_mod_eq hle hz_mod
  have hlen_le : L_list.length ≤ 2 ^ d := by
    have : L_list.length = Big2.card := Finset.length_toList Big2
    rw [this]
    exact le_trans (Finset.card_le_univ _) hcard
  have hz_diff_lo : 2 * d ^ 2 * L_list.length ≤ z_diff := by
    have : 2 * d ^ 2 * L_list.length ≤ 2 * d ^ 2 * 2 ^ d := Nat.mul_le_mul_left _ hlen_le
    dsimp only [z_diff, B_tot] at *
    omega
  have hsum_big2_eq : (L_list.map fun a => (if a ∈ Big2 then c' a else 5 * d ^ 2) * Δ' a).sum =
      ∑ a ∈ Big2, c' a * (high a - low a) := by
    have h1 : (L_list.map fun a => (if a ∈ Big2 then c' a else 5 * d ^ 2) * Δ' a) =
        L_list.map fun a => c' a * (high a - low a) := by
      refine List.map_congr_left fun a ha => ?_
      have ha2 : a ∈ Big2 := Finset.mem_toList.mp ha
      simp [ha2, Δ']
    rw [h1]
    exact sum_map_toList Big2 fun a => c' a * (high a - low a)
  have hR_sub_L : R_val - L_val ≤ 5 * d ^ 3 * 2 ^ d + ∑ a ∈ Big2, c' a * (high a - low a) := by
    have hdiff_each : ∀ a, c' a * low a ≤ c' a * high a := fun a => by
      by_cases hc0 : c' a = 0
      · simp [hc0]
      · exact Nat.mul_le_mul_left _ (hlow_le_high a (hS_ne_of_pos a (Nat.pos_of_ne_zero hc0)))
    have hRL : R_val - L_val = ∑ a, c' a * (high a - low a) := by
      have heq : ∑ a, c' a * high a = ∑ a, (c' a * low a + c' a * (high a - low a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hc0 : c' a = 0
        · simp [hc0]
        · have hle := hlow_le_high a (hS_ne_of_pos a (Nat.pos_of_ne_zero hc0))
          rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      rw [show R_val = 1 + ∑ a, c' a * high a from rfl, show L_val = 1 + ∑ a, c' a * low a from rfl,
        heq, Finset.sum_add_distrib]
      omega
    rw [hRL, ← Finset.sum_sdiff (Finset.subset_univ Big2)]
    have hsdiff : ∑ a ∈ Finset.univ \ Big2, c' a * (high a - low a) ≤ 5 * d ^ 3 * 2 ^ d := by
      calc ∑ a ∈ Finset.univ \ Big2, c' a * (high a - low a)
          ≤ ∑ _a ∈ Finset.univ \ Big2, 5 * d ^ 2 * d := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha_nmem : a ∉ Big2 := (Finset.mem_sdiff.mp ha).2
            by_cases hbig : a ∈ Big
            · have hcard_le : (S a).card ≤ 1 := by
                rw [hBig2, Finset.mem_filter] at ha_nmem
                push Not at ha_nmem
                have := ha_nmem hbig; omega
              have hcpos : 0 < c' a := lt_of_lt_of_le (by omega) (hc'_big a hbig)
              have hsne := hS_ne_of_pos a hcpos
              have hcard1 : (S a).card = 1 := le_antisymm hcard_le (Finset.card_pos.mpr hsne)
              obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
              have hle_eq : high a = low a := by
                rw [hhigh a, hlow a, dif_pos hsne, dif_pos hsne]
                simp [hv]
              rw [hle_eq, Nat.sub_self, mul_zero]; exact Nat.zero_le _
            · have hsm : a ∈ Small := (hPart a).mpr (by have := (hBig a).not.mp hbig; omega)
              have hc_lt : c' a ≤ 5 * d ^ 2 := by rw [hc'_sm a hsm]; exact ((hPart a).mp hsm).le
              have hd_sub : high a - low a ≤ d := le_trans (Nat.sub_le _ _) (hhigh_le_d a)
              exact Nat.mul_le_mul hc_lt hd_sub
        _ = (Finset.univ \ Big2).card * (5 * d ^ 2 * d) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ d * (5 * d ^ 2 * d) := Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ _) hcard)
        _ = 5 * d ^ 3 * 2 ^ d := by ring
    omega
  have hz_diff_hi : z_diff + 2 * d ^ 2 * L_list.length ≤
      (L_list.map fun a => (if a ∈ Big2 then c' a else 5 * d ^ 2) * Δ' a).sum := by
    rw [hsum_big2_eq]
    have hlen2 : 2 * d ^ 2 * L_list.length ≤ 2 * d ^ 2 * 2 ^ d := Nat.mul_le_mul_left _ hlen_le
    dsimp only [z_diff, B_tot, L_val, R_val] at *
    omega
  obtain ⟨g_f, hg_f, hg_sum⟩ :=
    combine_ap d (by omega) D' h0' hsub' Δ' hΔ' hΔ'_pos
      (fun a => if a ∈ Big2 then c' a else 5 * d ^ 2) hc'_ap
      L_list hL_nodup hL_ne z_diff hz_diff_dvd hz_diff_lo hz_diff_hi
  refine ⟨fun a j => if a ∈ Big2 then low a + g_f a j.1 else if a ∈ Small then f_S a j else low a, ?_, ?_⟩
  · intro a j
    dsimp only
    split_ifs with ha hsm
    · have ha_mem : a ∈ L_list := Finset.mem_toList.mpr ha
      have hmem : g_f a j.1 ∈ D' a := hg_f a ha_mem j.1 (by simp [ha])
      simp only [D', ha, ↓reduceIte, D, Finset.mem_image] at hmem
      obtain ⟨y, hy, hy_eq⟩ := hmem
      have hlow_le_y : low a ≤ y := by
        rw [hlow a, dif_pos ⟨y, hy⟩]; exact Finset.min'_le _ y hy
      have : low a + g_f a j.1 = y := by omega
      rwa [this]
    · exact hf_S a hsm j
    · have hcpos : 0 < c' a := Nat.pos_of_ne_zero fun h0 => by have := j.2; omega
      exact hlow_mem a (hS_ne_of_pos a hcpos)
  · have hsum_each : ∀ a, (∑ j : Fin (c' a), if a ∈ Big2 then low a + g_f a j.1 else if a ∈ Small then f_S a j else low a) =
        c' a * low a + (if a ∈ Big2 then ∑ j ∈ Finset.range (c' a), g_f a j else 0) +
          (if a ∈ Small then ∑ j : Fin (c' a), (f_S a j - low a) else 0) := by
      intro a
      by_cases ha : a ∈ Big2
      · have hnsm : a ∉ Small := by
          rw [hBig2, Finset.mem_filter] at ha
          have := (hBig a).mp ha.1
          rw [hPart a]; omega
        simp only [ha, hnsm, ↓reduceIte, add_zero]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        congr 1
        exact Fin.sum_univ_eq_sum_range (g_f a) (c' a)
      · by_cases hsm : a ∈ Small
        · simp only [ha, hsm, ↓reduceIte, add_zero]
          have hle_f : ∀ j : Fin (c' a), low a ≤ f_S a j := fun j => by
            have hmem := hf_S a hsm j
            rw [hlow a, dif_pos ⟨f_S a j, hmem⟩]
            exact Finset.min'_le _ _ hmem
          have heq : (∑ j : Fin (c' a), f_S a j) = ∑ j : Fin (c' a), (low a + (f_S a j - low a)) :=
            Finset.sum_congr rfl fun j _ => (Nat.add_sub_cancel' (hle_f j)).symm
          rw [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        · simp only [ha, hsm, ↓reduceIte, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp_rw [hsum_each, Finset.sum_add_distrib]
    have hsplit1 : (∑ a, if a ∈ Big2 then ∑ j ∈ Finset.range (c' a), g_f a j else 0) =
        ∑ a ∈ Big2, ∑ j ∈ Finset.range (c' a), g_f a j := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsplit2 : (∑ a, if a ∈ Small then ∑ j : Fin (c' a), (f_S a j - low a) else 0) = off := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsplit1, hsplit2]
    have hmap_sum : (∑ a ∈ Big2, ∑ j ∈ Finset.range (c' a), g_f a j) = z_diff := by
      have h1 : (L_list.map fun a => ∑ j ∈ Finset.range (if a ∈ Big2 then c' a else 5 * d ^ 2), g_f a j) =
          L_list.map fun a => ∑ j ∈ Finset.range (c' a), g_f a j := by
        refine List.map_congr_left fun a ha => ?_
        simp [Finset.mem_toList.mp ha]
      rw [h1, sum_map_toList Big2 fun a => ∑ j ∈ Finset.range (c' a), g_f a j] at hg_sum
      exact hg_sum
    rw [hmap_sum]
    dsimp only [z_diff, B_tot] at *
    omega

lemma val_decomp {α : Type*} [Fintype α] [DecidableEq α]
    (Small Big : Finset α) (hPart : Disjoint Small Big) (hUniv : Small ∪ Big = Finset.univ)
    (c w : α → ℕ) (P : ℕ) :
    let lowSum := 1 + ∑ a ∈ Small, c a * w a + ∑ a ∈ Big, (c a % P) * w a
    1 + ∑ a, c a * w a = (lowSum % P) + P * (lowSum / P + ∑ a ∈ Big, (c a / P) * w a) := by
  intro lowSum
  have hsplit : ∑ a, c a * w a = ∑ a ∈ Small, c a * w a + ∑ a ∈ Big, c a * w a := by
    rw [← hUniv, Finset.sum_union hPart]
  have hbig : ∑ a ∈ Big, c a * w a =
      ∑ a ∈ Big, (c a % P) * w a + P * ∑ a ∈ Big, (c a / P) * w a := by
    have heq : ∑ a ∈ Big, c a * w a =
        ∑ a ∈ Big, ((c a % P) * w a + P * ((c a / P) * w a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hdiv := Nat.div_add_mod (c a) P
      calc c a * w a = (P * (c a / P) + c a % P) * w a := by rw [hdiv]
        _ = (c a % P) * w a + P * ((c a / P) * w a) := by ring
    rw [heq, Finset.sum_add_distrib, Finset.mul_sum]
  have hlow_eq : 1 + ∑ a, c a * w a = lowSum + P * ∑ a ∈ Big, (c a / P) * w a := by
    rw [hsplit, hbig]
    dsimp [lowSum]
    ring
  rw [hlow_eq]
  have hdm := Nat.div_add_mod lowSum P
  linarith

lemma pad_witness {α : Type*} [Fintype α]
    (S : α → Finset ℕ) (c'' c' : α → ℕ) (hle : ∀ a, c'' a ≤ c' a)
    (f : (a : α) → Fin (c'' a) → ℕ) (hf : ∀ a j, f a j ∈ S a)
    (w : α → ℕ) (hw : ∀ a, 0 < c' a → w a ∈ S a) :
    let f' : (a : α) → Fin (c' a) → ℕ :=
      fun a j => if h : j.1 < c'' a then f a ⟨j.1, h⟩ else w a
    (∀ a j, f' a j ∈ S a) ∧
    1 + ∑ a, ∑ j, f' a j =
      (1 + ∑ a, ∑ j, f a j) + ((1 + ∑ a, c' a * w a) - (1 + ∑ a, c'' a * w a)) := by
  intro f'
  refine ⟨fun a j => ?_, ?_⟩
  · dsimp [f']
    split_ifs with h
    · exact hf a ⟨j.1, h⟩
    · exact hw a (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
  · have hle_sum : ∑ a, c'' a * w a ≤ ∑ a, c' a * w a :=
      Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (hle a)
    have hdiff : (1 + ∑ a, c' a * w a) - (1 + ∑ a, c'' a * w a) =
        ∑ a, (c' a - c'' a) * w a := by
      have heq : ∑ a, c' a * w a = ∑ a, (c'' a * w a + (c' a - c'' a) * w a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Nat.add_mul, Nat.add_sub_cancel' (hle a)]
      rw [heq, Finset.sum_add_distrib]
      omega
    rw [hdiff]
    have hper : ∀ a, ∑ j : Fin (c' a), f' a j =
        (∑ j : Fin (c'' a), f a j) + (c' a - c'' a) * w a := by
      intro a
      rw [Fin.sum_univ_eq_sum_range (fun i => if h : i < c'' a then f a ⟨i, h⟩ else w a) (c' a)]
      have hc_eq : c'' a + (c' a - c'' a) = c' a := Nat.add_sub_cancel' (hle a)
      rw [← hc_eq, Finset.sum_range_add]
      have s1 : (∑ i ∈ Finset.range (c'' a),
          if h : i < c'' a then f a ⟨i, h⟩ else w a) = ∑ j : Fin (c'' a), f a j := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < c'' a then f a ⟨i, h⟩ else w a) (c'' a)]
        refine Finset.sum_congr rfl fun j _ => by simp [j.2]
      have s2 : (∑ i ∈ Finset.range (c' a - c'' a),
          if h : c'' a + i < c'' a then f a ⟨c'' a + i, h⟩ else w a) =
          (c' a - c'' a) * w a := by
        have hcon : (∑ i ∈ Finset.range (c' a - c'' a),
            if h : c'' a + i < c'' a then f a ⟨c'' a + i, h⟩ else w a) =
            ∑ _i ∈ Finset.range (c' a - c'' a), w a := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Nat.not_lt_of_ge (Nat.le_add_right _ _)]
        rw [hcon, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have heq_sub : c'' a + (c' a - c'' a) - c'' a = c' a - c'' a := by omega
      rw [s1, s2, heq_sub]
    simp_rw [hper, Finset.sum_add_distrib]
    omega

lemma pump_step_avoid {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (hd : 4 ≤ d)
    (hcard : Fintype.card α ≤ 2 ^ d)
    (S : α → Finset ℕ) (hS : ∀ a, S a ⊆ Finset.Icc 2 d)
    (c : α → ℕ) (hne : ∀ a, 0 < c a → (S a).Nonempty)
    (Small Big Big2 : Finset α)
    (hPart : ∀ a, a ∈ Small ↔ c a < 5 * d ^ 2)
    (hBig : ∀ a, a ∈ Big ↔ 5 * d ^ 2 ≤ c a)
    (_hDisj : Disjoint Small Big)
    (hUniv : Small ∪ Big = Finset.univ)
    (hBig2 : Big2 = Big.filter (fun a => 2 ≤ (S a).card))
    (hBig2_ne : Big2.Nonempty)
    (low high : α → ℕ)
    (hlow : ∀ a, low a = if h : (S a).Nonempty then (S a).min' h else 0)
    (hhigh : ∀ a, high a = if h : (S a).Nonempty then (S a).max' h else 0)
    (c' c'' : α → ℕ)
    (hc''_le : ∀ a, c'' a ≤ c' a)
    (hc'_sm : ∀ a ∈ Small, c' a = c a)
    (hc''_sm : ∀ a ∈ Small, c'' a = c a)
    (hc'_big : ∀ a ∈ Big, 5 * d ^ 2 ≤ c' a)
    (hc''_big : ∀ a ∈ Big, 5 * d ^ 2 ≤ c'' a)
    (hc'_avoid : avoidsDyadic c' S)
    (b₁ b₂ : ℕ) (hb_lt : b₁ < b₂)
    (a₂ : α) (ha₂_big : a₂ ∈ Big) (ha₂_c'' : 2 ^ b₁ ≤ c'' a₂)
    (rL₁ rL₂ rR₁ rR₂ Q_L Q_R : ℕ)
    (h2b₁_gt : 5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d + 5 * d ^ 2 + 2 ^ d + 1 < 2 ^ b₁)
    (hr₁_lt : rL₁ < 2 ^ b₁) (hr₂_lt : rL₂ < 2 ^ b₂)
    (hrR₁_lt : rR₁ < 2 ^ b₁) (_hrR₂_lt : rR₂ < 2 ^ b₂)
    (hL_c' : 1 + ∑ a, c' a * low a = rL₂ + 2 ^ b₂ * Q_L)
    (hL_c'' : 1 + ∑ a, c'' a * low a = rL₁ + 2 ^ b₁ * Q_L)
    (hR_c' : 1 + ∑ a, c' a * high a = rR₂ + 2 ^ b₂ * Q_R)
    (hR_c'' : 1 + ∑ a, c'' a * high a = rR₁ + 2 ^ b₁ * Q_R)
    (hdistL_eq : (if rL₁ = 0 then 0 else min (5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d) (2 ^ b₁ - rL₁)) =
      (if rL₂ = 0 then 0 else min (5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d) (2 ^ b₂ - rL₂)))
    (hdistR_eq : min (5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d) rR₁ =
      min (5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d) rR₂)
    (hp2m_eq : 2 ^ b₁ % listGcd (fun a => (S a).image (fun x => x - low a)) Big2.toList =
      2 ^ b₂ % listGcd (fun a => (S a).image (fun x => x - low a)) Big2.toList)
    (hL_mod_G : (1 + ∑ a, c'' a * low a) % listGcd (fun a => (S a).image (fun x => x - low a)) Big2.toList =
      (1 + ∑ a, c' a * low a) % listGcd (fun a => (S a).image (fun x => x - low a)) Big2.toList) :
    avoidsDyadic c'' S := by
  set B_tot := 5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d
  set D := fun a => (S a).image (fun x => x - low a)
  set G := listGcd D Big2.toList
  have hd2_pos : 0 < d ^ 2 := Nat.pow_pos (by omega : 0 < d)
  have h2b₁_pos : 0 < 2 ^ b₁ := Nat.pow_pos (by norm_num)
  have h2b₂_pos : 0 < 2 ^ b₂ := Nat.pow_pos (by norm_num)
  have h2b₁_le_b₂ : 2 ^ b₁ ≤ 2 ^ b₂ := Nat.pow_le_pow_right (by norm_num) hb_lt.le
  have hS_ne_of_pos : ∀ a, 0 < c' a → (S a).Nonempty := by
    intro a ha
    by_cases hsm : a ∈ Small
    · exact hne a (by rwa [← hc'_sm a hsm])
    · have hbig : a ∈ Big := (hBig a).mpr (by have := (hPart a).not.mp hsm; omega)
      exact hne a (lt_of_lt_of_le (by omega) ((hBig a).mp hbig))
  have hlow_mem : ∀ a, (S a).Nonempty → low a ∈ S a := fun a h => by
    rw [hlow a, dif_pos h]; exact Finset.min'_mem _ h
  have hhigh_mem : ∀ a, (S a).Nonempty → high a ∈ S a := fun a h => by
    rw [hhigh a, dif_pos h]; exact Finset.max'_mem _ h
  intro k _ f hf hsum_pow
  set x := 1 + ∑ a, ∑ j, f a j
  have hx_eq : x = 2 ^ k := hsum_pow
  have ha₂_low_ge : 2 ≤ low a₂ := by
    have hsne := hne a₂ (lt_of_lt_of_le (by omega) ((hBig a₂).mp ha₂_big))
    exact (Finset.mem_Icc.mp (hS a₂ (hlow_mem a₂ hsne))).1
  have hx_gt_2b₁ : 2 ^ b₁ < x := by
    have hL : 1 + ∑ a, c'' a * low a ≤ x := by
      have h1 : ∑ a, c'' a * low a ≤ ∑ a, ∑ j : Fin (c'' a), f a j := by
        refine Finset.sum_le_sum fun a _ => ?_
        calc c'' a * low a = ∑ _j : Fin (c'' a), low a := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ j : Fin (c'' a), f a j := Finset.sum_le_sum fun j _ => by
            have := hf a j; rw [hlow a, dif_pos ⟨f a j, this⟩]; exact Finset.min'_le _ _ this
      dsimp [x]; omega
    have hterm : c'' a₂ * low a₂ ≤ ∑ a, c'' a * low a :=
      Finset.single_le_sum (f := fun a => c'' a * low a) (fun a _ => Nat.zero_le _) (Finset.mem_univ a₂)
    have h2 : 2 ^ b₁ * 2 ≤ c'' a₂ * low a₂ := Nat.mul_le_mul ha₂_c'' ha₂_low_ge
    omega
  have hk_gt_b₁ : b₁ < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (hx_eq ▸ hx_gt_2b₁)
  have hk_ge_b₁ : b₁ ≤ k := hk_gt_b₁.le
  set k' := k + (b₂ - b₁)
  have hk'_ge2 : 2 ≤ k' := by omega
  have h2k_decomp : 2 ^ k = 2 ^ b₁ * 2 ^ (k - b₁) := by
    rw [← pow_add]; congr 1; omega
  have h2k'_decomp : 2 ^ k' = 2 ^ b₂ * 2 ^ (k - b₁) := by
    rw [← pow_add]; congr 1; omega
  have hB_pos : 0 < B_tot := by dsimp [B_tot]; positivity
  by_cases hcase1 : x < (1 + ∑ a, c'' a * low a) + B_tot
  · have hshift := pad_witness S c'' c' hc''_le f hf low (fun a ha => hlow_mem a (hS_ne_of_pos a ha))
    let f' : (a : α) → Fin (c' a) → ℕ := fun a j => if h : j.1 < c'' a then f a ⟨j.1, h⟩ else low a
    have hsum_f' : 1 + ∑ a, ∑ j, f' a j = x + ((1 + ∑ a, c' a * low a) - (1 + ∑ a, c'' a * low a)) :=
      hshift.2
    have hL''_le_x : 1 + ∑ a, c'' a * low a ≤ x := by
      have h1 : ∑ a, c'' a * low a ≤ ∑ a, ∑ j : Fin (c'' a), f a j := by
        refine Finset.sum_le_sum fun a _ => ?_
        calc c'' a * low a = ∑ _j : Fin (c'' a), low a := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ j : Fin (c'' a), f a j := Finset.sum_le_sum fun j _ => by
            have := hf a j; rw [hlow a, dif_pos ⟨f a j, this⟩]; exact Finset.min'_le _ _ this
      dsimp [x]; omega
    have hpow_eq : x + ((1 + ∑ a, c' a * low a) - (1 + ∑ a, c'' a * low a)) = 2 ^ k' := by
      by_cases hr₁ : rL₁ = 0
      · rw [if_pos hr₁] at hdistL_eq
        have hr₂ : rL₂ = 0 := by
          by_contra hne2; rw [if_neg hne2] at hdistL_eq; omega
        rw [hr₁, zero_add] at hL_c''
        rw [hr₂, zero_add] at hL_c'
        have h1 : 2 ^ b₁ * Q_L ≤ 2 ^ b₁ * 2 ^ (k - b₁) := by omega
        have h2 : 2 ^ b₁ * 2 ^ (k - b₁) < 2 ^ b₁ * (Q_L + 1) := by
          have : 2 ^ b₁ * (Q_L + 1) = 2 ^ b₁ * Q_L + 2 ^ b₁ := by ring
          omega
        have hq_le : Q_L ≤ 2 ^ (k - b₁) := (Nat.mul_le_mul_left_iff h2b₁_pos).mp h1
        have hq_lt : 2 ^ (k - b₁) < Q_L + 1 := (Nat.mul_lt_mul_left h2b₁_pos).mp h2
        have hq_eq : 2 ^ (k - b₁) = Q_L := by omega
        have hL_le_mul : 2 ^ b₁ * Q_L ≤ 2 ^ b₂ * Q_L := Nat.mul_le_mul_right _ h2b₁_le_b₂
        rw [hx_eq, h2k_decomp, hq_eq, hL_c'', hL_c', h2k'_decomp, hq_eq]
        omega
      · have h1 : 2 ^ b₁ * Q_L < 2 ^ b₁ * 2 ^ (k - b₁) := by omega
        have h1' : Q_L < 2 ^ (k - b₁) := (Nat.mul_lt_mul_left h2b₁_pos).mp h1
        have h2 : 2 ^ b₁ * (Q_L + 1) ≤ 2 ^ b₁ * 2 ^ (k - b₁) := Nat.mul_le_mul_left _ h1'
        have h3 : rL₁ + 2 ^ b₁ * Q_L + (2 ^ b₁ - rL₁) = 2 ^ b₁ * (Q_L + 1) := by
          have := hr₁_lt.le; ring_nf; omega
        have hd1_lt : 2 ^ b₁ - rL₁ < B_tot := by omega
        rw [if_neg hr₁, min_eq_right hd1_lt.le] at hdistL_eq
        have hr₂ : rL₂ ≠ 0 := by intro hz; rw [if_pos hz] at hdistL_eq; omega
        rw [if_neg hr₂] at hdistL_eq
        have hd₂_eq : 2 ^ b₁ - rL₁ = 2 ^ b₂ - rL₂ := by omega
        have h4 : 2 ^ b₁ * 2 ^ (k - b₁) < 2 ^ b₁ * (Q_L + 2) := by
          have : 2 ^ b₁ * (Q_L + 2) = 2 ^ b₁ * Q_L + 2 ^ b₁ + 2 ^ b₁ := by ring
          omega
        have h4' : 2 ^ (k - b₁) < Q_L + 2 := (Nat.mul_lt_mul_left h2b₁_pos).mp h4
        have hq_eq : 2 ^ (k - b₁) = Q_L + 1 := by omega
        have h2k_val : 2 ^ k = (1 + ∑ a, c'' a * low a) + (2 ^ b₁ - rL₁) := by
          rw [h2k_decomp, hq_eq, hL_c'']; have := hr₁_lt.le; ring_nf; omega
        have h2k'_val : 2 ^ k' = (1 + ∑ a, c' a * low a) + (2 ^ b₂ - rL₂) := by
          rw [h2k'_decomp, hq_eq, hL_c']; have := hr₂_lt.le; ring_nf; omega
        have hL_le : 1 + ∑ a, c'' a * low a ≤ 1 + ∑ a, c' a * low a := by
          have : ∑ a, c'' a * low a ≤ ∑ a, c' a * low a :=
            Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (hc''_le a)
          omega
        rw [hx_eq, h2k_val, h2k'_val, hd₂_eq]
        omega
    exact hc'_avoid k' hk'_ge2 f' hshift.1 (hsum_f'.trans hpow_eq)
  · by_cases hcase2 : (1 + ∑ a, c'' a * high a) - B_tot < x
    · have hshift := pad_witness S c'' c' hc''_le f hf high (fun a ha => hhigh_mem a (hS_ne_of_pos a ha))
      let f' : (a : α) → Fin (c' a) → ℕ := fun a j => if h : j.1 < c'' a then f a ⟨j.1, h⟩ else high a
      have hsum_f' : 1 + ∑ a, ∑ j, f' a j = x + ((1 + ∑ a, c' a * high a) - (1 + ∑ a, c'' a * high a)) :=
        hshift.2
      have hx_le_R'' : x ≤ 1 + ∑ a, c'' a * high a := by
        have h1 : ∑ a, ∑ j : Fin (c'' a), f a j ≤ ∑ a, c'' a * high a := by
          refine Finset.sum_le_sum fun a _ => ?_
          calc ∑ j : Fin (c'' a), f a j
              ≤ ∑ _j : Fin (c'' a), high a := Finset.sum_le_sum fun j _ => by
                have := hf a j; rw [hhigh a, dif_pos ⟨f a j, this⟩]; exact Finset.le_max' _ _ this
            _ = c'' a * high a := by simp [Finset.sum_const, smul_eq_mul]
        dsimp [x]; omega
      have hpow_eq : x + ((1 + ∑ a, c' a * high a) - (1 + ∑ a, c'' a * high a)) = 2 ^ k' := by
        have h1 : 2 ^ b₁ * Q_R < 2 ^ b₁ * (2 ^ (k - b₁) + 1) := by
          have : 2 ^ b₁ * (2 ^ (k - b₁) + 1) = 2 ^ b₁ * 2 ^ (k - b₁) + 2 ^ b₁ := by ring
          omega
        have h2 : 2 ^ b₁ * 2 ^ (k - b₁) < 2 ^ b₁ * (Q_R + 1) := by
          have : 2 ^ b₁ * (Q_R + 1) = 2 ^ b₁ * Q_R + 2 ^ b₁ := by ring
          omega
        have h1' : Q_R < 2 ^ (k - b₁) + 1 := (Nat.mul_lt_mul_left h2b₁_pos).mp h1
        have h2' : 2 ^ (k - b₁) < Q_R + 1 := (Nat.mul_lt_mul_left h2b₁_pos).mp h2
        have hq_eq : 2 ^ (k - b₁) = Q_R := by omega
        have hr₁_lt_B : rR₁ < B_tot := by
          have : 2 ^ k = 2 ^ b₁ * Q_R := by rw [h2k_decomp, hq_eq]
          omega
        have hr_eq : rR₁ = rR₂ := by
          rw [min_eq_right hr₁_lt_B.le] at hdistR_eq
          omega
        have hle_Q : 2 ^ b₁ * Q_R ≤ 2 ^ b₂ * Q_R := Nat.mul_le_mul_right _ h2b₁_le_b₂
        rw [hx_eq, h2k_decomp, hq_eq, h2k'_decomp, hq_eq, hR_c', hR_c'', ← hr_eq]
        omega
      exact hc'_avoid k' hk'_ge2 f' hshift.1 (hsum_f'.trans hpow_eq)
    · have hx_lo_B : (1 + ∑ a, c'' a * low a) + B_tot ≤ x := not_lt.mp hcase1
      have hx_hi_B : x ≤ (1 + ∑ a, c'' a * high a) - B_tot := not_lt.mp hcase2
      have hk'_lo : (1 + ∑ a, c' a * low a) + B_tot ≤ 2 ^ k' := by
        by_cases hr₁ : rL₁ = 0
        · rw [if_pos hr₁] at hdistL_eq
          have hr₂ : rL₂ = 0 := by by_contra hne2; rw [if_neg hne2] at hdistL_eq; omega
          have h1 : 2 ^ b₁ * Q_L < 2 ^ b₁ * 2 ^ (k - b₁) := by omega
          have h1' : Q_L < 2 ^ (k - b₁) := (Nat.mul_lt_mul_left h2b₁_pos).mp h1
          have h2 : 2 ^ b₂ * (Q_L + 1) ≤ 2 ^ b₂ * 2 ^ (k - b₁) := Nat.mul_le_mul_left _ h1'
          rw [hr₂, zero_add] at hL_c'
          have heq : 2 ^ b₂ * (Q_L + 1) = 2 ^ b₂ * Q_L + 2 ^ b₂ := by ring
          omega
        · by_cases hltB : 2 ^ b₁ - rL₁ < B_tot
          · rw [if_neg hr₁, min_eq_right hltB.le] at hdistL_eq
            have hr₂ : rL₂ ≠ 0 := by intro hz; rw [if_pos hz] at hdistL_eq; omega
            rw [if_neg hr₂] at hdistL_eq
            have hd2 : 2 ^ b₁ - rL₁ = 2 ^ b₂ - rL₂ := by omega
            have h1 : 2 ^ b₁ * (Q_L + 1) < 2 ^ b₁ * 2 ^ (k - b₁) := by
              have : 2 ^ b₁ * (Q_L + 1) = 1 + ∑ a, c'' a * low a + (2 ^ b₁ - rL₁) := by
                rw [hL_c'']; have := hr₁_lt.le; ring_nf; omega
              omega
            have h1' : Q_L + 1 < 2 ^ (k - b₁) := (Nat.mul_lt_mul_left h2b₁_pos).mp h1
            have h2 : 2 ^ b₂ * (Q_L + 2) ≤ 2 ^ b₂ * 2 ^ (k - b₁) := Nat.mul_le_mul_left _ h1'
            have heq2 : 2 ^ b₂ * (Q_L + 2) = (1 + ∑ a, c' a * low a) + (2 ^ b₂ - rL₂) + 2 ^ b₂ := by
              rw [hL_c']; have := hr₂_lt.le; ring_nf; omega
            omega
          · have hgeB : B_tot ≤ 2 ^ b₁ - rL₁ := not_lt.mp hltB
            rw [if_neg hr₁, min_eq_left hgeB] at hdistL_eq
            have hr₂ : rL₂ ≠ 0 := by intro hz; rw [if_pos hz] at hdistL_eq; omega
            rw [if_neg hr₂] at hdistL_eq
            have hgeB₂ : B_tot ≤ 2 ^ b₂ - rL₂ := by omega
            have h1 : 2 ^ b₁ * Q_L < 2 ^ b₁ * 2 ^ (k - b₁) := by omega
            have h1' : Q_L < 2 ^ (k - b₁) := (Nat.mul_lt_mul_left h2b₁_pos).mp h1
            have h2 : 2 ^ b₂ * (Q_L + 1) ≤ 2 ^ b₂ * 2 ^ (k - b₁) := Nat.mul_le_mul_left _ h1'
            have heq2 : 2 ^ b₂ * (Q_L + 1) = (1 + ∑ a, c' a * low a) + (2 ^ b₂ - rL₂) := by
              rw [hL_c']; have := hr₂_lt.le; ring_nf; omega
            omega
      have hk'_hi : 2 ^ k' ≤ (1 + ∑ a, c' a * high a) - B_tot := by
        by_cases hltB : rR₁ < B_tot
        · rw [min_eq_right hltB.le] at hdistR_eq
          have hr₂ : rR₂ = rR₁ := by omega
          have h1 : 2 ^ b₁ * 2 ^ (k - b₁) < 2 ^ b₁ * Q_R := by omega
          have h1' : 2 ^ (k - b₁) < Q_R := (Nat.mul_lt_mul_left h2b₁_pos).mp h1
          have h2 : 2 ^ b₂ * (2 ^ (k - b₁) + 1) ≤ 2 ^ b₂ * Q_R := Nat.mul_le_mul_left _ h1'
          have : 2 ^ b₂ * (2 ^ (k - b₁) + 1) = 2 ^ k' + 2 ^ b₂ := by rw [h2k'_decomp]; ring
          omega
        · have hgeB : B_tot ≤ rR₁ := not_lt.mp hltB
          rw [min_eq_left hgeB] at hdistR_eq
          have hgeB₂ : B_tot ≤ rR₂ := by omega
          have h1 : 2 ^ b₁ * 2 ^ (k - b₁) < 2 ^ b₁ * (Q_R + 1) := by
            have : 2 ^ b₁ * (Q_R + 1) = 2 ^ b₁ * Q_R + 2 ^ b₁ := by ring
            omega
          have h1' : 2 ^ (k - b₁) < Q_R + 1 := (Nat.mul_lt_mul_left h2b₁_pos).mp h1
          have h2 : 2 ^ b₂ * 2 ^ (k - b₁) ≤ 2 ^ b₂ * Q_R := Nat.mul_le_mul_left _ (by omega)
          omega
      let f_S : (a : α) → Fin (c' a) → ℕ := fun a j =>
        if h : a ∈ Small then f a (Fin.cast (by rw [hc''_sm a h, hc'_sm a h]) j) else low a
      have hf_S : ∀ a ∈ Small, ∀ j, f_S a j ∈ S a := fun a ha j => by
        dsimp [f_S]; rw [dif_pos ha]; exact hf a _
      set off := ∑ a ∈ Small, ∑ j : Fin (c' a), (f_S a j - low a)
      have hoff_eq : off = ∑ a ∈ Small, ∑ j : Fin (c'' a), (f a j - low a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hceq : c'' a = c' a := by rw [hc''_sm a ha, hc'_sm a ha]
        exact (Fintype.sum_equiv (Fin.castOrderIso hceq).toEquiv
          (fun j => f a j - low a) (fun j => f_S a j - low a) fun j => by
            dsimp [f_S]; rw [dif_pos ha]; rfl).symm
      have hG_x_mod : x % G = ((1 + ∑ a, c'' a * low a) + off) % G := by
        rw [hoff_eq]
        have htot : x = (1 + ∑ a, c'' a * low a) + ∑ a, ∑ j : Fin (c'' a), (f a j - low a) := by
          have heq : ∑ a, ∑ j : Fin (c'' a), f a j =
              ∑ a, (c'' a * low a + ∑ j : Fin (c'' a), (f a j - low a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hle_j : ∀ j : Fin (c'' a), low a ≤ f a j := fun j => by
              have := hf a j; rw [hlow a, dif_pos ⟨f a j, this⟩]; exact Finset.min'_le _ _ this
            have heq_j : ∑ j : Fin (c'' a), f a j = ∑ j : Fin (c'' a), (low a + (f a j - low a)) :=
              Finset.sum_congr rfl fun j _ => (Nat.add_sub_cancel' (hle_j j)).symm
            rw [heq_j, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          dsimp [x]; rw [heq, Finset.sum_add_distrib]; ring
        have hdvd_rem : G ∣ ∑ a ∈ Finset.univ \ Small, ∑ j : Fin (c'' a), (f a j - low a) := by
          refine Finset.dvd_sum fun a ha => Finset.dvd_sum fun j _ => ?_
          have hbig : a ∈ Big := by
            have hns := (Finset.mem_sdiff.mp ha).2
            have hU := Finset.ext_iff.mp hUniv a; simp at hU; tauto
          by_cases ha2 : a ∈ Big2
          · have hmemL : a ∈ Big2.toList := Finset.mem_toList.mpr ha2
            exact dvd_trans (listGcd_dvd_mem D Big2.toList hmemL)
              (Finset.gcd_dvd (Finset.mem_image.mpr ⟨f a j, hf a j, rfl⟩))
          · have hcard_le : (S a).card ≤ 1 := by
              rw [hBig2, Finset.mem_filter] at ha2; push Not at ha2; have := ha2 hbig; omega
            have hcpos : 0 < c'' a := lt_of_lt_of_le (by omega) (hc''_big a hbig)
            have hsne : (S a).Nonempty := ⟨f a ⟨0, hcpos⟩, hf a ⟨0, hcpos⟩⟩
            obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le (Finset.card_pos.mpr hsne))
            have h1 : f a j = v := by have := hf a j; rw [hv, Finset.mem_singleton] at this; exact this
            have h2 : low a = v := by have := hlow_mem a hsne; rw [hv, Finset.mem_singleton] at this; exact this
            rw [h1, h2, Nat.sub_self]; exact dvd_zero G
        have hsplit_rem : (∑ a, ∑ j : Fin (c'' a), (f a j - low a)) =
            (∑ a ∈ Small, ∑ j : Fin (c'' a), (f a j - low a)) +
            (∑ a ∈ Finset.univ \ Small, ∑ j : Fin (c'' a), (f a j - low a)) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ Small), add_comm]
        rw [htot, hsplit_rem, ← add_assoc]
        obtain ⟨t, ht⟩ := hdvd_rem
        rw [ht, Nat.add_mul_mod_self_left]
      have h2k_mod : 2 ^ k' % G = 2 ^ k % G := by
        rw [h2k'_decomp, h2k_decomp, Nat.mul_mod, ← hp2m_eq, ← Nat.mul_mod]
      have hk'_mod : 2 ^ k' % G = (1 + ∑ a, c' a * low a + off) % G := by
        rw [h2k_mod, ← hx_eq, hG_x_mod]
        simp [Nat.add_mod, hL_mod_G]
      obtain ⟨f', hf', hsum'⟩ :=
        caseB_hit d hd hcard S hS c hne Small Big Big2 hPart hBig hBig2 hBig2_ne low high hlow hhigh
          c' hc'_sm hc'_big f_S hf_S (2 ^ k') hk'_lo hk'_hi hk'_mod
      exact hc'_avoid k' hk'_ge2 f' hf' hsum'

lemma pump_step {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (hd : 4 ≤ d)
    (hcard : Fintype.card α ≤ 2 ^ d)
    (S : α → Finset ℕ) (hS : ∀ a, S a ⊆ Finset.Icc 2 d)
    (c : α → ℕ) (hne : ∀ a, 0 < c a → (S a).Nonempty)
    (Small Big Big2 : Finset α)
    (hPart : ∀ a, a ∈ Small ↔ c a < 5 * d ^ 2)
    (hBig : ∀ a, a ∈ Big ↔ 5 * d ^ 2 ≤ c a)
    (hBig2 : Big2 = Big.filter (fun a => 2 ≤ (S a).card))
    (hBig2_ne : Big2.Nonempty)
    (low high : α → ℕ)
    (hlow : ∀ a, low a = if h : (S a).Nonempty then (S a).min' h else 0)
    (hhigh : ∀ a, high a = if h : (S a).Nonempty then (S a).max' h else 0) :
    let D := fun a => (S a).image (fun x => x - low a)
    let G := listGcd D Big2.toList
    let B_tot := 5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d
    let b₀ := 4 * d + 6
    let N_states := (2 ^ d + 1) * (d * 2 ^ d + 2) * (d * 2 ^ d + 2) * (B_tot + 1) * (B_tot + 1) * G * G
    ∀ c' : α → ℕ, (∀ a ∈ Small, c' a = c a) → (∀ a ∈ Big, 5 * d ^ 2 ≤ c' a) →
      avoidsDyadic c' S → (∃ a ∈ Big, 2 ^ (b₀ + N_states) ≤ c' a) →
      ∃ c'' : α → ℕ, (∀ a, c'' a ≤ c' a) ∧ (∑ a ∈ Big, c'' a < ∑ a ∈ Big, c' a) ∧
        (∀ a ∈ Small, c'' a = c a) ∧ (∀ a ∈ Big, 5 * d ^ 2 ≤ c'' a) ∧ avoidsDyadic c'' S := by
  intro D G B_tot b₀ N_states c' hc'_sm hc'_big hc'_avoid hmax
  have hd2_pos : 0 < d ^ 2 := Nat.pow_pos (by omega : 0 < d)
  have hS_ne_of_pos : ∀ a, 0 < c' a → (S a).Nonempty := by
    intro a ha
    by_cases hsm : a ∈ Small
    · exact hne a (by rwa [← hc'_sm a hsm])
    · have hbig : a ∈ Big := (hBig a).mpr (by have := (hPart a).not.mp hsm; omega)
      exact hne a (lt_of_lt_of_le (by omega) ((hBig a).mp hbig))
  have hlow_mem : ∀ a, (S a).Nonempty → low a ∈ S a := fun a h => by
    rw [hlow a, dif_pos h]; exact Finset.min'_mem _ h
  have hhigh_mem : ∀ a, (S a).Nonempty → high a ∈ S a := fun a h => by
    rw [hhigh a, dif_pos h]; exact Finset.max'_mem _ h
  have hhigh_le_d : ∀ a, high a ≤ d := fun a => by
    rw [hhigh a]; split_ifs with h
    · exact (Finset.mem_Icc.mp (hS a (Finset.max'_mem _ h))).2
    · omega
  have hlow_le_d : ∀ a, low a ≤ d := fun a => by
    rw [hlow a]; split_ifs with h
    · exact (Finset.mem_Icc.mp (hS a (Finset.min'_mem _ h))).2
    · omega
  have hDisj : Disjoint Small Big := Finset.disjoint_left.mpr fun a h1 h2 => by
    have := (hPart a).mp h1; have := (hBig a).mp h2; omega
  have hUniv : Small ∪ Big = Finset.univ := by
    ext a; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rw [hPart a, hBig a]; omega
  obtain ⟨hb₀_gt, _, _, _, _⟩ := bound_ineqs d hd
  have hG_bounds : 0 < G ∧ G ≤ d := by
    let D' : α → Finset ℕ := fun a => if a ∈ Big2 then D a else {0, 1}
    let Δ' : α → ℕ := fun a => if a ∈ Big2 then high a - low a else 1
    have hsub' : ∀ a, D' a ⊆ Finset.Icc 0 d := fun a x hx => by
      dsimp [D'] at hx; split_ifs at hx
      · rw [Finset.mem_image] at hx; obtain ⟨y, hy, rfl⟩ := hx
        rw [Finset.mem_Icc]; have := (Finset.mem_Icc.mp (hS a hy)).2; omega
      · simp at hx; rw [Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
    have hΔ' : ∀ a, Δ' a ∈ D' a := fun a => by
      dsimp [D', Δ']; split_ifs with ha
      · have hbig : a ∈ Big := by rw [hBig2] at ha; exact (Finset.mem_filter.mp ha).1
        have hsne := hS_ne_of_pos a (lt_of_lt_of_le (by omega) (hc'_big a hbig))
        exact Finset.mem_image.mpr ⟨high a, hhigh_mem a hsne, rfl⟩
      · simp
    have hΔ'_pos : ∀ a, 0 < Δ' a := fun a => by
      dsimp [Δ']; split_ifs with ha
      · have hcard2 : 2 ≤ (S a).card := by rw [hBig2] at ha; exact (Finset.mem_filter.mp ha).2
        have hsne : (S a).Nonempty := Finset.card_pos.mp (by omega)
        by_contra hle; have hge : (S a).max' hsne ≤ (S a).min' hsne := by
          rw [hlow a, hhigh a, dif_pos hsne, dif_pos hsne] at hle; omega
        have : S a = {(S a).min' hsne} := by
          ext x; constructor
          · intro hx; simp; have := Finset.min'_le _ x hx; have := Finset.le_max' _ x hx; omega
          · intro hx; simp at hx; subst hx; exact Finset.min'_mem _ hsne
        rw [this, Finset.card_singleton] at hcard2; omega
      · omega
    have hL_ne : Big2.toList ≠ [] := by
      intro h; obtain ⟨x, hx⟩ := hBig2_ne; have : x ∈ Big2.toList := Finset.mem_toList.mpr hx; rw [h] at this; exact List.not_mem_nil this
    have hG_eq : listGcd D' Big2.toList = G := by
      change listGcd D' Big2.toList = listGcd D Big2.toList
      have hcon : ∀ l : List α, (∀ a ∈ l, a ∈ Big2) → listGcd D' l = listGcd D l := by
        intro l hl; induction l with
        | nil => rfl
        | cons a xs ih => simp only [listGcd, D', hl a List.mem_cons_self, ↓reduceIte]; rw [ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
      exact hcon Big2.toList fun a ha => Finset.mem_toList.mp ha
    have res := listGcd_pos_of_ne_nil D' d hsub' Δ' hΔ' hΔ'_pos Big2.toList hL_ne
    rwa [hG_eq] at res
  obtain ⟨hG_pos, _⟩ := hG_bounds
  let L_low (b : ℕ) := 1 + ∑ a ∈ Small, c' a * low a + ∑ a ∈ Big, (c' a % 2 ^ b) * low a
  let R_low (b : ℕ) := 1 + ∑ a ∈ Small, c' a * high a + ∑ a ∈ Big, (c' a % 2 ^ b) * high a
  have hcarry_bound : ∀ (w : α → ℕ), (∀ a, w a ≤ d) → ∀ b, b₀ ≤ b →
      (1 + ∑ a ∈ Small, c' a * w a + ∑ a ∈ Big, (c' a % 2 ^ b) * w a) / 2 ^ b < d * 2 ^ d + 2 := by
    intro w hw b hb
    have h2b_pos : 0 < 2 ^ b := Nat.pow_pos (by norm_num)
    rw [Nat.div_lt_iff_lt_mul h2b_pos]
    have hsm_le : 1 + ∑ a ∈ Small, c' a * w a < 2 ^ b := by
      have h1 : ∑ a ∈ Small, c' a * w a ≤ 5 * d ^ 3 * 2 ^ d := by
        calc ∑ a ∈ Small, c' a * w a
            ≤ ∑ _a ∈ Small, 5 * d ^ 2 * d := Finset.sum_le_sum fun a ha => by
              rw [hc'_sm a ha]; exact Nat.mul_le_mul ((hPart a).mp ha).le (hw a)
          _ = Small.card * (5 * d ^ 2 * d) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 ^ d * (5 * d ^ 2 * d) := Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ _) hcard)
          _ = 5 * d ^ 3 * 2 ^ d := by ring
      have hpow : 2 ^ b₀ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      dsimp only [b₀] at hpow
      have hlt_b₀ : 1 + 5 * d ^ 3 * 2 ^ d < 2 ^ (4 * d + 6) := by omega
      omega
    have hbig_le : ∑ a ∈ Big, (c' a % 2 ^ b) * w a ≤ (d * 2 ^ d) * 2 ^ b := by
      calc ∑ a ∈ Big, (c' a % 2 ^ b) * w a
          ≤ ∑ _a ∈ Big, (2 ^ b) * d := Finset.sum_le_sum fun a _ =>
            Nat.mul_le_mul (Nat.mod_lt _ h2b_pos).le (hw a)
        _ = Big.card * (2 ^ b * d) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ d * (2 ^ b * d) := Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ _) hcard)
        _ = (d * 2 ^ d) * 2 ^ b := by ring
    have h2 : (d * 2 ^ d + 1) * 2 ^ b < (d * 2 ^ d + 2) * 2 ^ b := by
      have : (d * 2 ^ d + 2) * 2 ^ b = (d * 2 ^ d + 1) * 2 ^ b + 2 ^ b := by ring
      omega
    have h1 : 1 + ∑ a ∈ Small, c' a * w a + ∑ a ∈ Big, (c' a % 2 ^ b) * w a <
        2 ^ b + (d * 2 ^ d) * 2 ^ b := by omega
    have h1' : 2 ^ b + (d * 2 ^ d) * 2 ^ b = (d * 2 ^ d + 1) * 2 ^ b := by ring
    omega
  let State := Fin (2 ^ d + 1) × Fin (d * 2 ^ d + 2) × Fin (d * 2 ^ d + 2) ×
    Fin (B_tot + 1) × Fin (B_tot + 1) × Fin G × Fin G
  let phi : Fin (N_states + 1) → State := fun i =>
    let b := b₀ + i.1
    ( ⟨(Big.filter fun a => 2 ^ b ≤ c' a).card,
        Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (le_trans (Finset.card_le_univ _) hcard))⟩,
      ⟨L_low b / 2 ^ b, hcarry_bound low hlow_le_d b (Nat.le_add_right _ _)⟩,
      ⟨R_low b / 2 ^ b, hcarry_bound high hhigh_le_d b (Nat.le_add_right _ _)⟩,
      ⟨if L_low b % 2 ^ b = 0 then 0 else min B_tot (2 ^ b - L_low b % 2 ^ b), by
        split_ifs
        · exact Nat.zero_lt_succ _
        · exact Nat.lt_succ_of_le (min_le_left _ _)⟩,
      ⟨min B_tot (R_low b % 2 ^ b), Nat.lt_succ_of_le (min_le_left _ _)⟩,
      ⟨2 ^ b % G, Nat.mod_lt _ hG_pos⟩,
      ⟨(∑ a ∈ Big, (c' a / 2 ^ b) * low a) % G, Nat.mod_lt _ hG_pos⟩ )
  have hcard_lt : Fintype.card State < Fintype.card (Fin (N_states + 1)) := by
    simp only [State, Fintype.card_prod, Fintype.card_fin]
    have heq : (2 ^ d + 1) * ((d * 2 ^ d + 2) * ((d * 2 ^ d + 2) *
        ((B_tot + 1) * ((B_tot + 1) * (G * G))))) = N_states := by
      dsimp [N_states]; ring
    rw [heq]
    exact Nat.lt_succ_self _
  obtain ⟨i₁, i₂, hne_i, hphi⟩ := Fintype.exists_ne_map_eq_of_card_lt phi hcard_lt
  wlog hi_lt : i₁.1 < i₂.1 generalizing i₁ i₂
  · have hlt : i₂.1 < i₁.1 := by omega
    exact this i₂ i₁ hne_i.symm hphi.symm hlt
  set b₁ := b₀ + i₁.1
  set b₂ := b₀ + i₂.1
  have hb₁_ge : b₀ ≤ b₁ := Nat.le_add_right _ _
  have hb_lt : b₁ < b₂ := by omega
  have hb₂_le : b₂ ≤ b₀ + N_states := by have := i₂.2; omega
  have h2b₁_gt : B_tot + 5 * d ^ 2 + 2 ^ d + 1 < 2 ^ b₁ :=
    lt_of_lt_of_le hb₀_gt (Nat.pow_le_pow_right (by norm_num) hb₁_ge)
  have h2b₁_pos : 0 < 2 ^ b₁ := Nat.pow_pos (by norm_num)
  have h2b₂_pos : 0 < 2 ^ b₂ := Nat.pow_pos (by norm_num)
  have h2b₁_le_b₂ : 2 ^ b₁ ≤ 2 ^ b₂ := Nat.pow_le_pow_right (by norm_num) hb_lt.le
  have hcnt_eq : (Big.filter fun a => 2 ^ b₁ ≤ c' a).card = (Big.filter fun a => 2 ^ b₂ ≤ c' a).card := by
    simpa [phi, b₁, b₂] using congrArg (fun s : State => s.1.1) hphi
  have hcarL_eq : L_low b₁ / 2 ^ b₁ = L_low b₂ / 2 ^ b₂ := by
    simpa [phi, b₁, b₂] using congrArg (fun s : State => s.2.1.1) hphi
  have hcarR_eq : R_low b₁ / 2 ^ b₁ = R_low b₂ / 2 ^ b₂ := by
    simpa [phi, b₁, b₂] using congrArg (fun s : State => s.2.2.1.1) hphi
  have hdistL_eq : (if L_low b₁ % 2 ^ b₁ = 0 then 0 else min B_tot (2 ^ b₁ - L_low b₁ % 2 ^ b₁)) =
      (if L_low b₂ % 2 ^ b₂ = 0 then 0 else min B_tot (2 ^ b₂ - L_low b₂ % 2 ^ b₂)) := by
    simpa [phi, b₁, b₂] using congrArg (fun s : State => s.2.2.2.1.1) hphi
  have hdistR_eq : min B_tot (R_low b₁ % 2 ^ b₁) = min B_tot (R_low b₂ % 2 ^ b₂) := by
    simpa [phi, b₁, b₂] using congrArg (fun s : State => s.2.2.2.2.1.1) hphi
  have hp2m_eq : 2 ^ b₁ % G = 2 ^ b₂ % G := by
    simpa [phi, b₁, b₂] using congrArg (fun s : State => s.2.2.2.2.2.1.1) hphi
  have hsumHi_eq : (∑ a ∈ Big, (c' a / 2 ^ b₁) * low a) % G = (∑ a ∈ Big, (c' a / 2 ^ b₂) * low a) % G := by
    simpa [phi, b₁, b₂] using congrArg (fun s : State => s.2.2.2.2.2.2.1) hphi
  have halive_eq : Big.filter (fun a => 2 ^ b₁ ≤ c' a) = Big.filter (fun a => 2 ^ b₂ ≤ c' a) := by
    refine (Finset.eq_of_subset_of_card_le (fun a ha => ?_) hcnt_eq.le).symm
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, le_trans h2b₁_le_b₂ ha.2⟩
  have halive_iff : ∀ a ∈ Big, (2 ^ b₁ ≤ c' a ↔ 2 ^ b₂ ≤ c' a) := fun a ha => by
    have h := Finset.ext_iff.mp halive_eq a
    simpa [Finset.mem_filter, ha] using h
  obtain ⟨a₂, ha₂_big, ha₂_max⟩ := hmax
  have ha₂_b₂ : 2 ^ b₂ ≤ c' a₂ :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hb₂_le) ha₂_max
  let c'' : α → ℕ := fun a => if a ∈ Big then c' a % 2 ^ b₁ + 2 ^ b₁ * (c' a / 2 ^ b₂) else c' a
  have hc''_le : ∀ a, c'' a ≤ c' a := fun a => by
    dsimp [c'']
    split_ifs with ha
    · have hdiv_le : c' a / 2 ^ b₂ ≤ c' a / 2 ^ b₁ := Nat.div_le_div_left h2b₁_le_b₂ h2b₁_pos
      have hmul_le : 2 ^ b₁ * (c' a / 2 ^ b₂) ≤ 2 ^ b₁ * (c' a / 2 ^ b₁) := Nat.mul_le_mul_left _ hdiv_le
      have hdm := Nat.div_add_mod (c' a) (2 ^ b₁)
      omega
    · exact le_rfl
  have hc''_lt_a₂ : c'' a₂ < c' a₂ := by
    dsimp [c'']
    rw [if_pos ha₂_big]
    have hdiv_ge : 1 ≤ c' a₂ / 2 ^ b₂ := Nat.div_pos ha₂_b₂ h2b₂_pos
    have h2_mul : 2 * 2 ^ b₁ ≤ 2 ^ b₂ := by
      have : 2 ^ (b₁ + 1) ≤ 2 ^ b₂ := Nat.pow_le_pow_right (by norm_num) hb_lt
      rwa [pow_succ'] at this
    have hdiv_lt : c' a₂ / 2 ^ b₂ < c' a₂ / 2 ^ b₁ := by
      have h1 : 2 * (c' a₂ / 2 ^ b₂) ≤ c' a₂ / 2 ^ b₁ := by
        rw [Nat.le_div_iff_mul_le h2b₁_pos]
        calc 2 * (c' a₂ / 2 ^ b₂) * 2 ^ b₁ = (c' a₂ / 2 ^ b₂) * (2 * 2 ^ b₁) := by ring
          _ ≤ (c' a₂ / 2 ^ b₂) * 2 ^ b₂ := Nat.mul_le_mul_left _ h2_mul
          _ ≤ c' a₂ := Nat.div_mul_le_self _ _
      omega
    have hmul_lt : 2 ^ b₁ * (c' a₂ / 2 ^ b₂) < 2 ^ b₁ * (c' a₂ / 2 ^ b₁) :=
      Nat.mul_lt_mul_of_pos_left hdiv_lt h2b₁_pos
    have hdm := Nat.div_add_mod (c' a₂) (2 ^ b₁)
    omega
  have hc''_sum_lt : ∑ a ∈ Big, c'' a < ∑ a ∈ Big, c' a :=
    Finset.sum_lt_sum (fun a _ => hc''_le a) ⟨a₂, ha₂_big, hc''_lt_a₂⟩
  have hc''_sm : ∀ a ∈ Small, c'' a = c a := fun a ha => by
    have hnbig : a ∉ Big := Finset.disjoint_left.mp hDisj ha
    simp [c'', hnbig, hc'_sm a ha]
  have hc''_big : ∀ a ∈ Big, 5 * d ^ 2 ≤ c'' a := fun a ha => by
    dsimp [c'']
    rw [if_pos ha]
    by_cases h1 : 2 ^ b₁ ≤ c' a
    · have h2 : 2 ^ b₂ ≤ c' a := (halive_iff a ha).mp h1
      have hdiv : 1 ≤ c' a / 2 ^ b₂ := Nat.div_pos h2 h2b₂_pos
      have hmul : 2 ^ b₁ * 1 ≤ 2 ^ b₁ * (c' a / 2 ^ b₂) := Nat.mul_le_mul_left _ hdiv
      omega
    · have h1_lt : c' a < 2 ^ b₁ := not_le.mp h1
      have h2_lt : c' a < 2 ^ b₂ := lt_of_lt_of_le h1_lt h2b₁_le_b₂
      rw [Nat.mod_eq_of_lt h1_lt, Nat.div_eq_of_lt h2_lt, mul_zero, add_zero]
      exact hc'_big a ha
  have ha₂_c'' : 2 ^ b₁ ≤ c'' a₂ := by
    dsimp [c'']; rw [if_pos ha₂_big]
    have hdiv : 1 ≤ c' a₂ / 2 ^ b₂ := Nat.div_pos ha₂_b₂ h2b₂_pos
    have hmul : 2 ^ b₁ * 1 ≤ 2 ^ b₁ * (c' a₂ / 2 ^ b₂) := Nat.mul_le_mul_left _ hdiv
    omega
  have hc''_mod : ∀ a ∈ Big, c'' a % 2 ^ b₁ = c' a % 2 ^ b₁ := fun a ha => by
    dsimp [c'']; rw [if_pos ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ h2b₁_pos)]
  have hc''_div : ∀ a ∈ Big, c'' a / 2 ^ b₁ = c' a / 2 ^ b₂ := fun a ha => by
    dsimp [c'']; rw [if_pos ha, Nat.add_mul_div_left _ _ h2b₁_pos, Nat.div_eq_of_lt (Nat.mod_lt _ h2b₁_pos), zero_add]
  have hLlow'' : (1 + ∑ a ∈ Small, c'' a * low a + ∑ a ∈ Big, (c'' a % 2 ^ b₁) * low a) = L_low b₁ := by
    have hsm : ∑ a ∈ Small, c'' a * low a = ∑ a ∈ Small, c' a * low a :=
      Finset.sum_congr rfl fun a ha => by rw [hc''_sm a ha, hc'_sm a ha]
    have hbg : ∑ a ∈ Big, (c'' a % 2 ^ b₁) * low a = ∑ a ∈ Big, (c' a % 2 ^ b₁) * low a :=
      Finset.sum_congr rfl fun a ha => by rw [hc''_mod a ha]
    rw [hsm, hbg]
  have hRlow'' : (1 + ∑ a ∈ Small, c'' a * high a + ∑ a ∈ Big, (c'' a % 2 ^ b₁) * high a) = R_low b₁ := by
    have hsm : ∑ a ∈ Small, c'' a * high a = ∑ a ∈ Small, c' a * high a :=
      Finset.sum_congr rfl fun a ha => by rw [hc''_sm a ha, hc'_sm a ha]
    have hbg : ∑ a ∈ Big, (c'' a % 2 ^ b₁) * high a = ∑ a ∈ Big, (c' a % 2 ^ b₁) * high a :=
      Finset.sum_congr rfl fun a ha => by rw [hc''_mod a ha]
    rw [hsm, hbg]
  set Q_L := L_low b₂ / 2 ^ b₂ + ∑ a ∈ Big, (c' a / 2 ^ b₂) * low a
  set Q_R := R_low b₂ / 2 ^ b₂ + ∑ a ∈ Big, (c' a / 2 ^ b₂) * high a
  have hL_c' : 1 + ∑ a, c' a * low a = L_low b₂ % 2 ^ b₂ + 2 ^ b₂ * Q_L :=
    val_decomp Small Big hDisj hUniv c' low (2 ^ b₂)
  have hL_c'' : 1 + ∑ a, c'' a * low a = L_low b₁ % 2 ^ b₁ + 2 ^ b₁ * Q_L := by
    have h := val_decomp Small Big hDisj hUniv c'' low (2 ^ b₁)
    dsimp only at h
    have hdiv_sum : ∑ a ∈ Big, (c'' a / 2 ^ b₁) * low a = ∑ a ∈ Big, (c' a / 2 ^ b₂) * low a :=
      Finset.sum_congr rfl fun a ha => by rw [hc''_div a ha]
    rw [hLlow'', hdiv_sum, hcarL_eq] at h
    exact h
  have hR_c' : 1 + ∑ a, c' a * high a = R_low b₂ % 2 ^ b₂ + 2 ^ b₂ * Q_R :=
    val_decomp Small Big hDisj hUniv c' high (2 ^ b₂)
  have hR_c'' : 1 + ∑ a, c'' a * high a = R_low b₁ % 2 ^ b₁ + 2 ^ b₁ * Q_R := by
    have h := val_decomp Small Big hDisj hUniv c'' high (2 ^ b₁)
    dsimp only at h
    have hdiv_sum : ∑ a ∈ Big, (c'' a / 2 ^ b₁) * high a = ∑ a ∈ Big, (c' a / 2 ^ b₂) * high a :=
      Finset.sum_congr rfl fun a ha => by rw [hc''_div a ha]
    rw [hRlow'', hdiv_sum, hcarR_eq] at h
    exact h
  have hL_mod_G : (1 + ∑ a, c'' a * low a) % G = (1 + ∑ a, c' a * low a) % G := by
    have h1 := val_decomp Small Big hDisj hUniv c' low (2 ^ b₁)
    have h2 := val_decomp Small Big hDisj hUniv c'' low (2 ^ b₁)
    dsimp only at h1 h2
    have hdiv_sum : ∑ a ∈ Big, (c'' a / 2 ^ b₁) * low a = ∑ a ∈ Big, (c' a / 2 ^ b₂) * low a :=
      Finset.sum_congr rfl fun a ha => by rw [hc''_div a ha]
    rw [hLlow'', hdiv_sum] at h2
    change 1 + ∑ a, c' a * low a = L_low b₁ % 2 ^ b₁ + 2 ^ b₁ * (L_low b₁ / 2 ^ b₁ + ∑ a ∈ Big, (c' a / 2 ^ b₁) * low a) at h1
    have hm1 : L_low b₁ = L_low b₁ % 2 ^ b₁ + 2 ^ b₁ * (L_low b₁ / 2 ^ b₁) := by
      have := Nat.div_add_mod (L_low b₁) (2 ^ b₁); linarith
    have hc1_eq : 1 + ∑ a, c' a * low a = L_low b₁ + 2 ^ b₁ * ∑ a ∈ Big, (c' a / 2 ^ b₁) * low a := by
      rw [h1, mul_add, ← add_assoc, ← hm1]
    have hc2_eq : 1 + ∑ a, c'' a * low a = L_low b₁ + 2 ^ b₁ * ∑ a ∈ Big, (c' a / 2 ^ b₂) * low a := by
      rw [h2, mul_add, ← add_assoc, ← hm1]
    rw [hc1_eq, hc2_eq, Nat.add_mod, Nat.mul_mod, ← hsumHi_eq, ← Nat.mul_mod, ← Nat.add_mod]
  refine ⟨c'', hc''_le, hc''_sum_lt, hc''_sm, hc''_big, ?_⟩
  exact pump_step_avoid d hd hcard S hS c hne Small Big Big2 hPart hBig hDisj hUniv hBig2 hBig2_ne
    low high hlow hhigh c' c'' hc''_le hc'_sm hc''_sm hc'_big hc''_big hc'_avoid b₁ b₂ hb_lt
    a₂ ha₂_big ha₂_c'' (L_low b₁ % 2 ^ b₁) (L_low b₂ % 2 ^ b₂) (R_low b₁ % 2 ^ b₁)
    (R_low b₂ % 2 ^ b₂) Q_L Q_R h2b₁_gt (Nat.mod_lt _ h2b₁_pos) (Nat.mod_lt _ h2b₂_pos)
    (Nat.mod_lt _ h2b₁_pos) (Nat.mod_lt _ h2b₂_pos) hL_c' hL_c'' hR_c' hR_c''
    hdistL_eq hdistR_eq hp2m_eq hL_mod_G

lemma pump_loop {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (hd : 4 ≤ d)
    (hcard : Fintype.card α ≤ 2 ^ d)
    (S : α → Finset ℕ) (hS : ∀ a, S a ⊆ Finset.Icc 2 d)
    (c : α → ℕ) (hne : ∀ a, 0 < c a → (S a).Nonempty)
    (Small Big Big2 : Finset α)
    (hPart : ∀ a, a ∈ Small ↔ c a < 5 * d ^ 2)
    (hBig : ∀ a, a ∈ Big ↔ 5 * d ^ 2 ≤ c a)
    (hBig2 : Big2 = Big.filter (fun a => 2 ≤ (S a).card))
    (hBig2_ne : Big2.Nonempty)
    (low high : α → ℕ)
    (hlow : ∀ a, low a = if h : (S a).Nonempty then (S a).min' h else 0)
    (hhigh : ∀ a, high a = if h : (S a).Nonempty then (S a).max' h else 0) :
    let D := fun a => (S a).image (fun x => x - low a)
    let G := listGcd D Big2.toList
    let B_tot := 5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d
    let b₀ := 4 * d + 6
    let N_states := (2 ^ d + 1) * (d * 2 ^ d + 2) * (d * 2 ^ d + 2) * (B_tot + 1) * (B_tot + 1) * G * G
    ∀ (m : ℕ) (c' : α → ℕ), ∑ a ∈ Big, c' a = m →
      (∀ a, c' a ≤ c a) → (∀ a ∈ Small, c' a = c a) → (∀ a ∈ Big, 5 * d ^ 2 ≤ c' a) →
      avoidsDyadic c' S →
      ∃ c'' : α → ℕ, (∀ a, c'' a ≤ c a) ∧ (∀ a ∈ Small, c'' a = c a) ∧
        (∀ a ∈ Big, 5 * d ^ 2 ≤ c'' a) ∧ avoidsDyadic c'' S ∧
        (∀ a ∈ Big, c'' a < 2 ^ (b₀ + N_states)) := by
  intro D G B_tot b₀ N_states m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro c' hm hle hsm hbig havoid
    by_cases hex : ∃ a ∈ Big, 2 ^ (b₀ + N_states) ≤ c' a
    · obtain ⟨c'', hc''_le, hc''_sum_lt, hc''_sm, hc''_big, hc''_avoid⟩ :=
        pump_step d hd hcard S hS c hne Small Big Big2 hPart hBig hBig2 hBig2_ne low high hlow hhigh
          c' hsm hbig havoid hex
      have hc''_le_c : ∀ a, c'' a ≤ c a := fun a => le_trans (hc''_le a) (hle a)
      exact ih (∑ a ∈ Big, c'' a) (hm ▸ hc''_sum_lt) c'' rfl hc''_le_c hc''_sm hc''_big hc''_avoid
    · push Not at hex
      exact ⟨c', hle, hsm, hbig, havoid, hex⟩

theorem shrink_multiset {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (hd : 4 ≤ d)
    (hcard : Fintype.card α ≤ 2 ^ d)
    (S : α → Finset ℕ) (hS : ∀ a, S a ⊆ Finset.Icc 2 d)
    (c : α → ℕ) (hne : ∀ a, 0 < c a → (S a).Nonempty)
    (havoid : avoidsDyadic c S) :
    let carries := 2 * (d + 1) ^ (2 ^ d) * (d ^ 2 * 2 ^ d + 2)
    ∃ c' : α → ℕ, (∀ a, c' a ≤ c a) ∧ (∀ a, 1 ≤ c a → 1 ≤ c' a) ∧
      avoidsDyadic c' S ∧ ∀ a, c' a ≤ 2 ^ (2 * 2 ^ carries) := by
  intro carries
  obtain ⟨_, hfinal_big, hcaseA_bound, _, h5d2_le⟩ := bound_ineqs d hd
  let Small := Finset.univ.filter fun a => c a < 5 * d ^ 2
  let Big := Finset.univ.filter fun a => 5 * d ^ 2 ≤ c a
  have hPart : ∀ a, a ∈ Small ↔ c a < 5 * d ^ 2 := fun a => by simp [Small]
  have hBig : ∀ a, a ∈ Big ↔ 5 * d ^ 2 ≤ c a := fun a => by simp [Big]
  let Big2 := Big.filter fun a => 2 ≤ (S a).card
  by_cases hBig2_ne : Big2.Nonempty
  · -- Case B: at least one large non-singleton type
    let low : α → ℕ := fun a => if h : (S a).Nonempty then (S a).min' h else 0
    let high : α → ℕ := fun a => if h : (S a).Nonempty then (S a).max' h else 0
    let D := fun a => (S a).image (fun x => x - low a)
    let G := listGcd D Big2.toList
    let B_tot := 5 * d ^ 3 * 2 ^ d + 2 * d ^ 2 * 2 ^ d
    let b₀ := 4 * d + 6
    let N_states := (2 ^ d + 1) * (d * 2 ^ d + 2) * (d * 2 ^ d + 2) * (B_tot + 1) * (B_tot + 1) * G * G
    have hsm_c : ∀ a ∈ Small, c a = c a := fun _ _ => rfl
    have hbig_c : ∀ a ∈ Big, 5 * d ^ 2 ≤ c a := fun a ha => (hBig a).mp ha
    obtain ⟨c', hc'_le, hc'_sm, hc'_big, hc'_avoid, hc'_lt⟩ :=
      pump_loop d hd hcard S hS c hne Small Big Big2 hPart hBig rfl hBig2_ne low high
        (fun _ => rfl) (fun _ => rfl) (∑ a ∈ Big, c a) c rfl (fun _ => le_rfl) hsm_c hbig_c havoid
    -- Bound G ≤ d to connect N_states with bound_ineqs
    have hG_le : G ≤ d := by
      let D' : α → Finset ℕ := fun a => if a ∈ Big2 then D a else {0, 1}
      let Δ' : α → ℕ := fun a => if a ∈ Big2 then high a - low a else 1
      have hd2_pos : 0 < d ^ 2 := Nat.pow_pos (by omega : 0 < d)
      have hsub' : ∀ a, D' a ⊆ Finset.Icc 0 d := fun a x hx => by
        dsimp [D'] at hx; split_ifs at hx
        · rw [Finset.mem_image] at hx; obtain ⟨y, hy, rfl⟩ := hx
          rw [Finset.mem_Icc]; have := (Finset.mem_Icc.mp (hS a hy)).2; omega
        · simp at hx; rw [Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
      have hΔ' : ∀ a, Δ' a ∈ D' a := fun a => by
        dsimp [D', Δ']; split_ifs with ha
        · have hbig : a ∈ Big := (Finset.mem_filter.mp ha).1
          have hsne := hne a (lt_of_lt_of_le (by omega) ((hBig a).mp hbig))
          exact Finset.mem_image.mpr ⟨high a, by dsimp [high]; rw [dif_pos hsne]; exact Finset.max'_mem _ hsne, rfl⟩
        · simp
      have hΔ'_pos : ∀ a, 0 < Δ' a := fun a => by
        dsimp [Δ']; split_ifs with ha
        · have hcard2 : 2 ≤ (S a).card := (Finset.mem_filter.mp ha).2
          have hsne : (S a).Nonempty := Finset.card_pos.mp (by omega)
          by_contra hle; have hge : (S a).max' hsne ≤ (S a).min' hsne := by
            dsimp [low, high] at hle; rw [dif_pos hsne, dif_pos hsne] at hle; omega
          have : S a = {(S a).min' hsne} := by
            ext x; constructor
            · intro hx; simp; have := Finset.min'_le _ x hx; have := Finset.le_max' _ x hx; omega
            · intro hx; simp at hx; subst hx; exact Finset.min'_mem _ hsne
          rw [this, Finset.card_singleton] at hcard2; omega
        · omega
      have hL_ne : Big2.toList ≠ [] := by
        intro h; obtain ⟨x, hx⟩ := hBig2_ne; have : x ∈ Big2.toList := Finset.mem_toList.mpr hx; rw [h] at this; exact List.not_mem_nil this
      have hG_eq : listGcd D' Big2.toList = G := by
        change listGcd D' Big2.toList = listGcd D Big2.toList
        have hcon : ∀ l : List α, (∀ a ∈ l, a ∈ Big2) → listGcd D' l = listGcd D l := by
          intro l hl; induction l with
          | nil => rfl
          | cons a xs ih => simp only [listGcd, D', hl a List.mem_cons_self, ↓reduceIte]; rw [ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
        exact hcon Big2.toList fun a ha => Finset.mem_toList.mp ha
      exact (hG_eq ▸ (listGcd_pos_of_ne_nil D' d hsub' Δ' hΔ' hΔ'_pos Big2.toList hL_ne)).2
    have hN_le_d : N_states ≤
        (2 ^ d + 1) * (d * 2 ^ d + 2) * (d * 2 ^ d + 2) * (B_tot + 1) * (B_tot + 1) * d * d := by
      dsimp [N_states]
      gcongr
    refine ⟨c', hc'_le, fun a ha => ?_, hc'_avoid, fun a => ?_⟩
    · by_cases ha_big : a ∈ Big
      · have := hc'_big a ha_big; have hd2_pos : 0 < d ^ 2 := Nat.pow_pos (by omega : 0 < d); omega
      · have hsm : a ∈ Small := (hPart a).mpr (by have := (hBig a).not.mp ha_big; omega)
        rw [hc'_sm a hsm]; exact ha
    · by_cases ha_big : a ∈ Big
      · have h1 := (hc'_lt a ha_big).le
        have h2 : 2 ^ (b₀ + N_states) ≤ 2 ^ (b₀ +
            (2 ^ d + 1) * (d * 2 ^ d + 2) * (d * 2 ^ d + 2) * (B_tot + 1) * (B_tot + 1) * d * d) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact le_trans h1 (le_trans h2 hfinal_big)
      · have hsm : a ∈ Small := (hPart a).mpr (by have := (hBig a).not.mp ha_big; omega)
        rw [hc'_sm a hsm]
        exact le_trans ((hPart a).mp hsm).le h5d2_le
  · -- Case A: all types in Big are singletons
    by_cases hBig_ne : Big.Nonempty
    · have hsing : ∀ a ∈ Big, (S a).card = 1 := fun a ha => by
        have hna : a ∉ Big2 := fun h => hBig2_ne ⟨a, h⟩
        rw [Finset.mem_filter] at hna; push Not at hna
        have hle1 : (S a).card ≤ 1 := by have := hna ha; omega
        have hd2_pos : 0 < d ^ 2 := Nat.pow_pos (by omega : 0 < d)
        have hcpos : 0 < c a := lt_of_lt_of_le (by omega) ((hBig a).mp ha)
        exact le_antisymm hle1 (Finset.card_pos.mpr (hne a hcpos))
      let val : α → ℕ := fun a => if h : (S a).Nonempty then (S a).min' h else 0
      have hS_sing : ∀ a ∈ Big, ∀ x ∈ S a, x = val a := fun a ha x hx => by
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hsing a ha)
        have hx' : x = v := by rw [hv, Finset.mem_singleton] at hx; exact hx
        have hne_a : (S a).Nonempty := ⟨x, hx⟩
        have hm := Finset.min'_mem (S a) hne_a
        have hv' : val a = v := by
          dsimp [val]; rw [dif_pos hne_a]
          have hm2 : (S a).min' hne_a ∈ ({v} : Finset ℕ) := hv ▸ hm
          exact Finset.mem_singleton.mp hm2
        exact hx'.trans hv'.symm
      have hval_bounds : ∀ a ∈ Big, 1 ≤ val a ∧ val a ≤ d := fun a ha => by
        have hd2_pos : 0 < d ^ 2 := Nat.pow_pos (by omega : 0 < d)
        have hsne := hne a (lt_of_lt_of_le (by omega) ((hBig a).mp ha))
        have hmem : val a ∈ S a := by dsimp [val]; rw [dif_pos hsne]; exact Finset.min'_mem _ hsne
        have hicc := Finset.mem_Icc.mp (hS a hmem)
        omega
      let F_max := 1 + ∑ a ∈ Small, c a * d
      let N_min := ∑ a ∈ Big, val a
      let M₀ := max (F_max + d) N_min
      let r := Nat.log 2 M₀ + 1
      have hM₀_pos : 0 < M₀ := by
        have : 1 ≤ F_max + d := by omega
        exact lt_of_lt_of_le this (le_max_left _ _)
      have hM₀_lt_2r : M₀ < 2 ^ r := Nat.lt_pow_succ_log_self (by norm_num) M₀
      have h2r_le_2M₀ : 2 ^ r ≤ 2 * M₀ := by
        have h1 : 2 ^ Nat.log 2 M₀ ≤ M₀ := Nat.pow_log_le_self 2 hM₀_pos.ne'
        dsimp [r]; rw [pow_succ']; omega
      have hM₀_le_bound : M₀ ≤ max (1 + 5 * d ^ 3 * 2 ^ d + d) (d * 2 ^ d) := by
        have hF_le : F_max ≤ 1 + 5 * d ^ 3 * 2 ^ d := by
          have : ∑ a ∈ Small, c a * d ≤ 5 * d ^ 3 * 2 ^ d := by
            calc ∑ a ∈ Small, c a * d
                ≤ ∑ _a ∈ Small, 5 * d ^ 2 * d :=
                  Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right d ((hPart a).mp ha).le
              _ = Small.card * (5 * d ^ 2 * d) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ 2 ^ d * (5 * d ^ 2 * d) := Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ _) hcard)
              _ = 5 * d ^ 3 * 2 ^ d := by ring
          dsimp [F_max]; omega
        have hN_le : N_min ≤ d * 2 ^ d := by
          calc N_min = ∑ a ∈ Big, val a := rfl
            _ ≤ ∑ _a ∈ Big, d := Finset.sum_le_sum fun a ha => (hval_bounds a ha).2
            _ = Big.card * d := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 2 ^ d * d := Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ _) hcard)
            _ = d * 2 ^ d := by ring
        dsimp [M₀]; exact max_le_max (by omega) hN_le
      have h2rp1_bound : 2 ^ (r + 1) ≤ 2 ^ (2 * 2 ^ carries) := by
        have h1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
        have h2 : 2 * 2 ^ r ≤ 4 * M₀ := by omega
        exact le_trans (by omega) (le_trans (Nat.mul_le_mul_left 4 hM₀_le_bound) hcaseA_bound)
      by_cases hsmall_sum : ∑ a ∈ Big, c a * val a < 2 ^ (r + 1) - F_max
      · refine ⟨c, fun _ => le_rfl, fun _ h => h, havoid, fun a => ?_⟩
        by_cases ha_big : a ∈ Big
        · have hle_sum : c a ≤ ∑ x ∈ Big, c x * val x := by
            have h1 : c a ≤ c a * val a := Nat.le_mul_of_pos_right _ (hval_bounds a ha_big).1
            exact le_trans h1 (Finset.single_le_sum (f := fun x => c x * val x) (fun x _ => Nat.zero_le _) ha_big)
          omega
        · have hsm : a ∈ Small := (hPart a).mpr (by have := (hBig a).not.mp ha_big; omega)
          exact le_trans ((hPart a).mp hsm).le h5d2_le
      · have hbig_sum : 2 ^ (r + 1) - F_max ≤ ∑ a ∈ Big, c a * val a := not_lt.mp hsmall_sum
        have hNmin_le : N_min ≤ 2 ^ r := le_trans (le_max_right _ _) hM₀_lt_2r.le
        have hgap : 2 ^ r + d < 2 ^ (r + 1) - F_max := by
          have h1 : F_max + d ≤ M₀ := le_max_left _ _
          have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
          omega
        have hc_ge1 : ∀ a ∈ Big, 1 ≤ c a := fun a ha => by
          have hd2_pos : 0 < d ^ 2 := Nat.pow_pos (by omega : 0 < d)
          have := (hBig a).mp ha; omega
        obtain ⟨c', hc'_le, hc'_out, hc'_ge, hc'_lo, hc'_hi⟩ :=
          shrink_singletons Big val d (2 ^ r) (2 ^ (r + 1) - F_max) hval_bounds hNmin_le hgap c hc_ge1 hbig_sum
        refine ⟨c', hc'_le, fun a ha => ?_, ?_, fun a => ?_⟩
        · by_cases ha_big : a ∈ Big
          · exact hc'_ge a ha_big
          · rw [hc'_out a ha_big]; exact ha
        · intro k _ f hf hsum
          have hDisj : Disjoint Small Big := Finset.disjoint_left.mpr fun a h1 h2 => by
            have := (hPart a).mp h1; have := (hBig a).mp h2; omega
          have hUniv : Small ∪ Big = Finset.univ := by
            ext a; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            rw [hPart a, hBig a]; omega
          have hsplit : ∑ a, ∑ j : Fin (c' a), f a j =
              (∑ a ∈ Small, ∑ j : Fin (c' a), f a j) + ∑ a ∈ Big, ∑ j : Fin (c' a), f a j := by
            rw [← hUniv, Finset.sum_union hDisj]
          have hbig_eq : ∑ a ∈ Big, ∑ j : Fin (c' a), f a j = ∑ a ∈ Big, c' a * val a := by
            refine Finset.sum_congr rfl fun a ha => ?_
            calc ∑ j : Fin (c' a), f a j
                = ∑ _j : Fin (c' a), val a := Finset.sum_congr rfl fun j _ => hS_sing a ha (f a j) (hf a j)
              _ = c' a * val a := by simp [Finset.sum_const, smul_eq_mul]
          have hsm_le : 1 + ∑ a ∈ Small, ∑ j : Fin (c' a), f a j ≤ F_max := by
            have : ∑ a ∈ Small, ∑ j : Fin (c' a), f a j ≤ ∑ a ∈ Small, c a * d := by
              refine Finset.sum_le_sum fun a ha => ?_
              have hnbig : a ∉ Big := Finset.disjoint_left.mp hDisj ha
              have hca : c' a = c a := hc'_out a hnbig
              calc ∑ j : Fin (c' a), f a j
                  ≤ ∑ _j : Fin (c' a), d := Finset.sum_le_sum fun j _ => (Finset.mem_Icc.mp (hS a (hf a j))).2
                _ = c' a * d := by simp [Finset.sum_const, smul_eq_mul]
                _ = c a * d := by rw [hca]
            dsimp [F_max]; omega
          have hpow_between : 2 ^ r < 2 ^ k ∧ 2 ^ k < 2 ^ (r + 1) := by
            have : 1 + ∑ a, ∑ j, f a j =
                (1 + ∑ a ∈ Small, ∑ j : Fin (c' a), f a j) + ∑ a ∈ Big, c' a * val a := by
              rw [hsplit, hbig_eq]; ring
            omega
          by_cases hk_le : k ≤ r
          · have : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hk_le
            omega
          · have : r + 1 ≤ k := by omega
            have : 2 ^ (r + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) this
            omega
        · by_cases ha_big : a ∈ Big
          · have h1 : c' a ≤ c' a * val a := Nat.le_mul_of_pos_right _ (hval_bounds a ha_big).1
            have h2 : c' a * val a ≤ ∑ x ∈ Big, c' x * val x :=
              Finset.single_le_sum (f := fun x => c' x * val x) (fun x _ => Nat.zero_le _) ha_big
            omega
          · rw [hc'_out a ha_big]
            have hsm : a ∈ Small := (hPart a).mpr (by have := (hBig a).not.mp ha_big; omega)
            exact le_trans ((hPart a).mp hsm).le h5d2_le
    · refine ⟨c, fun _ => le_rfl, fun _ h => h, havoid, fun a => ?_⟩
      have hna : a ∉ Big := fun h => hBig_ne ⟨a, h⟩
      have hsm : a ∈ Small := (hPart a).mpr (by have := (hBig a).not.mp hna; omega)
      exact le_trans ((hPart a).mp hsm).le h5d2_le

end Erdos64PartA

namespace Erdos64PartB

open SimpleGraph
open scoped Classical

lemma cycle_edge_not_isBridge {V : Type*} (G : SimpleGraph V) {v : V} (W : G.Walk v v)
    (hW : W.IsCycle) {e : Sym2 V} (he : e ∈ W.edges) : ¬ G.IsBridge e := by
  intro hbr
  have hed := W.edges_subset_edgeSet he
  exact (isBridge_iff_forall_cycle_notMem hed).mp hbr W hW he

def liftWalkAvoid {V : Type*} (G : SimpleGraph V) (S : Set V) :
    ∀ {a b : V} (p : G.Walk a b) (hs : ∀ v ∈ p.support, v ∈ S),
      { q : (G.induce S).Walk ⟨a, hs a (Walk.start_mem_support p)⟩
          ⟨b, hs b (Walk.end_mem_support p)⟩ //
        q.length = p.length ∧ q.support.map Subtype.val = p.support }
  | a, _, .nil, hs => ⟨.nil, rfl, by simp⟩
  | a, b, .cons (v := c) hadj p, hs => by
    have hsub : ∀ v ∈ p.support, v ∈ S := fun v hv => hs v (by simp [hv])
    obtain ⟨q, hlen, hsup⟩ := liftWalkAvoid G S p hsub
    refine ⟨.cons (show (G.induce S).Adj ⟨a, hs a (Walk.start_mem_support _)⟩
        ⟨c, hsub c (Walk.start_mem_support p)⟩ from hadj) q,
      by simp [hlen], by simp [hsup]⟩

lemma liftWalkAvoid_isPath {V : Type*} (G : SimpleGraph V) (S : Set V)
    {a b : V} (p : G.Walk a b) (hs : ∀ v ∈ p.support, v ∈ S) (hp : p.IsPath) :
    (liftWalkAvoid G S p hs).1.IsPath := by
  have hnd : ((liftWalkAvoid G S p hs).1.support.map Subtype.val).Nodup := by
    rw [(liftWalkAvoid G S p hs).2.2]; exact hp.support_nodup
  exact Walk.IsPath.mk' (List.Nodup.of_map Subtype.val hnd)

lemma neighbors_of_root {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (hdeg : G.degree r = 2) :
    ∃ (u₀ u₁ : {v : V // v ≠ r}), u₀ ≠ u₁ ∧
      ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁ := by
  have hcard : (G.neighborFinset r).card = 2 := by rw [G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨x₀, x₁, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hx₀_adj : G.Adj r x₀ := (G.mem_neighborFinset r x₀).mp (hset ▸ by simp)
  have hx₁_adj : G.Adj r x₁ := (G.mem_neighborFinset r x₁).mp (hset ▸ by simp)
  let u₀ : {v : V // v ≠ r} := ⟨x₀, (G.ne_of_adj hx₀_adj).symm⟩
  let u₁ : {v : V // v ≠ r} := ⟨x₁, (G.ne_of_adj hx₁_adj).symm⟩
  refine ⟨u₀, u₁, fun h => hne (congrArg Subtype.val h), fun v => ?_⟩
  rw [← G.mem_neighborFinset r v.1, hset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  · rintro (rfl | rfl)
    · left; rfl
    · right; rfl

lemma path_from_root_avoid {V : Type*} (H : SimpleGraph V) (r : V)
    {y : V} (hy : y = r) {x : {v : V // v ≠ r}}
    (p : H.Walk y x.1) (hp : p.IsPath) :
    ∃ (z : {v : V // v ≠ r}), H.Adj r z.1 ∧ ∃ q : H.Walk z.1 x.1, r ∉ q.support := by
  cases p with
  | nil => exact absurd hy x.2
  | @cons _ c _ hadj q =>
    rw [hy] at hadj
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons, hy] at hnd
    have hcr : c ≠ r := fun h => hnd.1 (h ▸ Walk.start_mem_support q)
    exact ⟨⟨c, hcr⟩, hadj, q, hnd.1⟩

lemma J_connected {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hconn : G.Connected)
    (hbr : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u, v))
    (u₀ u₁ : {v : V // v ≠ r})
    (hroot_adj : ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁) :
    (G.induce {v : V | v ≠ r}).Connected := by
  set J := G.induce {v : V | v ≠ r}
  have hu₀_adj : G.Adj r u₀.1 := (hroot_adj u₀).mpr (Or.inl rfl)
  have hreach_u₁u₀ : J.Reachable u₁ u₀ := by
    have hnb : ¬ G.IsBridge s(r, u₀.1) := hbr hu₀_adj
    have hreach_del : (G.deleteEdges {s(r, u₀.1)}).Reachable r u₀.1 := by
      rwa [isBridge_iff, not_not] at hnb
    obtain ⟨w⟩ := hreach_del
    obtain ⟨z, hadj_del, q, hr_nmem⟩ :=
      path_from_root_avoid (G.deleteEdges {s(r, u₀.1)}) r rfl w.toPath.1 w.toPath.2
    have hadj_G : G.Adj r z.1 := (deleteEdges_adj.mp hadj_del).1
    have hne_del : s(r, z.1) ≠ s(r, u₀.1) := (deleteEdges_adj.mp hadj_del).2
    have hz_eq : z = u₁ := by
      rcases (hroot_adj z).mp hadj_G with h1 | h1
      · exact absurd (congrArg (fun t : {v : V // v ≠ r} => s(r, t.1)) h1) hne_del
      · exact h1
    let qG : G.Walk z.1 u₀.1 := q.map ⟨id, fun h => (deleteEdges_adj.mp h).1⟩
    have hr_nmem_G : r ∉ qG.support := by simpa [qG] using hr_nmem
    have hs : ∀ v ∈ qG.support, v ∈ {w : V | w ≠ r} := fun v hv heq => hr_nmem_G (heq ▸ hv)
    have hrz : J.Reachable z u₀ := ⟨(liftWalkAvoid G {w : V | w ≠ r} qG hs).1⟩
    exact hz_eq ▸ hrz
  have hpre : J.Preconnected := by
    intro x y
    obtain ⟨w⟩ := hconn.preconnected x.1 y.1
    let p := w.toPath
    by_cases hr : r ∈ p.1.support
    · let p₁ := (p.1.takeUntil r hr).reverse
      let p₂ := p.1.dropUntil r hr
      have hp₁ : p₁.IsPath := (p.2.takeUntil hr).reverse
      have hp₂ : p₂.IsPath := p.2.dropUntil hr
      obtain ⟨z₁, hadj₁, q₁, hnr₁⟩ := path_from_root_avoid G r rfl p₁ hp₁
      obtain ⟨z₂, hadj₂, q₂, hnr₂⟩ := path_from_root_avoid G r rfl p₂ hp₂
      have hrz₁ : J.Reachable z₁ x :=
        ⟨(liftWalkAvoid G {w : V | w ≠ r} q₁ fun v hv heq => hnr₁ (heq ▸ hv)).1⟩
      have hrz₂ : J.Reachable z₂ y :=
        ⟨(liftWalkAvoid G {w : V | w ≠ r} q₂ fun v hv heq => hnr₂ (heq ▸ hv)).1⟩
      have hz₁_u : J.Reachable u₀ z₁ := by
        rcases (hroot_adj z₁).mp hadj₁ with rfl | rfl
        · exact Reachable.refl _
        · exact hreach_u₁u₀.symm
      have hz₂_u : J.Reachable u₀ z₂ := by
        rcases (hroot_adj z₂).mp hadj₂ with rfl | rfl
        · exact Reachable.refl _
        · exact hreach_u₁u₀.symm
      exact (hrz₁.symm.trans hz₁_u.symm).trans (hz₂_u.trans hrz₂)
    · exact ⟨(liftWalkAvoid G {w : V | w ≠ r} p.1 fun v hv heq => hr (heq ▸ hv)).1⟩
  exact @Connected.mk _ J hpre ⟨u₀⟩

lemma J_degrees {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hdeg_other : ∀ v, v ≠ r → G.degree v = 3)
    (u₀ u₁ : {v : V // v ≠ r})
    (hroot_adj : ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁) :
    ∀ v : {v : V // v ≠ r},
      (G.induce {w : V | w ≠ r}).degree v = if v = u₀ ∨ v = u₁ then 2 else 3 := by
  intro v
  set J := G.induce {w : V | w ≠ r}
  have hbij : ((J.neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩) =
      (G.neighborFinset v.1).erase r := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset, Finset.mem_erase]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨hxr, hxv⟩
      exact ⟨⟨x, hxr⟩, hxv, rfl⟩
  have hcard_J : J.degree v = ((G.neighborFinset v.1).erase r).card := by
    rw [← J.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hbij]
  rw [hcard_J]
  split_ifs with hv
  · have hmem : r ∈ G.neighborFinset v.1 := by
      rw [mem_neighborFinset, adj_comm]
      exact (hroot_adj v).mpr hv
    rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree, hdeg_other v.1 v.2]
  · have hnmem : r ∉ G.neighborFinset v.1 := by
      rw [mem_neighborFinset, adj_comm]
      exact fun hadj => hv ((hroot_adj v).mp hadj)
    rw [Finset.erase_eq_of_notMem hnmem, G.card_neighborFinset_eq_degree, hdeg_other v.1 v.2]

lemma J_bridge_separates {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hbr : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u, v))
    (u₀ u₁ : {v : V // v ≠ r})
    (hroot_adj : ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁)
    (hJ_conn : (G.induce {w : V | w ≠ r}).Connected) :
    let J := G.induce {w : V | w ≠ r}
    ∀ e : Sym2 {w : V // w ≠ r}, J.IsBridge e →
      ¬ (J.deleteEdges {e}).Reachable u₀ u₁ := by
  intro J e he_br hreach_u
  induction e using Sym2.ind with
  | _ x y =>
    have hJx : J.Adj x y := he_br.reachable_iff_adj.mp (hJ_conn.preconnected x y)
    have hGx : G.Adj x.1 y.1 := hJx
    have hnb_G : ¬ G.IsBridge s(x.1, y.1) := hbr hGx
    have hreach_G : (G.deleteEdges {s(x.1, y.1)}).Reachable x.1 y.1 := by
      rwa [isBridge_iff, not_not] at hnb_G
    obtain ⟨w⟩ := hreach_G
    let p := w.toPath
    have lift_del : ∀ {a b : {w : V // w ≠ r}} (q : (G.deleteEdges {s(x.1, y.1)}).Walk a.1 b.1),
        r ∉ q.support → (J.deleteEdges {s(x, y)}).Reachable a b := by
      intro a b q hnr
      have hwalk_del : ∀ {u v : V} (qu : (G.deleteEdges {s(x.1, y.1)}).Walk u v)
          (hu : u ≠ r) (hv : v ≠ r) (hn : r ∉ qu.support),
          (J.deleteEdges {s(x, y)}).Walk ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v qu
        induction qu with
        | nil => intro hu hv _; exact .nil
        | @cons u c v hadj_q qu ih =>
          intro hu hv hn
          simp only [Walk.support_cons, List.mem_cons, not_or] at hn
          have hc : c ≠ r := fun h => hn.2 (h ▸ Walk.start_mem_support qu)
          refine .cons (deleteEdges_adj.mpr ⟨(show J.Adj ⟨u, hu⟩ ⟨c, hc⟩ from (deleteEdges_adj.mp hadj_q).1), ?_⟩) (ih hc hv hn.2)
          intro heq
          apply (deleteEdges_adj.mp hadj_q).2
          rw [Set.mem_singleton_iff] at heq ⊢
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2]
          · rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2, Sym2.eq_swap]
      exact ⟨hwalk_del q a.2 b.2 hnr⟩
    by_cases hr : r ∈ p.1.support
    · let p₁ := (p.1.takeUntil r hr).reverse
      let p₂ := p.1.dropUntil r hr
      have hp₁ : p₁.IsPath := (p.2.takeUntil hr).reverse
      have hp₂ : p₂.IsPath := p.2.dropUntil hr
      obtain ⟨z₁, hadj₁, q₁, hnr₁⟩ := path_from_root_avoid (G.deleteEdges {s(x.1, y.1)}) r rfl p₁ hp₁
      obtain ⟨z₂, hadj₂, q₂, hnr₂⟩ := path_from_root_avoid (G.deleteEdges {s(x.1, y.1)}) r rfl p₂ hp₂
      have hrxz₁ : (J.deleteEdges {s(x, y)}).Reachable x z₁ := (lift_del q₁ hnr₁).symm
      have hryz₂ : (J.deleteEdges {s(x, y)}).Reachable z₂ y := lift_del q₂ hnr₂
      have hz₁_u : (J.deleteEdges {s(x, y)}).Reachable z₁ z₂ := by
        rcases (hroot_adj z₁).mp (deleteEdges_adj.mp hadj₁).1 with rfl | rfl <;>
        rcases (hroot_adj z₂).mp (deleteEdges_adj.mp hadj₂).1 with rfl | rfl
        · exact Reachable.refl _
        · exact hreach_u
        · exact hreach_u.symm
        · exact Reachable.refl _
      exact (isBridge_iff.mp he_br) ((hrxz₁.trans hz₁_u).trans hryz₂)
    · exact (isBridge_iff.mp he_br) (lift_del p.1 hr)

/- Part B2: Chain Decomposition via extractPairs -/

noncomputable def extractPairs {V : Type*} (J : SimpleGraph V) (u₁ : V) :
    ∀ {x : V}, J.Walk x u₁ → V → List (V × V)
  | _, .nil, a => [(a, u₁)]
  | x, .cons (v := z) _ q, a =>
    if J.IsBridge s(x, z) then (a, x) :: extractPairs J u₁ q z
    else extractPairs J u₁ q a

lemma extractPairs_ne_nil {V : Type*} (J : SimpleGraph V) (u₁ : V) :
    ∀ {x : V} (P : J.Walk x u₁) (a : V), extractPairs J u₁ P a ≠ []
  | _, .nil, _ => by simp [extractPairs]
  | x, .cons (v := z) _ q, a => by
    dsimp [extractPairs]
    split_ifs
    · simp
    · exact extractPairs_ne_nil J u₁ q a

lemma extractPairs_head_fst {V : Type*} (J : SimpleGraph V) (u₁ : V) :
    ∀ {x : V} (P : J.Walk x u₁) (a : V) (h : extractPairs J u₁ P a ≠ []),
      ((extractPairs J u₁ P a).head h).1 = a
  | _, .nil, a, _ => by simp [extractPairs]
  | x, .cons (v := z) _ q, a, h => by
    dsimp [extractPairs]
    split_ifs with hbr
    · rfl
    · exact extractPairs_head_fst J u₁ q a _

lemma extractPairs_getLast_snd {V : Type*} (J : SimpleGraph V) (u₁ : V) :
    ∀ {x : V} (P : J.Walk x u₁) (a : V) (h : extractPairs J u₁ P a ≠ []),
      ((extractPairs J u₁ P a).getLast h).2 = u₁
  | _, .nil, a, _ => by simp [extractPairs]
  | x, .cons (v := z) _ q, a, h => by
    dsimp [extractPairs]
    split_ifs with hbr
    · rw [List.getLast_cons (extractPairs_ne_nil J u₁ q z)]
      exact extractPairs_getLast_snd J u₁ q z _
    · exact extractPairs_getLast_snd J u₁ q a _

lemma extractPairs_intra {V : Type*} (J : SimpleGraph V) (u₁ : V) :
    ∀ {x : V} (P : J.Walk x u₁) (a : V),
      (J.deleteEdges {e | J.IsBridge e}).Reachable a x →
      ∀ p ∈ extractPairs J u₁ P a, (J.deleteEdges {e | J.IsBridge e}).Reachable p.1 p.2
  | x, .nil, a, hreach, p, hp => by
    simp only [extractPairs, List.mem_singleton] at hp
    subst hp
    exact hreach
  | x, .cons (v := z) hadj q, a, hreach, p, hp => by
    dsimp [extractPairs] at hp
    split_ifs at hp with hbr
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact hreach
      · exact extractPairs_intra J u₁ q z (Reachable.refl z) p hmem
    · have hadj_K : (J.deleteEdges {e | J.IsBridge e}).Adj x z :=
        deleteEdges_adj.mpr ⟨hadj, hbr⟩
      exact extractPairs_intra J u₁ q a (hreach.trans hadj_K.reachable) p hp

lemma extractPairs_bridges {V : Type*} (J : SimpleGraph V) (u₁ : V) :
    ∀ {x : V} (P : J.Walk x u₁) (a : V),
      (∀ (j : ℕ) (hj : j + 1 < (extractPairs J u₁ P a).length),
        let pairs := extractPairs J u₁ P a
        J.IsBridge s(pairs[j].2, pairs[j + 1].1) ∧
          J.Adj pairs[j].2 pairs[j + 1].1 ∧
          s(pairs[j].2, pairs[j + 1].1) ∈ P.edges) ∧
      (∀ e ∈ P.edges, J.IsBridge e →
        ∃ (j : ℕ) (hj : j + 1 < (extractPairs J u₁ P a).length),
          e = s((extractPairs J u₁ P a)[j].2, (extractPairs J u₁ P a)[j + 1].1))
  | _, .nil, a => ⟨fun j hj => by simp [extractPairs] at hj, fun e he _ => by simp at he⟩
  | x, .cons (v := z) hadj q, a => by
    have ih_z := extractPairs_bridges J u₁ q z
    have ih_a := extractPairs_bridges J u₁ q a
    dsimp [extractPairs]
    split_ifs with hbr
    · refine ⟨?_, ?_⟩
      · intro j hj
        rcases j with _ | j
        · have hfst : ((extractPairs J u₁ q z)[0]'(by
              have := extractPairs_ne_nil J u₁ q z; exact List.length_pos_of_ne_nil this)).1 = z := by
            rw [← List.head_eq_getElem_zero]
            · exact extractPairs_head_fst J u₁ q z _
            · exact extractPairs_ne_nil J u₁ q z
          refine ⟨by simpa [hfst] using hbr, by simpa [hfst] using hadj, by simp [hfst]⟩
        · have hj' : j + 1 < (extractPairs J u₁ q z).length := by simpa using hj
          obtain ⟨hb, ha, hm⟩ := ih_z.1 j hj'
          exact ⟨hb, ha, by simp [hm]⟩
      · intro e he hbe
        simp only [List.mem_cons] at he
        rcases he with rfl | hq
        · refine ⟨0, Nat.succ_lt_succ (List.length_pos_of_ne_nil (extractPairs_ne_nil J u₁ q z)), ?_⟩
          have hfst : ((extractPairs J u₁ q z)[0]'(List.length_pos_of_ne_nil
              (extractPairs_ne_nil J u₁ q z))).1 = z := by
            rw [← List.head_eq_getElem_zero]
            · exact extractPairs_head_fst J u₁ q z _
            · exact extractPairs_ne_nil J u₁ q z
          simp [hfst]
        · obtain ⟨j, hj, heq⟩ := ih_z.2 e hq hbe
          exact ⟨j + 1, Nat.succ_lt_succ hj, heq⟩
    · refine ⟨?_, ?_⟩
      · intro j hj
        obtain ⟨hb, ha, hm⟩ := ih_a.1 j hj
        exact ⟨hb, ha, by simp [hm]⟩
      · intro e he hbe
        simp only [List.mem_cons] at he
        rcases he with rfl | hq
        · exact absurd hbe hbr
        · exact ih_a.2 e hq hbe

lemma extractPairs_fst_mem_support_aux {V : Type*} (J : SimpleGraph V) (u₁ : V) :
    ∀ {x : V} (P : J.Walk x u₁) (a : V) (p : V × V),
      p ∈ extractPairs J u₁ P a → p.1 = a ∨ p.1 ∈ P.support
  | _, .nil, a, p, hp => by
    simp only [extractPairs, List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | x, .cons (v := z) _ q, a, p, hp => by
    dsimp [extractPairs] at hp
    split_ifs at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hq
      · exact Or.inl rfl
      · right
        simp only [Walk.support_cons, List.mem_cons]
        rcases extractPairs_fst_mem_support_aux J u₁ q z p hq with rfl | hmem
        · exact Or.inr (Walk.start_mem_support q)
        · exact Or.inr hmem
    · rcases extractPairs_fst_mem_support_aux J u₁ q a p hp with h1 | h2
      · exact Or.inl h1
      · right; simp only [Walk.support_cons, List.mem_cons]; exact Or.inr h2

lemma extractPairs_fst_mem_support {V : Type*} (J : SimpleGraph V) (u₁ : V)
    {x : V} (P : J.Walk x u₁) (p : V × V) (hp : p ∈ extractPairs J u₁ P x) :
    p.1 ∈ P.support := by
  rcases extractPairs_fst_mem_support_aux J u₁ P x p hp with rfl | hmem
  · exact Walk.start_mem_support P
  · exact hmem

lemma reachable_deleteEdges_of_notMem {V : Type*} (J : SimpleGraph V)
    {a b : V} (P : J.Walk a b) (e : Sym2 V) (he : e ∉ P.edges)
    {v : V} (hv : v ∈ P.support) :
    (J.deleteEdges {e}).Reachable v b := by
  let q := P.dropUntil v hv
  have hsub : q.edges ⊆ P.edges := by
    intro e' he'
    rw [← Walk.take_spec P hv, Walk.edges_append]
    exact List.mem_append_right _ he'
  refine ⟨q.toDeleteEdges {e} fun e' he' hmem => ?_⟩
  rw [Set.mem_singleton_iff] at hmem
  exact he (hmem ▸ hsub he')

lemma extractPairs_split {V : Type*} (J : SimpleGraph V) (u₁ : V) :
    ∀ {x : V} (P : J.Walk x u₁), P.IsPath →
      ∀ (a : V), (J.deleteEdges {e | J.IsBridge e}).Reachable a x →
      let pairs := extractPairs J u₁ P a
      ∀ (i : ℕ) (hi : i + 1 < pairs.length),
        let e := s(pairs[i].2, pairs[i + 1].1)
        (∀ t ≤ i, (ht : t < pairs.length) → (J.deleteEdges {e}).Reachable a (pairs[t].1)) ∧
        (∀ t, i + 1 ≤ t → (ht : t < pairs.length) → (J.deleteEdges {e}).Reachable (pairs[t].1) u₁)
  | _, .nil, _, _, _, i, hi => by simp [extractPairs] at hi
  | x, .cons (v := z) hadj q, hP, a, hK_ax, i, hi => by
    have hq_path : q.IsPath := Walk.IsPath.of_cons hP
    have hnd_edges : (Walk.cons hadj q).edges.Nodup := hP.isTrail.edges_nodup
    simp only [Walk.edges_cons, List.nodup_cons] at hnd_edges
    dsimp [extractPairs] at hi ⊢
    split_ifs with hbr
    · rw [if_pos hbr] at hi
      rcases i with _ | i'
      · have hfst' : ((extractPairs J u₁ q z)[0]'(List.length_pos_of_ne_nil
            (extractPairs_ne_nil J u₁ q z))).1 = z := by
          rw [← List.head_eq_getElem_zero]
          · exact extractPairs_head_fst J u₁ q z _
          · exact extractPairs_ne_nil J u₁ q z
        have he_eq : s(((a, x) :: extractPairs J u₁ q z)[0].2,
            ((a, x) :: extractPairs J u₁ q z)[0 + 1].1) = s(x, z) := by
          simp [hfst']
        simp only [he_eq]
        refine ⟨fun t ht _ => ?_, fun t ht hlt => ?_⟩
        · have ht0 : t = 0 := by omega
          subst ht0
          exact Reachable.refl a
        · rcases t with _ | t'
          · omega
          · have ht' : t' < (extractPairs J u₁ q z).length := by simpa using hlt
            have hmem : (extractPairs J u₁ q z)[t'] ∈ extractPairs J u₁ q z := List.getElem_mem ht'
            have hsupp : (extractPairs J u₁ q z)[t'].1 ∈ q.support := extractPairs_fst_mem_support J u₁ q _ hmem
            simpa using reachable_deleteEdges_of_notMem J q s(x, z) hnd_edges.1 hsupp
      · have hi' : i' + 1 < (extractPairs J u₁ q z).length := by simpa using hi
        have ih := extractPairs_split J u₁ q hq_path z (Reachable.refl z) i' hi'
        set e := s((extractPairs J u₁ q z)[i'].2, (extractPairs J u₁ q z)[i' + 1].1)
        have he_br_q : J.IsBridge e ∧ J.Adj (extractPairs J u₁ q z)[i'].2 (extractPairs J u₁ q z)[i' + 1].1 ∧ e ∈ q.edges :=
          (extractPairs_bridges J u₁ q z).1 i' hi'
        have hne_xz : s(x, z) ≠ e := fun h => hnd_edges.1 (h ▸ he_br_q.2.2)
        have hadj_del : (J.deleteEdges {e}).Adj x z := deleteEdges_adj.mpr ⟨hadj, hne_xz⟩
        have hax_del : (J.deleteEdges {e}).Reachable a x :=
          hK_ax.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr (show e ∈ {e' | J.IsBridge e'} from he_br_q.1)))
        refine ⟨fun t ht hlt => ?_, fun t ht hlt => ?_⟩
        · rcases t with _ | t'
          · exact Reachable.refl a
          · have ht' : t' ≤ i' := by omega
            have ht'_lt : t' < (extractPairs J u₁ q z).length := by simpa using hlt
            exact hax_del.trans (hadj_del.reachable.trans (ih.1 t' ht' ht'_lt))
        · rcases t with _ | t'
          · omega
          · have ht' : i' + 1 ≤ t' := by omega
            have ht'_lt : t' < (extractPairs J u₁ q z).length := by simpa using hlt
            simpa using ih.2 t' ht' ht'_lt
    · rw [if_neg hbr] at hi
      have hadj_K : (J.deleteEdges {e | J.IsBridge e}).Adj x z :=
        deleteEdges_adj.mpr ⟨hadj, show s(x, z) ∉ ({e | J.IsBridge e} : Set (Sym2 V)) from hbr⟩
      exact extractPairs_split J u₁ q hq_path a (hK_ax.trans hadj_K.reachable) i hi

lemma extractPairs_disjoint {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hbr : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u, v))
    (u₀ u₁ : {v : V // v ≠ r})
    (hroot_adj : ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁)
    (hJ_conn : (G.induce {w : V | w ≠ r}).Connected)
    (P₀ : (G.induce {w : V | w ≠ r}).Walk u₀ u₁) (hP₀ : P₀.IsPath) :
    let J := G.induce {w : V | w ≠ r}
    let K := J.deleteEdges {e | J.IsBridge e}
    let pairs := extractPairs J u₁ P₀ u₀
    ∀ (i j : ℕ) (hij : i < j) (hj : j < pairs.length),
      ¬ K.Reachable (pairs[i]'(Nat.lt_trans hij hj)).1 pairs[j].1 := by
  intro J K pairs i j hij hj hreach_K
  have hi1 : i + 1 < pairs.length := by dsimp only [pairs] at hj ⊢; omega
  have hi_lt : i < pairs.length := Nat.lt_trans hij hj
  let e := s(pairs[i].2, pairs[i + 1].1)
  have he_br : J.IsBridge e := ((extractPairs_bridges J u₁ P₀ u₀).1 i hi1).1
  have hsplit := extractPairs_split J u₁ P₀ hP₀ u₀ (Reachable.refl u₀) i hi1
  have h1 : (J.deleteEdges {e}).Reachable u₀ pairs[i].1 := hsplit.1 i le_rfl hi_lt
  have h2 : (J.deleteEdges {e}).Reachable pairs[j].1 u₁ := hsplit.2 j (by omega) hj
  have h12 : (J.deleteEdges {e}).Reachable pairs[i].1 pairs[j].1 :=
    hreach_K.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr (show e ∈ {e' | J.IsBridge e'} from he_br)))
  have hsep := J_bridge_separates G r hbr u₀ u₁ hroot_adj hJ_conn e he_br
  exact hsep ((h1.trans h12).trans h2)

lemma walk_exit_bridge {V : Type*} (J : SimpleGraph V) :
    ∀ {v u : V}, J.Walk v u →
      ¬ (J.deleteEdges {e | J.IsBridge e}).Reachable v u →
      ∃ x y : V, (J.deleteEdges {e | J.IsBridge e}).Reachable v x ∧ J.Adj x y ∧ J.IsBridge s(x, y)
  | v, _, .nil, hn => absurd (Reachable.refl v) hn
  | v, u, .cons (v := z) hadj q, hn => by
    by_cases hbr : J.IsBridge s(v, z)
    · exact ⟨v, z, Reachable.refl v, hadj, hbr⟩
    · have hadj_K : (J.deleteEdges {e | J.IsBridge e}).Adj v z :=
        deleteEdges_adj.mpr ⟨hadj, show s(v, z) ∉ ({e | J.IsBridge e} : Set _) from hbr⟩
      have hnq : ¬ (J.deleteEdges {e | J.IsBridge e}).Reachable z u :=
        fun h => hn (hadj_K.reachable.trans h)
      obtain ⟨x, y, hx, hxy, hbr_xy⟩ := walk_exit_bridge J q hnq
      exact ⟨x, y, hadj_K.reachable.trans hx, hxy, hbr_xy⟩

lemma chain_cover {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hbr : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u, v))
    (u₀ u₁ : {v : V // v ≠ r})
    (hroot_adj : ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁)
    (hJ_conn : (G.induce {w : V | w ≠ r}).Connected)
    (P₀ : (G.induce {w : V | w ≠ r}).Walk u₀ u₁) :
    let J := G.induce {w : V | w ≠ r}
    let K := J.deleteEdges {e | J.IsBridge e}
    let pairs := extractPairs J u₁ P₀ u₀
    ∀ v : {w : V // w ≠ r}, ∃ j : Fin pairs.length, K.Reachable pairs[j.1].1 v := by
  intro J K pairs v
  by_cases h0 : K.Reachable u₀ v
  · have hpos : 0 < pairs.length := List.length_pos_of_ne_nil (extractPairs_ne_nil J u₁ P₀ u₀)
    have hfst : pairs[0].1 = u₀ := by
      rw [← List.head_eq_getElem_zero]
      · exact extractPairs_head_fst J u₁ P₀ u₀ _
      · exact extractPairs_ne_nil J u₁ P₀ u₀
    exact ⟨⟨0, hpos⟩, by rw [hfst]; exact h0⟩
  · have hnv : ¬ K.Reachable v u₀ := fun h => h0 h.symm
    obtain ⟨w⟩ := hJ_conn.preconnected v u₀
    obtain ⟨x, y, hK_vx, hxy, hbr_xy⟩ := walk_exit_bridge J w hnv
    have hsep := J_bridge_separates G r hbr u₀ u₁ hroot_adj hJ_conn s(x, y) hbr_xy
    have hmem_P : s(x, y) ∈ P₀.edges := by
      by_contra hnmem
      exact hsep ⟨P₀.toDeleteEdges {s(x, y)} fun e' he' hmem => hnmem ((Set.mem_singleton_iff.mp hmem) ▸ he')⟩
    obtain ⟨j, hj, heq⟩ := (extractPairs_bridges J u₁ P₀ u₀).2 s(x, y) hmem_P hbr_xy
    rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨hx, _⟩
    · have hj_lt : j < pairs.length := Nat.lt_trans (Nat.lt_succ_self j) hj
      have hK_pj : K.Reachable pairs[j].1 pairs[j].2 :=
        extractPairs_intra J u₁ P₀ u₀ (Reachable.refl u₀) pairs[j] (List.getElem_mem hj_lt)
      exact ⟨⟨j, hj_lt⟩, hK_pj.trans (hx ▸ hK_vx.symm)⟩
    · exact ⟨⟨j + 1, hj⟩, hx ▸ hK_vx.symm⟩

lemma path_no_bridge_of_reachable_deleteEdges {V : Type*} (J : SimpleGraph V) :
    ∀ {u v : V} (q : J.Walk u v), q.IsPath →
      ∀ e : Sym2 V, J.IsBridge e → (J.deleteEdges {e}).Reachable u v → e ∉ q.edges
  | _, _, .nil, _, _, _, _, h => by simp at h
  | u, v, .cons (v := c) hadj q', hq, e, hbr, hreach, he => by
    have hnd := hq.isTrail.edges_nodup
    simp only [Walk.edges_cons, List.mem_cons, List.nodup_cons] at he hnd
    rcases he with rfl | heq'
    · have hrc : (J.deleteEdges {s(u, c)}).Reachable c v := by
        refine ⟨q'.toDeleteEdges {s(u, c)} fun e' he' hm => ?_⟩
        exact hnd.1 ((Set.mem_singleton_iff.mp hm) ▸ he')
      exact (isBridge_iff.mp hbr) (hreach.trans hrc.symm)
    · have hne : s(u, c) ≠ e := fun h => hnd.1 (h ▸ heq')
      have hadj_del : (J.deleteEdges {e}).Adj u c := deleteEdges_adj.mpr ⟨hadj, hne⟩
      have hrc : (J.deleteEdges {e}).Reachable c v := hadj_del.reachable.symm.trans hreach
      exact path_no_bridge_of_reachable_deleteEdges J q' (Walk.IsPath.of_cons hq) e hbr hrc heq'

lemma block_bridgeless {V : Type*} [Fintype V] (J : SimpleGraph V) (a : V) :
    let K := J.deleteEdges {e | J.IsBridge e}
    let C := {v : V | K.Reachable a v}
    let B := J.induce C
    B.Connected ∧ ∀ ⦃x y : C⦄, B.Adj x y → ¬ B.IsBridge s(x, y) := by
  intro K C B
  have hB_conn : B.Connected := by
    have hpre : B.Preconnected := by
      intro x y
      have hK_xy : K.Reachable x.1 y.1 := x.2.symm.trans y.2
      obtain ⟨w⟩ := hK_xy
      have hlift : ∀ {u v : V} (q : K.Walk u v) (hu : K.Reachable a u),
          B.Reachable ⟨u, hu⟩ ⟨v, hu.trans ⟨q⟩⟩ := by
        intro u v q hu
        induction q with
        | nil => exact Reachable.refl _
        | @cons u c v hadj_K q ih =>
          have hc : K.Reachable a c := hu.trans hadj_K.reachable
          have ih' := ih hc
          have hadj_B : B.Adj ⟨u, hu⟩ ⟨c, hc⟩ := (deleteEdges_adj.mp hadj_K).1
          exact hadj_B.reachable.trans ih'
      exact hlift w x.2
    exact @Connected.mk _ B hpre ⟨⟨a, Reachable.refl a⟩⟩
  refine ⟨hB_conn, fun x y hadj hbr => ?_⟩
  have hK_xy : K.Reachable x.1 y.1 := x.2.symm.trans y.2
  have hnb_J : ¬ J.IsBridge s(x.1, y.1) := fun h =>
    (isBridge_iff.mp h) (hK_xy.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr (show s(x.1, y.1) ∈ {e | J.IsBridge e} from h))))
  have hreach_del : (J.deleteEdges {s(x.1, y.1)}).Reachable x.1 y.1 := by
    rwa [isBridge_iff, not_not] at hnb_J
  obtain ⟨w⟩ := hreach_del
  let p_del := w.toPath
  let pJ : J.Walk x.1 y.1 := p_del.1.map ⟨id, fun h => (deleteEdges_adj.mp h).1⟩
  have hpJ_path : pJ.IsPath := by
    have hnd : pJ.support.Nodup := by simp [pJ, p_del.2.support_nodup]
    exact Walk.IsPath.mk' hnd
  have hpJ_no_br : ∀ e ∈ pJ.edges, ¬ J.IsBridge e := fun e he hbr_e =>
    path_no_bridge_of_reachable_deleteEdges J pJ hpJ_path e hbr_e
      (hK_xy.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr (show e ∈ {e' | J.IsBridge e'} from hbr_e)))) he
  have hp_avoid : s(x.1, y.1) ∉ pJ.edges := by
    have : ∀ e ∈ p_del.1.edges, e ≠ s(x.1, y.1) := fun e he => by
      have hed := p_del.1.edges_subset_edgeSet he
      intro heq
      induction e using Sym2.ind with
      | _ u v =>
        have hadj_del : (J.deleteEdges {s(x.1, y.1)}).Adj u v := hed
        exact (deleteEdges_adj.mp hadj_del).2 (Set.mem_singleton_iff.mpr heq)
    intro hmem
    have hmap_edges : pJ.edges = p_del.1.edges.map (Sym2.map id) := Walk.edges_map _ _
    rw [hmap_edges] at hmem
    obtain ⟨e', he', heq'⟩ := List.mem_map.mp hmem
    have hid : Sym2.map (fun x : V => x) e' = e' := by
      induction e' using Sym2.ind; simp
    rw [show Sym2.map id e' = Sym2.map (fun x : V => x) e' from rfl, hid] at heq'
    exact this e' he' heq'
  have hlift_B : ∀ {u v : V} (q : J.Walk u v) (hu : K.Reachable a u)
      (hnb : ∀ e ∈ q.edges, ¬ J.IsBridge e) (hne : s(x.1, y.1) ∉ q.edges),
      (B.deleteEdges {s(x, y)}).Reachable ⟨u, hu⟩ ⟨v,
        hu.trans ⟨q.toDeleteEdges {e | J.IsBridge e} fun e he hm => hnb e he hm⟩⟩ := by
    intro u v q hu hnb hne
    induction q with
    | nil => exact Reachable.refl _
    | @cons u c v hadj_q q ih =>
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hne
      have hnb_uc : ¬ J.IsBridge s(u, c) := hnb _ (by simp)
      have hc : K.Reachable a c :=
        hu.trans (deleteEdges_adj.mpr ⟨hadj_q, show s(u, c) ∉ ({e | J.IsBridge e} : Set (Sym2 V)) from hnb_uc⟩).reachable
      have ih' := ih hc (fun e he => hnb e (by simp [he])) hne.2
      have hadj_B : (B.deleteEdges {s(x, y)}).Adj ⟨u, hu⟩ ⟨c, hc⟩ := by
        refine deleteEdges_adj.mpr ⟨hadj_q, ?_⟩
        intro heq
        rw [Set.mem_singleton_iff] at heq
        apply hne.1
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2]
        · rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2, Sym2.eq_swap]
      exact hadj_B.reachable.trans ih'
  exact (isBridge_iff.mp hbr) (hlift_B pJ x.2 hpJ_no_br hp_avoid)

lemma deg_one_isBridge {V : Type*} [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj]
    {x : V} (hx : B.degree x = 1) : ∃ y : V, B.Adj x y ∧ B.IsBridge s(x, y) := by
  have hcard : (B.neighborFinset x).card = 1 := by rw [B.card_neighborFinset_eq_degree, hx]
  obtain ⟨y, hy_set⟩ := Finset.card_eq_one.mp hcard
  have hadj : B.Adj x y := (B.mem_neighborFinset x y).mp (hy_set ▸ Finset.mem_singleton_self y)
  refine ⟨y, hadj, isBridge_iff.mpr fun hreach => ?_⟩
  obtain ⟨w⟩ := hreach
  cases w with
  | nil => exact (B.ne_of_adj hadj) rfl
  | @cons _ z _ hadj_del _ =>
    have hz_mem : z ∈ B.neighborFinset x := (B.mem_neighborFinset x z).mpr (deleteEdges_adj.mp hadj_del).1
    rw [hy_set, Finset.mem_singleton] at hz_mem
    subst hz_mem
    exact (deleteEdges_adj.mp hadj_del).2 rfl

private lemma block_deg_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hbr : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u, v))
    (u₀ u₁ : {v : V // v ≠ r})
    (hroot_adj : ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁)
    (hJ_conn : (G.induce {w : V | w ≠ r}).Connected)
    (P₀ : (G.induce {w : V | w ≠ r}).Walk u₀ u₁) (hP₀ : P₀.IsPath) :
    let J := G.induce {w : V | w ≠ r}
    let K := J.deleteEdges {e | J.IsBridge e}
    let pairs := extractPairs J u₁ P₀ u₀
    ∀ (j : Fin pairs.length)
      (w : {v : {w : V // w ≠ r} | K.Reachable pairs[j.1].1 v}),
      (J.induce {v : {w : V // w ≠ r} | K.Reachable pairs[j.1].1 v}).degree w +
        (if 0 < j.1 ∧ w.1 = pairs[j.1].1 then 1 else 0) +
        (if j.1 + 1 < pairs.length ∧ w.1 = pairs[j.1].2 then 1 else 0) = J.degree w.1 := by
  intro J K pairs j w
  let C := {v : {w : V // w ≠ r} | K.Reachable pairs[j.1].1 v}
  let B := J.induce C
  have hdisj := extractPairs_disjoint G r hbr u₀ u₁ hroot_adj hJ_conn P₀ hP₀
  have hbr_list := extractPairs_bridges J u₁ P₀ u₀
  have hbridge_exit : ∀ (w' : C) (z : {v : V // v ≠ r}), J.Adj w'.1 z → z ∉ C →
      (∃ (h1 : 0 < j.1), w'.1 = pairs[j.1].1 ∧ z = pairs[j.1 - 1].2) ∨
      (∃ (h2 : j.1 + 1 < pairs.length), w'.1 = pairs[j.1].2 ∧ z = pairs[j.1 + 1].1) := by
    intro w' z hadj hz_nC
    have hbr_wz : J.IsBridge s(w'.1, z) := by
      by_contra hnb
      exact hz_nC (w'.2.trans (deleteEdges_adj.mpr ⟨hadj, show s(w'.1, z) ∉ ({e | J.IsBridge e} : Set _) from hnb⟩).reachable)
    have hsep := J_bridge_separates G r hbr u₀ u₁ hroot_adj hJ_conn s(w'.1, z) hbr_wz
    have hmem_P : s(w'.1, z) ∈ P₀.edges := by
      by_contra hnmem
      exact hsep ⟨P₀.toDeleteEdges {s(w'.1, z)} fun e' he' hm => hnmem ((Set.mem_singleton_iff.mp hm) ▸ he')⟩
    obtain ⟨i, hi, heq⟩ := hbr_list.2 s(w'.1, z) hmem_P hbr_wz
    have hi_lt : i < pairs.length := by
      change i + 1 < pairs.length at hi
      exact Nat.lt_trans (Nat.lt_succ_self i) hi
    have hi1_lt : i + 1 < pairs.length := hi
    have hKi2 : K.Reachable pairs[i].1 pairs[i].2 :=
      extractPairs_intra J u₁ P₀ u₀ (Reachable.refl u₀) pairs[i] (List.getElem_mem hi_lt)
    rcases Sym2.eq_iff.mp heq with ⟨hw_eq, hz_eq⟩ | ⟨hw_eq, hz_eq⟩
    · have hK_eq : K.Reachable pairs[j.1].1 pairs[i].1 := w'.2.trans (hw_eq ▸ hKi2.symm)
      have hij : i = j.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hdisj i j.1 hlt j.2 hK_eq.symm
        · exact hdisj j.1 i hgt hi_lt hK_eq
      subst hij
      exact Or.inr ⟨hi1_lt, hw_eq, hz_eq⟩
    · have hK_eq : K.Reachable pairs[j.1].1 pairs[i + 1].1 := hw_eq ▸ w'.2
      have hij : i + 1 = j.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hdisj (i + 1) j.1 hlt j.2 hK_eq.symm
        · exact hdisj j.1 (i + 1) hgt hi1_lt hK_eq
      have hj_pos : 0 < j.1 := by omega
      have hw_j : w'.1 = pairs[j.1].1 := by
        have hp_eq : (extractPairs J u₁ P₀ u₀)[i + 1] = pairs[j.1] := by
          simp only [pairs, hij]
        exact hw_eq.trans (congrArg Prod.fst hp_eq)
      have hz_j : z = pairs[j.1 - 1].2 := by
        rw [hz_eq]
        have hp_eq : (extractPairs J u₁ P₀ u₀)[i] = pairs[j.1 - 1]'(by omega) := by
          have hi_eq : i = j.1 - 1 := by omega
          simp only [pairs, hi_eq]
        exact congrArg Prod.snd hp_eq
      exact Or.inl ⟨hj_pos, hw_j, hz_j⟩
  set inC := (J.neighborFinset w.1).filter (· ∈ C)
  have hB_map : (B.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ = inC := by
    ext z
    simp only [inC, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, mem_neighborFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.2⟩
    · rintro ⟨hadj, hzC⟩; exact ⟨⟨z, hzC⟩, hadj, rfl⟩
  have hB_card : B.degree w = inC.card := by
    rw [← B.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hB_map]
  set out := (J.neighborFinset w.1).filter (· ∉ C)
  have hpart : inC.card + out.card = J.degree w.1 := by
    rw [← J.card_neighborFinset_eq_degree w.1]
    convert (J.neighborFinset w.1).card_filter_add_card_filter_not (· ∈ C)
  rw [← hB_card] at hpart
  have hout_eq : out =
      (if h1 : 0 < j.1 ∧ w.1 = pairs[j.1].1 then {pairs[j.1 - 1].2} else ∅) ∪
      (if h2 : j.1 + 1 < pairs.length ∧ w.1 = pairs[j.1].2 then {pairs[j.1 + 1].1} else ∅) := by
    ext z
    simp only [out, Finset.mem_filter, mem_neighborFinset, Finset.mem_union]
    constructor
    · rintro ⟨hadj, hz_nC⟩
      rcases hbridge_exit w z hadj hz_nC with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
      · left; simp [h1, h2]
      · right; simp [h1, h2]
    · intro hz
      rcases hz with hz | hz
      · split_ifs at hz with h1
        · rw [Finset.mem_singleton] at hz; subst hz
          have hm1 : j.1 - 1 + 1 < pairs.length := by omega
          have hbr1 := (hbr_list.1 (j.1 - 1) hm1).2.1
          have heq_j : j.1 - 1 + 1 = j.1 := by omega
          have hpair_eq : (extractPairs J u₁ P₀ u₀)[j.1 - 1 + 1] = pairs[j.1] := by
            simp only [pairs, heq_j]
          have hadj1 : J.Adj w.1 pairs[j.1 - 1].2 := by
            rw [h1.2, ← hpair_eq]
            exact hbr1.symm
          refine ⟨hadj1, fun hzC => ?_⟩
          have hj_m1 : j.1 - 1 < pairs.length := by omega
          have hmem : pairs[j.1 - 1] ∈ extractPairs J u₁ P₀ u₀ := by
            change pairs[j.1 - 1] ∈ pairs
            exact List.getElem_mem hj_m1
          have hK1 : K.Reachable pairs[j.1 - 1].1 pairs[j.1 - 1].2 :=
            extractPairs_intra J u₁ P₀ u₀ (Reachable.refl u₀) _ hmem
          exact hdisj (j.1 - 1) j.1 (by omega) j.2 (hK1.trans hzC.symm)
        · simp at hz
      · split_ifs at hz with h2
        · rw [Finset.mem_singleton] at hz; subst hz
          have hbr2 := (hbr_list.1 j.1 h2.1).2.1
          refine ⟨h2.2 ▸ hbr2, fun hzC => ?_⟩
          exact hdisj j.1 (j.1 + 1) (Nat.lt_succ_self _) h2.1 hzC
        · simp at hz
  have hout_disj : Disjoint
      (if h1 : 0 < j.1 ∧ w.1 = pairs[j.1].1 then ({pairs[j.1 - 1].2} : Finset _) else ∅)
      (if h2 : j.1 + 1 < pairs.length ∧ w.1 = pairs[j.1].2 then {pairs[j.1 + 1].1} else ∅) := by
    split_ifs with h1 h2
    · rw [Finset.disjoint_singleton]
      intro heq
      have hj_m1 : j.1 - 1 < pairs.length := by omega
      have hmem : pairs[j.1 - 1] ∈ extractPairs J u₁ P₀ u₀ := by
        change pairs[j.1 - 1] ∈ pairs
        exact List.getElem_mem hj_m1
      have hK1 : K.Reachable pairs[j.1 - 1].1 pairs[j.1 - 1].2 :=
        extractPairs_intra J u₁ P₀ u₀ (Reachable.refl u₀) _ hmem
      exact hdisj (j.1 - 1) (j.1 + 1) (by omega) h2.1 (heq ▸ hK1)
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  have hout_card : out.card =
      (if 0 < j.1 ∧ w.1 = pairs[j.1].1 then 1 else 0) +
      (if j.1 + 1 < pairs.length ∧ w.1 = pairs[j.1].2 then 1 else 0) := by
    rw [hout_eq, Finset.card_union_of_disjoint hout_disj]
    congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change B.degree w + _ + _ = J.degree w.1
  omega

lemma block_degrees_and_endpoints {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hdeg_other : ∀ v, v ≠ r → G.degree v = 3)
    (hbr : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u, v))
    (u₀ u₁ : {v : V // v ≠ r})
    (hroot_adj : ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁)
    (hJ_conn : (G.induce {w : V | w ≠ r}).Connected)
    (P₀ : (G.induce {w : V | w ≠ r}).Walk u₀ u₁) (hP₀ : P₀.IsPath)
    (hge2 : 2 ≤ (extractPairs (G.induce {w : V | w ≠ r}) u₁ P₀ u₀).length) :
    let J := G.induce {w : V | w ≠ r}
    let K := J.deleteEdges {e | J.IsBridge e}
    let pairs := extractPairs J u₁ P₀ u₀
    ∀ j : Fin pairs.length,
      let C := {v : {w : V // w ≠ r} | K.Reachable pairs[j.1].1 v}
      let B := J.induce C
      pairs[j.1].1 ≠ pairs[j.1].2 ∧
      B.degree ⟨pairs[j.1].1, Reachable.refl _⟩ = 2 ∧
      B.degree ⟨pairs[j.1].2, extractPairs_intra J u₁ P₀ u₀ (Reachable.refl u₀) pairs[j.1] (List.getElem_mem j.2)⟩ = 2 ∧
      (∀ w : C, w.1 ≠ pairs[j.1].1 → w.1 ≠ pairs[j.1].2 → B.degree w = 3) ∧
      4 ≤ Fintype.card C := by
  intro J K pairs j C B
  change 2 ≤ pairs.length at hge2
  have hJ_deg := J_degrees G r hdeg_other u₀ u₁ hroot_adj
  have hdisj := extractPairs_disjoint G r hbr u₀ u₁ hroot_adj hJ_conn P₀ hP₀
  have hK_intra := extractPairs_intra J u₁ P₀ u₀ (Reachable.refl u₀) pairs[j.1] (List.getElem_mem j.2)
  have hB_br := (block_bridgeless J pairs[j.1].1).2
  have hhead : (pairs[0]'(by omega)).1 = u₀ := by
    rw [← List.head_eq_getElem_zero]
    · exact extractPairs_head_fst J u₁ P₀ u₀ _
    · exact extractPairs_ne_nil _ _ _ _
  have hlast : (pairs[pairs.length - 1]'(by omega)).2 = u₁ := by
    rw [← List.getLast_eq_getElem]
    · exact extractPairs_getLast_snd J u₁ P₀ u₀ _
    · exact extractPairs_ne_nil _ _ _ _
  have hB_deg : ∀ w : C,
      B.degree w + (if 0 < j.1 ∧ w.1 = pairs[j.1].1 then 1 else 0) +
        (if j.1 + 1 < pairs.length ∧ w.1 = pairs[j.1].2 then 1 else 0) = J.degree w.1 :=
    fun w => block_deg_eq G r hbr u₀ u₁ hroot_adj hJ_conn P₀ hP₀ j w
  have h_u0_iff : ∀ w : C, w.1 = u₀ ↔ j.1 = 0 ∧ w.1 = pairs[j.1].1 := by
    intro w
    constructor
    · intro hwu
      have hj0 : j.1 = 0 := by
        by_contra hne
        have hpos : 0 < j.1 := Nat.pos_of_ne_zero hne
        have hK1 : K.Reachable u₀ pairs[j.1].1 := by
          have h := w.2.symm; rwa [hwu] at h
        have hK0 : K.Reachable (pairs[0]'(by omega)).1 pairs[j.1].1 := by
          rwa [hhead]
        exact hdisj 0 j.1 hpos j.2 hK0
      have hw_eq : w.1 = pairs[j.1].1 := by
        calc w.1 = u₀ := hwu
          _ = (pairs[0]'(by omega)).1 := hhead.symm
          _ = pairs[j.1].1 := by congr 2; exact hj0.symm
      exact ⟨hj0, hw_eq⟩
    · rintro ⟨hj0, hw⟩
      calc w.1 = pairs[j.1].1 := hw
        _ = (pairs[0]'(by omega)).1 := by congr 2
        _ = u₀ := hhead
  have h_u1_iff : ∀ w : C, w.1 = u₁ ↔ j.1 + 1 = pairs.length ∧ w.1 = pairs[j.1].2 := by
    intro w
    constructor
    · intro hwu
      have hjlast : j.1 + 1 = pairs.length := by
        by_contra hne
        have hlt : j.1 < pairs.length - 1 := by omega
        have hK_last : K.Reachable (pairs[pairs.length - 1]'(by omega)).1 u₁ := by
          have hmem : pairs[pairs.length - 1]'(by omega) ∈ extractPairs J u₁ P₀ u₀ := by
            change pairs[pairs.length - 1]'(by omega) ∈ pairs
            exact List.getElem_mem _
          have h := extractPairs_intra J u₁ P₀ u₀ (Reachable.refl u₀) _ hmem
          rwa [hlast] at h
        have hK_wj : K.Reachable pairs[j.1].1 u₁ := by
          have h := w.2; rwa [hwu] at h
        have hlast_idx : pairs.length - 1 < pairs.length := by omega
        exact hdisj j.1 (pairs.length - 1) hlt hlast_idx (hK_wj.trans hK_last.symm)
      have hw_eq : w.1 = pairs[j.1].2 := by
        calc w.1 = u₁ := hwu
          _ = (pairs[pairs.length - 1]'(by omega)).2 := hlast.symm
          _ = pairs[j.1].2 := by congr 2; omega
      exact ⟨hjlast, hw_eq⟩
    · rintro ⟨hjlast, hw⟩
      calc w.1 = pairs[j.1].2 := hw
        _ = (pairs[pairs.length - 1]'(by omega)).2 := by congr 2; omega
        _ = u₁ := hlast
  have hne_ab : pairs[j.1].1 ≠ pairs[j.1].2 := by
    intro heq
    let wa : C := ⟨pairs[j.1].1, Reachable.refl _⟩
    have hd_wa := hB_deg wa
    have hJu := hJ_deg wa.1
    change J.degree wa.1 = if wa.1 = u₀ ∨ wa.1 = u₁ then 2 else 3 at hJu
    have hcase_deg : B.degree wa = 1 := by
      by_cases hj0 : j.1 = 0
      · have hj_not_last : j.1 + 1 < pairs.length := by omega
        have hwa_u0 : wa.1 = u₀ := (h_u0_iff wa).mpr ⟨hj0, rfl⟩
        rw [if_pos (Or.inl hwa_u0)] at hJu
        have h1 : (if 0 < j.1 ∧ wa.1 = pairs[j.1].1 then 1 else 0) = 0 := if_neg (by omega)
        have h2 : (if j.1 + 1 < pairs.length ∧ wa.1 = pairs[j.1].2 then 1 else 0) = 1 :=
          if_pos ⟨hj_not_last, heq⟩
        rw [h1, h2, hJu] at hd_wa
        omega
      · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        by_cases hjlast : j.1 + 1 = pairs.length
        · have hwa_u1 : wa.1 = u₁ := (h_u1_iff wa).mpr ⟨hjlast, heq⟩
          rw [if_pos (Or.inr hwa_u1)] at hJu
          have h1 : (if 0 < j.1 ∧ wa.1 = pairs[j.1].1 then 1 else 0) = 1 := if_pos ⟨hj_pos, rfl⟩
          have h2 : (if j.1 + 1 < pairs.length ∧ wa.1 = pairs[j.1].2 then 1 else 0) = 0 :=
            if_neg (by omega)
          rw [h1, h2, hJu] at hd_wa
          omega
        · have hj_lt : j.1 + 1 < pairs.length := by omega
          have hwa_nu0 : wa.1 ≠ u₀ := fun h => hj0 ((h_u0_iff wa).mp h).1
          have hwa_nu1 : wa.1 ≠ u₁ := fun h => hjlast ((h_u1_iff wa).mp h).1
          rw [if_neg (fun h => h.elim hwa_nu0 hwa_nu1)] at hJu
          have h1 : (if 0 < j.1 ∧ wa.1 = pairs[j.1].1 then 1 else 0) = 1 := if_pos ⟨hj_pos, rfl⟩
          have h2 : (if j.1 + 1 < pairs.length ∧ wa.1 = pairs[j.1].2 then 1 else 0) = 1 :=
            if_pos ⟨hj_lt, heq⟩
          rw [h1, h2, hJu] at hd_wa
          change B.degree wa = 1
          omega
    obtain ⟨y, hadj_y, hbr_y⟩ := deg_one_isBridge B hcase_deg
    exact hB_br hadj_y hbr_y
  have hdeg_a : B.degree ⟨pairs[j.1].1, Reachable.refl _⟩ = 2 := by
    let wa : C := ⟨pairs[j.1].1, Reachable.refl _⟩
    have hd_wa := hB_deg wa
    have hJu := hJ_deg wa.1
    change J.degree wa.1 = if wa.1 = u₀ ∨ wa.1 = u₁ then 2 else 3 at hJu
    have h2 : (if j.1 + 1 < pairs.length ∧ wa.1 = pairs[j.1].2 then 1 else 0) = 0 :=
      if_neg (fun h => hne_ab h.2)
    by_cases hj0 : j.1 = 0
    · have hwa_u0 : wa.1 = u₀ := (h_u0_iff wa).mpr ⟨hj0, rfl⟩
      rw [if_pos (Or.inl hwa_u0)] at hJu
      have h1 : (if 0 < j.1 ∧ wa.1 = pairs[j.1].1 then 1 else 0) = 0 := if_neg (by omega)
      rw [h1, h2, hJu] at hd_wa
      change B.degree wa = 2; omega
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hwa_nu0 : wa.1 ≠ u₀ := fun h => hj0 ((h_u0_iff wa).mp h).1
      have hwa_nu1 : wa.1 ≠ u₁ := fun h => hne_ab ((h_u1_iff wa).mp h).2
      rw [if_neg (fun h => h.elim hwa_nu0 hwa_nu1)] at hJu
      have h1 : (if 0 < j.1 ∧ wa.1 = pairs[j.1].1 then 1 else 0) = 1 := if_pos ⟨hj_pos, rfl⟩
      rw [h1, h2, hJu] at hd_wa
      change B.degree wa = 2; omega
  have hdeg_b : B.degree ⟨pairs[j.1].2, hK_intra⟩ = 2 := by
    let wb : C := ⟨pairs[j.1].2, hK_intra⟩
    have hd_wb := hB_deg wb
    have hJu := hJ_deg wb.1
    change J.degree wb.1 = if wb.1 = u₀ ∨ wb.1 = u₁ then 2 else 3 at hJu
    have h1 : (if 0 < j.1 ∧ wb.1 = pairs[j.1].1 then 1 else 0) = 0 :=
      if_neg (fun h => hne_ab.symm h.2)
    by_cases hjlast : j.1 + 1 = pairs.length
    · have hwb_u1 : wb.1 = u₁ := (h_u1_iff wb).mpr ⟨hjlast, rfl⟩
      rw [if_pos (Or.inr hwb_u1)] at hJu
      have h2 : (if j.1 + 1 < pairs.length ∧ wb.1 = pairs[j.1].2 then 1 else 0) = 0 :=
        if_neg (by omega)
      rw [h1, h2, hJu] at hd_wb
      change B.degree wb = 2; omega
    · have hj_lt : j.1 + 1 < pairs.length := by omega
      have hwb_nu0 : wb.1 ≠ u₀ := fun h => hne_ab.symm ((h_u0_iff wb).mp h).2
      have hwb_nu1 : wb.1 ≠ u₁ := fun h => hjlast ((h_u1_iff wb).mp h).1
      rw [if_neg (fun h => h.elim hwb_nu0 hwb_nu1)] at hJu
      have h2 : (if j.1 + 1 < pairs.length ∧ wb.1 = pairs[j.1].2 then 1 else 0) = 1 :=
        if_pos ⟨hj_lt, rfl⟩
      rw [h1, h2, hJu] at hd_wb
      change B.degree wb = 2; omega
  have hdeg_int : ∀ w : C, w.1 ≠ pairs[j.1].1 → w.1 ≠ pairs[j.1].2 → B.degree w = 3 := by
    intro w hwa hwb
    have hd_w := hB_deg w
    have hJu := hJ_deg w.1
    change J.degree w.1 = if w.1 = u₀ ∨ w.1 = u₁ then 2 else 3 at hJu
    have hwnu0 : w.1 ≠ u₀ := fun h => hwa ((h_u0_iff w).mp h).2
    have hwnu1 : w.1 ≠ u₁ := fun h => hwb ((h_u1_iff w).mp h).2
    rw [if_neg (fun h => h.elim hwnu0 hwnu1)] at hJu
    have h1 : (if 0 < j.1 ∧ w.1 = pairs[j.1].1 then 1 else 0) = 0 := if_neg (fun h => hwa h.2)
    have h2 : (if j.1 + 1 < pairs.length ∧ w.1 = pairs[j.1].2 then 1 else 0) = 0 :=
      if_neg (fun h => hwb h.2)
    rw [h1, h2, hJu] at hd_w
    omega
  have hcard4 : 4 ≤ Fintype.card C := by
    by_contra hlt3
    have hle3 : Fintype.card C ≤ 3 := by omega
    by_cases hex : ∃ w : C, w.1 ≠ pairs[j.1].1 ∧ w.1 ≠ pairs[j.1].2
    · obtain ⟨w, hwa, hwb⟩ := hex
      have hlt := B.degree_lt_card_verts w
      rw [hdeg_int w hwa hwb] at hlt
      omega
    · push Not at hex
      have hinj : Function.Injective (fun w : C => if w.1 = pairs[j.1].1 then true else false) := by
        intro w₁ w₂ h
        by_cases h1 : w₁.1 = pairs[j.1].1 <;> by_cases h2 : w₂.1 = pairs[j.1].1
        · exact Subtype.ext (h1.trans h2.symm)
        · simp [h1, h2] at h
        · simp [h1, h2] at h
        · exact Subtype.ext ((hex w₁ h1).trans (hex w₂ h2).symm)
      have hle2 : Fintype.card C ≤ 2 := by
        have h := Fintype.card_le_of_injective _ hinj
        simpa using h
      have hlt := B.degree_lt_card_verts ⟨pairs[j.1].1, Reachable.refl _⟩
      rw [hdeg_a] at hlt
      omega
  exact ⟨hne_ab, hdeg_a, hdeg_b, hdeg_int, hcard4⟩

end Erdos64PartB

namespace Erdos64PartB3

open SimpleGraph
open scoped Classical
open Erdos64PartA (avoidsDyadic)
open Erdos64PartB (cycle_edge_not_isBridge liftWalkAvoid liftWalkAvoid_isPath)

noncomputable def blockWidthDef {V : Type} [Fintype V] (G : SimpleGraph V) (r : V) : ℕ := by
  classical
  let J := G.induce {v : V | v ≠ r}
  let K := J.deleteEdges {e | J.IsBridge e}
  exact Finset.univ.sup (fun v : {w : V // w ≠ r} =>
    (Finset.univ.filter (fun w => K.Reachable v w)).card)

def orderBoundDef (d : ℕ) : ℕ :=
  let types := 2 ^ d
  let carries := 2 * (d + 1) ^ types * (d ^ 2 * types + 2)
  1 + d * types * 2 ^ (2 * 2 ^ carries)

def rootedDef {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : Prop :=
  G.Connected ∧ G.degree r = 2 ∧ (∀ v, v ≠ r → G.degree v = 3) ∧
  ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u, v)

def dyadicDef {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

lemma isCycle_map_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {v : V} :
    ∀ {w : G.Walk v v}, w.IsCycle → (w.map f).IsCycle
  | .nil, h => by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.length_nil] at h
    omega
  | .cons hadj q, h => by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length] at h ⊢
    have hq_path : q.IsPath := by simpa using h.1
    refine ⟨?_, by simpa using h.2⟩
    have hnd : (q.map f).support.Nodup := by
      rw [Walk.support_map]
      exact hq_path.support_nodup.map hf
    simpa using Walk.IsPath.mk' hnd


lemma transport_rooted_blockWidth_nd (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) (hr : rootedDef G r) (hnd : ¬ dyadicDef G) :
    ∃ (H : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel H.Adj)
      (s : Fin (Fintype.card V)),
      rootedDef H s ∧ blockWidthDef H s = blockWidthDef G r ∧ ¬ dyadicDef H := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let H : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
  let s : Fin n := e r
  let f : G →g H := ⟨e, fun {u v} h => by simp [H, h]⟩
  let g : H →g G := ⟨e.symm, fun {u v} h => h⟩
  obtain ⟨hconn, hdeg_r, hdeg_other, hbr⟩ := hr
  have hH_conn : H.Connected := by
    have : Nonempty (Fin n) := ⟨s⟩
    refine ⟨fun u v => ?_⟩
    exact ⟨((hconn.preconnected (e.symm u) (e.symm v)).some.map f).copy
      (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
  have hdeg_eq : ∀ v : Fin n, H.degree v = G.degree (e.symm v) := by
    intro v
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hmap : (H.neighborFinset v).map e.symm.toEmbedding = G.neighborFinset (e.symm v) := by
      ext z
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_neighborFinset, SimpleGraph.comap_adj, H]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz; exact ⟨e z, by simp [hz], e.symm_apply_apply z⟩
    rw [← hmap, Finset.card_map]
  have hH_deg_r : H.degree s = 2 := by
    rw [hdeg_eq s]
    dsimp [s]
    rw [e.symm_apply_apply]
    exact hdeg_r
  have hH_deg_other : ∀ v, v ≠ s → H.degree v = 3 := by
    intro v hv
    rw [hdeg_eq v]
    exact hdeg_other (e.symm v) fun heq => hv (e.symm_apply_eq.mp heq)
  have hH_br : ∀ ⦃u v⦄, H.Adj u v → ¬ H.IsBridge s(u, v) := by
    intro u v hadj hbr_H
    have hadj_G : G.Adj (e.symm u) (e.symm v) := hadj
    have hnb_G : ¬ G.IsBridge s(e.symm u, e.symm v) := hbr hadj_G
    rw [isBridge_iff, not_not] at hnb_G
    obtain ⟨w⟩ := hnb_G
    let f_del : (G.deleteEdges {s(e.symm u, e.symm v)}) →g (H.deleteEdges {s(u, v)}) :=
      ⟨e, fun {x y} h => by
        rw [deleteEdges_adj] at h ⊢
        refine ⟨by simp [H, h.1], fun hm => h.2 ?_⟩
        rw [Set.mem_singleton_iff] at hm ⊢
        rcases Sym2.eq_iff.mp hm with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [← hx, ← hy, e.symm_apply_apply, e.symm_apply_apply]
        · rw [← hx, ← hy, e.symm_apply_apply, e.symm_apply_apply, Sym2.eq_swap]⟩
    have hreach_H : (H.deleteEdges {s(u, v)}).Reachable u v :=
      ⟨(w.map f_del).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
    exact (isBridge_iff.mp hbr_H) hreach_H
  have hH_nd : ¬ dyadicDef H := by
    rintro ⟨k, v, w, hk, hcyc, hlen⟩
    exact hnd ⟨k, e.symm v, w.map g, hk, isCycle_map_of_injective g e.symm.injective hcyc, by simpa using hlen⟩
  have hbw : blockWidthDef H s = blockWidthDef G r := by
    classical
    dsimp [blockWidthDef]
    let JH := H.induce {v : Fin n | v ≠ s}
    let KH := JH.deleteEdges {e | JH.IsBridge e}
    let JG := G.induce {v : V | v ≠ r}
    let KG := JG.deleteEdges {e | JG.IsBridge e}
    let eJ : {v : Fin n // v ≠ s} ≃ {v : V // v ≠ r} :=
      { toFun := fun x => ⟨e.symm x.1, fun h => x.2 (e.symm_apply_eq.mp h)⟩
        invFun := fun y => ⟨e y.1, fun h => y.2 (e.injective h)⟩
        left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
        right_inv := fun y => Subtype.ext (e.symm_apply_apply y.1) }
    have hJ_adj : ∀ x y, JH.Adj x y ↔ JG.Adj (eJ x) (eJ y) := fun _ _ => Iff.rfl
    let phi : JH →g JG := ⟨eJ, fun {x y} h => (hJ_adj x y).mp h⟩
    let psi : JG →g JH := ⟨eJ.symm, fun {x y} h => (hJ_adj (eJ.symm x) (eJ.symm y)).mpr (by simpa using h)⟩
    have hbr_iff : ∀ x y, JH.IsBridge s(x, y) ↔ JG.IsBridge s(eJ x, eJ y) := by
      intro x y
      simp only [isBridge_iff, not_iff_not]
      constructor
      · rintro ⟨w⟩
        let phi_d : (JH.deleteEdges {s(x, y)}) →g (JG.deleteEdges {s(eJ x, eJ y)}) :=
          ⟨eJ, fun {u v} h => by
            rw [deleteEdges_adj] at h ⊢
            refine ⟨(hJ_adj u v).mp h.1, fun hm => h.2 ?_⟩
            rw [Set.mem_singleton_iff] at hm ⊢
            rcases Sym2.eq_iff.mp hm with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · rw [eJ.injective hu, eJ.injective hv]
            · rw [eJ.injective hu, eJ.injective hv, Sym2.eq_swap]⟩
        exact ⟨w.map phi_d⟩
      · rintro ⟨w⟩
        let psi_d : (JG.deleteEdges {s(eJ x, eJ y)}) →g (JH.deleteEdges {s(x, y)}) :=
          ⟨eJ.symm, fun {u v} h => by
            rw [deleteEdges_adj] at h ⊢
            refine ⟨(hJ_adj _ _).mpr (by simpa using h.1), fun hm => h.2 ?_⟩
            rw [Set.mem_singleton_iff] at hm ⊢
            rcases Sym2.eq_iff.mp hm with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have hu' : u = eJ x := (eJ.symm_apply_eq.mp hu)
              have hv' : v = eJ y := (eJ.symm_apply_eq.mp hv)
              subst hu'; subst hv'; rfl
            · have hu' : u = eJ y := (eJ.symm_apply_eq.mp hu)
              have hv' : v = eJ x := (eJ.symm_apply_eq.mp hv)
              subst hu'; subst hv'; exact Sym2.eq_swap⟩
        exact ⟨(w.map psi_d).copy (eJ.symm_apply_apply x) (eJ.symm_apply_apply y)⟩
    have hK_adj : ∀ x y, KH.Adj x y ↔ KG.Adj (eJ x) (eJ y) := by
      intro x y
      simp only [KH, KG, deleteEdges_adj, Set.mem_ofPred_eq]
      rw [hJ_adj x y, hbr_iff x y]
    have hK_reach : ∀ x y, KH.Reachable x y ↔ KG.Reachable (eJ x) (eJ y) := by
      intro x y
      constructor
      · rintro ⟨w⟩
        exact ⟨w.map ⟨eJ, fun {u v} h => (hK_adj u v).mp h⟩⟩
      · rintro ⟨w⟩
        exact ⟨(w.map ⟨eJ.symm, fun {u v} h =>
          (hK_adj (eJ.symm u) (eJ.symm v)).mpr (by simpa using h)⟩).copy
          (eJ.symm_apply_apply x) (eJ.symm_apply_apply y)⟩
    have hcard_eq : ∀ x : {v : Fin n // v ≠ s},
        (Finset.univ.filter (fun w => KH.Reachable x w)).card =
        (Finset.univ.filter (fun w => KG.Reachable (eJ x) w)).card := by
      intro x
      have hmap : (Finset.univ.filter (fun w => KH.Reachable x w)).map eJ.toEmbedding =
          Finset.univ.filter (fun w => KG.Reachable (eJ x) w) := by
        ext z
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact (hK_reach x w).mp hw
        · intro hz
          exact ⟨eJ.symm z, (hK_reach x (eJ.symm z)).mpr (by simpa using hz), eJ.apply_symm_apply z⟩
      rw [← hmap, Finset.card_map]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun x _ => ?_
      have hx : (Finset.univ.filter (fun w => KH.Reachable x w)).card =
          (Finset.univ.filter (fun w => KG.Reachable (eJ x) w)).card := hcard_eq x
      have hsup := Finset.le_sup (f := fun v => (Finset.univ.filter (fun w => KG.Reachable v w)).card)
        (Finset.mem_univ (eJ x))
      rw [← hx] at hsup
      convert hsup
    · refine Finset.sup_le fun y _ => ?_
      have hy : (Finset.univ.filter (fun w => KG.Reachable y w)).card =
          (Finset.univ.filter (fun w => KH.Reachable (eJ.symm y) w)).card := by
        have := hcard_eq (eJ.symm y)
        simpa using this.symm
      have hsup := Finset.le_sup (f := fun v => (Finset.univ.filter (fun w => KH.Reachable v w)).card)
        (Finset.mem_univ (eJ.symm y))
      rw [← hy] at hsup
      convert hsup
  exact ⟨H, inferInstance, s, ⟨hH_conn, hH_deg_r, hH_deg_other, hH_br⟩, hbw, hH_nd⟩

lemma append_cons_isPath {V : Type*} {G : SimpleGraph V} {x y z w : V}
    (p : G.Walk x y) (hp : p.IsPath) (hadj : G.Adj y z) (q : G.Walk z w) (hq : q.IsPath)
    (hdisj : ∀ u ∈ p.support, u ∉ q.support) :
    (p.append (Walk.cons hadj q)).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append]
  have htail : (Walk.cons hadj q).support.tail = q.support := rfl
  rw [htail, List.nodup_append]
  exact ⟨hp.support_nodup, hq.support_nodup, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩

lemma cycle_from_root_path {V : Type*} {G : SimpleGraph V} {r u₀ u₁ : V}
    (hru0 : G.Adj r u₀) (hru1 : G.Adj u₁ r)
    (p : G.Walk u₀ u₁) (hp : p.IsPath) (hnmem : r ∉ p.support)
    (hlen : 2 ≤ p.length + 1) :
    (Walk.cons hru0 (p.append (Walk.cons hru1 Walk.nil))).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, ?_⟩
  · simpa using append_cons_isPath p hp hru1 Walk.nil Walk.IsPath.nil fun u hu1 hu2 => by
      simp only [Walk.support_nil, List.mem_singleton] at hu2
      subst hu2
      exact hnmem hu1
  · simp only [Walk.length_cons, Walk.length_append, Walk.length_nil]
    omega

def rewireAdj {m' : ℕ} {C : Fin m' → Type} (B : ∀ k, SimpleGraph (C k))
    (a b : ∀ k, C k) (u v : Option (Σ k : Fin m', C k)) : Prop :=
  match u, v with
  | none, none => False
  | none, some ⟨k, x⟩ => (k.1 = 0 ∧ x = a k) ∨ (k.1 + 1 = m' ∧ x = b k)
  | some ⟨k, x⟩, none => (k.1 = 0 ∧ x = a k) ∨ (k.1 + 1 = m' ∧ x = b k)
  | some ⟨k₁, x₁⟩, some ⟨k₂, x₂⟩ =>
    (∃ h : k₁ = k₂, (B k₂).Adj (h ▸ x₁) x₂) ∨
    (k₁.1 + 1 = k₂.1 ∧ x₁ = b k₁ ∧ x₂ = a k₂) ∨
    (k₂.1 + 1 = k₁.1 ∧ x₂ = b k₂ ∧ x₁ = a k₁)

def rewireGraph {m' : ℕ} {C : Fin m' → Type} (B : ∀ k, SimpleGraph (C k))
    (a b : ∀ k, C k) : SimpleGraph (Option (Σ k : Fin m', C k)) where
  Adj := rewireAdj B a b
  symm := ⟨by
    rintro (_ | ⟨k₁, x₁⟩) (_ | ⟨k₂, x₂⟩) h
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, hadj⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨rfl, hadj.symm⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨by
    rintro (_ | ⟨k, x⟩) h
    · exact h
    · rcases h with ⟨h, hadj⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (B k).ne_of_adj hadj rfl
      · omega
      · omega⟩

lemma rewire_ring_walk {m' : ℕ} (hm' : 1 ≤ m') {C : Fin m' → Type}
    (B : ∀ k, SimpleGraph (C k)) (a b : ∀ k, C k)
    (hconn : ∀ k, (B k).Connected) :
    ∀ (n : ℕ) (hn : n < m'),
      ∃ w : (rewireGraph B a b).Walk
          (some ⟨⟨0, hm'⟩, a ⟨0, hm'⟩⟩) (some ⟨⟨n, hn⟩, b ⟨n, hn⟩⟩),
        w.IsPath ∧
        (∀ u ∈ w.support, ∃ (k : Fin m') (x : C k), u = some ⟨k, x⟩ ∧ k.1 ≤ n) ∧
        (∀ (i : ℕ) (hi : i + 1 < n + 1),
          s(some ⟨⟨i, by omega⟩, b ⟨i, by omega⟩⟩,
            some ⟨⟨i + 1, by omega⟩, a ⟨i + 1, by omega⟩⟩) ∈ w.edges) := by
  intro n
  induction n with
  | zero =>
    intro hn
    let k0 : Fin m' := ⟨0, hm'⟩
    have hp := ((hconn k0).preconnected (a k0) (b k0)).some.toPath
    let f : (B k0) →g rewireGraph B a b :=
      ⟨fun x => some ⟨k0, x⟩, fun {x y} h => Or.inl ⟨rfl, h⟩⟩
    have hf_inj : Function.Injective f := fun x y h => by
      injection h with h'; exact eq_of_heq (Sigma.ext_iff.mp h').2
    refine ⟨hp.1.map f, Walk.IsPath.mk' ?_, ?_, fun i hi => by omega⟩
    · rw [Walk.support_map]; exact hp.2.support_nodup.map hf_inj
    · intro u hu
      rw [Walk.support_map, List.mem_map] at hu
      obtain ⟨x, _, rfl⟩ := hu
      exact ⟨k0, x, rfl, le_rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨w₁, hw₁_path, hw₁_sup, hw₁_edges⟩ := ih (by omega)
    let kn : Fin m' := ⟨n, by omega⟩
    let kn1 : Fin m' := ⟨n + 1, hn⟩
    have hp := ((hconn kn1).preconnected (a kn1) (b kn1)).some.toPath
    let f : (B kn1) →g rewireGraph B a b :=
      ⟨fun x => some ⟨kn1, x⟩, fun {x y} h => Or.inl ⟨rfl, h⟩⟩
    have hf_inj : Function.Injective f := fun x y h => by
      injection h with h'; exact eq_of_heq (Sigma.ext_iff.mp h').2
    let w₂ : (rewireGraph B a b).Walk (some ⟨kn1, a kn1⟩) (some ⟨kn1, b kn1⟩) := hp.1.map f
    have hw₂_path : w₂.IsPath := Walk.IsPath.mk' (by rw [Walk.support_map]; exact hp.2.support_nodup.map hf_inj)
    have hadj_br : (rewireGraph B a b).Adj (some ⟨kn, b kn⟩) (some ⟨kn1, a kn1⟩) :=
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    have hdisj : ∀ u ∈ w₁.support, u ∉ w₂.support := by
      intro u hu1 hu2
      obtain ⟨k₁, x₁, rfl, hk₁⟩ := hw₁_sup u hu1
      rw [Walk.support_map, List.mem_map] at hu2
      obtain ⟨x₂, _, heq⟩ := hu2
      injection heq with hsig
      have hkeq : k₁ = kn1 := (Sigma.ext_iff.mp hsig).1.symm
      have : k₁.1 = n + 1 := congrArg Fin.val hkeq
      omega
    refine ⟨w₁.append (Walk.cons hadj_br w₂), append_cons_isPath w₁ hw₁_path hadj_br w₂ hw₂_path hdisj, ?_, ?_⟩
    · intro u hu
      rw [Walk.support_append] at hu
      rcases List.mem_append.mp hu with hu1 | hu2
      · obtain ⟨k, x, rfl, hk⟩ := hw₁_sup u hu1
        exact ⟨k, x, rfl, by omega⟩
      · have hu2' : u ∈ w₂.support := hu2
        rw [Walk.support_map, List.mem_map] at hu2'
        obtain ⟨x, _, rfl⟩ := hu2'
        exact ⟨kn1, x, rfl, le_rfl⟩
    · intro i hi
      rw [Walk.edges_append]
      by_cases hi_lt : i + 1 < n + 1
      · exact List.mem_append_left _ (hw₁_edges i hi_lt)
      · have hi_eq : i = n := by omega
        subst hi_eq
        refine List.mem_append_right _ ?_
        simp only [Walk.edges_cons, List.mem_cons]
        left; rfl

def rewireBlk {m' : ℕ} {C : Fin m' → Type} :
    {w : Option (Σ k : Fin m', C k) // w ≠ none} → Fin m'
  | ⟨none, h⟩ => absurd rfl h
  | ⟨some ⟨k, _⟩, _⟩ => k

def rewireV {m' : ℕ} {C : Fin m' → Type} (k : Fin m') (x : C k) :
    {w : Option (Σ j : Fin m', C j) // w ≠ none} :=
  ⟨some ⟨k, x⟩, by simp⟩

lemma rewireV_inj {m' : ℕ} {C : Fin m' → Type} (k : Fin m') :
    Function.Injective (rewireV (C := C) k) := by
  intro x y h
  have h1 := congrArg (fun t => t.1) h
  simp only [rewireV, Option.some.injEq] at h1
  exact eq_of_heq (Sigma.ext_iff.mp h1).2

lemma rewireV_congr {m' : ℕ} {C : Fin m' → Type} (f : ∀ k : Fin m', C k)
    {k₁ k₂ : Fin m'} (h : k₁ = k₂) : rewireV k₁ (f k₁) = rewireV k₂ (f k₂) := by
  subst h; rfl

lemma rewire_adj_step {m' : ℕ} {C : Fin m' → Type} (B : ∀ k, SimpleGraph (C k))
    (a b : ∀ k, C k) {u v : {w : Option (Σ k : Fin m', C k) // w ≠ none}}
    (hadj : ((rewireGraph B a b).induce {w | w ≠ none}).Adj u v) :
    (∃ (k : Fin m') (x y : C k), u = rewireV k x ∧ v = rewireV k y ∧ (B k).Adj x y) ∨
    (∃ (h1 : (rewireBlk u).1 + 1 < m'),
      u = rewireV (rewireBlk u) (b (rewireBlk u)) ∧
      v = rewireV ⟨(rewireBlk u).1 + 1, h1⟩ (a ⟨(rewireBlk u).1 + 1, h1⟩)) ∨
    (∃ (h1 : (rewireBlk v).1 + 1 < m'),
      v = rewireV (rewireBlk v) (b (rewireBlk v)) ∧
      u = rewireV ⟨(rewireBlk v).1 + 1, h1⟩ (a ⟨(rewireBlk v).1 + 1, h1⟩)) := by
  rcases u with ⟨_ | ⟨k₁, x₁⟩, hu⟩
  · exact absurd rfl hu
  rcases v with ⟨_ | ⟨k₂, x₂⟩, hv⟩
  · exact absurd rfl hv
  rcases hadj with ⟨rfl, hadjB⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
  · exact Or.inl ⟨k₁, x₁, x₂, rfl, rfl, hadjB⟩
  · have hk1_lt : (rewireBlk ⟨some ⟨k₁, b k₁⟩, hu⟩).1 + 1 < m' := by
      simpa [rewireBlk] using h1.symm ▸ k₂.2
    refine Or.inr (Or.inl ⟨hk1_lt, rfl, ?_⟩)
    exact rewireV_congr a (Fin.ext h1.symm)
  · have hk2_lt : (rewireBlk ⟨some ⟨k₂, b k₂⟩, hv⟩).1 + 1 < m' := by
      simpa [rewireBlk] using h1.symm ▸ k₁.2
    refine Or.inr (Or.inr ⟨hk2_lt, rfl, ?_⟩)
    exact rewireV_congr a (Fin.ext h1.symm)

lemma rewire_walk_cross {m' : ℕ} {C : Fin m' → Type} (B : ∀ k, SimpleGraph (C k))
    (a b : ∀ k, C k) (k : ℕ) (hk : k < m') :
    ∀ {u v : {w : Option (Σ j : Fin m', C j) // w ≠ none}}
      (p : ((rewireGraph B a b).induce {w | w ≠ none}).Walk u v),
      (rewireBlk u).1 ≤ k → k < (rewireBlk v).1 →
      rewireV ⟨k, hk⟩ (b ⟨k, hk⟩) ∈ p.support := by
  intro u v p hu hv
  induction p with
  | nil => omega
  | @cons u z v hadj q ih =>
    by_cases hz : (rewireBlk z).1 ≤ k
    · rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ (ih hz hv)
    · have hk_z : k < (rewireBlk z).1 := by omega
      rcases rewire_adj_step B a b hadj with ⟨k₀, x, y, rfl, rfl, _⟩ | ⟨h1, hu_eq, hz_eq⟩ | ⟨h1, hz_eq, hu_eq⟩
      · simp [rewireBlk, rewireV] at hu hk_z; omega
      · have hku : (rewireBlk u).1 = k := by
          have hz_blk : (rewireBlk z).1 = (rewireBlk u).1 + 1 := by rw [hz_eq]; rfl
          omega
        have hu_k : u = rewireV ⟨k, hk⟩ (b ⟨k, hk⟩) :=
          hu_eq.trans (rewireV_congr b (Fin.ext hku))
        subst hu_k
        exact Walk.start_mem_support _
      · have : (rewireBlk u).1 = (rewireBlk z).1 + 1 := by rw [hu_eq]; rfl
        omega

lemma rewire_walk_stay_le {m' : ℕ} {C : Fin m' → Type} (B : ∀ k, SimpleGraph (C k))
    (a b : ∀ k, C k) (k : ℕ) (hk : k < m')
    {u v : {w : Option (Σ j : Fin m', C j) // w ≠ none}}
    (p : ((rewireGraph B a b).induce {w | w ≠ none}).Walk u v)
    (hnb : rewireV ⟨k, hk⟩ (b ⟨k, hk⟩) ∉ p.support)
    (hu : (rewireBlk u).1 ≤ k) :
    ∀ w ∈ p.support, (rewireBlk w).1 ≤ k := by
  intro w hw
  by_contra hgt
  have hlt : k < (rewireBlk w).1 := by omega
  have hmem := rewire_walk_cross B a b k hk (p.takeUntil w hw) hu hlt
  exact hnb (Walk.support_takeUntil_subset_support p hw hmem)

lemma rewire_walk_stay_gt {m' : ℕ} {C : Fin m' → Type} (B : ∀ k, SimpleGraph (C k))
    (a b : ∀ k, C k) (k : ℕ) (hk : k < m')
    {u v : {w : Option (Σ j : Fin m', C j) // w ≠ none}}
    (p : ((rewireGraph B a b).induce {w | w ≠ none}).Walk u v)
    (hnb : rewireV ⟨k, hk⟩ (b ⟨k, hk⟩) ∉ p.support)
    (hu : k < (rewireBlk u).1) :
    ∀ w ∈ p.support, k < (rewireBlk w).1 := by
  intro w hw
  by_contra hle
  have hwle : (rewireBlk w).1 ≤ k := by omega
  have hmem := rewire_walk_cross B a b k hk (p.takeUntil w hw).reverse hwle hu
  rw [Walk.support_reverse, List.mem_reverse] at hmem
  exact hnb (Walk.support_takeUntil_subset_support p hw hmem)

lemma walk_pos_cases {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (hpos : 0 < w.length) :
    ∃ (z : V) (hadj : G.Adj u z) (q : G.Walk z v), w = Walk.cons hadj q := by
  cases w with
  | nil => simp at hpos
  | cons hadj q => exact ⟨_, hadj, q, rfl⟩

lemma walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    (w : G.Walk u v) : 0 < w.length := by
  cases w with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

lemma rewire_lift_block_path {m' : ℕ} {C : Fin m' → Type} (B : ∀ k, SimpleGraph (C k))
    (a b : ∀ k, C k) (k : Fin m') {x y : C k}
    (p : ((rewireGraph B a b).induce {w | w ≠ none}).Walk (rewireV k x) (rewireV k y))
    (hp : p.IsPath) (hstay : ∀ w ∈ p.support, rewireBlk w = k) :
    ∃ q : (B k).Walk x y, q.IsPath ∧ q.length = p.length := by
  have haux : ∀ {u v : {w : Option (Σ j : Fin m', C j) // w ≠ none}}
      (p : ((rewireGraph B a b).induce {w | w ≠ none}).Walk u v),
      rewireBlk u = k → rewireBlk v = k →
      (∀ w ∈ p.support, rewireBlk w = k) →
      ∃ (x' y' : C k) (hx : u = rewireV k x') (hy : v = rewireV k y')
        (q : (B k).Walk x' y'), q.length = p.length ∧
        q.support.map (rewireV k) = p.support := by
    intro u v p hu hv hstay
    revert hu hv hstay
    induction p with
    | @nil u =>
      intro hu _ _
      rcases u with ⟨_ | ⟨ku, xu⟩, hnu⟩
      · exact absurd rfl hnu
      change ku = k at hu
      subst hu
      exact ⟨xu, xu, rfl, rfl, Walk.nil, rfl, by simp [rewireV]⟩
    | @cons u z v hadj r ih =>
      intro hu hv hstay
      have hz : rewireBlk z = k := hstay z (by simp)
      obtain ⟨xz, y', hz_eq, hv_eq, q, hlen, hsup⟩ :=
        ih hz hv fun w hw => hstay w (by simp [hw])
      rcases u with ⟨_ | ⟨ku, xu⟩, hnu⟩
      · exact absurd rfl hnu
      change ku = k at hu
      subst hu
      have hadjB : (B ku).Adj xu xz := by
        rcases rewire_adj_step B a b hadj with ⟨k₀, x₀, y₀, hu0, hz0, hB⟩ | ⟨h1, hu0, hz0⟩ | ⟨h1, hz0, hu0⟩
        · have hk0 : k₀ = ku := by
            have := congrArg rewireBlk hu0
            simpa [rewireBlk, rewireV] using this.symm
          subst hk0
          have hx_eq : xu = x₀ := rewireV_inj k₀ hu0
          have hy_eq : xz = y₀ := rewireV_inj k₀ (hz_eq.symm.trans hz0)
          rw [hx_eq, hy_eq]; exact hB
        · exfalso
          have h_zblk : (rewireBlk z).1 = ku.1 + 1 :=
            (congrArg (fun t => (rewireBlk t).1) hz0).trans rfl
          have hzk : (rewireBlk z).1 = ku.1 := congrArg Fin.val hz
          omega
        · exfalso
          have h_ublk : ku.1 = (rewireBlk z).1 + 1 :=
            (congrArg (fun t => (rewireBlk t).1) hu0).trans rfl
          have hzk : (rewireBlk z).1 = ku.1 := congrArg Fin.val hz
          omega
      exact ⟨xu, y', rfl, hv_eq, Walk.cons hadjB q, by simp [hlen], by simp [rewireV, hsup]⟩
  obtain ⟨x', y', hx, hy, q, hlen, hsup⟩ := haux p rfl rfl hstay
  have hx_eq : x' = x := (rewireV_inj k hx).symm
  have hy_eq : y' = y := (rewireV_inj k hy).symm
  subst hx_eq; subst hy_eq
  have hnd : (q.support.map (rewireV k)).Nodup := by
    rw [hsup]; exact hp.support_nodup
  exact ⟨q, Walk.IsPath.mk' (List.Nodup.of_map _ hnd), hlen⟩

lemma rewire_split_chain {m' : ℕ} (hm' : 1 ≤ m') {C : Fin m' → Type}
    (B : ∀ k, SimpleGraph (C k)) (a b : ∀ k, C k)
    (hab : ∀ k, a k ≠ b k) :
    ∀ (n : ℕ) (hn : n < m')
      (p : ((rewireGraph B a b).induce {w | w ≠ none}).Walk
        (rewireV ⟨0, hm'⟩ (a ⟨0, hm'⟩)) (rewireV ⟨n, hn⟩ (b ⟨n, hn⟩))),
      p.IsPath → (∀ w ∈ p.support, (rewireBlk w).1 ≤ n) →
      ∃ q : ∀ i : Fin (n + 1), (B ⟨i.1, by omega⟩).Walk (a ⟨i.1, by omega⟩) (b ⟨i.1, by omega⟩),
        (∀ i, (q i).IsPath) ∧ p.length = n + ∑ i : Fin (n + 1), (q i).length := by
  intro n
  induction n with
  | zero =>
    intro hn p hp hstay
    have hstay0 : ∀ w ∈ p.support, rewireBlk w = ⟨0, hm'⟩ := fun w hw =>
      Fin.ext (Nat.le_zero.mp (hstay w hw))
    obtain ⟨q₀, hq₀_path, hq₀_len⟩ := rewire_lift_block_path B a b ⟨0, hm'⟩ p hp hstay0
    let qfun : ∀ i : Fin 1, (B ⟨i.1, by omega⟩).Walk (a ⟨i.1, by omega⟩) (b ⟨i.1, by omega⟩) :=
      fun i =>
        have hi0 : i.1 = 0 := congrArg Fin.val (Fin.eq_zero i)
        have hfin : (⟨0, hm'⟩ : Fin m') = ⟨i.1, by omega⟩ := Fin.ext hi0.symm
        hfin ▸ q₀
    refine ⟨qfun, fun i => ?_, ?_⟩
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      exact hq₀_path
    · rw [Fin.sum_univ_one]
      have h0len : (qfun 0).length = q₀.length := rfl
      omega
  | succ n ih =>
    intro hn p hp hstay
    let kn : Fin m' := ⟨n, by omega⟩
    let kn1 : Fin m' := ⟨n + 1, hn⟩
    let vB := rewireV kn (b kn)
    let vA := rewireV kn1 (a kn1)
    have hvB_mem : vB ∈ p.support :=
      rewire_walk_cross B a b n (by omega) p (by simp [rewireBlk, rewireV]) (by simp [rewireBlk, rewireV])
    let p₁ := p.takeUntil vB hvB_mem
    let p₂ := p.dropUntil vB hvB_mem
    have hp₁ : p₁.IsPath := hp.takeUntil hvB_mem
    have hp₂ : p₂.IsPath := hp.dropUntil hvB_mem
    have hlen_split : p₁.length + p₂.length = p.length := by
      have := congrArg Walk.length (Walk.take_spec p hvB_mem)
      rw [Walk.length_append] at this
      exact this
    have hp₁_pos : 0 < p₁.length := by
      have hne : rewireV ⟨0, hm'⟩ (a ⟨0, hm'⟩) ≠ vB := by
        intro heq
        by_cases hn0 : n = 0
        · subst hn0; exact hab ⟨0, hm'⟩ (rewireV_inj ⟨0, hm'⟩ heq)
        · have h_eq : (0 : ℕ) = n := by
            simpa [vB, kn, rewireBlk, rewireV] using congrArg (fun t => (rewireBlk t).1) heq
          omega
      exact walk_length_pos_of_ne hne p₁
    have hp₁_stay : ∀ w ∈ p₁.support, (rewireBlk w).1 ≤ n := by
      obtain ⟨z, hadj, q₁, hrev⟩ := walk_pos_cases p₁.reverse (by rw [Walk.length_reverse]; exact hp₁_pos)
      have hnb : vB ∉ q₁.support := by
        have hnd := hp₁.reverse.support_nodup
        rw [hrev, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hkn_val : kn.1 = n := rfl
      have hz_le : (rewireBlk z).1 ≤ n := by
        rcases rewire_adj_step B a b hadj with ⟨_, _, _, hvB_eq, hz_eq, _⟩ | ⟨_, _, hz_eq⟩ | ⟨_, hz_eq, hvB_eq⟩
        · have : rewireBlk z = rewireBlk vB := by rw [hz_eq, hvB_eq]; rfl
          rw [this]; simp [vB, rewireBlk, rewireV, kn]
        · exfalso
          have hz_blk : (rewireBlk z).1 = n + 1 := by
            rw [hz_eq]; simp [vB, rewireBlk, rewireV, hkn_val]
          have hcross := rewire_walk_cross B a b n (by omega) q₁.reverse
            (by simp [rewireBlk, rewireV]) (by rw [hz_blk]; omega)
          rw [Walk.support_reverse, List.mem_reverse] at hcross
          exact hnb hcross
        · have : (rewireBlk z).1 + 1 = (rewireBlk vB).1 :=
            (congrArg (fun t => (rewireBlk t).1) hvB_eq).symm
          have hvB_n : (rewireBlk vB).1 = n := rfl
          omega
      have hq₁_stay := rewire_walk_stay_le B a b n (by omega) q₁ hnb hz_le
      intro w hw
      have hw_rev : w ∈ p₁.reverse.support := by rw [Walk.support_reverse, List.mem_reverse]; exact hw
      rw [hrev, Walk.support_cons, List.mem_cons] at hw_rev
      rcases hw_rev with rfl | hw_q
      · simp [vB, rewireBlk, rewireV, kn]
      · exact hq₁_stay w hw_q
    have hp₂_pos : 0 < p₂.length := by
      have hne : vB ≠ rewireV kn1 (b kn1) := by
        intro heq
        have := congrArg (fun t => (rewireBlk t).1) heq
        simp [vB, rewireBlk, rewireV, kn, kn1] at this
      exact walk_length_pos_of_ne hne p₂
    have hp₂_split : ∃ (hadj₂ : ((rewireGraph B a b).induce {w | w ≠ none}).Adj vB vA)
        (p₃ : ((rewireGraph B a b).induce {w | w ≠ none}).Walk vA (rewireV kn1 (b kn1))),
        p₃.IsPath ∧ p₂.length = 1 + p₃.length ∧ (∀ w ∈ p₃.support, rewireBlk w = kn1) := by
      obtain ⟨z', hadj₂, p₃, hp₂_case⟩ := walk_pos_cases p₂ hp₂_pos
      have hnd2 := hp₂.support_nodup
      rw [hp₂_case, Walk.support_cons, List.nodup_cons] at hnd2
      have hnb3 : vB ∉ p₃.support := hnd2.1
      have hp₃ : p₃.IsPath := Walk.IsPath.mk' hnd2.2
      have hz'_eq : z' = vA := by
        have hkn_val : kn.1 = n := rfl
        rcases rewire_adj_step B a b hadj₂ with ⟨_, _, _, hvB_eq, hz_eq, _⟩ | ⟨h1, _, hz_eq⟩ | ⟨_, hz_eq, hvB_eq⟩
        · exfalso
          have hz_blk : (rewireBlk z').1 ≤ n := by
            have : rewireBlk z' = rewireBlk vB := by rw [hz_eq, hvB_eq]; rfl
            rw [this]; simp [vB, rewireBlk, rewireV, kn]
          have hcross := rewire_walk_cross B a b n (by omega) p₃ hz_blk (by simp [rewireBlk, rewireV])
          exact hnb3 hcross
        · rw [hz_eq]
          exact rewireV_congr a (Fin.ext (by simp [vB, rewireBlk, rewireV, hkn_val, kn1]))
        · exfalso
          have hz_blk : (rewireBlk z').1 ≤ n := by
            have hvB_n : (rewireBlk vB).1 = n := rfl
            have hz_p1 : (rewireBlk z').1 + 1 = (rewireBlk vB).1 :=
              (congrArg (fun t => (rewireBlk t).1) hvB_eq).symm
            omega
          have hcross := rewire_walk_cross B a b n (by omega) p₃ hz_blk (by simp [rewireBlk, rewireV])
          exact hnb3 hcross
      subst hz'_eq
      refine ⟨hadj₂, p₃, hp₃, ?_, fun w hw => ?_⟩
      · have hlen2 : p₂.length = (Walk.cons hadj₂ p₃).length := congrArg Walk.length hp₂_case
        rw [Walk.length_cons] at hlen2; omega
      · have hw_p2 : w ∈ p₂.support := by
          rw [hp₂_case, Walk.support_cons]
          exact List.mem_cons_of_mem _ hw
        have hw_p : w ∈ p.support := Walk.support_dropUntil_subset_support p hvB_mem hw_p2
        have hle := hstay w hw_p
        have hgt := rewire_walk_stay_gt B a b n (by omega) p₃ hnb3 (by simp [vA, rewireBlk, rewireV, kn1]) w hw
        have hkn1_val : kn1.1 = n + 1 := rfl
        exact Fin.ext (by rw [hkn1_val]; omega)
    obtain ⟨_, p₃, hp₃, hp₂_len, hp₃_stay⟩ := hp₂_split
    obtain ⟨q_prev, hq_prev_path, hp₁_len⟩ := ih (by omega) p₁ hp₁ hp₁_stay
    obtain ⟨q_last, hq_last_path, hp₃_len⟩ := rewire_lift_block_path B a b kn1 p₃ hp₃ hp₃_stay
    let qfun : ∀ i : Fin (n + 2), (B ⟨i.1, by omega⟩).Walk (a ⟨i.1, by omega⟩) (b ⟨i.1, by omega⟩) :=
      fun i =>
        if hi : i.1 < n + 1 then q_prev ⟨i.1, hi⟩
        else
          have hfin : kn1 = ⟨i.1, by omega⟩ := Fin.ext (by simp [kn1]; omega)
          hfin ▸ q_last
    have hcast_path : ∀ {j₁ j₂ : Fin m'} (h : j₁ = j₂) (q : (B j₁).Walk (a j₁) (b j₁)),
        q.IsPath → (h ▸ q).IsPath := by
      intro j₁ j₂ h q hq; subst h; exact hq
    refine ⟨qfun, fun i => ?_, ?_⟩
    · dsimp [qfun]
      split_ifs with hi
      · exact hq_prev_path ⟨i.1, hi⟩
      · exact hcast_path _ q_last hq_last_path
    · rw [Fin.sum_univ_castSucc]
      have hsum_prev : (∑ i : Fin (n + 1), (qfun i.castSucc).length) =
          ∑ i : Fin (n + 1), (q_prev i).length := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [qfun]
        simp only [dif_pos i.2]
      have hlast_eq : (qfun (Fin.last (n + 1))).length = q_last.length := by
        dsimp [qfun]
        have hnot : ¬ (n + 1 < n + 1) := Nat.lt_irrefl _
        rw [dif_neg hnot]
      rw [hsum_prev, hlast_eq]
      omega

lemma rewire_inter_isBridge {m' : ℕ} {C : Fin m' → Type} (B : ∀ k, SimpleGraph (C k))
    (a b : ∀ k, C k) (k : ℕ) (hk : k + 1 < m') :
    ((rewireGraph B a b).induce {v | v ≠ none}).IsBridge
      s(rewireV ⟨k, by omega⟩ (b ⟨k, by omega⟩), rewireV ⟨k + 1, hk⟩ (a ⟨k + 1, hk⟩)) := by
  let J := (rewireGraph B a b).induce {v | v ≠ none}
  rw [isBridge_iff]
  rintro ⟨w⟩
  have hstay : ∀ z ∈ w.support, (rewireBlk z).1 ≤ k := by
    intro z hz
    suffices h : ∀ {u v : {w : Option (Σ j : Fin m', C j) // w ≠ none}}
        (p : (J.deleteEdges {s(rewireV ⟨k, by omega⟩ (b ⟨k, by omega⟩),
          rewireV ⟨k + 1, hk⟩ (a ⟨k + 1, hk⟩))}).Walk u v),
        (rewireBlk u).1 ≤ k → (rewireBlk v).1 ≤ k by
      exact h (w.takeUntil z hz) (by simp [rewireBlk, rewireV])
    intro u v p hu
    induction p with
    | nil => exact hu
    | @cons u y v hadj q ih =>
      apply ih
      rw [deleteEdges_adj] at hadj
      rcases rewire_adj_step B a b hadj.1 with ⟨k₀, x₀, y₀, rfl, rfl, _⟩ | ⟨h1, hu_eq, hy_eq⟩ | ⟨h1, hy_eq, hu_eq⟩
      · simp [rewireBlk, rewireV] at hu ⊢; exact hu
      · have hy_blk : (rewireBlk y).1 = (rewireBlk u).1 + 1 := by rw [hy_eq]; rfl
        by_cases hku : (rewireBlk u).1 = k
        · exfalso
          apply hadj.2
          rw [Set.mem_singleton_iff]
          have hu_k : rewireBlk u = ⟨k, by omega⟩ := Fin.ext hku
          have hu' : u = rewireV ⟨k, by omega⟩ (b ⟨k, by omega⟩) :=
            hu_eq.trans (rewireV_congr b hu_k)
          have hkp1 : (⟨(rewireBlk u).1 + 1, h1⟩ : Fin m') = ⟨k + 1, hk⟩ := Fin.ext (by simp [hku])
          have hy' : y = rewireV ⟨k + 1, hk⟩ (a ⟨k + 1, hk⟩) :=
            hy_eq.trans (rewireV_congr a hkp1)
          exact congrArg₂ (fun p q => s(p, q)) hu' hy'
        · omega
      · have : (rewireBlk u).1 = (rewireBlk y).1 + 1 := by rw [hu_eq]; rfl
        omega
  have hle := hstay _ (Walk.end_mem_support w)
  simp [rewireBlk, rewireV] at hle

private lemma rewire_root_cycle_aux {m' : ℕ} (hm' : 1 ≤ m') {C : Fin m' → Type}
    (B : ∀ k, SimpleGraph (C k)) (a b : ∀ k, C k)
    (hab : ∀ k, a k ≠ b k)
    (kpow : ℕ) (hkpow : 2 ≤ kpow) (w' : (rewireGraph B a b).Walk none none)
    (hw'_cyc : w'.IsCycle) (hw'_len : w'.length = 2 ^ kpow)
    (hno_dyadic_chain : ∀ (kpow : ℕ) (p : ∀ k : Fin m', (B k).Walk (a k) (b k)),
      2 ≤ kpow → (∀ k, (p k).IsPath) → 1 + ∑ k, ((p k).length + 1) ≠ 2 ^ kpow) :
    False := by
  let H := rewireGraph B a b
  let k0 : Fin m' := ⟨0, hm'⟩
  let kLast : Fin m' := ⟨m' - 1, by omega⟩
  have h4_le : 4 ≤ w'.length := by
    have : 2 ^ 2 ≤ 2 ^ kpow := Nat.pow_le_pow_right (by norm_num) hkpow
    omega
  obtain ⟨z₀, hadj₀, q, hw'_case⟩ := walk_pos_cases w' (by omega)
  have hq_path : q.IsPath := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, hw'_case] at hw'_cyc
    simpa using hw'_cyc.1
  have hq_len : 3 ≤ q.length := by
    rw [hw'_case, Walk.length_cons] at h4_le; omega
  obtain ⟨z₁, hadj₁, q_rev, hq_rev⟩ := walk_pos_cases q.reverse (by rw [Walk.length_reverse]; omega)
  have hqrev_path : q_rev.IsPath := by
    have := hq_path.reverse
    rw [hq_rev] at this
    exact Walk.IsPath.of_cons this
  have hqrev_len : q_rev.length + 2 = 2 ^ kpow := by
    have h1 : q.reverse.length = q.length := Walk.length_reverse q
    rw [hq_rev, Walk.length_cons] at h1
    have h2 : w'.length = 1 + q.length := by rw [hw'_case, Walk.length_cons]; omega
    omega
  have hnone_nmem : none ∉ q_rev.support := by
    have hnd := hq_path.reverse.support_nodup
    rw [hq_rev, Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hz_ne : z₀ ≠ z₁ := by
    intro heq; subst heq
    have h1 : q.reverse.length = q.length := Walk.length_reverse q
    rw [hq_rev, Walk.length_cons] at h1
    have h2 : 2 ≤ q_rev.length := by omega
    obtain ⟨z', _, q', hqr⟩ := walk_pos_cases q_rev (by omega)
    have hnd := hqrev_path.support_nodup
    rw [hqr, Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 (Walk.end_mem_support q')
  have h_nb_none : ∀ z, H.Adj none z → z = some ⟨k0, a k0⟩ ∨ z = some ⟨kLast, b kLast⟩ := by
    intro z hz
    rcases z with _ | ⟨k, x⟩
    · exact False.elim hz
    · rcases hz with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
      · left; have hkk : k = k0 := Fin.ext hk; subst hkk; rfl
      · right; have hkk : k = kLast := Fin.ext (by have := k.2; simp [kLast]; omega); subst hkk; rfl
  have hex_path : ∃ p_H : H.Walk (some ⟨k0, a k0⟩) (some ⟨kLast, b kLast⟩),
      p_H.IsPath ∧ none ∉ p_H.support ∧ p_H.length + 2 = 2 ^ kpow := by
    rcases h_nb_none z₀ hadj₀ with h0 | h0 <;> rcases h_nb_none z₁ hadj₁ with h1 | h1
    · exact absurd (h0.trans h1.symm) hz_ne
    · subst h0; subst h1
      refine ⟨q_rev.reverse, hqrev_path.reverse, ?_, ?_⟩
      · simpa [Walk.support_reverse] using hnone_nmem
      · simpa [Walk.length_reverse] using hqrev_len
    · subst h0; subst h1
      exact ⟨q_rev, hqrev_path, hnone_nmem, hqrev_len⟩
    · exact absurd (h0.trans h1.symm) hz_ne
  obtain ⟨p_H, hpH_path, hpH_nnone, hpH_len⟩ := hex_path
  let hs_pH : ∀ u ∈ p_H.support, u ∈ {v | v ≠ none} := fun u hu heq => hpH_nnone (heq ▸ hu)
  let p_J := (liftWalkAvoid H {v | v ≠ none} p_H hs_pH).1
  have hpJ_path : p_J.IsPath := liftWalkAvoid_isPath H {v | v ≠ none} p_H hs_pH hpH_path
  have hpJ_len : p_J.length + 2 = 2 ^ kpow := by
    have hlen_J : p_J.length = p_H.length := (liftWalkAvoid H {v | v ≠ none} p_H hs_pH).2.1
    omega
  obtain ⟨q_blk, hq_blk_path, hq_blk_len⟩ :=
    rewire_split_chain hm' B a b hab (m' - 1) (by omega) p_J hpJ_path (fun w _ => by
      have := (rewireBlk w).2; omega)
  let p_fin : ∀ k : Fin m', (B k).Walk (a k) (b k) := fun k =>
    q_blk ⟨k.1, by omega⟩
  have hp_fin_path : ∀ k, (p_fin k).IsPath := fun k => hq_blk_path ⟨k.1, by omega⟩
  have hsum_eq : ∑ k : Fin m', (p_fin k).length = ∑ i : Fin (m' - 1 + 1), (q_blk i).length := by
    refine (Fintype.sum_equiv (finCongr (by omega)) _ _ fun k => ?_).symm
    rfl
  have hcontra := hno_dyadic_chain kpow p_fin hkpow hp_fin_path
  have hsum_plus : 1 + ∑ k : Fin m', ((p_fin k).length + 1) = 2 ^ kpow := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hsum_eq]
    have hlen_p : p_J.length = m' - 1 + ∑ i : Fin (m' - 1 + 1), (q_blk i).length := hq_blk_len
    omega
  exact hcontra hsum_plus

private lemma rewire_blockWidth_aux {m' : ℕ} (_hm' : 1 ≤ m') {C : Fin m' → Type}
    [∀ k, Fintype (C k)] (B : ∀ k, SimpleGraph (C k)) (a b : ∀ k, C k)
    (hconn : ∀ k, (B k).Connected)
    (hbr : ∀ (k : Fin m') ⦃x y : C k⦄, (B k).Adj x y → ¬ (B k).IsBridge s(x, y))
    (d : ℕ) (hk0 : ∃ k₀ : Fin m', Fintype.card (C k₀) = d) (hcle : ∀ k, Fintype.card (C k) ≤ d) :
    blockWidthDef (rewireGraph B a b) none = d := by
  classical
  dsimp [blockWidthDef]
  let H := rewireGraph B a b
  let J := H.induce {v : Option (Σ k : Fin m', C k) | v ≠ none}
  let K := J.deleteEdges {e | J.IsBridge e}
  have hJ_inter_br := rewire_inter_isBridge B a b
  have hJ_intra_nbr : ∀ (k : Fin m') (x y : C k), (B k).Adj x y →
      ¬ J.IsBridge s(rewireV k x, rewireV k y) := by
    intro k x y hadjB hbrJ
    have hnbB := hbr k hadjB
    rw [isBridge_iff, not_not] at hnbB
    obtain ⟨wB⟩ := hnbB
    let f_del : ((B k).deleteEdges {s(x, y)}) →g (J.deleteEdges {s(rewireV k x, rewireV k y)}) :=
      ⟨rewireV k, fun {y₁ y₂} h => by
        rw [deleteEdges_adj] at h ⊢
        refine ⟨Or.inl ⟨rfl, h.1⟩, fun hm => h.2 ?_⟩
        rw [Set.mem_singleton_iff] at hm ⊢
        rcases Sym2.eq_iff.mp hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [rewireV_inj k ha, rewireV_inj k hb]
        · rw [rewireV_inj k ha, rewireV_inj k hb, Sym2.eq_swap]⟩
    exact (isBridge_iff.mp hbrJ) ⟨wB.map f_del⟩
  have hK_reach_iff : ∀ u v : {w : Option (Σ k : Fin m', C k) // w ≠ none},
      K.Reachable u v ↔ rewireBlk u = rewireBlk v := by
    intro u v
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | @cons u y v hadj q ih =>
        rw [← ih]
        rw [deleteEdges_adj] at hadj
        rcases rewire_adj_step B a b hadj.1 with ⟨_, _, _, rfl, rfl, _⟩ | ⟨h1, hu_eq, hy_eq⟩ | ⟨h1, hy_eq, hu_eq⟩
        · rfl
        · exfalso; apply hadj.2
          have hu_k : rewireBlk u = ⟨(rewireBlk u).1, (rewireBlk u).2⟩ := Fin.eta _ _
          have hu' : u = rewireV ⟨(rewireBlk u).1, (rewireBlk u).2⟩ (b ⟨(rewireBlk u).1, (rewireBlk u).2⟩) :=
            hu_eq.trans (rewireV_congr b hu_k)
          have hy' : y = rewireV ⟨(rewireBlk u).1 + 1, h1⟩ (a ⟨(rewireBlk u).1 + 1, h1⟩) := hy_eq
          have hs_eq : (s(u, y) : Sym2 _) =
              s(rewireV ⟨(rewireBlk u).1, (rewireBlk u).2⟩ (b ⟨(rewireBlk u).1, (rewireBlk u).2⟩),
                rewireV ⟨(rewireBlk u).1 + 1, h1⟩ (a ⟨(rewireBlk u).1 + 1, h1⟩)) :=
            congrArg₂ (fun p q => s(p, q)) hu' hy'
          exact hs_eq ▸ hJ_inter_br (rewireBlk u).1 h1
        · exfalso; apply hadj.2
          have hy_k : rewireBlk y = ⟨(rewireBlk y).1, (rewireBlk y).2⟩ := Fin.eta _ _
          have hy' : y = rewireV ⟨(rewireBlk y).1, (rewireBlk y).2⟩ (b ⟨(rewireBlk y).1, (rewireBlk y).2⟩) :=
            hy_eq.trans (rewireV_congr b hy_k)
          have hu' : u = rewireV ⟨(rewireBlk y).1 + 1, h1⟩ (a ⟨(rewireBlk y).1 + 1, h1⟩) := hu_eq
          have hs_eq : (s(u, y) : Sym2 _) =
              s(rewireV ⟨(rewireBlk y).1, (rewireBlk y).2⟩ (b ⟨(rewireBlk y).1, (rewireBlk y).2⟩),
                rewireV ⟨(rewireBlk y).1 + 1, h1⟩ (a ⟨(rewireBlk y).1 + 1, h1⟩)) :=
            (congrArg₂ (fun p q => s(p, q)) hu' hy').trans Sym2.eq_swap
          exact hs_eq ▸ hJ_inter_br (rewireBlk y).1 h1
    · intro heq
      rcases u with ⟨_ | ⟨ku, xu⟩, hu⟩
      · exact absurd rfl hu
      rcases v with ⟨_ | ⟨kv, xv⟩, hv⟩
      · exact absurd rfl hv
      have hkeq : ku = kv := heq
      subst hkeq
      obtain ⟨wB⟩ := (hconn ku).preconnected xu xv
      let f_K : (B ku) →g K :=
        ⟨rewireV ku, fun {y₁ y₂} h =>
          deleteEdges_adj.mpr ⟨Or.inl ⟨rfl, h⟩, hJ_intra_nbr ku y₁ y₂ h⟩⟩
      exact ⟨wB.map f_K⟩
  have hcard_blk : ∀ u : {w : Option (Σ k : Fin m', C k) // w ≠ none},
      (Finset.univ.filter (fun w => K.Reachable u w)).card = Fintype.card (C (rewireBlk u)) := by
    intro u
    let k := rewireBlk u
    have hmap : (Finset.univ : Finset (C k)).map ⟨rewireV k, rewireV_inj k⟩ =
        Finset.univ.filter (fun w => K.Reachable u w) := by
      ext w
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, hK_reach_iff u w]
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · intro hwk
        rcases w with ⟨_ | ⟨kw, xw⟩, hnw⟩
        · exact absurd rfl hnw
        have hkeq : kw = k := hwk.symm
        subst hkeq
        exact ⟨xw, rfl⟩
    rw [← hmap, Finset.card_map, Finset.card_univ]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun u _ => ?_
    have h1 : (Finset.univ.filter (fun w => K.Reachable u w)).card ≤ d := by
      rw [hcard_blk u]; exact hcle (rewireBlk u)
    refine le_trans (le_of_eq ?_) h1
    refine Finset.card_bij (fun x _ => x) (fun x hx => ?_) (fun _ _ _ _ h => h) (fun x hx => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨x, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx, rfl⟩
  · obtain ⟨k₀_max, hk₀_max⟩ := hk0
    rw [← hk₀_max]
    let u₀ : {w : Option (Σ k : Fin m', C k) // w ≠ none} := rewireV k₀_max (a k₀_max)
    have h1 : Fintype.card (C k₀_max) = (Finset.univ.filter (fun w => K.Reachable u₀ w)).card := by
      simpa [u₀, rewireBlk, rewireV] using (hcard_blk u₀).symm
    rw [h1]
    convert Finset.le_sup (f := fun v => (Finset.univ.filter (fun w => K.Reachable v w)).card)
      (Finset.mem_univ u₀)

private lemma rewire_not_dyadic_aux {m' : ℕ} (hm' : 1 ≤ m') {C : Fin m' → Type}
    (B : ∀ k, SimpleGraph (C k)) (a b : ∀ k, C k)
    (hab : ∀ k, a k ≠ b k)
    (hno_dyadic_block : ∀ (k : Fin m') (kpow : ℕ) (v : C k) (w : (B k).Walk v v),
      2 ≤ kpow → w.IsCycle → w.length ≠ 2 ^ kpow)
    (hno_dyadic_chain : ∀ (kpow : ℕ) (p : ∀ k : Fin m', (B k).Walk (a k) (b k)),
      2 ≤ kpow → (∀ k, (p k).IsPath) → 1 + ∑ k, ((p k).length + 1) ≠ 2 ^ kpow) :
    ¬ dyadicDef (rewireGraph B a b) := by
  let H := rewireGraph B a b
  rintro ⟨kpow, v, w, hkpow, hcyc, hlen⟩
  by_cases hnone : none ∈ w.support
  · exact rewire_root_cycle_aux hm' B a b hab kpow hkpow (w.rotate none hnone)
      ((Walk.isCycle_rotate hnone).mpr hcyc) (by rw [Walk.length_rotate, hlen]) hno_dyadic_chain
  · let J := H.induce {u : Option (Σ k : Fin m', C k) | u ≠ none}
    have hs : ∀ u ∈ w.support, u ∈ {u : Option (Σ k : Fin m', C k) | u ≠ none} :=
      fun u hu heq => hnone (heq ▸ hu)
    let w_J := (liftWalkAvoid H {u | u ≠ none} w hs).1
    have hwJ_cyc : w_J.IsCycle := by
      have hw_len3 : 3 ≤ w.length := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hcyc).2
      have hsup_eq : w_J.support.map Subtype.val = w.support :=
        (liftWalkAvoid H {u | u ≠ none} w hs).2.2
      have hwJ_pos : 0 < w_J.length := by
        rw [(liftWalkAvoid H {u | u ≠ none} w hs).2.1]; omega
      obtain ⟨z0, hadj0, q0, hcons0⟩ := walk_pos_cases w_J hwJ_pos
      have hq0_nd : q0.support.Nodup := by
        have hw_tail_nd : w.support.tail.Nodup := by
          obtain ⟨z1, hadj1, q1, hcons1⟩ := walk_pos_cases w (by omega)
          have hc1 := hcyc
          rw [hcons1, Walk.isCycle_iff_isPath_tail_and_le_length] at hc1
          rw [hcons1, Walk.support_cons, List.tail_cons]
          simpa using hc1.1.support_nodup
        have htail_map : q0.support.map Subtype.val = w.support.tail := by
          have h1 := congrArg List.tail hsup_eq
          rw [← List.map_tail, hcons0, Walk.support_cons, List.tail_cons] at h1
          exact h1
        exact List.Nodup.of_map _ (htail_map ▸ hw_tail_nd)
      rw [hcons0, Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, ?_⟩
      · simpa using Walk.IsPath.mk' hq0_nd
      · rw [← hcons0, (liftWalkAvoid H {u | u ≠ none} w hs).2.1]
        exact hw_len3
    have hwJ_len : w_J.length = 2 ^ kpow := by
      rw [(liftWalkAvoid H {u | u ≠ none} w hs).2.1, hlen]
    have hJ_nbr : ∀ e ∈ w_J.edges, ¬ J.IsBridge e := fun e he => cycle_edge_not_isBridge J w_J hwJ_cyc he
    rcases v with _ | ⟨kv, xv⟩
    · exact absurd rfl (hs none (Walk.start_mem_support w))
    have hstay_kv : ∀ u ∈ w_J.support, rewireBlk u = kv := by
      intro u hu
      suffices h : ∀ {x y : {u : Option (Σ k : Fin m', C k) | u ≠ none}} (p : J.Walk x y),
          (∀ e ∈ p.edges, ¬ J.IsBridge e) → rewireBlk x = rewireBlk y by
        exact (h (w_J.takeUntil u hu) fun e he => hJ_nbr e (Walk.edges_takeUntil_subset_edges w_J hu he)).symm
      intro x y p hp_nbr
      induction p with
      | nil => rfl
      | @cons x z y hadj q ih =>
        have hnb_xz : ¬ J.IsBridge s(x, z) := hp_nbr s(x, z) List.mem_cons_self
        have hxz_blk : rewireBlk x = rewireBlk z := by
          rcases rewire_adj_step B a b hadj with ⟨_, _, _, rfl, rfl, _⟩ | ⟨h1, hx_eq, hz_eq⟩ | ⟨h1, hz_eq, hx_eq⟩
          · rfl
          · exfalso; apply hnb_xz
            have hx_k : rewireBlk x = ⟨(rewireBlk x).1, (rewireBlk x).2⟩ := Fin.eta _ _
            have hx' : x = rewireV ⟨(rewireBlk x).1, (rewireBlk x).2⟩ (b ⟨(rewireBlk x).1, (rewireBlk x).2⟩) :=
              hx_eq.trans (rewireV_congr b hx_k)
            have hz' : z = rewireV ⟨(rewireBlk x).1 + 1, h1⟩ (a ⟨(rewireBlk x).1 + 1, h1⟩) := hz_eq
            have hs_eq : (s(x, z) : Sym2 _) =
                s(rewireV ⟨(rewireBlk x).1, (rewireBlk x).2⟩ (b ⟨(rewireBlk x).1, (rewireBlk x).2⟩),
                  rewireV ⟨(rewireBlk x).1 + 1, h1⟩ (a ⟨(rewireBlk x).1 + 1, h1⟩)) :=
              congrArg₂ (fun p q => s(p, q)) hx' hz'
            exact hs_eq ▸ rewire_inter_isBridge B a b (rewireBlk x).1 h1
          · exfalso; apply hnb_xz
            have hz_k : rewireBlk z = ⟨(rewireBlk z).1, (rewireBlk z).2⟩ := Fin.eta _ _
            have hz' : z = rewireV ⟨(rewireBlk z).1, (rewireBlk z).2⟩ (b ⟨(rewireBlk z).1, (rewireBlk z).2⟩) :=
              hz_eq.trans (rewireV_congr b hz_k)
            have hx' : x = rewireV ⟨(rewireBlk z).1 + 1, h1⟩ (a ⟨(rewireBlk z).1 + 1, h1⟩) := hx_eq
            have hs_eq : (s(x, z) : Sym2 _) =
                s(rewireV ⟨(rewireBlk z).1, (rewireBlk z).2⟩ (b ⟨(rewireBlk z).1, (rewireBlk z).2⟩),
                  rewireV ⟨(rewireBlk z).1 + 1, h1⟩ (a ⟨(rewireBlk z).1 + 1, h1⟩)) :=
              (congrArg₂ (fun p q => s(p, q)) hx' hz').trans Sym2.eq_swap
            exact hs_eq ▸ rewire_inter_isBridge B a b (rewireBlk z).1 h1
        exact hxz_blk.trans (ih fun e he => hp_nbr e (List.mem_cons_of_mem _ he))
    have hwJ_ge4 : 4 ≤ w_J.length := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hkpow
      omega
    have hwJ_pos : 0 < w_J.length := by omega
    obtain ⟨z_J, hadj_J, q_J, hwJ⟩ := walk_pos_cases w_J hwJ_pos
    have hqJ_path : q_J.IsPath := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length, hwJ] at hwJ_cyc
      simpa using hwJ_cyc.1
    have hqJ_stay : ∀ u ∈ q_J.support, rewireBlk u = kv := fun u hu =>
      hstay_kv u (by rw [hwJ]; exact List.mem_cons_of_mem _ hu)
    have hzJ_blk : rewireBlk z_J = kv := hqJ_stay z_J (Walk.start_mem_support q_J)
    rcases z_J with ⟨_ | ⟨kz, xz⟩, hnz⟩
    · exact absurd rfl hnz
    have hkz_eq : kz = kv := hzJ_blk
    have hadj_B : (B kv).Adj xv (hkz_eq ▸ xz) := by
      rcases hadj_J with ⟨h_eq, hB⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · have : h_eq = hkz_eq.symm := Subsingleton.elim _ _
        subst hkz_eq; exact hB
      · exfalso; subst hkz_eq; omega
      · exfalso; subst hkz_eq; omega
    let q_J' : J.Walk (rewireV kv (hkz_eq ▸ xz)) (rewireV kv xv) := by
      subst hkz_eq; exact q_J
    have hqJ'_path : q_J'.IsPath := by subst hkz_eq; exact hqJ_path
    have hqJ'_stay : ∀ u ∈ q_J'.support, rewireBlk u = kv := by subst hkz_eq; exact hqJ_stay
    obtain ⟨q_B, hqB_path, hqB_len⟩ := rewire_lift_block_path B a b kv q_J' hqJ'_path hqJ'_stay
    let w_B : (B kv).Walk xv xv := Walk.cons hadj_B q_B
    have hwB_cyc : w_B.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, ?_⟩
      · change (Walk.cons hadj_B q_B).tail.IsPath
        rw [Walk.tail_cons]
        simpa using hqB_path
      · have h1 : w_J.length = 1 + q_J.length := by rw [hwJ, Walk.length_cons]; omega
        have h2 : w_B.length = 1 + q_B.length := by simp [w_B]; omega
        have h3 : q_J'.length = q_J.length := by subst hkz_eq; rfl
        omega
    have hwB_len : w_B.length = 2 ^ kpow := by
      have h1 : w_J.length = 1 + q_J.length := by rw [hwJ, Walk.length_cons]; omega
      have h2 : w_B.length = 1 + q_B.length := by simp [w_B]; omega
      have h3 : q_J'.length = q_J.length := by subst hkz_eq; rfl
      rw [hwJ_len] at h1
      omega
    exact hno_dyadic_block kv kpow xv w_B hkpow hwB_cyc hwB_len

private lemma rewireSome_congr {m' : ℕ} {C : Fin m' → Type} (f : ∀ k : Fin m', C k)
    {k₁ k₂ : Fin m'} (h : k₁ = k₂) :
    (some ⟨k₁, f k₁⟩ : Option (Σ k : Fin m', C k)) = some ⟨k₂, f k₂⟩ := by
  subst h; rfl

theorem build_H_from_blocks {m' : ℕ} (hm' : 1 ≤ m')
    (C : Fin m' → Type) [∀ k, Fintype (C k)]
    (B : ∀ k, SimpleGraph (C k)) [∀ k, DecidableRel (B k).Adj]
    (a b : ∀ k, C k)
    (hab : ∀ k, a k ≠ b k)
    (hconn : ∀ k, (B k).Connected)
    (hbr : ∀ (k : Fin m') ⦃x y : C k⦄, (B k).Adj x y → ¬ (B k).IsBridge s(x, y))
    (hdeg_a : ∀ k, (B k).degree (a k) = 2)
    (hdeg_b : ∀ k, (B k).degree (b k) = 2)
    (hdeg_int : ∀ k (x : C k), x ≠ a k → x ≠ b k → (B k).degree x = 3)
    (d : ℕ) (hk0 : ∃ k₀ : Fin m', Fintype.card (C k₀) = d) (hcle : ∀ k, Fintype.card (C k) ≤ d)
    (hno_dyadic_block : ∀ (k : Fin m') (kpow : ℕ) (v : C k) (w : (B k).Walk v v),
      2 ≤ kpow → w.IsCycle → w.length ≠ 2 ^ kpow)
    (hno_dyadic_chain : ∀ (kpow : ℕ) (p : ∀ k : Fin m', (B k).Walk (a k) (b k)),
      2 ≤ kpow → (∀ k, (p k).IsPath) → 1 + ∑ k, ((p k).length + 1) ≠ 2 ^ kpow)
    (hsize : 1 + ∑ k : Fin m', Fintype.card (C k) ≤ orderBoundDef d) :
    ∃ (V_H : Type) (_ : Fintype V_H) (H : SimpleGraph V_H) (_ : DecidableRel H.Adj) (s : V_H),
      rootedDef H s ∧ blockWidthDef H s = d ∧ Fintype.card V_H ≤ orderBoundDef d ∧ ¬ dyadicDef H := by
  let V_H := Option (Σ k : Fin m', C k)
  let H : SimpleGraph V_H := rewireGraph B a b
  let k0 : Fin m' := ⟨0, hm'⟩
  let kLast : Fin m' := ⟨m' - 1, by omega⟩
  have hH_conn : H.Connected := by
    have hreach_a : ∀ (n : ℕ) (hn : n < m'), H.Reachable none (some ⟨⟨n, hn⟩, a ⟨n, hn⟩⟩) := by
      intro n
      induction n with
      | zero =>
        intro hn
        exact (show H.Adj none (some ⟨⟨0, hn⟩, a ⟨0, hn⟩⟩) from Or.inl ⟨rfl, rfl⟩).reachable
      | succ n ih =>
        intro hn
        let kn : Fin m' := ⟨n, by omega⟩
        let kn1 : Fin m' := ⟨n + 1, hn⟩
        have h1 : H.Reachable none (some ⟨kn, a kn⟩) := ih (by omega)
        obtain ⟨wb⟩ := (hconn kn).preconnected (a kn) (b kn)
        let f_in : (B kn) →g H := ⟨fun x => some ⟨kn, x⟩, fun {x y} h => Or.inl ⟨rfl, h⟩⟩
        have h2 : H.Reachable (some ⟨kn, a kn⟩) (some ⟨kn, b kn⟩) := ⟨wb.map f_in⟩
        have h3 : H.Adj (some ⟨kn, b kn⟩) (some ⟨kn1, a kn1⟩) := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        exact (h1.trans h2).trans h3.reachable
    have hpre : H.Preconnected := by
      have hnone : ∀ v : V_H, H.Reachable none v := by
        rintro (_ | ⟨k, x⟩)
        · exact Reachable.refl none
        · obtain ⟨wb⟩ := (hconn k).preconnected (a k) x
          have h1 := hreach_a k.1 k.2
          let f_in : (B k) →g H := ⟨fun y => some ⟨k, y⟩, fun {y z} h => Or.inl ⟨rfl, h⟩⟩
          have h2 : H.Reachable (some ⟨k, a k⟩) (some ⟨k, x⟩) := ⟨wb.map f_in⟩
          exact h1.trans h2
      exact fun u v => (hnone u).symm.trans (hnone v)
    exact @Connected.mk _ H hpre ⟨none⟩
  have hdeg_none : H.degree none = 2 := by
    have hset : H.neighborFinset none = {some ⟨k0, a k0⟩, some ⟨kLast, b kLast⟩} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases z with _ | ⟨k, x⟩
      · simp only [H, rewireGraph, rewireAdj]; simp
      · simp only [H, rewireGraph, rewireAdj]
        constructor
        · rintro (⟨hk, rfl⟩ | ⟨hk, rfl⟩)
          · left; have hkk : k = k0 := Fin.ext hk; subst hkk; rfl
          · right; have hkk : k = kLast := Fin.ext (by have := k.2; simp [kLast]; omega); subst hkk; rfl
        · rintro (h | h)
          · left; injection h with hs
            have hkk : k = k0 := (Sigma.ext_iff.mp hs).1
            subst hkk
            exact ⟨rfl, eq_of_heq (Sigma.ext_iff.mp hs).2⟩
          · right; injection h with hs
            have hkk : k = kLast := (Sigma.ext_iff.mp hs).1
            exact ⟨by rw [hkk]; simp [kLast]; omega, eq_of_heq (by subst hkk; exact (Sigma.ext_iff.mp hs).2)⟩
    have hne : (some ⟨k0, a k0⟩ : V_H) ≠ some ⟨kLast, b kLast⟩ := by
      intro heq
      by_cases hm1 : m' = 1
      · subst hm1
        injection heq with hs
        exact hab k0 (eq_of_heq (Sigma.ext_iff.mp hs).2)
      · injection heq with hs
        have := congrArg Fin.val ((Sigma.ext_iff.mp hs).1)
        simp [k0, kLast] at this; omega
    rw [← H.card_neighborFinset_eq_degree, hset, Finset.card_pair hne]
  have hdeg_some : ∀ v : V_H, v ≠ none → H.degree v = 3 := by
    rintro (_ | ⟨k, x⟩) hv
    · exact absurd rfl hv
    let f_in : C k ↪ V_H := ⟨fun y => some ⟨k, y⟩, fun y₁ y₂ h => by
      injection h with h'; exact eq_of_heq (Sigma.ext_iff.mp h').2⟩
    let inBlk := ((B k).neighborFinset x).map f_in
    have hinBlk_card : inBlk.card = (B k).degree x := by
      rw [Finset.card_map, (B k).card_neighborFinset_eq_degree]
    have h_not_inBlk : ∀ z : V_H, (∀ y : C k, z ≠ some ⟨k, y⟩) → z ∉ inBlk := by
      intro z hz hm
      rw [Finset.mem_map] at hm
      obtain ⟨y, _, hy⟩ := hm
      exact hz y hy.symm
    have hmem_inBlk_iff : ∀ y : C k, some ⟨k, y⟩ ∈ inBlk ↔ (B k).Adj x y := by
      intro y
      simp only [inBlk, Finset.mem_map, mem_neighborFinset, f_in]
      constructor
      · rintro ⟨y', hy', heq⟩
        injection heq with hsig
        have hy_eq : y' = y := eq_of_heq (Sigma.ext_iff.mp hsig).2
        rwa [← hy_eq]
      · intro hadj; exact ⟨y, hadj, rfl⟩
    have h_insert_eq : ∀ (z₀ : V_H), (∀ y : C k, z₀ ≠ some ⟨k, y⟩) →
        (∀ w : V_H, H.Adj (some ⟨k, x⟩) w ↔ w = z₀ ∨ w ∈ inBlk) →
        H.degree (some ⟨k, x⟩) = (B k).degree x + 1 := by
      intro z₀ hz₀ hiff
      have hset : H.neighborFinset (some ⟨k, x⟩) = insert z₀ inBlk := by
        ext w
        rw [mem_neighborFinset, Finset.mem_insert, hiff w]
      rw [← H.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem (h_not_inBlk z₀ hz₀), hinBlk_card]
    by_cases hxa : x = a k
    · subst hxa
      by_cases hk_zero : k.1 = 0
      · rw [h_insert_eq none (fun _ h => by cases h) (fun w => ?_), hdeg_a k]
        rcases w with _ | ⟨k', y'⟩
        · simp [H, rewireGraph, rewireAdj, hk_zero]
        · constructor
          · rintro (⟨rfl, hadj⟩ | ⟨_, hba, _⟩ | ⟨_, _, hba⟩)
            · right; exact (hmem_inBlk_iff y').mpr hadj
            · exact absurd hba (hab k)
            · omega
          · rintro (h | hm)
            · cases h
            · rw [Finset.mem_map] at hm
              obtain ⟨y, hy, heq⟩ := hm
              rw [mem_neighborFinset] at hy
              injection heq with hsig
              have hk_eq : k = k' := (Sigma.ext_iff.mp hsig).1
              subst hk_eq
              have hy_eq : y = y' := eq_of_heq (Sigma.ext_iff.mp hsig).2
              subst hy_eq
              exact Or.inl ⟨rfl, hy⟩
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk_zero
        let km1 : Fin m' := ⟨k.1 - 1, by omega⟩
        let z₀ : V_H := some ⟨km1, b km1⟩
        rw [h_insert_eq z₀ (fun y heq => ?_) (fun w => ?_), hdeg_a k]
        · injection heq with hsig
          have hk_eq : km1 = k := (Sigma.ext_iff.mp hsig).1
          have : km1.1 = k.1 := congrArg Fin.val hk_eq
          simp [km1] at this; omega
        · rcases w with _ | ⟨k', y'⟩
          · simp only [H, rewireGraph, rewireAdj, hk_zero, false_and, false_or]
            constructor
            · rintro ⟨_, hba⟩
              exact absurd hba (hab k)
            · rintro (h | hm)
              · simp [z₀] at h
              · exact absurd hm (h_not_inBlk none fun _ h => by cases h)
          · constructor
            · rintro (⟨rfl, hadj⟩ | ⟨_, hba, _⟩ | ⟨h1, hyb, _⟩)
              · right; exact (hmem_inBlk_iff y').mpr hadj
              · exact absurd hba (hab k)
              · left; dsimp [z₀]
                have hk_eq : k' = km1 := Fin.ext (by simp [km1]; omega)
                exact congrArg some (Sigma.ext hk_eq (by subst hk_eq; exact heq_of_eq hyb))
            · rintro (h | hm)
              · have hs : (some ⟨k', y'⟩ : V_H) = some ⟨km1, b km1⟩ := h
                injection hs with hsig
                have hk_eq : k' = km1 := (Sigma.ext_iff.mp hsig).1
                have hy_eq : y' = b k' := by subst hk_eq; exact eq_of_heq (Sigma.ext_iff.mp hsig).2
                right; right; exact ⟨by rw [hk_eq]; simp [km1]; omega, hy_eq, rfl⟩
              · rw [Finset.mem_map] at hm
                obtain ⟨y, hy, heq⟩ := hm
                rw [mem_neighborFinset] at hy
                injection heq with hsig
                have hk_eq : k = k' := (Sigma.ext_iff.mp hsig).1
                subst hk_eq
                have hy_eq : y = y' := eq_of_heq (Sigma.ext_iff.mp hsig).2
                subst hy_eq
                exact Or.inl ⟨rfl, hy⟩
    · by_cases hxb : x = b k
      · subst hxb
        by_cases hk_last : k.1 + 1 = m'
        · rw [h_insert_eq none (fun _ h => by cases h) (fun w => ?_), hdeg_b k]
          rcases w with _ | ⟨k', y'⟩
          · simp [H, rewireGraph, rewireAdj, hk_last, hxa]
          · constructor
            · rintro (⟨rfl, hadj⟩ | ⟨_, _, _⟩ | ⟨_, _, hba⟩)
              · right; exact (hmem_inBlk_iff y').mpr hadj
              · omega
              · exact absurd hba.symm (hab k)
            · rintro (h | hm)
              · cases h
              · rw [Finset.mem_map] at hm
                obtain ⟨y, hy, heq⟩ := hm
                rw [mem_neighborFinset] at hy
                injection heq with hsig
                have hk_eq : k = k' := (Sigma.ext_iff.mp hsig).1
                subst hk_eq
                have hy_eq : y = y' := eq_of_heq (Sigma.ext_iff.mp hsig).2
                subst hy_eq
                exact Or.inl ⟨rfl, hy⟩
        · have hk_lt : k.1 + 1 < m' := by omega
          let kp1 : Fin m' := ⟨k.1 + 1, hk_lt⟩
          let z₀ : V_H := some ⟨kp1, a kp1⟩
          rw [h_insert_eq z₀ (fun y heq => ?_) (fun w => ?_), hdeg_b k]
          · injection heq with hsig
            have hk_eq : kp1 = k := (Sigma.ext_iff.mp hsig).1
            have : kp1.1 = k.1 := congrArg Fin.val hk_eq
            simp [kp1] at this
          · rcases w with _ | ⟨k', y'⟩
            · simp only [H, rewireGraph, rewireAdj, hk_last, false_and, or_false]
              constructor
              · rintro ⟨_, hba⟩; exfalso; exact hxa hba
              · rintro (h | hm)
                · simp [z₀] at h
                · exact absurd hm (h_not_inBlk none fun _ h => by cases h)
            · constructor
              · rintro (⟨rfl, hadj⟩ | ⟨h1, _, hya⟩ | ⟨_, _, hba⟩)
                · right; exact (hmem_inBlk_iff y').mpr hadj
                · left; dsimp [z₀]
                  have hk_eq : k' = kp1 := Fin.ext (by simp [kp1]; omega)
                  exact congrArg some (Sigma.ext hk_eq (by subst hk_eq; exact heq_of_eq hya))
                · exact absurd hba.symm (hab k)
              · rintro (h | hm)
                · have hs : (some ⟨k', y'⟩ : V_H) = some ⟨kp1, a kp1⟩ := h
                  injection hs with hsig
                  have hk_eq : k' = kp1 := (Sigma.ext_iff.mp hsig).1
                  have hy_eq : y' = a k' := by subst hk_eq; exact eq_of_heq (Sigma.ext_iff.mp hsig).2
                  right; left; exact ⟨by rw [hk_eq], rfl, hy_eq⟩
                · rw [Finset.mem_map] at hm
                  obtain ⟨y, hy, heq⟩ := hm
                  rw [mem_neighborFinset] at hy
                  injection heq with hsig
                  have hk_eq : k = k' := (Sigma.ext_iff.mp hsig).1
                  subst hk_eq
                  have hy_eq : y = y' := eq_of_heq (Sigma.ext_iff.mp hsig).2
                  subst hy_eq
                  exact Or.inl ⟨rfl, hy⟩
      · have hset : H.neighborFinset (some ⟨k, x⟩) = inBlk := by
          ext w
          rw [mem_neighborFinset]
          rcases w with _ | ⟨k', y'⟩
          · simp only [H, rewireGraph, rewireAdj]
            constructor
            · rintro (⟨_, hxa'⟩ | ⟨_, hxb'⟩)
              · exact absurd hxa' hxa
              · exact absurd hxb' hxb
            · intro hm; exact absurd hm (h_not_inBlk none fun _ h => by cases h)
          · constructor
            · rintro (⟨rfl, hadj⟩ | ⟨_, hxb', _⟩ | ⟨_, _, hxa'⟩)
              · exact (hmem_inBlk_iff y').mpr hadj
              · exact absurd hxb' hxb
              · exact absurd hxa' hxa
            · intro hm
              rw [Finset.mem_map] at hm
              obtain ⟨y, hy, heq⟩ := hm
              rw [mem_neighborFinset] at hy
              injection heq with hsig
              have hk_eq : k = k' := (Sigma.ext_iff.mp hsig).1
              subst hk_eq
              have hy_eq : y = y' := eq_of_heq (Sigma.ext_iff.mp hsig).2
              subst hy_eq
              exact Or.inl ⟨rfl, hy⟩
        rw [← H.card_neighborFinset_eq_degree, hset, hinBlk_card, hdeg_int k x hxa hxb]
  have hH_br : ∀ ⦃u v : V_H⦄, H.Adj u v → ¬ H.IsBridge s(u, v) := by
    obtain ⟨w_ring, hw_ring_path, hw_ring_sup, hw_ring_edges⟩ := rewire_ring_walk hm' B a b hconn (m' - 1) (by omega)
    have hru0 : H.Adj none (some ⟨k0, a k0⟩) := Or.inl ⟨rfl, rfl⟩
    have hru1 : H.Adj (some ⟨kLast, b kLast⟩) none := Or.inr ⟨by simp [kLast]; omega, rfl⟩
    have hnmem_ring : none ∉ w_ring.support := by
      intro hmem
      obtain ⟨k, x, heq, _⟩ := hw_ring_sup none hmem
      cases heq
    have hring_len : 2 ≤ w_ring.length + 1 := by
      have hne_ab : (some ⟨k0, a k0⟩ : V_H) ≠ some ⟨kLast, b kLast⟩ := by
        intro h; by_cases hm1 : m' = 1
        · subst hm1; injection h with hs; exact hab k0 (eq_of_heq (Sigma.ext_iff.mp hs).2)
        · injection h with hs; have := congrArg Fin.val ((Sigma.ext_iff.mp hs).1)
          simp [k0, kLast] at this; omega
      have := walk_length_pos_of_ne hne_ab w_ring
      omega
    let C_ring : H.Walk none none := Walk.cons hru0 (w_ring.append (Walk.cons hru1 Walk.nil))
    have hC_cyc : C_ring.IsCycle := cycle_from_root_path hru0 hru1 w_ring hw_ring_path hnmem_ring hring_len
    intro u v hadj
    rcases u with _ | ⟨k₁, x₁⟩ <;> rcases v with _ | ⟨k₂, x₂⟩
    · exact absurd hadj (by simp [H, rewireGraph])
    · rcases hadj with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
      · have hk_eq : k₂ = k0 := Fin.ext hk
        subst hk_eq
        exact cycle_edge_not_isBridge H C_ring hC_cyc (List.mem_cons_self)
      · have hk_eq : k₂ = kLast := Fin.ext (by have := k₂.2; simp [kLast]; omega)
        subst hk_eq
        refine cycle_edge_not_isBridge H C_ring hC_cyc ?_
        rw [Walk.edges_cons]
        refine List.mem_cons_of_mem _ ?_
        rw [Walk.edges_append]
        refine List.mem_append_right _ ?_
        simp only [Walk.edges_cons, List.mem_cons]
        left; exact Sym2.eq_swap
    · rcases hadj with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
      · have hk_eq : k₁ = k0 := Fin.ext hk
        subst hk_eq
        refine cycle_edge_not_isBridge H C_ring hC_cyc ?_
        rw [Walk.edges_cons, Sym2.eq_swap]
        exact List.mem_cons_self
      · have hk_eq : k₁ = kLast := Fin.ext (by have := k₁.2; simp [kLast]; omega)
        subst hk_eq
        refine cycle_edge_not_isBridge H C_ring hC_cyc ?_
        rw [Walk.edges_cons]
        refine List.mem_cons_of_mem _ ?_
        rw [Walk.edges_append]
        refine List.mem_append_right _ ?_
        simp only [Walk.edges_cons, List.mem_cons]
        left; rfl
    · rcases hadj with ⟨rfl, hadjB⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
      · intro hbrH
        have hnbB := hbr k₁ hadjB
        rw [isBridge_iff, not_not] at hnbB
        obtain ⟨wB⟩ := hnbB
        let f_del : ((B k₁).deleteEdges {s(x₁, x₂)}) →g (H.deleteEdges {s(some ⟨k₁, x₁⟩, some ⟨k₁, x₂⟩)}) :=
          ⟨fun z => some ⟨k₁, z⟩, fun {y₁ y₂} h => by
            rw [deleteEdges_adj] at h ⊢
            refine ⟨Or.inl ⟨rfl, h.1⟩, fun hm => h.2 ?_⟩
            rw [Set.mem_singleton_iff] at hm ⊢
            rcases Sym2.eq_iff.mp hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · injection ha with hsa; injection hb with hsb
              have hya : y₁ = x₁ := eq_of_heq (Sigma.ext_iff.mp hsa).2
              have hyb : y₂ = x₂ := eq_of_heq (Sigma.ext_iff.mp hsb).2
              rw [hya, hyb]
            · injection ha with hsa; injection hb with hsb
              have hya : y₁ = x₂ := eq_of_heq (Sigma.ext_iff.mp hsa).2
              have hyb : y₂ = x₁ := eq_of_heq (Sigma.ext_iff.mp hsb).2
              rw [hya, hyb, Sym2.eq_swap]⟩
        exact (isBridge_iff.mp hbrH) ⟨wB.map f_del⟩
      · have hm_edge := hw_ring_edges k₁.1 (by omega)
        refine cycle_edge_not_isBridge H C_ring hC_cyc ?_
        rw [Walk.edges_cons]
        refine List.mem_cons_of_mem _ ?_
        rw [Walk.edges_append]
        refine List.mem_append_left _ ?_
        have hs_eq : (s(some ⟨k₁, b k₁⟩, some ⟨k₂, a k₂⟩) : Sym2 V_H) =
            s((some ⟨⟨k₁.1, k₁.2⟩, b ⟨k₁.1, k₁.2⟩⟩ : V_H),
              (some ⟨⟨k₁.1 + 1, by omega⟩, a ⟨k₁.1 + 1, by omega⟩⟩ : V_H)) :=
          congrArg₂ (fun p q => s(p, q)) rfl (rewireSome_congr a (Fin.ext h1)).symm
        rw [hs_eq]
        exact hm_edge
      · have hm_edge := hw_ring_edges k₂.1 (by omega)
        refine cycle_edge_not_isBridge H C_ring hC_cyc ?_
        rw [Walk.edges_cons]
        refine List.mem_cons_of_mem _ ?_
        rw [Walk.edges_append]
        refine List.mem_append_left _ ?_
        have hs_eq : (s(some ⟨k₁, a k₁⟩, some ⟨k₂, b k₂⟩) : Sym2 V_H) =
            s((some ⟨⟨k₂.1, k₂.2⟩, b ⟨k₂.1, k₂.2⟩⟩ : V_H),
              (some ⟨⟨k₂.1 + 1, by omega⟩, a ⟨k₂.1 + 1, by omega⟩⟩ : V_H)) :=
          Sym2.eq_swap.trans (congrArg₂ (fun p q => s(p, q)) rfl (rewireSome_congr a (Fin.ext h1)).symm)
        rw [hs_eq]
        exact hm_edge
  have hbw : blockWidthDef H none = d :=
    rewire_blockWidth_aux hm' B a b hconn hbr d hk0 hcle
  have hH_nd : ¬ dyadicDef H :=
    rewire_not_dyadic_aux hm' B a b hab hno_dyadic_block hno_dyadic_chain
  have hV_card : Fintype.card V_H ≤ orderBoundDef d := by
    have hcard_VH : Fintype.card V_H = 1 + ∑ k : Fin m', Fintype.card (C k) := by
      simp [V_H, Fintype.card_option, Fintype.card_sigma, add_comm]
    omega
  exact ⟨V_H, inferInstance, H, inferInstance, none, ⟨hH_conn, hdeg_none, hdeg_some, hH_br⟩, hbw, hV_card, hH_nd⟩

end Erdos64PartB3

namespace Erdos64Assembly

open SimpleGraph
open scoped Classical
open Erdos64PartA Erdos64PartB Erdos64PartB3

private lemma stitch_block_paths {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (hG_br : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u, v))
    (u₀ u₁ : {v : V // v ≠ r})
    (hroot_adj : ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁)
    (hJ_conn : (G.induce {w : V | w ≠ r}).Connected)
    (P₀ : (G.induce {w : V | w ≠ r}).Walk u₀ u₁) (hP₀ : P₀.IsPath)
    (hnd_G : ¬ dyadicDef G) :
    let J := G.induce {w : V | w ≠ r}
    let K := J.deleteEdges {e | J.IsBridge e}
    let pairs := extractPairs J u₁ P₀ u₀
    2 ≤ pairs.length →
    ∀ (p : ∀ j : Fin pairs.length,
      (J.induce {v : {w : V // w ≠ r} | K.Reachable pairs[j.1].1 v}).Walk
        ⟨pairs[j.1].1, Reachable.refl _⟩
        ⟨pairs[j.1].2, extractPairs_intra J u₁ P₀ u₀ (Reachable.refl u₀) pairs[j.1] (List.getElem_mem j.2)⟩),
      (∀ j, (p j).IsPath) →
      ∀ (kpow : ℕ), 2 ≤ kpow → 1 + ∑ j : Fin pairs.length, ((p j).length + 1) ≠ 2 ^ kpow := by
  intro J K pairs hge2 p hp kpow hkpow hsum
  have hdisj := extractPairs_disjoint G r hG_br u₀ u₁ hroot_adj hJ_conn P₀ hP₀
  have hbridges := (extractPairs_bridges J u₁ P₀ u₀).1
  have hchain : ∀ (n : ℕ) (hn : n < pairs.length),
      ∃ w : J.Walk (pairs[0]'(by omega)).1 pairs[n].2,
        w.IsPath ∧
        (∀ z ∈ w.support, ∃ (i : ℕ), i ≤ n ∧ ∃ hi : i < pairs.length, K.Reachable pairs[i].1 z) ∧
        w.length = n + ∑ i : Fin (n + 1), (p ⟨i.1, by omega⟩).length := by
    intro n
    induction n with
    | zero =>
      intro hn
      let j0 : Fin pairs.length := ⟨0, hn⟩
      let C0 := {v : {w : V // w ≠ r} | K.Reachable pairs[j0.1].1 v}
      let f0 : J.induce C0 →g J := ⟨Subtype.val, fun h => h⟩
      let w0 : J.Walk (pairs[0]'(by omega)).1 pairs[0].2 := (p j0).map f0
      refine ⟨w0, Walk.IsPath.mk' ?_, ?_, ?_⟩
      · rw [Walk.support_map]
        exact (hp j0).support_nodup.map Subtype.val_injective
      · intro z hz
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨x, _, rfl⟩ := hz
        exact ⟨0, le_rfl, hn, x.2⟩
      · simp [w0, j0]
    | succ n ih =>
      intro hn
      obtain ⟨w₁, hw₁_path, hw₁_sup, hw₁_len⟩ := ih (by omega)
      let jn1 : Fin pairs.length := ⟨n + 1, hn⟩
      let Cn1 := {v : {w : V // w ≠ r} | K.Reachable pairs[jn1.1].1 v}
      let f1 : J.induce Cn1 →g J := ⟨Subtype.val, fun h => h⟩
      let w₂ : J.Walk pairs[n + 1].1 pairs[n + 1].2 := (p jn1).map f1
      have hw₂_path : w₂.IsPath := by
        refine Walk.IsPath.mk' ?_
        rw [Walk.support_map]
        exact (hp jn1).support_nodup.map Subtype.val_injective
      have hadj : J.Adj pairs[n].2 pairs[n + 1].1 := (hbridges n hn).2.1
      have hdisj_sup : ∀ z ∈ w₁.support, z ∉ w₂.support := by
        intro z hz1 hz2
        obtain ⟨i, hi_le, hi_lt, hKi⟩ := hw₁_sup z hz1
        rw [Walk.support_map, List.mem_map] at hz2
        obtain ⟨x, _, rfl⟩ := hz2
        exact hdisj i (n + 1) (by omega) hn (hKi.trans x.2.symm)
      refine ⟨w₁.append (Walk.cons hadj w₂), append_cons_isPath w₁ hw₁_path hadj w₂ hw₂_path hdisj_sup, ?_, ?_⟩
      · intro z hz
        rw [Walk.support_append] at hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · obtain ⟨i, hi_le, hi_lt, hKi⟩ := hw₁_sup z hz1
          exact ⟨i, by omega, hi_lt, hKi⟩
        · have hz2' : z ∈ w₂.support := hz2
          rw [Walk.support_map, List.mem_map] at hz2'
          obtain ⟨x, _, rfl⟩ := hz2'
          exact ⟨n + 1, le_rfl, hn, x.2⟩
      · have hsum_rhs : (∑ i : Fin (n + 2), (p ⟨i.1, by omega⟩).length) =
            (∑ i : Fin (n + 1), (p ⟨i.1, by omega⟩).length) + (p jn1).length := by
          rw [Fin.sum_univ_castSucc]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => rfl) ?_
          have : (⟨(Fin.last (n + 1)).1, by omega⟩ : Fin pairs.length) = jn1 := Fin.ext rfl
          rw [this]
        rw [Walk.length_append, Walk.length_cons, Walk.length_map, hw₁_len, hsum_rhs]
        omega
  obtain ⟨w_end, hw_end_path, _, hw_end_len⟩ := hchain (pairs.length - 1) (by omega)
  have hhead : (pairs[0]'(by omega)).1 = u₀ := by
    rw [← List.head_eq_getElem_zero]
    · exact extractPairs_head_fst J u₁ P₀ u₀ _
    · exact extractPairs_ne_nil _ _ _ _
  have hlast : (pairs[pairs.length - 1]'(by omega)).2 = u₁ := by
    rw [← List.getLast_eq_getElem]
    · exact extractPairs_getLast_snd J u₁ P₀ u₀ _
    · exact extractPairs_ne_nil _ _ _ _
  let wJ : J.Walk u₀ u₁ := w_end.copy hhead hlast
  have hwJ_path : wJ.IsPath := Walk.IsPath.mk' (by simp [wJ, hw_end_path.support_nodup])
  let gJ : J →g G := ⟨Subtype.val, fun h => h⟩
  let wG : G.Walk u₀.1 u₁.1 := wJ.map gJ
  have hwG_path : wG.IsPath := Walk.IsPath.mk' (by rw [Walk.support_map]; exact hwJ_path.support_nodup.map Subtype.val_injective)
  have hr_nmem : r ∉ wG.support := by
    intro hr_mem
    rw [Walk.support_map, List.mem_map] at hr_mem
    obtain ⟨x, _, hxr⟩ := hr_mem
    exact x.2 hxr
  have hru0 : G.Adj r u₀.1 := (hroot_adj u₀).mpr (Or.inl rfl)
  have hru1 : G.Adj u₁.1 r := ((hroot_adj u₁).mpr (Or.inr rfl)).symm
  have hwG_len : wG.length = (pairs.length - 1) + ∑ j : Fin pairs.length, (p j).length := by
    have h1 : wG.length = w_end.length := by simp [wG, wJ]
    have hsum_eq : (∑ i : Fin (pairs.length - 1 + 1), (p ⟨i.1, by omega⟩).length) =
        ∑ j : Fin pairs.length, (p j).length := by
      refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => ?_
      rfl
    rw [h1, hw_end_len, hsum_eq]
  have hlen2 : 2 ≤ wG.length + 1 := by omega
  have hcyc : (Walk.cons hru0 (wG.append (Walk.cons hru1 Walk.nil))).IsCycle :=
    cycle_from_root_path hru0 hru1 wG hwG_path hr_nmem hlen2
  have hcyc_len : (Walk.cons hru0 (wG.append (Walk.cons hru1 Walk.nil))).length = 2 ^ kpow := by
    simp only [Walk.length_cons, Walk.length_append, Walk.length_nil]
    have hsum_add : ∑ j : Fin pairs.length, ((p j).length + 1) =
        (∑ j : Fin pairs.length, (p j).length) + pairs.length := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    rw [hwG_len]
    omega
  exact hnd_G ⟨kpow, r, _, hkpow, hcyc, hcyc_len⟩

private lemma card_reach_eq_block {V : Type} [Fintype V] (G : SimpleGraph V) (r : V)
    (a v : {w : V // w ≠ r})
    (hav : ((G.induce {v : V | v ≠ r}).deleteEdges {e | (G.induce {v : V | v ≠ r}).IsBridge e}).Reachable a v)
    (instF : Fintype {w : V // w ≠ r})
    (instD : DecidablePred (((G.induce {v : V | v ≠ r}).deleteEdges {e | (G.induce {v : V | v ≠ r}).IsBridge e}).Reachable v))
    (instFC : Fintype {w : {w : V // w ≠ r} // ((G.induce {v : V | v ≠ r}).deleteEdges {e | (G.induce {v : V | v ≠ r}).IsBridge e}).Reachable a w}) :
    (@Finset.filter {w : V // w ≠ r} _ instD (@Finset.univ _ instF)).card = @Fintype.card _ instFC := by
  let K := (G.induce {v : V | v ≠ r}).deleteEdges {e | (G.induce {v : V | v ≠ r}).IsBridge e}
  change (@Finset.filter _ (fun w => K.Reachable v w) instD (@Finset.univ _ instF)).card =
    (@Finset.univ _ instFC).card
  refine Finset.card_bij (fun w hw => ⟨w, hav.trans (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ => @Finset.mem_univ _ instFC _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instF x.1, hav.symm.trans x.2⟩, Subtype.ext rfl⟩)

private lemma card_reach_eq_all {V : Type} [Fintype V] (G : SimpleGraph V) (r : V)
    (hall : ∀ u v : {w : V // w ≠ r},
      ((G.induce {v : V | v ≠ r}).deleteEdges {e | (G.induce {v : V | v ≠ r}).IsBridge e}).Reachable u v)
    (u : {w : V // w ≠ r})
    (instF : Fintype {w : V // w ≠ r})
    (instD : DecidablePred (((G.induce {v : V | v ≠ r}).deleteEdges {e | (G.induce {v : V | v ≠ r}).IsBridge e}).Reachable u))
    (instFC : Fintype {w : V // w ≠ r}) :
    (@Finset.filter {w : V // w ≠ r} _ instD (@Finset.univ _ instF)).card = @Fintype.card _ instFC := by
  rw [Finset.filter_true_of_mem fun w _ => hall u w]
  exact @Fintype.card_congr _ _ instF instFC (Equiv.refl _)

private lemma solution_bridge_case (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V)
    (hG_dother : ∀ v, v ≠ r → G.degree v = 3)
    (hG_br : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u, v))
    (hnd_G : ¬ dyadicDef G)
    (u₀ u₁ : {v : V // v ≠ r})
    (hroot_adj : ∀ v : {v : V // v ≠ r}, G.Adj r v.1 ↔ v = u₀ ∨ v = u₁)
    (hJ_conn : (G.induce {w : V | w ≠ r}).Connected)
    (h_ex_br : ∃ e, (G.induce {w : V | w ≠ r}).IsBridge e) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (s : Fin n),
      rootedDef H s ∧ blockWidthDef H s = blockWidthDef G r ∧
      n ≤ orderBoundDef (blockWidthDef H s) ∧ ¬ dyadicDef H := by
  let J := G.induce {w : V | w ≠ r}
  let K := J.deleteEdges {e | J.IsBridge e}
  let d := blockWidthDef G r
  let P₀_path := (hJ_conn.preconnected u₀ u₁).some.toPath
  let P₀ := P₀_path.1
  have hP₀ : P₀.IsPath := P₀_path.2
  let pairs := extractPairs J u₁ P₀ u₀
  have hne_nil : pairs ≠ [] := extractPairs_ne_nil J u₁ P₀ u₀
  have hpos_len : 0 < pairs.length := List.length_pos_of_ne_nil hne_nil
  have hge2 : 2 ≤ pairs.length := by
    by_contra hlt2
    have hlen1 : (extractPairs (G.induce {w | w ≠ r}) u₁ P₀ u₀).length = 1 := by
      have hlt' : ¬ 2 ≤ pairs.length := hlt2
      change pairs.length = 1
      omega
    have hall_K : ∀ x y : {w : V // w ≠ r}, K.Reachable x y := by
      intro x y
      obtain ⟨ix, hKx⟩ := chain_cover G r hG_br u₀ u₁ hroot_adj hJ_conn P₀ x
      obtain ⟨iy, hKy⟩ := chain_cover G r hG_br u₀ u₁ hroot_adj hJ_conn P₀ y
      have hixy : ix = iy := Fin.ext (by omega)
      rw [hixy] at hKx
      exact hKx.symm.trans hKy
    obtain ⟨e, he_br⟩ := h_ex_br
    have hsep := J_bridge_separates G r hG_br u₀ u₁ hroot_adj hJ_conn e he_br
    have hK_01 : (J.deleteEdges {e}).Reachable u₀ u₁ :=
      (hall_K u₀ u₁).mono (deleteEdges_anti (Set.singleton_subset_iff.mpr (show e ∈ {e' | J.IsBridge e'} from he_br)))
    exact hsep hK_01
  let C_set : Fin pairs.length → Set {w : V // w ≠ r} := fun j =>
    {v : {w : V // w ≠ r} | K.Reachable pairs[j.1].1 v}
  let C : Fin pairs.length → Type := fun j => C_set j
  let B : ∀ j, SimpleGraph (C j) := fun j => J.induce (C_set j)
  let a_blk : ∀ j, C j := fun j => ⟨pairs[j.1].1, Reachable.refl _⟩
  let b_blk : ∀ j, C j := fun j =>
    ⟨pairs[j.1].2, extractPairs_intra J u₁ P₀ u₀ (Reachable.refl u₀) pairs[j.1] (List.getElem_mem j.2)⟩
  have hB_props := block_degrees_and_endpoints G r hG_dother hG_br u₀ u₁ hroot_adj hJ_conn P₀ hP₀ hge2
  have hab : ∀ j, a_blk j ≠ b_blk j := fun j heq =>
    (hB_props j).1 (congrArg Subtype.val heq)
  have hB_conn : ∀ j, (B j).Connected := fun j => (block_bridgeless J pairs[j.1].1).1
  have hB_br : ∀ (j : Fin pairs.length) ⦃x y : C j⦄, (B j).Adj x y → ¬ (B j).IsBridge s(x, y) :=
    fun j x y hadj => (block_bridgeless J pairs[j.1].1).2 hadj
  have hdeg_a : ∀ j, (B j).degree (a_blk j) = 2 := fun j => by
    convert (hB_props j).2.1
  have hdeg_b : ∀ j, (B j).degree (b_blk j) = 2 := fun j => by
    convert (hB_props j).2.2.1
  have hdeg_int : ∀ j (x : C j), x ≠ a_blk j → x ≠ b_blk j → (B j).degree x = 3 :=
    fun j x hxa hxb => by
      convert (hB_props j).2.2.2.1 x (fun h => hxa (Subtype.ext h)) (fun h => hxb (Subtype.ext h))
  have hcard4 : ∀ j, 4 ≤ Fintype.card (C j) := fun j => (hB_props j).2.2.2.2
  have hcle : ∀ j, Fintype.card (C j) ≤ d := by
    intro j
    dsimp [d, blockWidthDef]
    refine le_trans (le_of_eq ?_) (Finset.le_sup (by exact Finset.mem_univ pairs[j.1].1))
    exact (card_reach_eq_block G r pairs[j.1].1 pairs[j.1].1 (Reachable.refl _) _ _ _).symm
  have hd_le_sup : d ≤ Finset.univ.sup (fun j : Fin pairs.length => Fintype.card (C j)) := by
    dsimp [d, blockWidthDef]
    refine Finset.sup_le fun v _ => ?_
    obtain ⟨j, hKj⟩ := chain_cover G r hG_br u₀ u₁ hroot_adj hJ_conn P₀ v
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun k => Fintype.card (C k)) (Finset.mem_univ j))
    exact card_reach_eq_block G r pairs[j.1].1 v hKj _ _ _
  let j_univ_ne : (Finset.univ : Finset (Fin pairs.length)).Nonempty := ⟨⟨0, hpos_len⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin pairs.length)) j_univ_ne
    (fun j => Fintype.card (C j))
  have hd_eq_sup : d = Finset.univ.sup (fun j : Fin pairs.length => Fintype.card (C j)) :=
    le_antisymm hd_le_sup (Finset.sup_le fun j _ => hcle j)
  have hj₀_card : Fintype.card (C j₀) = d := by rw [← hj₀_eq, ← hd_eq_sup]
  have hd4 : 4 ≤ d := by rw [← hj₀_card]; exact hcard4 j₀
  -- Finite dictionary of path-length inventories
  let α := ↥(Finset.Icc 2 d).powerset
  have hcard_alpha : Fintype.card α ≤ 2 ^ d := by
    rw [Fintype.card_coe, Finset.card_powerset, Nat.card_Icc]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  let L_set : Fin pairs.length → Finset ℕ := fun j =>
    (Finset.Icc 2 d).filter (fun len => ∃ q : (B j).Walk (a_blk j) (b_blk j), q.IsPath ∧ q.length + 1 = len)
  have hL_sub : ∀ j, L_set j ⊆ Finset.Icc 2 d := fun j => Finset.filter_subset _ _
  have hL_ne : ∀ j, (L_set j).Nonempty := by
    intro j
    let q := ((hB_conn j).preconnected (a_blk j) (b_blk j)).some.toPath
    have hpos_q : 0 < q.1.length := walk_length_pos_of_ne (hab j) q.1
    have hsup_len : q.1.support.length = q.1.length + 1 := Walk.length_support q.1
    have hle_d : q.1.length + 1 ≤ d := by
      rw [← hsup_len]
      exact le_trans (q.2.support_nodup.length_le_card) (hcle j)
    refine ⟨q.1.length + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle_d⟩, q.1, q.2, rfl⟩⟩
  let S : α → Finset ℕ := fun t => t.1
  have hS : ∀ t : α, S t ⊆ Finset.Icc 2 d := fun t => Finset.mem_powerset.mp t.2
  let typeOf : Fin pairs.length → α := fun j => ⟨L_set j, Finset.mem_powerset.mpr (hL_sub j)⟩
  let c : α → ℕ := fun t => (Finset.univ.filter (fun j : Fin pairs.length => typeOf j = t)).card
  have hc_ne : ∀ t : α, 0 < c t → (S t).Nonempty := by
    intro t ht
    obtain ⟨j, hj⟩ := Finset.card_pos.mp ht
    have heq : typeOf j = t := (Finset.mem_filter.mp hj).2
    rw [← heq]
    exact hL_ne j
  have havoid : avoidsDyadic c S := by
    intro kpow hkpow f hf
    let e_fib : ∀ t : α, Fin (c t) ≃ {j : Fin pairs.length // typeOf j = t} := fun t =>
      (Fintype.equivFinOfCardEq (Fintype.card_subtype _)).symm
    let Φ : (Σ t : α, Fin (c t)) ≃ Fin pairs.length :=
      (Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaFiberEquiv typeOf)
    have hΦ_type : ∀ j : Fin pairs.length, typeOf j = (Φ.symm j).1 := by
      intro j
      have h1 : Φ (Φ.symm j) = j := Φ.apply_symm_apply j
      dsimp [Φ] at h1
      have h2 := congrArg typeOf h1
      exact ((e_fib (Φ.symm j).1 (Φ.symm j).2).2).symm.trans h2 |>.symm
    have hex_p : ∀ j : Fin pairs.length,
        ∃ q : (B j).Walk (a_blk j) (b_blk j), q.IsPath ∧ q.length + 1 = f (Φ.symm j).1 (Φ.symm j).2 := by
      intro j
      have hmem : f (Φ.symm j).1 (Φ.symm j).2 ∈ L_set j := by
        have := hf (Φ.symm j).1 (Φ.symm j).2
        change f (Φ.symm j).1 (Φ.symm j).2 ∈ S (Φ.symm j).1 at this
        exact (congrArg (fun t => f (Φ.symm j).1 (Φ.symm j).2 ∈ S t) (hΦ_type j).symm).mp this
      exact (Finset.mem_filter.mp hmem).2
    let p : ∀ j : Fin pairs.length, (B j).Walk (a_blk j) (b_blk j) := fun j => (hex_p j).choose
    have hp_spec : ∀ j, (p j).IsPath ∧ (p j).length + 1 = f (Φ.symm j).1 (Φ.symm j).2 :=
      fun j => (hex_p j).choose_spec
    have hsum_eq : ∑ j : Fin pairs.length, ((p j).length + 1) = ∑ t : α, ∑ i : Fin (c t), f t i := by
      calc ∑ j : Fin pairs.length, ((p j).length + 1)
          = ∑ j : Fin pairs.length, f (Φ.symm j).1 (Φ.symm j).2 :=
            Finset.sum_congr rfl fun j _ => (hp_spec j).2
        _ = ∑ x : Σ t : α, Fin (c t), f x.1 x.2 :=
            (Fintype.sum_equiv Φ.symm _ _ fun _ => rfl)
        _ = ∑ t : α, ∑ i : Fin (c t), f t i :=
            Fintype.sum_sigma (fun x : Σ t : α, Fin (c t) => f x.1 x.2)
    rw [← hsum_eq]
    exact stitch_block_paths G r hG_br u₀ u₁ hroot_adj hJ_conn P₀ hP₀ hnd_G hge2 p
      (fun j => (hp_spec j).1) kpow hkpow
  obtain ⟨c', hc'_le, hc'_pos, hc'_avoid, hc'_bound⟩ :=
    shrink_multiset d hd4 hcard_alpha S hS c hc_ne havoid
  let t₀ := typeOf j₀
  have hc_t₀ : 1 ≤ c t₀ := Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hc'_t₀ : 1 ≤ c' t₀ := hc'_pos t₀ hc_t₀
  let m' := ∑ t : α, c' t
  have hm' : 1 ≤ m' := le_trans hc'_t₀ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t₀))
  let e_sigma : (Σ t : α, Fin (c' t)) ≃ Fin m' :=
    Fintype.equivFinOfCardEq (by simp [m', Fintype.card_sigma])
  let rep : ∀ t : α, 0 < c' t → Fin pairs.length := fun t ht =>
    if h : t = t₀ then j₀
    else (Finset.card_pos.mp (lt_of_lt_of_le ht (hc'_le t))).choose
  have hrep_type : ∀ t (ht : 0 < c' t), typeOf (rep t ht) = t := by
    intro t ht
    dsimp [rep]
    split_ifs with h
    · exact h.symm
    · exact (Finset.mem_filter.mp (Finset.card_pos.mp (lt_of_lt_of_le ht (hc'_le t))).choose_spec).2
  let kept : Fin m' → Fin pairs.length := fun k =>
    let x := e_sigma.symm k
    rep x.1 (lt_of_le_of_lt (Nat.zero_le _) x.2.2)
  have hkept_type : ∀ k, typeOf (kept k) = (e_sigma.symm k).1 := fun k =>
    hrep_type _ (lt_of_le_of_lt (Nat.zero_le _) (e_sigma.symm k).2.2)
  let C' : Fin m' → Type := fun k => C (kept k)
  let B' : ∀ k, SimpleGraph (C' k) := fun k => B (kept k)
  let a' : ∀ k, C' k := fun k => a_blk (kept k)
  let b' : ∀ k, C' k := fun k => b_blk (kept k)
  have hk0' : ∃ k₀ : Fin m', Fintype.card (C' k₀) = d := by
    refine ⟨e_sigma ⟨t₀, ⟨0, hc'_t₀⟩⟩, ?_⟩
    have heq : kept (e_sigma ⟨t₀, ⟨0, hc'_t₀⟩⟩) = j₀ := by
      dsimp [kept, rep]
      rw [e_sigma.symm_apply_apply]
      exact dif_pos rfl
    dsimp [C']; rw [heq]; exact hj₀_card
  have hno_dyadic_block : ∀ (k : Fin m') (kpow : ℕ) (v : C' k) (w : (B' k).Walk v v),
      2 ≤ kpow → w.IsCycle → w.length ≠ 2 ^ kpow := by
    intro k kpow v w hkpow hcyc hlen
    let f_G : B' k →g G := ⟨fun x => x.1.1, fun h => h⟩
    have hf_inj : Function.Injective f_G := fun x y h => Subtype.ext (Subtype.ext h)
    exact hnd_G ⟨kpow, f_G v, w.map f_G, hkpow, isCycle_map_of_injective f_G hf_inj hcyc,
      by rw [Walk.length_map, hlen]⟩
  have hno_dyadic_chain : ∀ (kpow : ℕ) (p : ∀ k : Fin m', (B' k).Walk (a' k) (b' k)),
      2 ≤ kpow → (∀ k, (p k).IsPath) → 1 + ∑ k, ((p k).length + 1) ≠ 2 ^ kpow := by
    intro kpow p hkpow hp_path
    let f : ∀ t : α, Fin (c' t) → ℕ := fun t i => (p (e_sigma ⟨t, i⟩)).length + 1
    have hf_mem : ∀ t i, f t i ∈ S t := by
      intro t i
      let k := e_sigma ⟨t, i⟩
      have hpos_p : 0 < (p k).length := walk_length_pos_of_ne (hab (kept k)) (p k)
      have hsup_len : (p k).support.length = (p k).length + 1 := Walk.length_support (p k)
      have hle_d : f t i ≤ d := by
        dsimp [f]
        rw [← hsup_len]
        exact le_trans ((hp_path k).support_nodup.length_le_card) (hcle (kept k))
      have hmemL : f t i ∈ L_set (kept k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f, k] at *; omega, hle_d⟩, p k, hp_path k, rfl⟩
      have htype_k : typeOf (kept k) = t := by
        rw [hkept_type k, e_sigma.symm_apply_apply]
      exact (congrArg (fun x => f t i ∈ S x) htype_k).mp hmemL
    have hsum_f : ∑ k : Fin m', ((p k).length + 1) = ∑ t : α, ∑ i : Fin (c' t), f t i := by
      calc ∑ k : Fin m', ((p k).length + 1)
          = ∑ x : Σ t : α, Fin (c' t), f x.1 x.2 :=
            (Fintype.sum_equiv e_sigma _ _ fun x => rfl).symm
        _ = ∑ t : α, ∑ i : Fin (c' t), f t i :=
            Fintype.sum_sigma (fun x : Σ t : α, Fin (c' t) => f x.1 x.2)
    rw [hsum_f]
    exact hc'_avoid kpow hkpow f hf_mem
  have hsize : 1 + ∑ k : Fin m', Fintype.card (C' k) ≤ orderBoundDef d := by
    let carries := 2 * (d + 1) ^ (2 ^ d) * (d ^ 2 * (2 ^ d) + 2)
    have hm'_bound : m' ≤ 2 ^ d * 2 ^ (2 * 2 ^ carries) := by
      calc m' = ∑ t : α, c' t := rfl
        _ ≤ ∑ _t : α, 2 ^ (2 * 2 ^ carries) := Finset.sum_le_sum fun t _ => hc'_bound t
        _ = Fintype.card α * 2 ^ (2 * 2 ^ carries) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ d * 2 ^ (2 * 2 ^ carries) := Nat.mul_le_mul_right _ hcard_alpha
    calc 1 + ∑ k : Fin m', Fintype.card (C' k)
        ≤ 1 + ∑ _k : Fin m', d := Nat.add_le_add_left (Finset.sum_le_sum fun k _ => hcle (kept k)) 1
      _ = 1 + m' * d := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ 1 + (2 ^ d * 2 ^ (2 * 2 ^ carries)) * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hm'_bound) 1
      _ = orderBoundDef d := by
        dsimp [orderBoundDef, carries]
        rw [Nat.mul_comm (2 ^ d * _) d, ← Nat.mul_assoc d (2 ^ d)]
  obtain ⟨V_H, _, H, _, s_H, hH_rooted, hH_bw, hH_card, hH_nd⟩ :=
    build_H_from_blocks hm' C' B' a' b' (fun k => hab (kept k)) (fun k => hB_conn (kept k))
      (fun k x y hadj => hB_br (kept k) hadj) (fun k => hdeg_a (kept k)) (fun k => hdeg_b (kept k))
      (fun k x => hdeg_int (kept k) x) d hk0' (fun k => hcle (kept k))
      hno_dyadic_block hno_dyadic_chain hsize
  obtain ⟨H_fin, instH_fin, s_fin, hr_fin, hbw_fin, hnd_fin⟩ :=
    transport_rooted_blockWidth_nd V_H H s_H hH_rooted hH_nd
  exact ⟨Fintype.card V_H, H_fin, instH_fin, s_fin, hr_fin, hbw_fin.trans hH_bw,
    by rw [hbw_fin, hH_bw]; exact hH_card, hnd_fin⟩

theorem solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R4.H1 := by
  classical
  intro V G instV instAdj r hrooted hnd_G
  change rootedDef G r at hrooted
  change ¬ dyadicDef G at hnd_G
  obtain ⟨hG_conn, hG_dr, hG_dother, hG_br⟩ := hrooted
  obtain ⟨u₀, u₁, _hu_ne, hroot_adj⟩ := neighbors_of_root G r hG_dr
  have hJ_conn : (G.induce {w : V | w ≠ r}).Connected :=
    J_connected G r hG_conn hG_br u₀ u₁ hroot_adj
  let J := G.induce {w : V | w ≠ r}
  let K := J.deleteEdges {e | J.IsBridge e}
  let d := blockWidthDef G r
  by_cases h_ex_br : ∃ e, J.IsBridge e
  · exact solution_bridge_case V G r hG_dother hG_br hnd_G u₀ u₁ hroot_adj hJ_conn h_ex_br
  · -- Case 1: J has no bridges, so G is a single block of size 1 + d ≤ orderBound d
    have hall_K : ∀ u v : {w : V // w ≠ r}, K.Reachable u v := by
      intro u v
      obtain ⟨w⟩ := hJ_conn.preconnected u v
      exact ⟨w.toDeleteEdges {e | J.IsBridge e} fun e _ he => h_ex_br ⟨e, he⟩⟩
    have hd_eq : d = Fintype.card {w : V // w ≠ r} := by
      dsimp [d, blockWidthDef]
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun u _ => ?_
        exact (card_reach_eq_all G r hall_K u _ _ _).le
      · refine le_trans (le_of_eq ?_) (Finset.le_sup (by exact Finset.mem_univ u₀))
        exact (card_reach_eq_all G r hall_K u₀ _ _ _).symm
    have hcard_V : Fintype.card V = 1 + d := by
      have heq := Fintype.card_subtype_compl (fun w : V => w = r)
      have hle : Fintype.card {w : V // w = r} ≤ Fintype.card V := Fintype.card_subtype_le _
      have h1 : Fintype.card {w : V // w = r} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨r, rfl⟩, fun x => Subtype.ext x.2⟩
      have hne : Fintype.card {w : V // ¬ w = r} = d := by rw [hd_eq]
      omega
    have hcard_le : Fintype.card V ≤ orderBoundDef d := by
      rw [hcard_V]
      dsimp [orderBoundDef]
      set carries := 2 * (d + 1) ^ (2 ^ d) * (d ^ 2 * 2 ^ d + 2)
      set cap := 2 ^ d * 2 ^ (2 * 2 ^ carries)
      have h1 : 0 < 2 ^ d := Nat.pow_pos (by norm_num)
      have h2 : 0 < 2 ^ (2 * 2 ^ carries) := Nat.pow_pos (by norm_num)
      have hmul : 0 < cap := Nat.mul_pos h1 h2
      have hd_mul : d ≤ d * cap := Nat.le_mul_of_pos_right d hmul
      have hassoc : d * 2 ^ d * 2 ^ (2 * 2 ^ carries) = d * cap := by dsimp [cap]; ring
      omega
    obtain ⟨H_fin, instH_fin, s_fin, hr_fin, hbw_fin, hnd_fin⟩ :=
      transport_rooted_blockWidth_nd V G r ⟨hG_conn, hG_dr, hG_dother, hG_br⟩ hnd_G
    have hle_H : Fintype.card V ≤ orderBoundDef (blockWidthDef H_fin s_fin) := by
      rw [hbw_fin]; exact hcard_le
    exact ⟨Fintype.card V, H_fin, instH_fin, s_fin, hr_fin, hbw_fin, hle_H, hnd_fin⟩

end Erdos64Assembly

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R4.H1 :=
  Erdos64Assembly.solution
