import OMAStatements.S_arxiv_2211_16302
import Mathlib

open OMA.S_arxiv_2211_16302
open scoped Classical

namespace OMA2211Proof

private lemma part1_iter {A : Type} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    (φ u : A) (hu : D u = D φ * u) :
    ∀ i : ℕ, D^[i] u = expDerivSeq D φ i * u
  | 0 => by simp [expDerivSeq]
  | i + 1 => by
    rw [Function.iterate_succ_apply', part1_iter D φ u hu i, D.leibniz, hu]
    simp only [expDerivSeq, smul_eq_mul]
    ring

/-- The coefficient factor `1 / (k!^v * v!)` as a rational. -/
private noncomputable def partCoeff (k v : ℕ) : ℚ :=
  (((k.factorial ^ v * v.factorial : ℕ) : ℚ))⁻¹

private lemma partCoeff_zero_right (k : ℕ) : partCoeff k 0 = 1 := by
  simp [partCoeff]

/-- Monomial indexed by a `ℕ →₀ ℕ` partition vector supported on positive integers. -/
private noncomputable def partWeight {A : Type} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (φ : A) (p : ℕ →₀ ℕ) : A :=
  ∏ k ∈ p.support, partCoeff k (p k) • (D^[k] φ) ^ (p k)

private lemma partWeight_eq_prod_superset {A : Type} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (φ : A) (p : ℕ →₀ ℕ) (S : Finset ℕ) (hS : p.support ⊆ S) :
    partWeight D φ p = ∏ k ∈ S, partCoeff k (p k) • (D^[k] φ) ^ (p k) := by
  unfold partWeight
  refine Finset.prod_subset hS fun k _ hk => ?_
  have h0 : p k = 0 := Finsupp.notMem_support_iff.mp hk
  simp [h0, partCoeff_zero_right]

/-- The finite set of `p : ℕ →₀ ℕ` with `p 0 = 0` and `∑ k ∈ p.support, k * p k = i`. -/
private noncomputable def fsPartitionsOf (i : ℕ) : Finset (ℕ →₀ ℕ) :=
  (partitionsOf i).image fun m =>
    ∑ j : Fin i, Finsupp.single (j.1 + 1) (m j)

private lemma mem_fsPartitionsOf_iff {i : ℕ} (p : ℕ →₀ ℕ) :
    p ∈ fsPartitionsOf i ↔ p 0 = 0 ∧ (∑ k ∈ p.support, k * p k) = i := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    have hm_sum : ∑ j : Fin i, (j.1 + 1) * m j = i := (Finset.mem_filter.mp hm).2
    have hval : ∀ k : ℕ, (∑ j : Fin i, Finsupp.single (j.1 + 1) (m j)) k =
        if hk : 1 ≤ k ∧ k ≤ i then m ⟨k - 1, by omega⟩ else 0 := by
      intro k
      rw [Finsupp.finsetSum_apply]
      by_cases hk : 1 ≤ k ∧ k ≤ i
      · rw [dif_pos hk]
        calc ∑ j : Fin i, (Finsupp.single (j.1 + 1) (m j) : ℕ →₀ ℕ) k
            = ∑ j : Fin i, if j = ⟨k - 1, by omega⟩ then m ⟨k - 1, by omega⟩ else 0 :=
              Finset.sum_congr rfl fun j _ => by
                by_cases hj : j = ⟨k - 1, by omega⟩
                · subst hj
                  have he : k - 1 + 1 = k := by omega
                  simp only [he, Finsupp.single_eq_same, ↓reduceIte]
                · have hne : j.1 + 1 ≠ k := fun h => hj (Fin.ext (by dsimp; omega))
                  simp [Finsupp.single_eq_of_ne hne.symm, hj]
          _ = m ⟨k - 1, by omega⟩ := by simp
      · rw [dif_neg hk]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : j.1 + 1 ≠ k := by omega
        exact Finsupp.single_eq_of_ne hne.symm
    refine ⟨by rw [hval 0]; simp, ?_⟩
    have hsub : (∑ j : Fin i, Finsupp.single (j.1 + 1) (m j)).support ⊆ Finset.Icc 1 i := by
      intro k hk
      rw [Finsupp.mem_support_iff, hval k] at hk
      by_cases h : 1 ≤ k ∧ k ≤ i
      · exact Finset.mem_Icc.mpr h
      · rw [dif_neg h] at hk; exact (hk rfl).elim
    calc ∑ k ∈ (∑ j : Fin i, Finsupp.single (j.1 + 1) (m j)).support,
            k * (∑ j : Fin i, Finsupp.single (j.1 + 1) (m j)) k
        = ∑ k ∈ Finset.Icc 1 i, k * (∑ j : Fin i, Finsupp.single (j.1 + 1) (m j)) k :=
          Finset.sum_subset hsub fun k _ hk => by
            rw [Finsupp.notMem_support_iff.mp hk, mul_zero]
      _ = ∑ j : Fin i, (j.1 + 1) * m j := by
          refine (Finset.sum_bij (fun (j : Fin i) _ => j.1 + 1) ?_ ?_ ?_ ?_).symm
          · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j1 _ j2 _ he; exact Fin.ext (by omega)
          · intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
            exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
          · intro j _
            rw [hval (j.1 + 1), dif_pos ⟨by omega, by omega⟩]
            have : (⟨j.1 + 1 - 1, by omega⟩ : Fin i) = j := Fin.ext (show j.1 + 1 - 1 = j.1 by omega)
            rw [this]
      _ = i := hm_sum
  · rintro ⟨hp0, hpsum⟩
    let m : Fin i → ℕ := fun j => p (j.1 + 1)
    have hsupp_sub : p.support ⊆ Finset.Icc 1 i := by
      intro k hk
      have hpos : 0 < p k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
      have hk_ne : k ≠ 0 := fun h => by subst h; rw [hp0] at hpos; omega
      have hk_le : k ≤ i := by
        have hle : k * p k ≤ ∑ x ∈ p.support, x * p x :=
          Finset.single_le_sum (f := fun x => x * p x) (fun _ _ => Nat.zero_le _) hk
        have : k ≤ k * p k := Nat.le_mul_of_pos_right k hpos
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, hk_le⟩
    have hm_sum : ∑ j : Fin i, (j.1 + 1) * m j = i := by
      calc ∑ j : Fin i, (j.1 + 1) * m j
          = ∑ k ∈ Finset.Icc 1 i, k * p k :=
            Finset.sum_bij (fun j _ => j.1 + 1)
              (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun _ _ _ _ he => Fin.ext (by omega))
              (fun k hk => ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
                by have := Finset.mem_Icc.mp hk; dsimp; omega⟩)
              (fun j _ => rfl)
        _ = ∑ k ∈ p.support, k * p k :=
            (Finset.sum_subset hsupp_sub fun k _ hk => by
              rw [Finsupp.notMem_support_iff.mp hk, mul_zero]).symm
        _ = i := hpsum
    have hm_mem : m ∈ partitionsOf i := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, hm_sum⟩
      rw [Finset.mem_range]
      have hle : (j.1 + 1) * m j ≤ ∑ x : Fin i, (x.1 + 1) * m x :=
        Finset.single_le_sum (f := fun x : Fin i => (x.1 + 1) * m x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have : m j ≤ (j.1 + 1) * m j := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine Finset.mem_image.mpr ⟨m, hm_mem, ?_⟩
    ext k
    rw [Finsupp.finsetSum_apply]
    by_cases hk : 1 ≤ k ∧ k ≤ i
    · calc ∑ j : Fin i, (Finsupp.single (j.1 + 1) (m j) : ℕ →₀ ℕ) k
          = ∑ j : Fin i, if j = ⟨k - 1, by omega⟩ then m ⟨k - 1, by omega⟩ else 0 :=
            Finset.sum_congr rfl fun j _ => by
              by_cases hj : j = ⟨k - 1, by omega⟩
              · subst hj; simp [show k - 1 + 1 = k by omega]
              · have hne : j.1 + 1 ≠ k := fun h => hj (Fin.ext (by dsimp; omega))
                simp [Finsupp.single_eq_of_ne hne.symm, hj]
        _ = p k := by simp [m, show k - 1 + 1 = k by omega]
    · have hp_k : p k = 0 := by
        by_contra hne
        have := Finset.mem_Icc.mp (hsupp_sub (Finsupp.mem_support_iff.mpr hne))
        exact hk this
      rw [hp_k]
      refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (by omega)

private lemma faaDiBruno_eq_fs {A : Type} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (φ : A) (i : ℕ) :
    faaDiBruno D φ i = (i.factorial : ℚ) • ∑ p ∈ fsPartitionsOf i, partWeight D φ p := by
  unfold faaDiBruno fsPartitionsOf
  congr 1
  symm
  refine Finset.sum_image (fun m1 _ m2 _ heq => ?_) |> fun h => h.trans ?_
  · funext j
    have h1 := congrArg (fun p : ℕ →₀ ℕ => p (j.1 + 1)) heq
    simp only [Finsupp.finsetSum_apply] at h1
    have hsim : ∀ m : Fin i → ℕ,
        ∑ x : Fin i, (Finsupp.single (x.1 + 1) (m x) : ℕ →₀ ℕ) (j.1 + 1) = m j := fun m => by
      calc ∑ x : Fin i, (Finsupp.single (x.1 + 1) (m x) : ℕ →₀ ℕ) (j.1 + 1)
          = ∑ x : Fin i, if x = j then m j else 0 := Finset.sum_congr rfl fun x _ => by
            by_cases hx : x = j
            · subst hx; simp
            · have hne : j.1 + 1 ≠ x.1 + 1 := fun h => hx (Fin.ext (by omega))
              simp [Finsupp.single_eq_of_ne hne, hx]
        _ = m j := by simp
    rw [hsim m1, hsim m2] at h1
    exact h1
  · refine Finset.sum_congr rfl fun m _ => ?_
    set p : ℕ →₀ ℕ := ∑ j : Fin i, Finsupp.single (j.1 + 1) (m j)
    have hpm : ∀ j : Fin i, p (j.1 + 1) = m j := fun j => by
      simp only [p, Finsupp.finsetSum_apply]
      calc ∑ x : Fin i, (Finsupp.single (x.1 + 1) (m x) : ℕ →₀ ℕ) (j.1 + 1)
          = ∑ x : Fin i, if x = j then m j else 0 := Finset.sum_congr rfl fun x _ => by
            by_cases hx : x = j
            · subst hx; simp
            · have hne : j.1 + 1 ≠ x.1 + 1 := fun h => hx (Fin.ext (by omega))
              simp [Finsupp.single_eq_of_ne hne, hx]
        _ = m j := by simp
    have hsupp_sub : p.support ⊆ Finset.univ.image (fun j : Fin i => j.1 + 1) := by
      intro k hk
      have hne := Finsupp.mem_support_iff.mp hk
      simp only [p, Finsupp.finsetSum_apply] at hne
      rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨j, _, hj⟩
      have he : j.1 + 1 = k := by
        by_contra hne'; exact hj (Finsupp.single_eq_of_ne (Ne.symm hne'))
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, he⟩
    rw [partWeight_eq_prod_superset D φ p _ hsupp_sub]
    rw [Finset.prod_image (fun _ _ _ _ he => Fin.ext (by omega))]
    refine Finset.prod_congr rfl fun j _ => by simp [hpm j, partCoeff]

/-- Leibniz rule for a derivation on a finite product. -/
private lemma deriv_prod {A : Type} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    {ι : Type*} (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne
      rw [her, Finset.prod_insert (by simp [ha])]
      ring

private lemma deriv_pow {A : Type} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    (a : A) : ∀ n : ℕ, D (a ^ n) = (n : ℚ) • (a ^ (n - 1) * D a)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, D.leibniz, deriv_pow D a n, smul_eq_mul, smul_eq_mul]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      have hcast : ((k + 1 + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
      rw [hcast, add_smul, one_smul]
      simp only [Algebra.mul_smul_comm]
      rw [show a * (a ^ k * D a) = a ^ k * a * D a by ring]
      abel

private lemma partCoeff_mul_add_one (k v : ℕ) :
    ((v + 1 : ℚ) * (k.factorial : ℚ)) * partCoeff k (v + 1) = partCoeff k v := by
  unfold partCoeff
  have hk : ((k.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hv : ((v.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
  have hv1 : ((v + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

private lemma partCoeff_deriv (k v : ℕ) (hv : 1 ≤ v) (w : ℕ) :
    ((v : ℚ) * partCoeff k v) * partCoeff (k + 1) w =
    (((k + 1) * (w + 1) : ℕ) : ℚ) * (partCoeff k (v - 1) * partCoeff (k + 1) (w + 1)) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hv
  have hk : ((k.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hu : ((u.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  have hw : ((w.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w)
  have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u)
  have hw1 : ((w + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero w)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  unfold partCoeff
  simp only [Nat.add_sub_cancel, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

private lemma deriv_partWeight_eq {A : Type} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (φ : A) (p : ℕ →₀ ℕ) :
    D (partWeight D φ p) + D φ * partWeight D φ p =
      ((1 * (p 1 + 1) : ℕ) : ℚ) • partWeight D φ (p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) +
      ∑ k ∈ p.support, (((k + 1) * (p (k + 1) + 1) : ℕ) : ℚ) •
        partWeight D φ (p - (Finsupp.single k 1 : ℕ →₀ ℕ) + (Finsupp.single (k + 1) 1 : ℕ →₀ ℕ)) := by
  have hterm1 : D φ * partWeight D φ p =
      ((1 * (p 1 + 1) : ℕ) : ℚ) • partWeight D φ (p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) := by
    let S := insert 1 p.support
    rw [partWeight_eq_prod_superset D φ p S (Finset.subset_insert 1 p.support)]
    rw [partWeight_eq_prod_superset D φ (p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) S (by
      intro k hk
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hk
      by_cases h1 : k = 1
      · subst h1; exact Finset.mem_insert_self 1 _
      · simp only [Finsupp.single_eq_of_ne h1, add_zero] at hk
        exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hk))]
    rw [← Finset.mul_prod_erase S _ (Finset.mem_insert_self 1 p.support)]
    rw [← Finset.mul_prod_erase S (fun k => partCoeff k ((p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) k) •
      (D^[k] φ) ^ ((p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) k)) (Finset.mem_insert_self 1 p.support)]
    have hrest : ∏ k ∈ S.erase 1, partCoeff k ((p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) k) •
        (D^[k] φ) ^ ((p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) k) =
        ∏ k ∈ S.erase 1, partCoeff k (p k) • (D^[k] φ) ^ (p k) :=
      Finset.prod_congr rfl fun k hk => by
        have hne : 1 ≠ k := (Finset.ne_of_mem_erase hk).symm
        simp [Finsupp.add_apply, hne.symm]
    rw [hrest, ← mul_assoc, ← smul_mul_assoc]
    congr 1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Function.iterate_one, one_mul,
      pow_succ, smul_smul]
    have hc : partCoeff 1 (p 1) = ((p 1 + 1 : ℕ) : ℚ) * partCoeff 1 (p 1 + 1) := by
      have := partCoeff_mul_add_one 1 (p 1)
      simp only [Nat.factorial_one, Nat.cast_one, mul_one] at this
      push_cast at this ⊢; linarith
    rw [hc, Algebra.mul_smul_comm]; exact congrArg ((↑(p 1 + 1) * partCoeff 1 (p 1 + 1)) • ·) (mul_comm (D φ) ((D φ) ^ p 1))
  have hterm2 : D (partWeight D φ p) =
      ∑ k ∈ p.support, (((k + 1) * (p (k + 1) + 1) : ℕ) : ℚ) •
        partWeight D φ (p - (Finsupp.single k 1 : ℕ →₀ ℕ) + (Finsupp.single (k + 1) 1 : ℕ →₀ ℕ)) := by
    unfold partWeight
    rw [deriv_prod]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hpk_pos : 1 ≤ p k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    let q := p - (Finsupp.single k 1 : ℕ →₀ ℕ) + (Finsupp.single (k + 1) 1 : ℕ →₀ ℕ)
    let S := insert (k + 1) p.support
    have hq_supp : q.support ⊆ S := by
      intro x hx
      rw [Finsupp.mem_support_iff] at hx
      by_cases hx1 : x = k + 1
      · subst hx1; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr ?_)
        simp only [q, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne hx1, add_zero] at hx
        intro hp0; rw [hp0, Nat.zero_sub] at hx; exact hx rfl
    have hk_ne_k1 : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
    have hpair_sub : ({k, k + 1} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_of_mem hk
      · exact Finset.mem_insert_self _ _
    have hrest_eq : ∏ x ∈ S \ {k, k + 1}, partCoeff x (q x) • (D^[x] φ) ^ (q x) =
        ∏ x ∈ S \ {k, k + 1}, partCoeff x (p x) • (D^[x] φ) ^ (p x) :=
      Finset.prod_congr rfl fun x hx => by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [q, Finsupp.add_apply, Finsupp.tsub_apply, hx.2.1, hx.2.2]
    have hP_split : ∏ j ∈ p.support.erase k, partCoeff j (p j) • (D^[j] φ) ^ (p j) =
        (partCoeff (k + 1) (p (k + 1)) • (D^[k + 1] φ) ^ (p (k + 1))) *
        ∏ x ∈ S \ {k, k + 1}, partCoeff x (p x) • (D^[x] φ) ^ (p x) := by
      have hsub1 : p.support.erase k ⊆ S.erase k := Finset.erase_subset_erase k (Finset.subset_insert _ _)
      have heq1 : ∏ j ∈ p.support.erase k, partCoeff j (p j) • (D^[j] φ) ^ (p j) =
          ∏ j ∈ S.erase k, partCoeff j (p j) • (D^[j] φ) ^ (p j) :=
        Finset.prod_subset hsub1 fun x hx hnot => by
          have hx_ne : x ≠ k := Finset.ne_of_mem_erase hx
          have hx_nots : x ∉ p.support := fun hs => hnot (Finset.mem_erase.mpr ⟨hx_ne, hs⟩)
          simp [Finsupp.notMem_support_iff.mp hx_nots, partCoeff_zero_right]
      rw [heq1, ← Finset.mul_prod_erase (S.erase k) _
        (Finset.mem_erase.mpr ⟨hk_ne_k1.symm, Finset.mem_insert_self _ _⟩)]
      congr 1
      have : (S.erase k).erase (k + 1) = S \ {k, k + 1} := by
        ext x; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
      rw [this]
    have hQ_split : partWeight D φ q =
        (partCoeff k (p k - 1) • (D^[k] φ) ^ (p k - 1)) *
        (partCoeff (k + 1) (p (k + 1) + 1) • (D^[k + 1] φ) ^ (p (k + 1) + 1)) *
        ∏ x ∈ S \ {k, k + 1}, partCoeff x (p x) • (D^[x] φ) ^ (p x) := by
      rw [partWeight_eq_prod_superset D φ q S hq_supp]
      rw [← Finset.mul_prod_erase S _ (Finset.mem_insert_of_mem hk)]
      rw [← Finset.mul_prod_erase (S.erase k) _
        (Finset.mem_erase.mpr ⟨hk_ne_k1.symm, Finset.mem_insert_self _ _⟩)]
      have hqk : q k = p k - 1 := by
        simp [q, Finsupp.add_apply, Finsupp.tsub_apply]
      have hqk1 : q (k + 1) = p (k + 1) + 1 := by
        simp [q, Finsupp.add_apply, Finsupp.tsub_apply]
      have : (S.erase k).erase (k + 1) = S \ {k, k + 1} := by
        ext x; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
      rw [this, hqk, hqk1, hrest_eq, mul_assoc]
    unfold partWeight at hQ_split
    have hcl_eq : (∏ j ∈ @Finset.erase ℕ (fun a b => Classical.propDecidable (a = b)) p.support k,
          partCoeff j (p j) • (D^[j] φ) ^ p j) =
        partCoeff (k + 1) (p (k + 1)) • (D^[k + 1] φ) ^ p (k + 1) *
          ∏ x ∈ S \ {k, k + 1}, partCoeff x (p x) • (D^[x] φ) ^ p x := by
      refine (Finset.prod_congr ?_ (fun _ _ => rfl)).trans hP_split
      ext x; simp only [Finset.mem_erase]
    have hstep1 := congrArg (D (partCoeff k (p k) • (D^[k] φ) ^ p k) * ·) hcl_eq
    refine hstep1.trans (Eq.trans ?_ (congrArg ((((k + 1) * (p (k + 1) + 1) : ℕ) : ℚ) • ·) hQ_split).symm)
    rw [← mul_assoc, ← smul_mul_assoc]
    congr 1
    rw [D.map_smul, deriv_pow, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (partCoeff k (p k)) (p k : ℚ), partCoeff_deriv k (p k) hpk_pos (p (k + 1))]
    rw [Function.iterate_succ_apply']
    rw [smul_smul, ← mul_assoc]
    congr 1 <;> ring
  rw [hterm1, hterm2, add_comm]

private lemma part2_faaDiBruno {A : Type} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (φ : A) : ∀ i : ℕ, expDerivSeq D φ i = faaDiBruno D φ i := by
  intro i
  rw [faaDiBruno_eq_fs]
  induction i with
  | zero =>
    have h0 : fsPartitionsOf 0 = {0} := by
      ext p; rw [mem_fsPartitionsOf_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hp0, hsum⟩
        ext k
        by_cases hk : k = 0
        · subst hk; exact hp0
        · by_contra hne
          have hm : k ∈ p.support := Finsupp.mem_support_iff.mpr hne
          have hpos : 0 < k * p k := Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hne)
          have hle : k * p k ≤ ∑ x ∈ p.support, x * p x :=
            Finset.single_le_sum (f := fun x => x * p x) (fun _ _ => Nat.zero_le _) hm
          omega
      · rintro rfl; simp
    rw [h0]
    simp [expDerivSeq, partWeight]
  | succ i ih =>
    rw [expDerivSeq, ih, D.map_smul, mul_smul_comm, ← smul_add, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    have hstep : ∑ p ∈ fsPartitionsOf i, (D (partWeight D φ p) + D φ * partWeight D φ p) =
        ((i + 1 : ℕ) : ℚ) • ∑ q ∈ fsPartitionsOf (i + 1), partWeight D φ q := by
      have hexp : ∑ p ∈ fsPartitionsOf i, (D (partWeight D φ p) + D φ * partWeight D φ p) =
          (∑ p ∈ fsPartitionsOf i,
            ((1 * (p 1 + 1) : ℕ) : ℚ) • partWeight D φ (p + (Finsupp.single 1 1 : ℕ →₀ ℕ))) +
          (∑ p ∈ fsPartitionsOf i, ∑ k ∈ p.support,
            (((k + 1) * (p (k + 1) + 1) : ℕ) : ℚ) •
              partWeight D φ (p - (Finsupp.single k 1 : ℕ →₀ ℕ) + (Finsupp.single (k + 1) 1 : ℕ →₀ ℕ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => deriv_partWeight_eq D φ p
      rw [hexp]
      -- Reindex first sum by `q = p + single 1 1`
      have hsum1 : ∑ p ∈ fsPartitionsOf i,
            ((1 * (p 1 + 1) : ℕ) : ℚ) • partWeight D φ (p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) =
          ∑ q ∈ fsPartitionsOf (i + 1), ((1 * q 1 : ℕ) : ℚ) • partWeight D φ q := by
        calc ∑ p ∈ fsPartitionsOf i,
              ((1 * (p 1 + 1) : ℕ) : ℚ) • partWeight D φ (p + (Finsupp.single 1 1 : ℕ →₀ ℕ))
            = ∑ q ∈ (fsPartitionsOf i).image (· + (Finsupp.single 1 1 : ℕ →₀ ℕ)),
                ((1 * q 1 : ℕ) : ℚ) • partWeight D φ q := by
              rw [Finset.sum_image (fun p1 _ p2 _ heq => add_right_cancel heq)]
              refine Finset.sum_congr rfl fun p _ => by simp [Finsupp.add_apply]
          _ = ∑ q ∈ fsPartitionsOf (i + 1), ((1 * q 1 : ℕ) : ℚ) • partWeight D φ q := by
              refine Finset.sum_subset ?_ ?_
              · intro q hq
                rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
                rw [mem_fsPartitionsOf_iff] at hp ⊢
                refine ⟨by simp [Finsupp.add_apply, hp.1], ?_⟩
                have hsupp : (p + (Finsupp.single 1 1 : ℕ →₀ ℕ)).support ⊆ insert 1 p.support := by
                  intro k hk
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hk
                  by_cases h1 : k = 1
                  · subst h1; exact Finset.mem_insert_self _ _
                  · simp only [Finsupp.single_eq_of_ne h1, add_zero] at hk
                    exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hk)
                have hsum_eq : ∑ k ∈ insert 1 p.support, k * (p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) k =
                    (∑ k ∈ insert 1 p.support, k * p k) + 1 := by
                  have hsplit : ∀ k : ℕ, k * (p + (Finsupp.single 1 1 : ℕ →₀ ℕ)) k =
                      k * p k + if k = 1 then 1 else 0 := fun k => by
                    by_cases h1 : k = 1
                    · subst h1; simp [Finsupp.add_apply, mul_add]
                    · simp [Finsupp.add_apply, Finsupp.single_eq_of_ne h1, h1]
                  simp_rw [hsplit]
                  rw [Finset.sum_add_distrib]; simp
                rw [Finset.sum_subset hsupp (fun k _ hk => by
                  rw [Finsupp.notMem_support_iff.mp hk, mul_zero]), hsum_eq]
                rw [← Finset.sum_subset (Finset.subset_insert 1 p.support) (fun k _ hk => by
                  rw [Finsupp.notMem_support_iff.mp hk, mul_zero]), hp.2]
              · intro q hq hnot
                rw [mem_fsPartitionsOf_iff] at hq
                have hq1 : q 1 = 0 := by
                  by_contra hne
                  apply hnot
                  refine Finset.mem_image.mpr ⟨q - (Finsupp.single 1 1 : ℕ →₀ ℕ), ?_, ?_⟩
                  · rw [mem_fsPartitionsOf_iff]
                    refine ⟨by simp [Finsupp.tsub_apply, hq.1], ?_⟩
                    have hsub : (q - (Finsupp.single 1 1 : ℕ →₀ ℕ)).support ⊆ q.support := by
                      intro k hk
                      rw [Finsupp.mem_support_iff] at hk ⊢
                      rw [Finsupp.tsub_apply] at hk
                      intro h0; rw [h0, Nat.zero_sub] at hk; exact hk rfl
                    rw [Finset.sum_subset hsub (fun k _ hk => by
                      rw [Finsupp.notMem_support_iff.mp hk, mul_zero])]
                    have h1mem : 1 ∈ q.support := Finsupp.mem_support_iff.mpr hne
                    have : (∑ k ∈ q.support, k * (q - (Finsupp.single 1 1 : ℕ →₀ ℕ)) k) + 1 =
                        ∑ k ∈ q.support, k * q k := by
                      have hsplit : ∀ k : ℕ, k * q k =
                          k * (q - (Finsupp.single 1 1 : ℕ →₀ ℕ)) k + if k = 1 then 1 else 0 := fun k => by
                        by_cases h1 : k = 1
                        · subst h1
                          have : 1 ≤ q 1 := Nat.pos_of_ne_zero hne
                          simp [Finsupp.tsub_apply]; omega
                        · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h1, h1]
                      rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]; simp [h1mem]
                    omega
                  · ext k
                    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
                    by_cases h1 : k = 1
                    · subst h1; simp; omega
                    · simp [Finsupp.single_eq_of_ne h1]
                simp [hq1]
      -- Reindex second double sum by `(q, k)` where `q = p - single k 1 + single (k+1) 1`
      have hsum2 : ∑ p ∈ fsPartitionsOf i, ∑ k ∈ p.support,
            (((k + 1) * (p (k + 1) + 1) : ℕ) : ℚ) •
              partWeight D φ (p - (Finsupp.single k 1 : ℕ →₀ ℕ) + (Finsupp.single (k + 1) 1 : ℕ →₀ ℕ)) =
          ∑ q ∈ fsPartitionsOf (i + 1),
            (∑ r ∈ q.support.filter (fun r => 2 ≤ r), ((r * q r : ℕ) : ℚ)) •
              partWeight D φ q := by
        let S_src : Finset ((ℕ →₀ ℕ) × ℕ) :=
          (fsPartitionsOf i).sigma (fun p => p.support) |>.image fun x => (x.1, x.2)
        let S_dst : Finset ((ℕ →₀ ℕ) × ℕ) :=
          (fsPartitionsOf (i + 1)).sigma (fun q => q.support.filter (fun r => 2 ≤ r)) |>.image
            fun x => (x.1, x.2)
        have hbij_sum : ∑ x ∈ S_src,
              (((x.2 + 1) * (x.1 (x.2 + 1) + 1) : ℕ) : ℚ) •
                partWeight D φ (x.1 - Finsupp.single x.2 1 + Finsupp.single (x.2 + 1) 1) =
            ∑ y ∈ S_dst, ((y.2 * y.1 y.2 : ℕ) : ℚ) • partWeight D φ y.1 := by
          refine Finset.sum_bij
            (fun x _ => (x.1 - Finsupp.single x.2 1 + Finsupp.single (x.2 + 1) 1, x.2 + 1))
            ?_ ?_ ?_ ?_
          · intro ⟨p, k⟩ hpk
            rcases Finset.mem_image.mp hpk with ⟨⟨p', k'⟩, hs, heq⟩
            rcases Prod.mk.inj heq.symm with ⟨rfl, rfl⟩
            rcases Finset.mem_sigma.mp hs with ⟨hp, hk⟩
            have hp' := (mem_fsPartitionsOf_iff p).mp hp
            have hk_pos : 1 ≤ k := by
              have : k ≠ 0 := fun h => by
                subst h; exact (Finsupp.mem_support_iff.mp hk) hp'.1
              omega
            have hpk_pos : 1 ≤ p k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
            set q := p - (Finsupp.single k 1 : ℕ →₀ ℕ) + (Finsupp.single (k + 1) 1 : ℕ →₀ ℕ)
            refine Finset.mem_image.mpr ⟨⟨q, k + 1⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
            · rw [mem_fsPartitionsOf_iff]
              refine ⟨by simp [q, Finsupp.add_apply, Finsupp.tsub_apply, hp'.1], ?_⟩
              let U := insert (k + 1) p.support
              have hqU : q.support ⊆ U := by
                intro x hx
                rw [Finsupp.mem_support_iff] at hx
                by_cases hx1 : x = k + 1
                · subst hx1; exact Finset.mem_insert_self _ _
                · refine Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr ?_)
                  simp only [q, Finsupp.add_apply, Finsupp.tsub_apply,
                    Finsupp.single_eq_of_ne hx1, add_zero] at hx
                  intro hp0; rw [hp0, Nat.zero_sub] at hx; exact hx rfl
              rw [Finset.sum_subset hqU (fun x _ hx => by
                rw [Finsupp.notMem_support_iff.mp hx, mul_zero])]
              have hsum_rel : ∑ x ∈ U, x * q x = (∑ x ∈ U, x * p x) + 1 := by
                have hpt : ∀ x : ℕ, x * q x + (if x = k then k else 0) =
                    x * p x + (if x = k + 1 then k + 1 else 0) := fun x => by
                  by_cases h1 : x = k
                  · subst x
                    have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
                    simp [q, Finsupp.add_apply, Finsupp.tsub_apply, hne]
                    have : k * (p k - 1) + k = k * p k := by
                      have : p k = (p k - 1) + 1 := by omega
                      conv_rhs => rw [this, mul_add, mul_one]
                    omega
                  · by_cases h2 : x = k + 1
                    · subst x
                      simp [q, Finsupp.add_apply, Finsupp.tsub_apply, mul_add]
                    · simp [q, Finsupp.add_apply, Finsupp.tsub_apply, h1, h2]
                have htot : ∑ x ∈ U, (x * q x + if x = k then k else 0) =
                    ∑ x ∈ U, (x * p x + if x = k + 1 then k + 1 else 0) :=
                  Finset.sum_congr rfl fun x _ => hpt x
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
                have hkU : k ∈ U := Finset.mem_insert_of_mem hk
                have hk1U : k + 1 ∈ U := Finset.mem_insert_self _ _
                simp [hkU, hk1U] at htot
                omega
              rw [hsum_rel, ← Finset.sum_subset (Finset.subset_insert (k + 1) p.support) (fun x _ hx => by
                rw [Finsupp.notMem_support_iff.mp hx, mul_zero]), hp'.2]
            · refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, show 2 ≤ k + 1 by omega⟩
              simp [q, Finsupp.add_apply, Finsupp.tsub_apply]
          · intro ⟨p1, k1⟩ h1 ⟨p2, k2⟩ h2 heq
            rcases Prod.mk.inj heq with ⟨hq, hk⟩
            have hk_eq : k1 = k2 := by omega
            subst hk_eq
            rcases Finset.mem_image.mp h1 with ⟨⟨p1', k1'⟩, hs1, e1⟩
            rcases Prod.mk.inj e1.symm with ⟨rfl, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨⟨p2', k2'⟩, hs2, e2⟩
            rcases Prod.mk.inj e2.symm with ⟨rfl, rfl⟩
            have hp1_pos : 1 ≤ p1 k1 :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hs1).2)
            have hp2_pos : 1 ≤ p2 k1 :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hs2).2)
            have hsub_eq : p1 - Finsupp.single k1 1 = p2 - Finsupp.single k1 1 :=
              add_right_cancel hq
            have hp_eq : p1 = p2 := by
              ext x
              have hx := congrArg (fun f : ℕ →₀ ℕ => f x) hsub_eq
              simp only [Finsupp.tsub_apply] at hx
              by_cases hxk : x = k1
              · subst x; simp only [Finsupp.single_eq_same] at hx; omega
              · simp only [Finsupp.single_apply, if_neg (Ne.symm hxk), Nat.sub_zero] at hx; exact hx
            exact Prod.ext hp_eq rfl
          · intro ⟨q, r⟩ hqr
            rcases Finset.mem_image.mp hqr with ⟨⟨q', r'⟩, hs, heq⟩
            rcases Prod.mk.inj heq.symm with ⟨rfl, rfl⟩
            rcases Finset.mem_sigma.mp hs with ⟨hq, hr⟩
            rcases Finset.mem_filter.mp hr with ⟨hr_supp, hr2⟩
            have hq' := (mem_fsPartitionsOf_iff q).mp hq
            change r ∈ q.support at hr_supp
            change 2 ≤ r at hr2
            have hqr_pos : 1 ≤ q r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr_supp)
            let k := r - 1
            have hk1 : k + 1 = r := by omega
            let p := q - Finsupp.single r 1 + (Finsupp.single k 1 : ℕ →₀ ℕ)
            have hp_mem : p ∈ fsPartitionsOf i := by
              rw [mem_fsPartitionsOf_iff]
              refine ⟨by
                have hk0 : k ≠ 0 := by dsimp [k]; omega
                have hr0 : r ≠ 0 := by omega
                simp [p, Finsupp.add_apply, Finsupp.tsub_apply, hq'.1,
                  Finsupp.single_apply, if_neg hk0, if_neg hr0], ?_⟩
              let U := insert k q.support
              have hpU : p.support ⊆ U := by
                intro x hx
                rw [Finsupp.mem_support_iff] at hx
                by_cases hxk : x = k
                · subst hxk; exact Finset.mem_insert_self _ _
                · refine Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr ?_)
                  simp only [p, Finsupp.add_apply, Finsupp.tsub_apply,
                    Finsupp.single_eq_of_ne hxk, add_zero] at hx
                  intro h0; rw [h0, Nat.zero_sub] at hx; exact hx rfl
              rw [Finset.sum_subset hpU (fun x _ hx => by
                rw [Finsupp.notMem_support_iff.mp hx, mul_zero])]
              have hpt : ∀ x : ℕ, x * p x + (if x = r then r else 0) =
                  x * q x + (if x = k then k else 0) := fun x => by
                by_cases h1 : x = r
                · subst x
                  have hne : r ≠ k := by omega
                  simp [p, Finsupp.add_apply, Finsupp.tsub_apply, hne]
                  have : r * (q r - 1) + r = r * q r := by
                    have : q r = (q r - 1) + 1 := by omega
                    conv_rhs => rw [this, mul_add, mul_one]
                  omega
                · by_cases h2 : x = k
                  · subst x
                    simp [p, Finsupp.add_apply, Finsupp.tsub_apply, h1, mul_add]
                  · simp [p, Finsupp.add_apply, Finsupp.tsub_apply, h1, h2]
              have htot : ∑ x ∈ U, (x * p x + if x = r then r else 0) =
                  ∑ x ∈ U, (x * q x + if x = k then k else 0) :=
                Finset.sum_congr rfl fun x _ => hpt x
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
              have hkU : k ∈ U := Finset.mem_insert_self _ _
              have hrU : r ∈ U := Finset.mem_insert_of_mem hr_supp
              simp [hkU, hrU] at htot
              have hqU_eq : ∑ x ∈ U, x * q x = ∑ x ∈ q.support, x * q x :=
                (Finset.sum_subset (Finset.subset_insert k q.support) (fun x _ hx => by
                  rw [Finsupp.notMem_support_iff.mp hx, mul_zero])).symm
              rw [hqU_eq, hq'.2] at htot
              omega
            have hk_supp : k ∈ p.support := by
              rw [Finsupp.mem_support_iff]
              simp [p, Finsupp.add_apply, Finsupp.tsub_apply]
            refine ⟨(p, k), Finset.mem_image.mpr ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨hp_mem, hk_supp⟩, rfl⟩, ?_⟩
            apply Prod.ext
            · ext x
              simp only [p, hk1, Finsupp.add_apply, Finsupp.tsub_apply]
              by_cases hxr : x = r
              · subst x; simp [show r ≠ k by omega]; omega
              · by_cases hxk : x = k
                · subst x; simp [show k ≠ r by omega]
                · simp [hxr, hxk]
            · exact hk1
          · intro ⟨p, k⟩ _
            congr 1; congr 1
            simp [Finsupp.add_apply, Finsupp.tsub_apply]
        have hlhs : ∑ p ∈ fsPartitionsOf i, ∑ k ∈ p.support,
            (((k + 1) * (p (k + 1) + 1) : ℕ) : ℚ) •
              partWeight D φ (p - (Finsupp.single k 1 : ℕ →₀ ℕ) + (Finsupp.single (k + 1) 1 : ℕ →₀ ℕ)) =
            ∑ x ∈ S_src,
              (((x.2 + 1) * (x.1 (x.2 + 1) + 1) : ℕ) : ℚ) •
                partWeight D φ (x.1 - Finsupp.single x.2 1 + Finsupp.single (x.2 + 1) 1) := by
          rw [Finset.sum_sigma']
          symm
          exact Finset.sum_image fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
            cases h; rfl
        have hrhs : ∑ y ∈ S_dst, ((y.2 * y.1 y.2 : ℕ) : ℚ) • partWeight D φ y.1 =
            ∑ q ∈ fsPartitionsOf (i + 1),
              (∑ r ∈ q.support.filter (fun r => 2 ≤ r), ((r * q r : ℕ) : ℚ)) •
                partWeight D φ q := by
          calc ∑ y ∈ S_dst, ((y.2 * y.1 y.2 : ℕ) : ℚ) • partWeight D φ y.1
              = ∑ x ∈ (fsPartitionsOf (i + 1)).sigma (fun q => q.support.filter (fun r => 2 ≤ r)),
                  ((x.2 * x.1 x.2 : ℕ) : ℚ) • partWeight D φ x.1 :=
                Finset.sum_image fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl
            _ = ∑ q ∈ fsPartitionsOf (i + 1),
                  ∑ r ∈ q.support.filter (fun r => 2 ≤ r),
                    ((r * q r : ℕ) : ℚ) • partWeight D φ q := (Finset.sum_sigma' (fsPartitionsOf (i + 1)) (fun q => q.support.filter (fun r => 2 ≤ r)) (fun q r => ((r * q r : ℕ) : ℚ) • partWeight D φ q)).symm
            _ = ∑ q ∈ fsPartitionsOf (i + 1),
                  (∑ r ∈ q.support.filter (fun r => 2 ≤ r), ((r * q r : ℕ) : ℚ)) •
                    partWeight D φ q :=
                Finset.sum_congr rfl fun q _ => (Finset.sum_smul).symm
        exact hlhs.trans (hbij_sum.trans hrhs)
      rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← add_smul]
      congr 1
      have hq' := (mem_fsPartitionsOf_iff q).mp hq
      have hq_sum_eq : ((1 * q 1 : ℕ) : ℚ) +
          ∑ r ∈ q.support.filter (fun r => 2 ≤ r), ((r * q r : ℕ) : ℚ) =
          ∑ r ∈ q.support, ((r * q r : ℕ) : ℚ) := by
        rw [Finset.sum_filter]
        by_cases h1 : 1 ∈ q.support
        · have hsplit := Finset.add_sum_erase q.support (fun r => ((r * q r : ℕ) : ℚ)) h1
          have htail : ∑ r ∈ q.support.erase 1, (if 2 ≤ r then ((r * q r : ℕ) : ℚ) else 0) =
              ∑ r ∈ q.support.erase 1, ((r * q r : ℕ) : ℚ) :=
            Finset.sum_congr rfl fun r hr => by
              have hne1 : r ≠ 1 := Finset.ne_of_mem_erase hr
              have hne0 : r ≠ 0 := fun h => by
                subst h; exact Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hr) hq'.1
              rw [if_pos (by omega)]
          have hrest := Finset.add_sum_erase q.support
            (fun r => if 2 ≤ r then ((r * q r : ℕ) : ℚ) else 0) h1
          simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, zero_add] at hrest
          rw [← hrest, htail, hsplit]
        · have hq1 : q 1 = 0 := Finsupp.notMem_support_iff.mp h1
          simp only [hq1, mul_zero, Nat.cast_zero, zero_add]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne1 : r ≠ 1 := fun h => h1 (h ▸ hr)
          have hne0 : r ≠ 0 := fun h => by subst h; exact Finsupp.mem_support_iff.mp hr hq'.1
          rw [if_pos (by omega)]
      rw [hq_sum_eq, ← Nat.cast_sum, hq'.2]
    rw [hstep, smul_smul, Nat.factorial_succ]
    push_cast; congr 1; ring


private lemma extDerivFun_coeff {A : Type} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    (f : HahnSeries ℤ A) (k : ℤ) : (extDerivFun D f).coeff k = D (f.coeff k) := rfl

private lemma part3_eps_exp {A : Type} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    (φ : HahnSeries ℤ A) (hφ : ∀ k : ℤ, k < -1 → φ.coeff k = 0) :
    ∀ i : ℕ,
      (∀ k : ℤ, k < -(i : ℤ) → (expDerivSeq (extDerivFun D) φ i).coeff k = 0) ∧
      (expDerivSeq (extDerivFun D) φ i).coeff (-(i : ℤ)) = (D (φ.coeff (-1))) ^ i ∧
      (expDerivSeq (extDerivFun D) φ i).coeff (-(i : ℤ) + 1) =
        (i : ℚ) • ((D (φ.coeff (-1))) ^ (i - 1) * D (φ.coeff 0)) +
        (((i * (i - 1) : ℕ) : ℚ) / 2) •
          ((D (φ.coeff (-1))) ^ (i - 2) * (D (D (φ.coeff (-1))))) := by
  have hmul_lead : ∀ (f g : HahnSeries ℤ A) (a b : ℤ),
      (∀ k < a, f.coeff k = 0) → (∀ k < b, g.coeff k = 0) →
      (∀ k < a + b, (f * g).coeff k = 0) ∧
      (f * g).coeff (a + b) = f.coeff a * g.coeff b ∧
      (f * g).coeff (a + b + 1) = f.coeff a * g.coeff (b + 1) + f.coeff (a + 1) * g.coeff b := by
    intro f g a b hf hg
    have hcoeff_sum : ∀ (m : ℤ) (T : Finset (ℤ × ℤ)),
        (∀ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support m,
          f.coeff ij.1 * g.coeff ij.2 ≠ 0 → ij ∈ T) →
        (f * g).coeff m = ∑ ij ∈ T, if ij.1 + ij.2 = m then f.coeff ij.1 * g.coeff ij.2 else 0 := by
      intro m T hT
      rw [HahnSeries.coeff_mul]
      have hsub : (Finset.antidiagonal f.isPWO_support g.isPWO_support m).filter
          (fun ij => f.coeff ij.1 * g.coeff ij.2 ≠ 0) ⊆ T := by
        intro ij hij
        rcases Finset.mem_filter.mp hij with ⟨h1, h2⟩
        exact hT ij h1 h2
      calc ∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support m,
            f.coeff ij.1 * g.coeff ij.2
          = ∑ ij ∈ (Finset.antidiagonal f.isPWO_support g.isPWO_support m).filter
              (fun ij => f.coeff ij.1 * g.coeff ij.2 ≠ 0), f.coeff ij.1 * g.coeff ij.2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ij _ => by split_ifs with h <;> [rfl; simp [not_not.mp h]]
        _ = ∑ ij ∈ (Finset.antidiagonal f.isPWO_support g.isPWO_support m).filter
              (fun ij => f.coeff ij.1 * g.coeff ij.2 ≠ 0),
              if ij.1 + ij.2 = m then f.coeff ij.1 * g.coeff ij.2 else 0 :=
            Finset.sum_congr rfl fun ij hij => by
              rw [if_pos (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hij).1).2.2]
        _ = ∑ ij ∈ T, if ij.1 + ij.2 = m then f.coeff ij.1 * g.coeff ij.2 else 0 := by
            refine Finset.sum_subset hsub fun ij _ hnot => ?_
            by_cases hsum : ij.1 + ij.2 = m
            · rw [if_pos hsum]
              by_contra hne
              have hf1 : ij.1 ∈ f.support := left_ne_zero_of_mul hne
              have hg2 : ij.2 ∈ g.support := right_ne_zero_of_mul hne
              exact hnot (Finset.mem_filter.mpr
                ⟨Finset.mem_antidiagonal.mpr ⟨hf1, hg2, hsum⟩, hne⟩)
            · rw [if_neg hsum]
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [hcoeff_sum k ∅ (fun ij hij hne => by
        have hsum := (Finset.mem_antidiagonal.mp hij).2.2
        have h1 : a ≤ ij.1 := by by_contra hlt; exact left_ne_zero_of_mul hne (hf _ (by omega))
        have h2 : b ≤ ij.2 := by by_contra hlt; exact right_ne_zero_of_mul hne (hg _ (by omega))
        omega)]
      simp
    · rw [hcoeff_sum (a + b) {(a, b)} (fun ij hij hne => by
        have hsum := (Finset.mem_antidiagonal.mp hij).2.2
        have h1 : a ≤ ij.1 := by by_contra hlt; exact left_ne_zero_of_mul hne (hf _ (by omega))
        have h2 : b ≤ ij.2 := by by_contra hlt; exact right_ne_zero_of_mul hne (hg _ (by omega))
        rw [Finset.mem_singleton]
        exact Prod.ext (by omega) (by omega))]
      simp
    · rw [hcoeff_sum (a + b + 1) {(a, b + 1), (a + 1, b)} (fun ij hij hne => by
        have hsum := (Finset.mem_antidiagonal.mp hij).2.2
        have h1 : a ≤ ij.1 := by by_contra hlt; exact left_ne_zero_of_mul hne (hf _ (by omega))
        have h2 : b ≤ ij.2 := by by_contra hlt; exact right_ne_zero_of_mul hne (hg _ (by omega))
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases ha : ij.1 = a
        · exact Or.inl (Prod.ext ha (by omega))
        · exact Or.inr (Prod.ext (by omega) (by omega)))]
      have hne_pair : (a, b + 1) ≠ (a + 1, b) := fun h => by
        have := congrArg Prod.fst h; omega
      rw [Finset.sum_pair hne_pair]
      simp [show a + (b + 1) = a + b + 1 by omega, show a + 1 + b = a + b + 1 by omega]
  intro i
  induction i with
  | zero =>
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · simp only [expDerivSeq, HahnSeries.coeff_one]
      have hne : k ≠ 0 := by omega
      simp [hne]
    · simp [expDerivSeq, HahnSeries.coeff_one]
    · simp [expDerivSeq, HahnSeries.coeff_one]
  | succ i ih =>
    rcases ih with ⟨hvan, hlead, hsub⟩
    have hDφ_van : ∀ k < -1, (extDerivFun D φ).coeff k = 0 := fun k hk => by
      rw [extDerivFun_coeff, hφ k hk, map_zero]
    have hprod := hmul_lead (extDerivFun D φ) (expDerivSeq (extDerivFun D) φ i) (-1) (-(i : ℤ))
      hDφ_van hvan
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · change (extDerivFun D (expDerivSeq (extDerivFun D) φ i) +
        extDerivFun D φ * expDerivSeq (extDerivFun D) φ i).coeff k = 0
      rw [HahnSeries.coeff_add, extDerivFun_coeff, hvan k (by omega), map_zero, zero_add]
      exact hprod.1 k (by omega)
    · change (extDerivFun D (expDerivSeq (extDerivFun D) φ i) +
        extDerivFun D φ * expDerivSeq (extDerivFun D) φ i).coeff (-(i + 1 : ℕ)) = _
      rw [HahnSeries.coeff_add, extDerivFun_coeff, hvan _ (by omega), map_zero, zero_add]
      have hidx : -((i + 1 : ℕ) : ℤ) = -1 + -(i : ℤ) := by omega
      rw [hidx, hprod.2.1, extDerivFun_coeff, hlead, pow_succ']
    · change (extDerivFun D (expDerivSeq (extDerivFun D) φ i) +
        extDerivFun D φ * expDerivSeq (extDerivFun D) φ i).coeff (-((i + 1 : ℕ) : ℤ) + 1) = _
      rw [HahnSeries.coeff_add, extDerivFun_coeff]
      have hidx1 : -((i + 1 : ℕ) : ℤ) + 1 = -(i : ℤ) := by omega
      have hidx2 : -((i + 1 : ℕ) : ℤ) + 1 = -1 + -(i : ℤ) + 1 := by omega
      rw [hidx1, hlead, deriv_pow, show -↑i = -1 + -↑i + 1 by omega, hprod.2.2, extDerivFun_coeff, extDerivFun_coeff, hsub, hlead]
      simp only [show (-1 : ℤ) + 1 = 0 by omega, Nat.add_sub_cancel]
      cases i with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel, mul_add, Algebra.mul_smul_comm, pow_succ']
        have h1 : D (φ.coeff (-1)) * (D (φ.coeff (-1)) ^ j * D (φ.coeff 0)) =
            D (φ.coeff (-1)) ^ (j + 1) * D (φ.coeff 0) := by
          rw [pow_succ']; ring
        have h2_term : ((((j + 1) * j : ℕ) : ℚ) / 2) •
            (D (φ.coeff (-1)) * (D (φ.coeff (-1)) ^ (j + 1 - 2) * D (D (φ.coeff (-1))))) =
            ((((j + 1) * j : ℕ) : ℚ) / 2) • (D (φ.coeff (-1)) ^ j * D (D (φ.coeff (-1)))) := by
          cases j with
          | zero => simp
          | succ m =>
            congr 1
            have : m + 1 + 1 - 2 = m := by omega
            rw [this, pow_succ']; ring
        have h3 : D (φ.coeff 0) * (D (φ.coeff (-1)) * D (φ.coeff (-1)) ^ j) =
            D (φ.coeff (-1)) ^ (j + 1) * D (φ.coeff 0) := by rw [pow_succ']; ring
        rw [h1, h2_term, h3]
        simp only [show j + 1 + 1 - 2 = j by omega, ← pow_succ']
        have hc1 : ((j + 1 : ℕ) : ℚ) + 1 = ((j + 1 + 1 : ℕ) : ℚ) := by push_cast; ring
        have hc2 : ((j + 1 : ℕ) : ℚ) + (((j + 1) * j : ℕ) : ℚ) / 2 =
            (((j + 1 + 1) * (j + 1) : ℕ) : ℚ) / 2 := by push_cast; ring
        have hA : ((j + 1 : ℕ) : ℚ) • (D (φ.coeff (-1)) ^ (j + 1) * D (φ.coeff 0)) +
            D (φ.coeff (-1)) ^ (j + 1) * D (φ.coeff 0) =
            ((j + 1 + 1 : ℕ) : ℚ) • (D (φ.coeff (-1)) ^ (j + 1) * D (φ.coeff 0)) := by
          rw [← hc1, add_smul, one_smul]
        have hB : ((((j + 1) * j : ℕ) : ℚ) / 2) • (D (φ.coeff (-1)) ^ j * D (D (φ.coeff (-1)))) +
            ((j + 1 : ℕ) : ℚ) • (D (φ.coeff (-1)) ^ j * D (D (φ.coeff (-1)))) =
            ((((j + 1 + 1) * (j + 1) : ℕ) : ℚ) / 2) • (D (φ.coeff (-1)) ^ j * D (D (φ.coeff (-1)))) := by
          rw [← add_smul, add_comm ((((j + 1) * j : ℕ) : ℚ) / 2), hc2]
        have hC : ((j + 1 + 1) * j + (j + 1 + 1) * 1 : ℕ) = (j + 1 + 1) * (j + 1) := by ring
        rw [hC, ← hA, ← hB]
        abel

private lemma part4_openGD {A : Type} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    (φ : HahnSeries ℤ A) (a : ℕ) (ha : 1 ≤ a)
    (hφ : ∀ k : ℤ, k < -1 → φ.coeff k = 0)
    (R : Fin (a + 1) → HahnSeries ℤ A)
    (hR : ∀ i : Fin (a + 1), ∀ k : ℤ, k < (i.1 : ℤ) - (a : ℤ) → (R i).coeff k = 0) :
    let P0 : Polynomial A :=
      ∑ i : Fin (a + 1), Polynomial.C ((R i).coeff ((i.1 : ℤ) - (a : ℤ))) * Polynomial.X ^ i.1
    let P1 : Polynomial A :=
      ∑ i : Fin (a + 1), Polynomial.C ((R i).coeff ((i.1 : ℤ) - (a : ℤ) + 1)) * Polynomial.X ^ i.1
    let z : A := D (φ.coeff (-1))
    (HahnSeries.single ((a : ℤ) - 1) (1 : A) *
      ∑ i : Fin (a + 1), R i * expDerivSeq (extDerivFun D) φ i.1).coeff 0 =
      D (φ.coeff 0) * (Polynomial.derivative P0).eval z +
      ((1 / 2 : ℚ) • D (D (φ.coeff (-1)))) *
        (Polynomial.derivative (Polynomial.derivative P0)).eval z +
      P1.eval z := by
  intro P0 P1 z
  rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sum]
  have hmul_c : ∀ (f g : HahnSeries ℤ A) (p q : ℤ),
      (∀ k < p, f.coeff k = 0) → (∀ k < q, g.coeff k = 0) →
      (f * g).coeff (p + q + 1) = f.coeff p * g.coeff (q + 1) + f.coeff (p + 1) * g.coeff q := by
    intro f g p q hf hg
    rw [HahnSeries.coeff_mul]
    let T : Finset (ℤ × ℤ) := {(p, q + 1), (p + 1, q)}
    have hsub : (Finset.antidiagonal f.isPWO_support g.isPWO_support (p + q + 1)).filter
        (fun ij => f.coeff ij.1 * g.coeff ij.2 ≠ 0) ⊆ T := by
      intro ij hij
      rcases Finset.mem_filter.mp hij with ⟨h1, hne⟩
      have hsum := (Finset.mem_antidiagonal.mp h1).2.2
      have ha1 : p ≤ ij.1 := by by_contra hlt; exact left_ne_zero_of_mul hne (hf _ (by omega))
      have hb1 : q ≤ ij.2 := by by_contra hlt; exact right_ne_zero_of_mul hne (hg _ (by omega))
      simp only [T, Finset.mem_insert, Finset.mem_singleton]
      by_cases he : ij.1 = p
      · exact Or.inl (Prod.ext he (by omega))
      · exact Or.inr (Prod.ext (by omega) (by omega))
    calc ∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support (p + q + 1),
          f.coeff ij.1 * g.coeff ij.2
        = ∑ ij ∈ (Finset.antidiagonal f.isPWO_support g.isPWO_support (p + q + 1)).filter
            (fun ij => f.coeff ij.1 * g.coeff ij.2 ≠ 0),
            if ij.1 + ij.2 = p + q + 1 then f.coeff ij.1 * g.coeff ij.2 else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ij hij => ?_
          rw [if_pos (Finset.mem_antidiagonal.mp hij).2.2]
          split_ifs with h <;> [rfl; exact not_not.mp h]
      _ = ∑ ij ∈ T, if ij.1 + ij.2 = p + q + 1 then f.coeff ij.1 * g.coeff ij.2 else 0 := by
          refine Finset.sum_subset hsub fun ij _ hnot => ?_
          by_cases hsum : ij.1 + ij.2 = p + q + 1
          · rw [if_pos hsum]
            by_contra hne
            exact hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_antidiagonal.mpr
                ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, hsum⟩, hne⟩)
          · rw [if_neg hsum]
      _ = f.coeff p * g.coeff (q + 1) + f.coeff (p + 1) * g.coeff q := by
          have hne : (p, q + 1) ≠ (p + 1, q) := fun h => by have := congrArg Prod.fst h; omega
          rw [Finset.sum_pair hne]
          simp [show p + (q + 1) = p + q + 1 by omega, show p + 1 + q = p + q + 1 by omega]
  have hterm : ∀ i : Fin (a + 1),
      (R i * expDerivSeq (extDerivFun D) φ i.1).coeff (0 - ((a : ℤ) - 1)) =
      D (φ.coeff 0) * ((R i).coeff ((i.1 : ℤ) - (a : ℤ)) * ((i.1 : ℚ) • z ^ (i.1 - 1))) +
      ((1 / 2 : ℚ) • D (D (φ.coeff (-1)))) *
        ((R i).coeff ((i.1 : ℤ) - (a : ℤ)) * (((i.1 * (i.1 - 1) : ℕ) : ℚ) • z ^ (i.1 - 2))) +
      (R i).coeff ((i.1 : ℤ) - (a : ℤ) + 1) * z ^ i.1 := by
    intro i
    have hidx : (0 : ℤ) - ((a : ℤ) - 1) = ((i.1 : ℤ) - (a : ℤ)) + (-(i.1 : ℤ)) + 1 := by omega
    have hB := part3_eps_exp D φ hφ i.1
    rw [hidx, hmul_c (R i) (expDerivSeq (extDerivFun D) φ i.1) ((i.1 : ℤ) - (a : ℤ)) (-(i.1 : ℤ))
      (hR i) hB.1, hB.2.1, hB.2.2]
    change (R i).coeff ((i.1 : ℤ) - (a : ℤ)) *
        ((i.1 : ℚ) • (z ^ (i.1 - 1) * D (φ.coeff 0)) +
          (((i.1 * (i.1 - 1) : ℕ) : ℚ) / 2) • (z ^ (i.1 - 2) * D (D (φ.coeff (-1))))) +
        (R i).coeff ((i.1 : ℤ) - (a : ℤ) + 1) * z ^ i.1 = _
    simp only [mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, div_eq_mul_inv,
      ← smul_assoc]
    congr 1; congr 1
    · rw [mul_comm (z ^ (i.1 - 1)) (D (φ.coeff 0))]
      rw [show (R i).coeff ((i.1 : ℤ) - (a : ℤ)) * (D (φ.coeff 0) * z ^ (i.1 - 1)) =
          D (φ.coeff 0) * ((R i).coeff ((i.1 : ℤ) - (a : ℤ)) * z ^ (i.1 - 1)) by ring]
    · simp only [one_mul, smul_eq_mul]
      congr 1
      ring
  have hd1 : (Polynomial.derivative P0).eval z =
      ∑ i : Fin (a + 1), (R i).coeff ((i.1 : ℤ) - (a : ℤ)) * ((i.1 : ℚ) • z ^ (i.1 - 1)) := by
    simp only [P0, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    cases i.1 with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Algebra.smul_def, mul_assoc, map_natCast]
  have hd2 : (Polynomial.derivative (Polynomial.derivative P0)).eval z =
      ∑ i : Fin (a + 1), (R i).coeff ((i.1 : ℤ) - (a : ℤ)) * (((i.1 * (i.1 - 1) : ℕ) : ℚ) • z ^ (i.1 - 2)) := by
    simp only [P0, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    cases i.1 with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, show m + 1 + 1 - 2 = m by omega,
          ← map_natCast (algebraMap ℚ A), Algebra.mul_smul_comm, Algebra.smul_def,
          map_mul, Nat.cast_mul]
        ring
  have he1 : P1.eval z =
      ∑ i : Fin (a + 1), (R i).coeff ((i.1 : ℤ) - (a : ℤ) + 1) * z ^ i.1 := by
    simp only [P1, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hd1, hd2, he1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hterm i

end OMA2211Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_16302.main :=
  ⟨fun _ _ _ D φ u hu i => OMA2211Proof.part1_iter D φ u hu i,
   fun _ _ _ D φ i => OMA2211Proof.part2_faaDiBruno D φ i,
   fun _ _ _ D φ hφ i => OMA2211Proof.part3_eps_exp D φ hφ i,
   fun _ _ _ D φ a ha hφ R hR => OMA2211Proof.part4_openGD D φ a ha hφ R hR,
   fun i => OMA2211Proof.part1_iter (PowerSeries.derivative ℚ) PowerSeries.X
     (PowerSeries.exp ℚ) (by
       rw [PowerSeries.derivative_exp, PowerSeries.derivative_X, one_mul]) i⟩

