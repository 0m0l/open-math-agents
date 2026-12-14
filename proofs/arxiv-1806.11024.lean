import OMAStatements.S_arxiv_1806_11024
import Mathlib

open OMA.S_arxiv_1806_11024

private lemma delta_iter_zero {R : Type*} [Ring R] (σ : R ≃+* R) (n : ℕ) :
    (fun h : R => σ h - h)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

private lemma delta_iter_eq_zero_of_le {R : Type*} [Ring R] (σ : R ≃+* R) {x : R} {i j : ℕ}
    (h : (fun h : R => σ h - h)^[i] x = 0) (hij : i ≤ j) :
    (fun h : R => σ h - h)^[j] x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply, h, delta_iter_zero]

private lemma delta_comm_sigma {R : Type*} [Ring R] (σ : R ≃+* R) (n : ℕ) (x : R) :
    (fun h : R => σ h - h)^[n] (σ x) = σ ((fun h : R => σ h - h)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_sub]

private lemma delta_add {R : Type*} [Ring R] (σ : R ≃+* R) (x y : R) :
    (σ (x + y) - (x + y)) = (σ x - x) + (σ y - y) := by
  rw [map_add]; abel

private lemma delta_sum {R : Type*} [Ring R] {ι : Type*} (σ : R ≃+* R)
    (s : Finset ι) (f : ι → R) :
    σ (∑ i ∈ s, f i) - ∑ i ∈ s, f i = ∑ i ∈ s, (σ (f i) - f i) := by
  rw [map_sum, Finset.sum_sub_distrib]

private lemma delta_nsmul {R : Type*} [Ring R] (σ : R ≃+* R) (c : ℕ) (x : R) :
    σ (c • x) - c • x = c • (σ x - x) := by
  rw [map_nsmul, smul_sub]

private lemma ringEquiv_iter_zero {R : Type*} [Ring R] (σ : R ≃+* R) (n : ℕ) :
    σ^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma sigma_iter_delta_comm {R : Type*} [Ring R] (σ : R ≃+* R) (j : ℕ) (x : R) :
    σ (σ^[j] x) - σ^[j] x = σ^[j] (σ x - x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_sub, ih]

private lemma delta_mul_leibniz {R : Type*} [CommRing R] (σ : R ≃+* R) (n : ℕ) (f g : R) :
    (fun h : R => σ h - h)^[n] (f * g) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j) • ((fun h : R => σ h - h)^[j] f *
          σ^[j] ((fun h : R => σ h - h)^[n - j] g)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, delta_sum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        σ ((n.choose j) • ((fun h => σ h - h)^[j] f * σ^[j] ((fun h => σ h - h)^[n - j] g))) -
          (n.choose j) • ((fun h => σ h - h)^[j] f * σ^[j] ((fun h => σ h - h)^[n - j] g)) =
        (n.choose j) • ((fun h => σ h - h)^[j + 1] f * σ^[j + 1] ((fun h => σ h - h)^[n - j] g)) +
        (n.choose j) • ((fun h => σ h - h)^[j] f * σ^[j] ((fun h => σ h - h)^[n + 1 - j] g)) := by
      intro j hj
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [delta_nsmul]
      have hcomm : σ (σ^[j] ((fun h => σ h - h)^[n - j] g)) -
          σ^[j] ((fun h => σ h - h)^[n - j] g) =
          σ^[j] ((fun h => σ h - h)^[n + 1 - j] g) := by
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
        exact sigma_iter_delta_comm σ j _
      have hprod : σ ((fun h => σ h - h)^[j] f * σ^[j] ((fun h => σ h - h)^[n - j] g)) -
          (fun h => σ h - h)^[j] f * σ^[j] ((fun h => σ h - h)^[n - j] g) =
          (fun h => σ h - h)^[j + 1] f * σ^[j + 1] ((fun h => σ h - h)^[n - j] g) +
          (fun h => σ h - h)^[j] f * σ^[j] ((fun h => σ h - h)^[n + 1 - j] g) := by
        rw [map_mul, Function.iterate_succ_apply', Function.iterate_succ_apply' (f := σ), ← hcomm]
        ring
      rw [hprod, smul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    set F : ℕ → ℕ → R := fun a b => (fun h => σ h - h)^[a] f * σ^[a] ((fun h => σ h - h)^[b] g)
    have h1 : ∑ j ∈ Finset.range (n + 1), (n.choose j) • F (j + 1) (n - j) =
        ∑ j ∈ Finset.range (n + 1), (n.choose j) • F (j + 1) (n + 1 - (j + 1)) := by
      apply Finset.sum_congr rfl; intro j _; simp
    rw [h1]
    have hsplit_rhs : ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j) • F j (n + 1 - j) =
        ((n + 1).choose 0) • F 0 (n + 1) +
        ∑ j ∈ Finset.range n, ((n + 1).choose (j + 1)) • F (j + 1) (n - j) +
        ((n + 1).choose (n + 1)) • F (n + 1) 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
      abel
    have hsplit1 : ∑ j ∈ Finset.range (n + 1), (n.choose j) • F (j + 1) (n + 1 - (j + 1)) =
        ∑ j ∈ Finset.range n, (n.choose j) • F (j + 1) (n - j) + (n.choose n) • F (n + 1) 0 := by
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_add_right, Nat.sub_self]
    have hsplit2 : ∑ j ∈ Finset.range (n + 1), (n.choose j) • F j (n + 1 - j) =
        (n.choose 0) • F 0 (n + 1) + ∑ j ∈ Finset.range n, (n.choose (j + 1)) • F (j + 1) (n - j) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_sub_add_right]
      abel
    rw [hsplit_rhs, hsplit1, hsplit2]
    have hmid : ∑ j ∈ Finset.range n, ((n + 1).choose (j + 1)) • F (j + 1) (n - j) =
        ∑ j ∈ Finset.range n, (n.choose j) • F (j + 1) (n - j) +
        ∑ j ∈ Finset.range n, (n.choose (j + 1)) • F (j + 1) (n - j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, add_smul]
    rw [hmid, Nat.choose_zero_right, Nat.choose_zero_right, Nat.choose_self, Nat.choose_self]
    abel

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_11024.main := by
  intro p _ k _ _ m σ f g d e hf0 hg0 hd he hle
  have hd_pos : 0 < d := hd.1.1
  have he_pos : 0 < e := he.1.1
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hd_pos
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' he_pos
  have hde_eq : (a + 1) + (b + 1) - 1 = a + b + 1 := by omega
  rw [hde_eq] at hle ⊢
  have hf_zero : (fun h => σ.toRingEquiv h - h)^[a + 1] f = 0 := hd.1.2
  have hg_zero : (fun h => σ.toRingEquiv h - h)^[b + 1] g = 0 := he.1.2
  have hf_ne : (fun h => σ.toRingEquiv h - h)^[a] f ≠ 0 := by
    cases a with
    | zero => simpa using hf0
    | succ a' =>
      intro h0
      have hge := hd.2 ⟨Nat.succ_pos a', h0⟩
      omega
  have hg_ne : (fun h => σ.toRingEquiv h - h)^[b] g ≠ 0 := by
    cases b with
    | zero => simpa using hg0
    | succ b' =>
      intro h0
      have hge := he.2 ⟨Nat.succ_pos b', h0⟩
      omega
  have hfg_zero : (fun h => σ h - h)^[a + b + 1] (f * g) = 0 := by
    change (fun h => σ.toRingEquiv h - h)^[a + b + 1] (f * g) = 0
    rw [delta_mul_leibniz σ.toRingEquiv (a + b + 1) f g]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hja : a + 1 ≤ j
    · rw [delta_iter_eq_zero_of_le σ.toRingEquiv hf_zero hja, zero_mul, smul_zero]
    · have hjb : b + 1 ≤ a + b + 1 - j := by omega
      have hg0' : (fun h => σ.toRingEquiv h - h)^[a + b + 1 - j] g = 0 :=
        delta_iter_eq_zero_of_le σ.toRingEquiv hg_zero hjb
      rw [hg0', ringEquiv_iter_zero σ.toRingEquiv j, mul_zero, smul_zero]
  have hfg_ne : (fun h => σ.toRingEquiv h - h)^[a + b] (f * g) ≠ 0 := by
    rw [delta_mul_leibniz σ.toRingEquiv (a + b) f g]
    rw [Finset.sum_eq_single a]
    · rw [Nat.add_sub_cancel_left]
      have hsig_ne : (σ.toRingEquiv)^[a] ((fun h => σ.toRingEquiv h - h)^[b] g) ≠ 0 := by
        have hinj : Function.Injective ((σ.toRingEquiv)^[a]) := σ.toRingEquiv.injective.iterate a
        intro h
        exact hg_ne (hinj (h.trans (ringEquiv_iter_zero σ.toRingEquiv a).symm))
      have hprod_ne : (fun h => σ.toRingEquiv h - h)^[a] f * (σ.toRingEquiv)^[a] ((fun h => σ.toRingEquiv h - h)^[b] g) ≠ 0 :=
        mul_ne_zero hf_ne hsig_ne
      have hch_ne : (((a + b).choose a : ℕ) : k) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff k p]
        intro hdvd
        have hfac_dvd : (a + b).choose a ∣ (a + b).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
          exact ⟨a.factorial * (a + b - a).factorial, by linarith⟩
        have hpfac : p ∣ (a + b).factorial := dvd_trans hdvd hfac_dvd
        have hple := ((Fact.out : p.Prime).dvd_factorial).mp hpfac
        omega
      intro hsmul
      rw [← Nat.cast_smul_eq_nsmul k] at hsmul
      rcases smul_eq_zero.mp hsmul with hc | hp
      · exact hch_ne hc
      · exact hprod_ne hp
    · intro j hj hja
      by_cases hgt : a + 1 ≤ j
      · rw [delta_iter_eq_zero_of_le σ.toRingEquiv hf_zero hgt, zero_mul, smul_zero]
      · have hjb : b + 1 ≤ a + b - j := by omega
        have hg0' : (fun h => σ.toRingEquiv h - h)^[a + b - j] g = 0 :=
          delta_iter_eq_zero_of_le σ.toRingEquiv hg_zero hjb
        rw [hg0', ringEquiv_iter_zero σ.toRingEquiv j, mul_zero, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  refine ⟨⟨by omega, hfg_zero⟩, ?_⟩
  rintro i ⟨_, hi0⟩
  by_contra hlt
  push Not at hlt
  exact hfg_ne (delta_iter_eq_zero_of_le σ.toRingEquiv hi0 (by omega))
