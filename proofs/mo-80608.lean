import OMAStatements.S_mo_80608
import Mathlib
-- Credit: @pankajarm
open Module LinearMap

namespace OMA.X286W2A

variable {k K I : Type} [Field k] [Field K] [Algebra k K]

theorem mem_sec (A : I → Subalgebra k K) (h : I → K) (m : ℕ) (f : K) :
    f ∈ OMA.S_mo_80608.sec A h m ↔ ∀ i, h i ^ m * f ∈ A i := by
  simp [OMA.S_mo_80608.sec, Submodule.mem_iInf]

theorem sec_pow (A : I → Subalgebra k K) (h : I → K) (m e : ℕ) (f : K)
    (hf : f ∈ OMA.S_mo_80608.sec A h m) : f ^ e ∈ OMA.S_mo_80608.sec A h (e * m) := by
  rw [mem_sec] at *
  intro i
  have := pow_mem (hf i) e
  rw [mul_pow, ← pow_mul, mul_comm m e] at this
  exact this

theorem sec_mul (A : I → Subalgebra k K) (h : I → K) (m m' : ℕ) (f g : K)
    (hf : f ∈ OMA.S_mo_80608.sec A h m) (hg : g ∈ OMA.S_mo_80608.sec A h m') :
    f * g ∈ OMA.S_mo_80608.sec A h (m + m') := by
  rw [mem_sec] at *
  intro i
  have := mul_mem (hf i) (hg i)
  rw [pow_add]
  convert this using 1
  ring

theorem sec_mono (A : I → Subalgebra k K) (h : I → K) (hh : ∀ i, h i ∈ A i) (m m' : ℕ)
    (hm : m ≤ m') (f : K)
    (hf : f ∈ OMA.S_mo_80608.sec A h m) : f ∈ OMA.S_mo_80608.sec A h m' := by
  rw [mem_sec] at *
  intro i
  have := mul_mem (pow_mem (hh i) (m' - m)) (hf i)
  convert this using 1
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

theorem frob_indep (p : ℕ) [Fact p.Prime] [CharP K p] [CharP k p] [PerfectRing k p]
    {ι : Type} [Fintype ι] (f : ι → K) (hf : LinearIndependent k f) (c : ι → k)
    (hc : ∑ i, c i • f i ^ p = 0) : ∀ i, c i = 0 := by
  have hcp : ∀ i, c i = ((frobeniusEquiv k p).symm (c i)) ^ p := by
    intro i
    conv_lhs => rw [← (frobeniusEquiv k p).apply_symm_apply (c i)]
    rfl
  have hsum : (∑ i, (frobeniusEquiv k p).symm (c i) • f i) ^ p = 0 := by
    rw [sum_pow_char]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, ← hcp]
  have h0 := pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 hsum
  intro i
  have := (Fintype.linearIndependent_iff.1 hf) _ h0 i
  rw [hcp i, this, zero_pow (Fact.out : p.Prime).ne_zero]

theorem poly_zero {p : ℕ} [Fact p.Prime] [CharP K p] (δ : Derivation k K K) (x : K) (hx : δ x = 1) :
    ∀ N, N ≤ p → ∀ a : ℕ → K, (∀ m, δ (a m) = 0) →
      ∑ m ∈ Finset.range N, a m * x ^ m = 0 → ∀ m < N, a m = 0 := by
  intro N
  induction N with
  | zero => intro _ _ _ _ m hm; omega
  | succ N ih =>
    intro hN a ha hs
    have hd : ∑ m ∈ Finset.range N, (((m:K) + 1) * a (m + 1)) * x ^ m = 0 := by
      have := congrArg δ hs
      rw [map_zero, map_sum] at this
      rw [← this, Finset.sum_range_succ' _ N]
      simp only [Derivation.leibniz, Derivation.leibniz_pow, ha, hx, add_zero,
        pow_zero, smul_eq_mul, mul_one]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, add_zero]
      push_cast
      ring
    have hd2 : ∀ m : ℕ, δ (((m:K) + 1) * a (m + 1)) = 0 := by
      intro m
      rw [Derivation.leibniz, ha]
      have : δ ((m:K) + 1) = 0 := by
        rw [show ((m:K) + 1) = ((m + 1 : ℕ) : K) by push_cast; ring, Derivation.map_natCast]
      rw [this]; simp
    have ih' := ih (by omega) _ hd2 hd
    have hpos : ∀ m < N, a (m + 1) = 0 := by
      intro m hm
      have h1 := ih' m hm
      have h2 : ((m:K) + 1) ≠ 0 := by
        rw [show ((m:K) + 1) = ((m + 1 : ℕ) : K) by push_cast; ring]
        rw [Ne, CharP.cast_eq_zero_iff K p]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (mul_eq_zero.1 h1).resolve_left h2
    have h0 : a 0 = 0 := by
      rw [Finset.sum_range_succ'] at hs
      rw [Finset.sum_eq_zero (fun m hm => by rw [hpos m (Finset.mem_range.1 hm), zero_mul])] at hs
      simpa using hs
    intro m hm
    rcases m with _ | m
    · exact h0
    · exact hpos m (by omega)

theorem der_pow_p (p : ℕ) [CharP K p] {N : Type} [AddCommGroup N] [Module k N] [Module K N]
    (D : Derivation k K N) (y : K) : D (y ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]

theorem der_hpow (p : ℕ) [CharP K p] {N : Type} [AddCommGroup N] [Module k N] [Module K N]
    (D : Derivation k K N) (M : ℕ) (hM : p ∣ M) (u g : K) : u ^ M • D g = D (u ^ M * g) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K,
    (CharP.cast_eq_zero_iff K p M).2 hM, zero_smul, smul_zero, add_zero]

theorem sum_frob (p : ℕ) [Fact p.Prime] [CharP K p] [CharP k p] [PerfectRing k p]
    {ι : Type} [Fintype ι] (f : ι → K) (c : ι → k) :
    ∃ y : K, ∑ i, c i • f i ^ p = y ^ p := by
  have hcp : ∀ i, c i = ((frobeniusEquiv k p).symm (c i)) ^ p := by
    intro i
    conv_lhs => rw [← (frobeniusEquiv k p).apply_symm_apply (c i)]
    rfl
  refine ⟨∑ i, (frobeniusEquiv k p).symm (c i) • f i, ?_⟩
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_pow, ← hcp]

theorem nle (p : ℕ) (n j : ℕ) (hj : j < p - 1) : p * n + (j + 1) * 1 ≤ p * (n + 1) := by
  rw [Nat.mul_add, Nat.mul_one]; omega

theorem indepB (p : ℕ) [Fact p.Prime] [CharP K p] [CharP k p] [PerfectRing k p]
    (δ : Derivation k K K) (x : K) (hδ : δ x = 1) {r : ℕ} (f : Fin r → K)
    (hf : LinearIndependent k f) :
    LinearIndependent k (fun q : Fin r × Fin (p - 1) => δ (f q.1 ^ p * x ^ (q.2.val + 1))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have hu : ∀ (j : Fin r) (t : ℕ), δ (f j ^ p * x ^ (t + 1)) = f j ^ p * (((t:K) + 1) * x ^ t) := by
    intro j t
    rw [Derivation.leibniz, der_pow_p p δ, Derivation.leibniz_pow, hδ]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
    push_cast; ring
  let a : ℕ → K := fun m => if hm : m < p - 1 then
    ((m:K) + 1) * ∑ j, g (j, ⟨m, hm⟩) • f j ^ p else 0
  have ha : ∀ m, δ (a m) = 0 := by
    intro m
    by_cases hm : m < p - 1
    · simp only [a, dif_pos hm]
      obtain ⟨y, hy⟩ := sum_frob p f (fun j => g (j, ⟨m, hm⟩))
      rw [hy, Derivation.leibniz, der_pow_p p δ]
      have : δ ((m:K) + 1) = 0 := by
        rw [show ((m:K) + 1) = ((m + 1 : ℕ) : K) by push_cast; ring, Derivation.map_natCast]
      rw [this]; simp
    · simp only [a, dif_neg hm, map_zero]
  have hs : ∑ m ∈ Finset.range (p - 1), a m * x ^ m = 0 := by
    rw [← hg, Fintype.sum_prod_type, Finset.sum_comm,
      ← Fin.sum_univ_eq_sum_range (fun m => a m * x ^ m)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [a, dif_pos t.2, Fin.eta]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu, Algebra.smul_def, Algebra.smul_def]
    ring
  have hz := poly_zero (p := p) δ x hδ (p - 1) (by omega) a ha hs
  obtain ⟨j, t⟩ := q
  have h1 := hz t t.2
  simp only [a, dif_pos t.2, Fin.eta] at h1
  have h2 : ((t:K) + 1) ≠ 0 := by
    rw [show ((t:K) + 1) = ((t + 1 : ℕ) : K) by push_cast; ring]
    rw [Ne, CharP.cast_eq_zero_iff K p]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    have := t.2
    omega
  exact frob_indep p f hf (fun j => g (j, t)) ((mul_eq_zero.1 h1).resolve_left h2) j

theorem solve : type_of% @OMA.S_mo_80608.main := by
  intro k K I _ _ _ p _ _ _ _ A h hh x hx δ hδ n hfin hforms
  intro M E
  have hMp : p ∣ M := dvd_mul_right p (n + 1)
  have := hfin M
  have hE : ∀ w ∈ E, ∃ g ∈ OMA.S_mo_80608.sec A h M, w = KaehlerDifferential.D k K g := by
    rintro w ⟨g, rfl⟩; exact ⟨g.1, g.2, rfl⟩
  have hEf : E ≤ OMA.S_mo_80608.forms A h M := by
    intro w hw
    obtain ⟨g, hg, rfl⟩ := hE w hw
    simp only [OMA.S_mo_80608.forms, Submodule.mem_iInf, Submodule.mem_comap]
    intro i
    show h i ^ M • KaehlerDifferential.D k K g ∈ OMA.S_mo_80608.loc (A i)
    rw [der_hpow p _ M hMp]
    unfold OMA.S_mo_80608.loc
    rw [Submodule.restrictScalars_mem]
    exact Submodule.subset_span ⟨⟨_, (mem_sec A h M g).1 hg i⟩, rfl⟩
  refine ⟨?_, ?_, Submodule.finrank_mono hEf, ?_⟩
  · intro w hw i
    obtain ⟨g, hg, rfl⟩ := hE w hw
    exact ⟨h i ^ M * g, (mem_sec A h M g).1 hg i, der_hpow p _ M hMp _ _⟩
  · have := hfin n
    let bf := Module.finBasis k (OMA.S_mo_80608.sec A h n)
    let f : Fin (finrank k (OMA.S_mo_80608.sec A h n)) → K := fun j => (bf j : K)
    have hf : LinearIndependent k f :=
      bf.linearIndependent.map' (OMA.S_mo_80608.sec A h n).subtype (Submodule.ker_subtype _)
    have hmem : ∀ q : Fin (finrank k (OMA.S_mo_80608.sec A h n)) × Fin (p - 1),
        f q.1 ^ p * x ^ (q.2.val + 1) ∈ OMA.S_mo_80608.sec A h M := fun q =>
      sec_mono A h hh _ _ (nle p n q.2.val q.2.2) _
        (sec_mul A h _ _ _ _ (sec_pow A h n p _ (bf q.1).2) (sec_pow A h 1 (q.2.val + 1) x hx))
    let v : Fin (finrank k (OMA.S_mo_80608.sec A h n)) × Fin (p - 1) → E := fun q =>
      ⟨KaehlerDifferential.D k K (f q.1 ^ p * x ^ (q.2.val + 1)), ⟨⟨_, hmem q⟩, rfl⟩⟩
    let L : Ω[K⁄k] →ₗ[k] K := (δ.liftKaehlerDifferential).restrictScalars k
    have hv : LinearIndependent k v := by
      refine LinearIndependent.of_comp (L.comp E.subtype) ?_
      convert indepB p δ x hδ f hf using 1
      funext q
      simp [L, v]
    have := hv.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    rw [mul_comm]
    exact this
  · have hrn := LinearMap.finrank_range_add_finrank_ker (OMA.S_mo_80608.diff A h M)
    have hle : finrank k (OMA.S_mo_80608.sec A h (n + 1))
        ≤ finrank k (LinearMap.ker (OMA.S_mo_80608.diff A h M)) := by
      have := hfin (n + 1)
      let bf := Module.finBasis k (OMA.S_mo_80608.sec A h (n + 1))
      let f : Fin (finrank k (OMA.S_mo_80608.sec A h (n + 1))) → K := fun j => (bf j : K)
      have hf : LinearIndependent k f :=
        bf.linearIndependent.map' (OMA.S_mo_80608.sec A h (n + 1)).subtype
          (Submodule.ker_subtype _)
      have hmem : ∀ j, f j ^ p ∈ OMA.S_mo_80608.sec A h M := fun j =>
        sec_pow A h (n + 1) p _ (bf j).2
      let w : Fin (finrank k (OMA.S_mo_80608.sec A h (n + 1))) →
          LinearMap.ker (OMA.S_mo_80608.diff A h M) := fun j =>
        ⟨⟨f j ^ p, hmem j⟩, by
          rw [LinearMap.mem_ker]
          exact der_pow_p p (KaehlerDifferential.D k K) (f j)⟩
      have hw : LinearIndependent k w := by
        have hK : LinearIndependent k (fun j => f j ^ p) :=
          Fintype.linearIndependent_iff.2 (fun g hg => frob_indep p f hf g hg)
        refine LinearIndependent.of_comp ((OMA.S_mo_80608.sec A h M).subtype.comp
          (LinearMap.ker (OMA.S_mo_80608.diff A h M)).subtype) ?_
        exact hK
      have := hw.fintype_card_le_finrank
      simpa using this
    change finrank k (LinearMap.range (OMA.S_mo_80608.diff A h M)) + _ ≤ _
    omega

end OMA.X286W2A

theorem OMA.solution : type_of% @OMA.S_mo_80608.main := OMA.X286W2A.solve
