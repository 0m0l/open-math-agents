import OMAStatements.S_arxiv_1903_00610
import Mathlib

open scoped TensorProduct
open OMA.S_arxiv_1903_00610

namespace OMA_H_S

theorem mono {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (𝔪 : Ideal R) {i j : ℕ}
    (h : i ≤ j) : (𝔪 ^ j) • (⊤ : Submodule R M) ≤ (𝔪 ^ i) • ⊤ :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right h)

theorem graded {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (𝔪 : Ideal R) (H : AddSubgroup M) (s : ℕ) :
    SeparatesJets 𝔪 H s ↔
        ∀ i ≤ s, ∀ m ∈ (𝔪 ^ i) • (⊤ : Submodule R M),
          ∃ h ∈ H, h ∈ (𝔪 ^ i) • (⊤ : Submodule R M) ∧
            m - h ∈ (𝔪 ^ (i + 1)) • (⊤ : Submodule R M) := by
  constructor
  · intro hs i hi m hm
    obtain ⟨h, hH, hd⟩ := hs m
    have h1 := mono (M := M) 𝔪 (Nat.succ_le_succ hi) hd
    refine ⟨h, hH, ?_, h1⟩
    have := sub_mem hm (mono (M := M) 𝔪 (Nat.le_succ i) h1)
    simpa using this
  · intro hg m
    have key : ∀ i ≤ s + 1, ∃ h ∈ H, m - h ∈ (𝔪 ^ i) • (⊤ : Submodule R M) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨0, H.zero_mem, by simp⟩
      | succ i ih =>
        intro hi
        obtain ⟨h, hH, hd⟩ := ih (by omega)
        obtain ⟨h', hH', _, hd'⟩ := hg i (by omega) _ hd
        exact ⟨h + h', H.add_mem hH hH', by rwa [← sub_sub]⟩
    exact key (s+1) le_rfl

theorem mulmem {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (𝔪 : Ideal R) (μ : M →ₗ[R] N →ₗ[R] P) (j k : ℕ)
    (x : M) (hx : x ∈ (𝔪 ^ j) • (⊤ : Submodule R M)) (y : N)
    (hy : y ∈ (𝔪 ^ k) • (⊤ : Submodule R N)) : μ x y ∈ (𝔪 ^ (j+k)) • (⊤ : Submodule R P) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr m _
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro t ht n _
      rw [LinearMap.map_smul₂, map_smul, smul_smul, pow_add]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr ht) Submodule.mem_top
    · intro a b ha hb
      rw [map_add]; exact add_mem ha hb
  · intro a b ha hb
    rw [map_add, LinearMap.add_apply]; exact add_mem ha hb

theorem sep {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (𝔪 : Ideal R) (μ : M →ₗ[R] N →ₗ[R] P)
    (H_M : AddSubgroup M) (H_N : AddSubgroup N) (H_P : AddSubgroup P)
    (hs : Function.Surjective (TensorProduct.lift μ))
    (hμ : ∀ h₁ ∈ H_M, ∀ h₂ ∈ H_N, μ h₁ h₂ ∈ H_P)
    (a b : ℕ) (ha : SeparatesJets 𝔪 H_M a) (hb : SeparatesJets 𝔪 H_N b) :
    SeparatesJets 𝔪 H_P (a + b) := by
  rw [graded]
  intro i hi z hz
  have key : ∀ z ∈ (𝔪 ^ i) • (⊤ : Submodule R P), ∃ h ∈ H_P,
      z - h ∈ (𝔪 ^ (i+1)) • (⊤ : Submodule R P) := by
    obtain ⟨j, k, hj, hk, rfl⟩ : ∃ j k, j ≤ a ∧ k ≤ b ∧ i = j + k :=
      ⟨min i a, i - min i a, by omega, by omega, by omega⟩
    let T : AddSubgroup P := H_P ⊔ ((𝔪 ^ (j+k+1)) • (⊤ : Submodule R P)).toAddSubgroup
    have hT : ∀ z ∈ (𝔪 ^ (j+k)) • (⊤ : Submodule R P), z ∈ T := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ (fun _ _ h1 h2 => T.add_mem h1 h2)
      intro r hr p hp
      clear hp
      obtain ⟨w, rfl⟩ := hs p
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [map_add, smul_add]; exact T.add_mem hu hv
      | tmul m n =>
        rw [TensorProduct.lift.tmul]
        rw [pow_add] at hr
        refine Submodule.mul_induction_on hr ?_ (fun u v h1 h2 => by
          rw [add_smul]; exact T.add_mem h1 h2)
        intro u hu v hv
        have e : (u * v) • μ m n = μ (u • m) (v • n) := by
          rw [LinearMap.map_smul₂, map_smul, smul_smul]
        rw [e]
        have hx : u • m ∈ (𝔪 ^ j) • (⊤ : Submodule R M) :=
          Submodule.smul_mem_smul hu Submodule.mem_top
        have hy : v • n ∈ (𝔪 ^ k) • (⊤ : Submodule R N) :=
          Submodule.smul_mem_smul hv Submodule.mem_top
        obtain ⟨h1, h1H, h1m, h1d⟩ := (graded 𝔪 H_M a).1 ha j hj _ hx
        obtain ⟨h2, h2H, _, h2d⟩ := (graded 𝔪 H_N b).1 hb k hk _ hy
        have e2 : μ (u • m) (v • n) = μ h1 h2 +
            (μ (u • m - h1) (v • n) + μ h1 (v • n - h2)) := by
          simp only [map_sub, LinearMap.sub_apply]; abel
        rw [e2]
        have d1 : μ (u • m - h1) (v • n) ∈ (𝔪 ^ (j+k+1)) • (⊤ : Submodule R P) := by
          have := mulmem (P := P) 𝔪 μ (j+1) k (u • m - h1) h1d (v • n) hy
          rwa [show j + 1 + k = j + k + 1 by omega] at this
        have d2 : μ h1 (v • n - h2) ∈ (𝔪 ^ (j+k+1)) • (⊤ : Submodule R P) :=
          mulmem (P := P) 𝔪 μ j (k+1) h1 h1m (v • n - h2) h2d
        have d3 := Submodule.add_mem _ d1 d2
        exact AddSubgroup.add_mem_sup (hμ h1 h1H h2 h2H) d3
    intro z hz
    obtain ⟨h, hh, t, ht, e⟩ := AddSubgroup.mem_sup.1 (hT z hz)
    exact ⟨h, hh, by rw [← e, add_sub_cancel_left]; exact ht⟩
  obtain ⟨h, hh, hd⟩ := key z hz
  refine ⟨h, hh, ?_, hd⟩
  have := sub_mem hz (mono (M := P) 𝔪 (Nat.le_succ i) hd)
  simpa using this

theorem jo {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (𝔪 : Ideal R)
    (H_M : AddSubgroup M) (H_N : AddSubgroup N) (H_P : AddSubgroup P)
    (h : ∀ a b : ℕ, SeparatesJets 𝔪 H_M a → SeparatesJets 𝔪 H_N b → SeparatesJets 𝔪 H_P (a+b))
    (hM : SeparatesJets 𝔪 H_M 0) (hN : SeparatesJets 𝔪 H_N 0) :
    jetOrder 𝔪 H_M + jetOrder 𝔪 H_N ≤ jetOrder 𝔪 H_P := by
  have e : ∀ (X : Type) [AddCommGroup X] [Module R X] (H : AddSubgroup X),
      jetOrder 𝔪 H = ⨆ n : {n // SeparatesJets 𝔪 H n}, (n.1 : ℕ∞) := by
    intro X _ _ H
    apply le_antisymm
    · apply sSup_le
      rintro s ⟨n, rfl, hn⟩
      exact le_iSup (fun n : {n // SeparatesJets 𝔪 H n} => (n.1 : ℕ∞)) ⟨n, hn⟩
    · exact iSup_le fun n => le_sSup ⟨n.1, rfl, n.2⟩
  have : Nonempty {n // SeparatesJets 𝔪 H_M n} := ⟨⟨0, hM⟩⟩
  have : Nonempty {n // SeparatesJets 𝔪 H_N n} := ⟨⟨0, hN⟩⟩
  rw [e M H_M, e N H_N, e P H_P, ENat.iSup_add]
  refine iSup_le fun a => ?_
  rw [ENat.add_iSup]
  refine iSup_le fun b => ?_
  exact le_iSup_of_le ⟨a.1 + b.1, h _ _ a.2 b.2⟩ (by simp)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_00610.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ M _ _ 𝔪 H s
    exact OMA_H_S.graded 𝔪 H s
  · intro R _ M _ _ N _ _ 𝔪 H_M H_N
    have hs : Function.Surjective (TensorProduct.lift (TensorProduct.mk R M N)) := by
      intro z
      refine ⟨z, ?_⟩
      rw [TensorProduct.lift_mk]; rfl
    have h := OMA_H_S.sep 𝔪 (TensorProduct.mk R M N) H_M H_N (tensorImg (R := R) H_M H_N) hs
      (fun h₁ a h₂ b => AddSubgroup.subset_closure ⟨h₁, a, h₂, b, rfl⟩)
    exact ⟨h, OMA_H_S.jo 𝔪 _ _ _ h⟩
  · intro R _ M _ _ N _ _ P _ _ 𝔪 μ H_M H_N H_P hs hμ
    have h := OMA_H_S.sep 𝔪 μ H_M H_N H_P hs hμ
    exact ⟨h, OMA_H_S.jo 𝔪 _ _ _ h⟩
  · intro R _ A _ _ 𝔪 S H _ hSS hH m n Hm Hn Hmn h0 h1
    have hm : ∀ (x : S m) (y : S n), (x : A) * y ∈ S (m+n) := fun x y => by
      rw [← hSS]; exact Submodule.mul_mem_mul x.2 y.2
    let μ : S m →ₗ[R] S n →ₗ[R] S (m+n) :=
      LinearMap.mk₂ R (fun x y => ⟨(x : A) * y, hm x y⟩)
        (fun _ _ _ => Subtype.ext (by simp [add_mul]))
        (fun _ _ _ => Subtype.ext (by simp))
        (fun _ _ _ => Subtype.ext (by simp [mul_add]))
        (fun _ _ _ => Subtype.ext (by simp))
    have hs : Function.Surjective (TensorProduct.lift μ) := by
      rintro ⟨z, hz⟩
      have : ∀ z ∈ S m * S n, ∃ w, ((TensorProduct.lift μ w : S (m+n)) : A) = z := by
        intro z hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro x hx y hy
          exact ⟨(⟨x, hx⟩ : S m) ⊗ₜ[R] (⟨y, hy⟩ : S n), rfl⟩
        · rintro x y ⟨u, rfl⟩ ⟨v, rfl⟩
          exact ⟨u + v, by simp⟩
      obtain ⟨w, hw⟩ := this z (by rw [hSS]; exact hz)
      exact ⟨w, Subtype.ext hw⟩
    have h := OMA_H_S.sep 𝔪 μ Hm Hn Hmn hs (fun x hx y hy => hH m n _ hx _ hy)
    exact OMA_H_S.jo 𝔪 _ _ _ h h0 h1
  · intro f hf hb L
    let u : ℕ → ℝ := fun n => -(f n : ℝ)
    have hu : Subadditive u := fun a b => by
      have : (f a : ℝ) + f b ≤ f (a+b) := by exact_mod_cast hf a b
      simp only [u]; linarith
    have hle : ∀ k : ℕ, 1 ≤ k → (f k : ℝ) / k ≤ L := fun k hk =>
      le_ciSup hb (⟨k, hk⟩ : {k : ℕ // 1 ≤ k})
    have hbb : BddBelow (Set.range fun n => u n / n) := by
      obtain ⟨C, hC⟩ := hb
      refine ⟨min (-C) 0, ?_⟩
      rintro x ⟨n, rfl⟩
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have : (f n : ℝ) / n ≤ C := hC ⟨⟨n, h⟩, rfl⟩
        refine (min_le_left _ _).trans ?_
        simp only [u, neg_div]; linarith
    have ht := (hu.tendsto_lim hbb).neg
    have ht' : Filter.Tendsto (fun k : ℕ => (f k : ℝ) / k) Filter.atTop (nhds (-hu.lim)) := by
      refine ht.congr fun k => ?_
      simp only [u, neg_div, neg_neg]
    have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
    have e : -hu.lim = L := by
      apply le_antisymm
      · exact le_of_tendsto ht' (Filter.eventually_atTop.2 ⟨1, hle⟩)
      · refine ciSup_le fun k => ?_
        have := hu.lim_le_div hbb (n := k.1) (by have := k.2; omega)
        simp only [u, neg_div] at this
        linarith
    refine ⟨e ▸ ht', ?_⟩
    simpa using hle 1 le_rfl
  · intro 𝔪 H
    have mem : ∀ (s : ℕ) (p : Polynomial ℚ),
        p ∈ (𝔪 ^ (s+1)) • (⊤ : Submodule (Polynomial ℚ) (Polynomial ℚ)) ↔ Polynomial.X ^ (s+1) ∣ p := by
      intro s p
      simp only [𝔪, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have iff : ∀ m s, SeparatesJets 𝔪 (H m) s ↔ s ≤ m := by
      intro m s
      constructor
      · intro h
        by_contra hc
        obtain ⟨q, hq, hd⟩ := h (Polynomial.X ^ (m+1))
        rw [mem, Polynomial.X_pow_dvd_iff] at hd
        have := hd (m+1) (by omega)
        have hq' : q.natDegree ≤ m := hq
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at this
        simp at this
      · intro h p
        have hmon : (Polynomial.X ^ (s+1) : Polynomial ℚ).Monic := Polynomial.monic_X_pow _
        refine ⟨p %ₘ Polynomial.X ^ (s+1), ?_, ?_⟩
        · change (p %ₘ Polynomial.X ^ (s+1)).natDegree ≤ m
          have h1 := Polynomial.natDegree_modByMonic_lt p hmon (by
            intro h1
            have := congrArg Polynomial.natDegree h1
            simp at this)
          rw [Polynomial.natDegree_X_pow] at h1
          omega
        · rw [mem]
          refine ⟨p /ₘ Polynomial.X ^ (s+1), ?_⟩
          rw [sub_eq_iff_eq_add, add_comm]
          exact (Polynomial.modByMonic_add_div p _).symm
    have jv : ∀ m, jetOrder 𝔪 (H m) = (m : ℕ∞) := by
      intro m
      apply le_antisymm
      · apply sSup_le
        rintro s ⟨n, rfl, hn⟩
        exact_mod_cast (iff m n).1 hn
      · exact le_sSup ⟨m, rfl, (iff m m).2 le_rfl⟩
    intro m n
    refine ⟨(iff m 0).2 (Nat.zero_le _), jv m, ?_⟩
    rw [jv, jv, jv, Nat.cast_add]
