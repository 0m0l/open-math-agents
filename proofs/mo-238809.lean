import OMAStatements.S_mo_238809
namespace OMAScratch
open MonoidWithZeroHom Topology

theorem restrict_surj {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (g : ValueGroup₀ (.ofClass v)) (hg : g ≠ 0) : ∃ y, v.restrict y = g := by
  rcases ValueGroup₀.zero_or_exists_mk _ g with h | ⟨r, s, hr, hs, rfl⟩
  · exact absurd h hg
  refine ⟨s / r, ?_⟩
  rw [← ValueGroup₀.embedding_inj]
  simp [Valuation.restrict_def]
  simp [ValueGroup₀.embedding, valueGroup.mk, div_eq_mul_inv, mul_comm]

theorem v_mem_nhds {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued K Γ₀] {s : Set K} {a : K} :
    s ∈ 𝓝 a ↔ ∃ y : K, y ≠ 0 ∧ {x | Valued.v (x - a) < Valued.v y} ⊆ s := by
  rw [Valued.mem_nhds]
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨y, hy⟩ := restrict_surj (Valued.v : Valuation K Γ₀) γ.1 γ.ne_zero
    refine ⟨y, ?_, ?_⟩
    · rintro rfl
      exact γ.ne_zero (by rw [← hy]; simp)
    · intro x hx
      apply hγ
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [← hy, Valuation.restrict_lt_iff]
      exact hx
  · rintro ⟨y, hy0, hy⟩
    have hne : (Valued.v : Valuation K Γ₀).restrict y ≠ 0 := by simpa using hy0
    refine ⟨Units.mk0 _ hne, ?_⟩
    intro x hx
    apply hy
    simp only [Set.mem_ofPred_eq, Units.val_mk0] at hx ⊢
    exact (Valuation.restrict_lt_iff _).mp hx

end OMAScratch
namespace OMAScratch
open Polynomial Finset

section
variable {R : Type*} [Field R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem root_bound (v : Valuation R Γ₀) (d : ℕ) (hd : 1 ≤ d) (a : ℕ → R) (c w : R)
    (hw : 1 ≤ v w) (ha : ∀ i < d, v (a i) ≤ v w)
    (hc : c ^ d + ∑ i ∈ range d, a i * c ^ i = 0) : v c ≤ v w := by
  by_contra h
  push Not at h
  have h1 : 1 < v c := lt_of_le_of_lt hw h
  have hpos : (0 : Γ₀) < v c := lt_trans zero_lt_one h1
  have hsum : v (∑ i ∈ range d, a i * c ^ i) < v c ^ d := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hpos.ne')
    intro i hi
    rw [mem_range] at hi
    rw [map_mul, map_pow]
    calc v (a i) * v c ^ i ≤ v w * v c ^ i := mul_le_mul_left (ha i hi) _
      _ < v c * v c ^ i := mul_lt_mul_of_pos_right h (pow_pos hpos _)
      _ = v c ^ (i + 1) := by rw [pow_succ']
      _ ≤ v c ^ d := pow_le_pow_right₀ h1.le (by omega)
  have heq : c ^ d = -(∑ i ∈ range d, a i * c ^ i) := eq_neg_of_add_eq_zero_left hc
  have : v (c ^ d) = v (∑ i ∈ range d, a i * c ^ i) := by rw [heq, Valuation.map_neg]
  rw [map_pow] at this
  rw [this] at hsum
  exact lt_irrefl _ hsum

noncomputable def mpoly (d : ℕ) (a : ℕ → R) : R[X] := X ^ d + ∑ i ∈ range d, C (a i) * X ^ i

theorem mpoly_eval (d : ℕ) (a : ℕ → R) (x : R) :
    (mpoly d a).eval x = x ^ d + ∑ i ∈ range d, a i * x ^ i := by
  simp [mpoly, eval_finsetSum]

theorem mpoly_monic (d : ℕ) (a : ℕ → R) : (mpoly d a).Monic := by
  unfold mpoly
  apply monic_X_pow_add
  rw [Finset.sum_range (fun i => C (a i) * X ^ i)]
  exact degree_sum_fin_lt (fun i : Fin d => a i)

theorem mpoly_natDegree (d : ℕ) (a : ℕ → R) : (mpoly d a).natDegree = d := by
  unfold mpoly
  rw [natDegree_add_eq_left_of_degree_lt]
  · simp
  · rw [Finset.sum_range (fun i => C (a i) * X ^ i), degree_X_pow]
    exact degree_sum_fin_lt (fun i : Fin d => a i)

theorem exists_root_mpoly [IsAlgClosed R] (d : ℕ) (hd : 1 ≤ d) (a : ℕ → R) :
    ∃ b : R, b ^ d + ∑ i ∈ range d, a i * b ^ i = 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (mpoly d a) (by
    rw [degree_eq_natDegree (mpoly_monic d a).ne_zero, mpoly_natDegree]
    exact_mod_cast (show d ≠ 0 by omega))
  exact ⟨b, by rw [← mpoly_eval]; exact hb⟩

theorem root_near [IsAlgClosed R] (v : Valuation R Γ₀) (d : ℕ) (a : ℕ → R) (c : R) (δ : Γ₀)
    (h : v (c ^ d + ∑ i ∈ range d, a i * c ^ i) < δ ^ d) :
    ∃ b : R, b ^ d + ∑ i ∈ range d, a i * b ^ i = 0 ∧ v (c - b) < δ := by
  by_contra hno
  push Not at hno
  have hspl : (mpoly d a).Splits := IsAlgClosed.splits _
  have heval := hspl.eval_eq_prod_roots_of_monic (mpoly_monic d a) c
  have hcard : (mpoly d a).roots.card = d := by
    rw [splits_iff_card_roots.mp hspl, mpoly_natDegree]
  rw [mpoly_eval] at heval
  rw [heval, map_multiset_prod, Multiset.map_map] at h
  have : δ ^ d ≤ ((mpoly d a).roots.map (v ∘ fun x => c - x)).prod := by
    have hc2 : ((mpoly d a).roots.map (v ∘ fun x => c - x)).card = d := by
      rw [Multiset.card_map, hcard]
    calc δ ^ d = δ ^ ((mpoly d a).roots.map (v ∘ fun x => c - x)).card := by rw [hc2]
      _ ≤ _ := Multiset.pow_card_le_prod ?_
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    have hroot : (mpoly d a).eval b = 0 := (mem_roots (mpoly_monic d a).ne_zero).mp hb
    rw [mpoly_eval] at hroot
    exact hno b hroot
  exact absurd h (not_lt.mpr this)

end
end OMAScratch
namespace OMAScratch
open MonoidWithZeroHom Topology Filter Polynomial Finset

section
variable {K : Type} [Field K] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] [hV : Valued K Γ₀]


theorem nonarch_L : NonarchimedeanAddGroup (UniformSpace.Completion K) where
  is_nonarchimedean U hU := by
    obtain ⟨y, hy0, hy⟩ := v_mem_nhds.mp hU
    have hvy : (Valued.v y : Γ₀) ≠ 0 := by simpa using hy0
    let H := (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).ltAddSubgroup (Units.mk0 _ hvy)
    have hH : (H : Set (UniformSpace.Completion K)) ∈ 𝓝 (0 : (UniformSpace.Completion K)) := by
      rw [v_mem_nhds]
      refine ⟨y, hy0, fun z hz => ?_⟩
      simp only [Set.mem_ofPred_eq, sub_zero] at hz
      show z ∈ H
      rw [Valuation.mem_ltAddSubgroup_iff]
      simpa using hz
    refine ⟨⟨H, H.isOpen_of_mem_nhds hH⟩, fun z hz => hy ?_⟩
    have : z ∈ H := hz
    rw [Valuation.mem_ltAddSubgroup_iff] at this
    simpa using this

theorem coe_poly (a : ℕ → K) (d : ℕ) (x : K) :
    ((x ^ d + ∑ i ∈ range d, a i * x ^ i : K) : (UniformSpace.Completion K)) =
      (x : (UniformSpace.Completion K)) ^ d + ∑ i ∈ range d, (a i : (UniformSpace.Completion K)) * (x : (UniformSpace.Completion K)) ^ i := by
  show (UniformSpace.Completion.coeRingHom : K →+* (UniformSpace.Completion K)) (x ^ d + ∑ i ∈ range d, a i * x ^ i) =
    (UniformSpace.Completion.coeRingHom x) ^ d + ∑ i ∈ range d,
      (UniformSpace.Completion.coeRingHom (a i)) * (UniformSpace.Completion.coeRingHom x) ^ i
  simp only [map_add, map_sum, map_mul, map_pow]

theorem isAlgClosed_completion [IsAlgClosed K] (u : ℕ → K) (hu0 : ∀ n, u n ≠ 0)
    (hu1 : ∀ n, Valued.v (u n) < 1)
    (hanti : ∀ n m, n ≤ m → Valued.v (u m) ≤ Valued.v (u n))
    (hcof : ∀ y : (UniformSpace.Completion K), y ≠ 0 → ∃ N, Valued.v ((u N : K) : (UniformSpace.Completion K)) < Valued.v y) : IsAlgClosed (UniformSpace.Completion K) := by
  have := nonarch_L (K := K)
  refine IsAlgClosed.of_exists_root _ (fun p hmon hirr => ?_)
  set d := p.natDegree with hd_def
  have hd : 1 ≤ d := hirr.natDegree_pos
  let V : Valuation (UniformSpace.Completion K) Γ₀ := Valued.v
  have hVc : ∀ z : K, V (z : (UniformSpace.Completion K)) = Valued.v z := fun z => Valued.valuedCompletion_apply z
  obtain ⟨w, hw1, hw⟩ : ∃ w : (UniformSpace.Completion K), 1 ≤ V w ∧ ∀ i < d, V (p.coeff i) ≤ V w := by
    obtain ⟨i₀, -, hmax⟩ := (range d).exists_max_image (fun i => V (p.coeff i))
      ⟨0, by simp; omega⟩
    rcases le_total (V (p.coeff i₀)) 1 with h | h
    · exact ⟨1, by simp, fun i hi => (hmax i (by simpa using hi)).trans (by simpa using h)⟩
    · exact ⟨p.coeff i₀, h, fun i hi => hmax i (by simpa using hi)⟩
  have hw0 : w ≠ 0 := by
    rintro rfl; simp at hw1
  let U : ℕ → (UniformSpace.Completion K) := fun n => ((u n : K) : (UniformSpace.Completion K))
  have hU0 : ∀ n, U n ≠ 0 := fun n h => hu0 n (UniformSpace.Completion.coe_injective K (by simpa [U] using h))
  have hU1 : ∀ n, V (U n) < 1 := fun n => by simpa [U, hVc] using hu1 n
  have hUanti : ∀ n m, n ≤ m → V (U m) ≤ V (U n) := fun n m h => by simpa [U, hVc] using hanti n m h
  let e : ℕ → (UniformSpace.Completion K) := fun n => U n ^ d / w ^ d
  have he0 : ∀ n, e n ≠ 0 := fun n => div_ne_zero (pow_ne_zero _ (hU0 n)) (pow_ne_zero _ hw0)
  have hew : ∀ n, V (e n) * V w ^ d = V (U n) ^ d := by
    intro n
    rw [← map_pow, ← map_pow, ← map_mul]
    congr 1
    simp only [e]
    field_simp
  have hVe : ∀ n, V (e n) = V (U n) ^ d * (V w ^ d)⁻¹ := by
    intro n; simp [e, div_eq_mul_inv]
  have he1 : ∀ n, V (e n) ≤ 1 := by
    intro n
    by_contra h
    push Not at h
    have h2 : 1 < V (e n) * V w ^ d := one_lt_mul_of_lt_of_le h (one_le_pow₀ hw1)
    rw [hew] at h2
    exact absurd h2 (not_lt.mpr (pow_le_one₀ zero_le (hU1 n).le))
  have heanti : ∀ n, V (e (n+1)) ≤ V (e n) := by
    intro n
    rw [hVe, hVe]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hUanti n (n+1) (by omega)) _) le_rfl
  -- approximations
  have happrox : ∀ n i, ∃ k : K, V (p.coeff i - (k : (UniformSpace.Completion K))) < V (e n) := by
    intro n i
    have hmem : {z : (UniformSpace.Completion K) | V (z - p.coeff i) < V (e n)} ∈ 𝓝 (p.coeff i) :=
      v_mem_nhds.mpr ⟨e n, he0 n, fun z hz => hz⟩
    obtain ⟨S, hS, hSo, hpS⟩ := mem_nhds_iff.mp hmem
    obtain ⟨k, hk⟩ := (UniformSpace.Completion.denseRange_coe).exists_mem_open hSo ⟨_, hpS⟩
    refine ⟨k, ?_⟩
    have := hS hk
    simp only [Set.mem_ofPred_eq] at this
    rwa [Valuation.map_sub_swap]
  choose kk hkk using happrox
  have hkb : ∀ n i, i < d → V (kk n i : (UniformSpace.Completion K)) ≤ V w := by
    intro n i hi
    have : (kk n i : (UniformSpace.Completion K)) = p.coeff i - (p.coeff i - (kk n i : (UniformSpace.Completion K))) := by ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le (hw i hi) ?_)
    exact ((hkk n i).le.trans (he1 n)).trans hw1
  -- key term estimate
  have hterm : ∀ n (y : (UniformSpace.Completion K)) (D : ℕ → (UniformSpace.Completion K)), V y ≤ V w → (∀ i < d, V (D i) < V (e n)) →
      V (∑ i ∈ range d, D i * y ^ i) < V (U n) ^ d := by
    intro n y D hy hD
    have hg : V (U n) ^ d ≠ 0 := pow_ne_zero _ (by simpa using hU0 n)
    apply Valuation.map_sum_lt _ hg
    intro i hi
    rw [mem_range] at hi
    rw [map_mul, map_pow, ← hew]
    rcases eq_or_ne (V y ^ i) 0 with h0 | h0
    · rw [h0, mul_zero]
      exact zero_lt_iff.mpr (by rw [hew]; exact hg)
    · calc V (D i) * V y ^ i < V (e n) * V y ^ i :=
            mul_lt_mul_of_pos_right (hD i hi) (zero_lt_iff.mpr h0)
        _ ≤ V (e n) * V w ^ d :=
            mul_le_mul' le_rfl ((pow_le_pow_left₀ zero_le hy i).trans
              (pow_le_pow_right₀ hw1 hi.le))
  let Q : ℕ → K → K := fun n x => x ^ d + ∑ i ∈ range d, kk n i * x ^ i
  have hrb : ∀ n (x : K), Q n x = 0 → V (x : (UniformSpace.Completion K)) ≤ V w := by
    intro n x hx
    apply root_bound V d hd (fun i => (kk n i : (UniformSpace.Completion K))) (x : (UniformSpace.Completion K)) w hw1 (hkb n)
    rw [← coe_poly]
    simp only [Q] at hx
    rw [hx]; simp
  have hstep : ∀ n (x : K), Q n x = 0 →
      ∃ y : K, Q (n+1) y = 0 ∧ Valued.v (x - y) < Valued.v (u n) := by
    intro n x hx
    apply root_near (Valued.v : Valuation K Γ₀) d (kk (n+1)) x
    rw [← hVc, ← hVc, coe_poly]
    have h0 : (x : (UniformSpace.Completion K)) ^ d + ∑ i ∈ range d, (kk n i : (UniformSpace.Completion K)) * (x : (UniformSpace.Completion K)) ^ i = 0 := by
      rw [← coe_poly]; simp only [Q] at hx; rw [hx]; simp
    have : (x : (UniformSpace.Completion K)) ^ d + ∑ i ∈ range d, (kk (n+1) i : (UniformSpace.Completion K)) * (x : (UniformSpace.Completion K)) ^ i =
        ∑ i ∈ range d, ((kk (n+1) i : (UniformSpace.Completion K)) - (kk n i : (UniformSpace.Completion K))) * (x : (UniformSpace.Completion K)) ^ i := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination h0
    rw [this]
    apply hterm n _ _ (hrb n x hx)
    intro i hi
    have : (kk (n+1) i : (UniformSpace.Completion K)) - (kk n i : (UniformSpace.Completion K)) =
        (p.coeff i - (kk n i : (UniformSpace.Completion K))) + -(p.coeff i - (kk (n+1) i : (UniformSpace.Completion K))) := by ring
    rw [this]
    apply Valuation.map_add_lt _ (hkk n i)
    rw [Valuation.map_neg]
    exact lt_of_lt_of_le (hkk (n+1) i) (heanti n)
  choose! nxt hnxt using hstep
  obtain ⟨c0, hc0⟩ := exists_root_mpoly d hd (kk 0)
  let c : ℕ → K := fun n => Nat.rec c0 (fun n x => nxt n x) n
  have hcQ : ∀ n, Q n (c n) = 0 := by
    intro n
    induction n with
    | zero => exact hc0
    | succ n ih => exact (hnxt n (c n) ih).1
  have hcstep : ∀ n, Valued.v (c n - c (n+1)) < Valued.v (u n) := fun n => (hnxt n (c n) (hcQ n)).2
  have htend0 : ∀ z : ℕ → (UniformSpace.Completion K), (∀ n, V (z n) ≤ V (U n)) → Tendsto z atTop (𝓝 0) := by
    intro z hz
    intro s hs
    obtain ⟨y, hy0, hy⟩ := v_mem_nhds.mp hs
    obtain ⟨N, hN⟩ := hcof y hy0
    rw [Filter.mem_map, Filter.mem_atTop_sets]
    refine ⟨N, fun n hn => hy ?_⟩
    simp only [Set.mem_ofPred_eq, sub_zero]
    exact lt_of_le_of_lt ((hz n).trans (hUanti N n hn)) hN
  have hcauchy : CauchySeq (fun n : ℕ => (UniformSpace.Completion.coe' (c n) : (UniformSpace.Completion K))) := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    apply htend0
    intro n
    have : (UniformSpace.Completion.coe' (c (n+1)) : (UniformSpace.Completion K)) - (UniformSpace.Completion.coe' (c n) : (UniformSpace.Completion K)) = ((c (n+1) - c n : K) : (UniformSpace.Completion K)) :=
      (UniformSpace.Completion.coe_sub _ _).symm
    rw [this, hVc, Valuation.map_sub_swap]
    simpa [U, hVc] using (hcstep n).le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpe : ∀ y : (UniformSpace.Completion K), p.eval y = y ^ d + ∑ i ∈ range d, p.coeff i * y ^ i := by
    intro y
    conv_lhs => rw [hmon.as_sum]
    simp [eval_finsetSum, hd_def]
  have h1 : Tendsto (fun n => p.eval (UniformSpace.Completion.coe' (c n) : (UniformSpace.Completion K))) atTop (𝓝 0) := by
    apply htend0
    intro n
    have h0 : (UniformSpace.Completion.coe' (c n) : (UniformSpace.Completion K)) ^ d + ∑ i ∈ range d, (kk n i : (UniformSpace.Completion K)) * (UniformSpace.Completion.coe' (c n) : (UniformSpace.Completion K)) ^ i = 0 := by
      rw [← coe_poly]; have := hcQ n; simp only [Q] at this; rw [this]; simp
    have : p.eval (UniformSpace.Completion.coe' (c n) : (UniformSpace.Completion K)) = ∑ i ∈ range d, (p.coeff i - (kk n i : (UniformSpace.Completion K))) * (UniformSpace.Completion.coe' (c n) : (UniformSpace.Completion K)) ^ i := by
      rw [hpe]
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination h0
    rw [this]
    refine (hterm n (UniformSpace.Completion.coe' (c n) : (UniformSpace.Completion K)) _ (hrb n (c n) (hcQ n)) (fun i _ => hkk n i)).le.trans ?_
    exact pow_le_of_le_one zero_le (hU1 n).le (by omega)
  have h2 : Tendsto (fun n => p.eval (UniformSpace.Completion.coe' (c n) : (UniformSpace.Completion K))) atTop (𝓝 (p.eval x)) :=
    (p.continuous.tendsto x).comp hx
  exact ⟨x, tendsto_nhds_unique h2 h1⟩

end
end OMAScratch
namespace OMAScratch
open MonoidWithZeroHom Topology Cardinal

section
variable {K : Type} [Field K] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] [hV : Valued K Γ₀]


theorem exists_coe_val_eq (x : (UniformSpace.Completion K)) (hx : x ≠ 0) : ∃ y : K, y ≠ 0 ∧ Valued.v x = Valued.v (y : (UniformSpace.Completion K)) := by
  have hvx : (Valued.v x : Γ₀) ≠ 0 := by simpa using hx
  have hU := Valued.locally_const hvx
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hU
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe).exists_mem_open hUo ⟨x, hxU⟩
  have := hUs hy
  simp only [Set.mem_ofPred_eq] at this
  refine ⟨y, ?_, this.symm⟩
  rintro rfl
  simp at this
  exact hvx this.symm

theorem key_of_valued [Countable K] [IsAlgClosed K] [CharZero K] (t : ℕ → K) (ht0 : ∀ k, t k ≠ 0)
    (ht1 : ∀ k, Valued.v (t k) < 1)
    (htb : ∀ x : K, x ≠ 0 → ∃ k, ∀ n : ℕ, Valued.v (t k) < Valued.v x ^ n) :
    ∃ (L' : Type) (_ : Field L') (_ : TopologicalSpace L'), IsTopologicalRing L' ∧
    PolishSpace L' ∧ IsAlgClosed L' ∧ CharZero L' ∧ #L' = #ℂ ∧ ¬ IsOpen ({0} : Set L') ∧
    ∀ x : L', x ≠ 0 → ∃ U ∈ 𝓝 (0 : L'), ∀ n : ℕ, x ^ n ∉ U := by
  -- bound in (UniformSpace.Completion K)
  have htbL : ∀ x : (UniformSpace.Completion K), x ≠ 0 → ∃ k, ∀ n : ℕ, Valued.v ((t k : K) : (UniformSpace.Completion K)) < Valued.v x ^ n := by
    intro x hx
    obtain ⟨y, hy0, hy⟩ := exists_coe_val_eq x hx
    obtain ⟨k, hk⟩ := htb y hy0
    refine ⟨k, fun n => ?_⟩
    rw [hy, Valued.valuedCompletion_apply, Valued.valuedCompletion_apply]
    exact hk n
  have ht0L : ∀ k, ((t k : K) : (UniformSpace.Completion K)) ≠ 0 := by
    intro k h
    apply ht0 k
    exact UniformSpace.Completion.coe_injective K (by simpa using h)
  have hball : ∀ k, {z : (UniformSpace.Completion K) | Valued.v z < Valued.v ((t k : K) : (UniformSpace.Completion K))} ∈ 𝓝 (0 : (UniformSpace.Completion K)) := by
    intro k
    rw [v_mem_nhds]
    exact ⟨_, ht0L k, fun z hz => by simpa using hz⟩
  have hbasis : (𝓝 (0 : (UniformSpace.Completion K))).HasBasis (fun _ : ℕ => True)
      (fun k => {z : (UniformSpace.Completion K) | Valued.v z < Valued.v ((t k : K) : (UniformSpace.Completion K))}) := by
    refine ⟨fun s => ⟨fun hs => ?_, fun ⟨k, _, hk⟩ => Filter.mem_of_superset (hball k) hk⟩⟩
    obtain ⟨y, hy0, hy⟩ := v_mem_nhds.mp hs
    obtain ⟨k, hk⟩ := htbL y hy0
    refine ⟨k, trivial, fun z hz => hy ?_⟩
    simp only [Set.mem_ofPred_eq, sub_zero] at hz ⊢
    exact lt_trans hz (by simpa using hk 1)
  have : (𝓝 (0 : (UniformSpace.Completion K))).IsCountablyGenerated := hbasis.isCountablyGenerated
  have : (uniformity (UniformSpace.Completion K)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : TopologicalSpace.MetrizableSpace (UniformSpace.Completion K) := UniformSpace.metrizableSpace
  have : SecondCountableTopology (UniformSpace.Completion K) := inferInstance
  have : TopologicalSpace.IsCompletelyMetrizableSpace (UniformSpace.Completion K) := inferInstance
  have hPol : PolishSpace (UniformSpace.Completion K) := ⟨⟩
  have hnd : ¬ IsOpen ({0} : Set (UniformSpace.Completion K)) := by
    intro h
    have h0 : {0} ∈ 𝓝 (0 : (UniformSpace.Completion K)) := h.mem_nhds rfl
    rcases hbasis.mem_iff.mp h0 with ⟨j, _, hj⟩
    obtain ⟨k', hk'⟩ := htbL _ (ht0L j)
    apply ht0L k'
    exact hj (by simpa using hk' 1)
  have hunc : ¬ Countable (UniformSpace.Completion K) := by
    intro hc
    have hd : ∀ x : (UniformSpace.Completion K), Dense ({x}ᶜ : Set (UniformSpace.Completion K)) := fun x =>
      dense_compl_singleton_iff_not_open.mpr (fun ho => hnd (by
        have : (fun z => z + x) ⁻¹' {x} = {0} := by ext z; simp
        rw [← this]; exact ho.preimage (continuous_add_const x)))
    have := dense_iInter_of_isOpen (f := fun x : (UniformSpace.Completion K) => ({x}ᶜ : Set (UniformSpace.Completion K)))
      (fun x => isOpen_compl_singleton) hd
    have hempty : (⋂ x : (UniformSpace.Completion K), ({x}ᶜ : Set (UniformSpace.Completion K))) = ∅ := by ext z; simp
    rw [hempty] at this
    obtain ⟨z, hz⟩ := this.nonempty
    exact hz
  have hcard : #(UniformSpace.Completion K) = #ℂ := by
    let _ : MeasurableSpace (UniformSpace.Completion K) := borel (UniformSpace.Completion K)
    have : BorelSpace (UniformSpace.Completion K) := ⟨rfl⟩
    let e := PolishSpace.measurableEquivNatBoolOfNotCountable hunc
    rw [Cardinal.mk_congr e.toEquiv, Cardinal.mk_complex]
    simp
  let u : ℕ → K := fun n => ∏ k ∈ Finset.range (n+1), t k
  have hu0 : ∀ n, u n ≠ 0 := fun n => Finset.prod_ne_zero_iff.mpr (fun k _ => ht0 k)
  have hut : ∀ n, Valued.v (u n) ≤ Valued.v (t n) := by
    intro n
    simp only [u, Finset.prod_range_succ, map_mul, map_prod]
    calc (∏ k ∈ Finset.range n, Valued.v (t k)) * Valued.v (t n) ≤ 1 * Valued.v (t n) :=
          mul_le_mul' (Finset.prod_le_one' (fun k _ => (ht1 k).le)) le_rfl
      _ = Valued.v (t n) := one_mul _
  have hu1 : ∀ n, Valued.v (u n) < 1 := fun n => lt_of_le_of_lt (hut n) (ht1 n)
  have hanti : ∀ n m, n ≤ m → Valued.v (u m) ≤ Valued.v (u n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      refine le_trans ?_ ih
      have : u (m+1) = u m * t (m+1) := by simp only [u]; rw [Finset.prod_range_succ]
      rw [this, map_mul]
      calc Valued.v (u m) * Valued.v (t (m+1)) ≤ Valued.v (u m) * 1 :=
            mul_le_mul' le_rfl (ht1 _).le
        _ = Valued.v (u m) := mul_one _
  have hcof : ∀ y : (UniformSpace.Completion K), y ≠ 0 → ∃ N, Valued.v ((u N : K) : (UniformSpace.Completion K)) < Valued.v y := by
    intro y hy
    obtain ⟨k, hk⟩ := htbL y hy
    refine ⟨k, ?_⟩
    rw [Valued.valuedCompletion_apply]
    have := hk 1
    rw [pow_one, Valued.valuedCompletion_apply] at this
    exact lt_of_le_of_lt (hut k) this
  have hCZ : CharZero (UniformSpace.Completion K) :=
    charZero_of_injective_ringHom (f := UniformSpace.Completion.coeRingHom)
      (UniformSpace.Completion.coe_injective K)
  refine ⟨(UniformSpace.Completion K), inferInstance, inferInstance, inferInstance, hPol, isAlgClosed_completion u hu0 hu1 hanti hcof, hCZ, hcard,
    hnd, ?_⟩
  intro x hx
  obtain ⟨k, hk⟩ := htbL x hx
  refine ⟨_, hball k, fun n hn => ?_⟩
  simp only [Set.mem_ofPred_eq, map_pow] at hn
  exact lt_asymm (hk n) hn

end
end OMAScratch
namespace OMAScratch
open Topology
abbrev Γ := Lex (ℕᵒᵈ →₀ ℤ)
noncomputable def ee (k : ℕ) : Γ := toLex (Finsupp.single (OrderDual.toDual k) 1)
example : LinearOrder Γ := inferInstance
example : IsOrderedCancelAddMonoid Γ := inferInstance
noncomputable example : Field (HahnSeries Γ ℚ) := inferInstance
theorem ee_big (g : Γ) : ∃ k, ∀ n : ℕ, n • g < ee k := by
  classical
  set N := (ofLex g).support.sup (fun i => OrderDual.ofDual i) with hN
  have hg0 : ∀ m : ℕ, N < m → ofLex g (OrderDual.toDual m) = 0 := by
    intro m hm
    by_contra h
    have hmem : OrderDual.toDual m ∈ (ofLex g).support := Finsupp.mem_support_iff.mpr h
    have := Finset.le_sup (f := fun i => OrderDual.ofDual i) hmem
    simp at this
    omega
  refine ⟨N + 1, fun n => ?_⟩
  have hs : ∀ j, ofLex (n • g) j = n • ofLex g j := fun j => rfl
  have he : ∀ j, ofLex (ee (N+1)) j = (Finsupp.single (OrderDual.toDual (N+1)) (1:ℤ)) j :=
    fun j => rfl
  rw [Finsupp.Lex.lt_iff]
  refine ⟨OrderDual.toDual (N+1), fun j hj => ?_, ?_⟩
  · have hj' : N + 1 < OrderDual.ofDual j := hj
    have h1 := hg0 (OrderDual.ofDual j) (by omega)
    rw [hs, he, Finsupp.single_eq_of_ne]
    · rw [OrderDual.toDual_ofDual] at h1
      rw [h1, smul_zero]
    · intro h; rw [h] at hj'; exact lt_irrefl _ hj'
  · have h1 := hg0 (N+1) (by omega)
    rw [hs, he, h1, Finsupp.single_eq_same, smul_zero]
    exact one_pos

theorem ee_pos (k : ℕ) : 0 < ee k := by
  rw [Finsupp.Lex.lt_iff]
  refine ⟨OrderDual.toDual k, fun j hj => ?_, ?_⟩
  · show (0 : ℕᵒᵈ →₀ ℤ) j = (Finsupp.single (OrderDual.toDual k) (1:ℤ)) j
    rw [Finsupp.single_eq_of_ne]
    · rfl
    · intro h; rw [h] at hj; exact lt_irrefl _ hj
  · show (0 : ℕᵒᵈ →₀ ℤ) (OrderDual.toDual k) < (Finsupp.single (OrderDual.toDual k) (1:ℤ)) (OrderDual.toDual k)
    rw [Finsupp.single_eq_same]; exact one_pos

abbrev H := HahnSeries Γ ℚ

theorem ord_inv (x : H) (hx : x ≠ 0) : x⁻¹.order = - x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

noncomputable def OH : ValuationSubring H where
  carrier := {x | 0 ≤ x.orderTop}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, HahnSeries.orderTop_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp [HahnSeries.orderTop_one]
  add_mem' {a b} ha hb := show 0 ≤ (a+b).orderTop from le_trans (le_min ha hb) HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.orderTop_neg] using ha
  mem_or_inv_mem' x := by
    show 0 ≤ x.orderTop ∨ 0 ≤ x⁻¹.orderTop
    rcases eq_or_ne x 0 with rfl | hx
    · left; simp
    rw [HahnSeries.zero_le_orderTop_iff, HahnSeries.zero_le_orderTop_iff, ord_inv x hx, neg_nonneg]
    exact le_total _ _

theorem mem_OH (x : H) : x ∈ OH ↔ 0 ≤ x.orderTop := by rfl

theorem small_of_pos (a : H) (ha : a ≠ 0) (hp : 0 < a.order) : a ∈ OH ∧ a⁻¹ ∉ OH := by
  rw [mem_OH, mem_OH, HahnSeries.zero_le_orderTop_iff, HahnSeries.zero_le_orderTop_iff,
    ord_inv a ha, neg_nonneg, not_le]
  exact ⟨hp.le, hp⟩

noncomputable def T (k : ℕ) : H := HahnSeries.single (ee k) (1:ℚ)

theorem T_ne (k : ℕ) : T k ≠ 0 := by simp [T]

theorem T_order (k : ℕ) : (T k).order = ee k := HahnSeries.order_single one_ne_zero

theorem P_H (f : H) (hf : f ≠ 0) : ∃ k, ∀ n : ℕ, T k / f ^ n ∈ OH ∧ (T k / f ^ n)⁻¹ ∉ OH := by
  obtain ⟨k, hk⟩ := ee_big f.order
  refine ⟨k, fun n => small_of_pos _ (div_ne_zero (T_ne k) (pow_ne_zero _ hf)) ?_⟩
  rw [div_eq_mul_inv, HahnSeries.order_mul (T_ne k) (inv_ne_zero (pow_ne_zero _ hf)),
    ord_inv _ (pow_ne_zero _ hf), HahnSeries.order_pow, T_order, ← sub_eq_add_neg, sub_pos]
  exact hk n

theorem T_small (k : ℕ) : T k ∈ OH ∧ (T k)⁻¹ ∉ OH :=
  small_of_pos _ (T_ne k) (by rw [T_order]; exact ee_pos k)

theorem transfer_small {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
    (B : ValuationSubring K)
    (hAB : LocalSubring.map (algebraMap F K) O.toLocalSubring ≤ B.toLocalSubring)
    (a : F) (ha : a ∈ O) (ha' : a⁻¹ ∉ O) : B.valuation (algebraMap F K a) < 1 := by
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hAB
  have hmemA : algebraMap F K a ∈ (LocalSubring.map (algebraMap F K) O.toLocalSubring).toSubring :=
    ⟨a, ha, rfl⟩
  have hmemB : algebraMap F K a ∈ B := hle hmemA
  rcases (B.valuation_lt_one_or_eq_one ⟨_, hmemB⟩) with h | h
  · exact h
  exfalso
  have hu : IsUnit (⟨_, hmemB⟩ : B) := (B.valuation_eq_one_iff _).mpr h
  have hu' : IsUnit (⟨_, hmemA⟩ : (LocalSubring.map (algebraMap F K) O.toLocalSubring).toSubring) :=
    IsUnit.of_map (Subring.inclusion hle) _ hu
  obtain ⟨⟨u, w, huw, hwu⟩, hu⟩ := hu'
  obtain ⟨b, hb, hbw⟩ := w.2
  have h1 : algebraMap F K a * algebraMap F K b = 1 := by
    have hu2 : (u : K) = algebraMap F K a := congrArg Subtype.val hu
    have := congrArg Subtype.val huw
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [hbw, ← hu2]; exact this
  rw [← map_mul, ← map_one (algebraMap F K)] at h1
  have h2 : a * b = 1 := (algebraMap F K).injective h1
  have : b = a⁻¹ := eq_inv_of_mul_eq_one_right h2
  exact ha' (this ▸ hb)

theorem alg_lower {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (x : K) (hx : x ≠ 0) :
    ∃ f : F, f ≠ 0 ∧ ∃ i : ℕ, 1 ≤ i ∧ v (algebraMap F K f) ≤ v x ^ i := by
  have hint : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set p := minpoly F x with hp
  have h0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hx
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hint
  have he := minpoly.aeval F x
  rw [← hp, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at he
  simp only [pow_zero, Algebra.smul_def, mul_one] at he
  obtain ⟨j, hj, hmax⟩ := (Finset.range p.natDegree).exists_max_image
    (fun i => v (algebraMap F K (p.coeff (i+1)) * x^(i+1))) ⟨0, by simp [hd]⟩
  have hle : v (algebraMap F K (p.coeff 0)) ≤ v (algebraMap F K (p.coeff (j+1)) * x^(j+1)) := by
    have : algebraMap F K (p.coeff 0) =
        -(∑ i ∈ Finset.range p.natDegree, algebraMap F K (p.coeff (i+1)) * x^(i+1)) := by
      linear_combination he
    rw [this, Valuation.map_neg]
    exact Valuation.map_sum_le _ (fun i hi => hmax i hi)
  have hpj : p.coeff (j+1) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, map_zero] at hle
    have : v (algebraMap F K (p.coeff 0)) = 0 := le_antisymm hle zero_le
    rw [Valuation.zero_iff] at this
    exact h0 ((algebraMap F K).injective (by rw [this, map_zero]))
  refine ⟨p.coeff 0 / p.coeff (j+1), div_ne_zero h0 hpj, j+1, by omega, ?_⟩
  have hb : 0 < v (algebraMap F K (p.coeff (j+1))) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff]
    exact fun h => hpj ((algebraMap F K).injective (by rw [h, map_zero]))
  rw [map_div₀, map_div₀, div_le_iff₀ hb, mul_comm]
  rw [map_mul, map_pow] at hle
  exact hle

theorem charZero_H : CharZero H :=
  charZero_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective

noncomputable abbrev F0 : Subfield H := Subfield.closure (Set.range T)

abbrev FF := ↥F0

theorem exists_K : ∃ (K : Type) (_ : Field K) (B : ValuationSubring K) (t : ℕ → K),
    Countable K ∧ IsAlgClosed K ∧ CharZero K ∧ (∀ k, t k ≠ 0) ∧
    (∀ k, B.valuation (t k) < 1) ∧
    ∀ x : K, x ≠ 0 → ∃ k, ∀ n : ℕ, B.valuation (t k) < B.valuation x ^ n := by
  have := charZero_H
  have hCF : CharZero FF := RingHom.charZero F0.subtype
  let OF : ValuationSubring FF := OH.comap F0.subtype
  have hOF : ∀ a : FF, a ∈ OF ↔ (a : H) ∈ OH := fun a => ValuationSubring.mem_comap
  let K := AlgebraicClosure FF
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.map (algebraMap FF K) OF.toLocalSubring)
  have hcF : Countable FF := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
    exact Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range T).to_subtype
  have hcK : Countable K := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (Algebra.IsAlgebraic.cardinalMk_le_max FF K).trans (max_le ?_ le_rfl)
    exact Cardinal.mk_le_aleph0_iff.mpr hcF
  have hCK : CharZero K := charZero_of_injective_algebraMap (algebraMap FF K).injective
  let TF : ℕ → FF := fun k => ⟨T k, Subfield.subset_closure ⟨k, rfl⟩⟩
  let t : ℕ → K := fun k => algebraMap FF K (TF k)
  let v := B.valuation
  have ht0 : ∀ k, t k ≠ 0 := by
    intro k h
    apply T_ne k
    have : TF k = 0 := (algebraMap FF K).injective (by rw [map_zero]; exact h)
    exact congrArg Subtype.val this
  have ht1 : ∀ k, v (t k) < 1 := by
    intro k
    apply transfer_small OF B hB
    · rw [hOF]; exact (T_small k).1
    · rw [hOF]; exact (T_small k).2
  have hP : ∀ f : FF, f ≠ 0 → ∃ k, ∀ n : ℕ, v (t k) < v (algebraMap FF K f) ^ n := by
    intro f hf
    have hf' : (f : H) ≠ 0 := fun h => hf (Subtype.val_injective h)
    obtain ⟨k, hk⟩ := P_H f hf'
    refine ⟨k, fun n => ?_⟩
    have hvf : v (algebraMap FF K f) ^ n ≠ 0 := by
      apply pow_ne_zero
      rw [Ne, Valuation.zero_iff]
      exact fun h => hf ((algebraMap FF K).injective (by rw [h, map_zero]))
    have := transfer_small OF B hB (TF k / f ^ n) (by rw [hOF]; exact (hk n).1)
      (by rw [hOF]; exact (hk n).2)
    rw [map_div₀, map_div₀, map_pow, map_pow] at this
    exact (div_lt_one₀ (zero_lt_iff.mpr hvf)).mp this
  refine ⟨K, inferInstance, B, t, hcK, inferInstance, hCK, ht0, ht1, fun x hx => ?_⟩
  obtain ⟨f, hf0, i, hi, hfi⟩ := alg_lower (F := FF) v x hx
  obtain ⟨k, hk⟩ := hP f hf0
  refine ⟨k, fun n => ?_⟩
  rcases le_or_gt 1 (v x) with h1 | h1
  · have := hk 0
    rw [pow_zero] at this
    exact lt_of_lt_of_le this (one_le_pow₀ h1)
  · calc v (t k) < v (algebraMap FF K f) ^ n := hk n
      _ ≤ (v x ^ i) ^ n := pow_le_pow_left₀ zero_le hfi n
      _ = (v x ^ n) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ v x ^ n := pow_le_of_le_one zero_le (pow_le_one₀ zero_le h1.le) (by omega)
end OMAScratch
open Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238809.main) := by
  intro hmain
  obtain ⟨K, _, B, t, hc, hac, hcz, ht0, ht1, htb⟩ := OMAScratch.exists_K
  letI : Valued K B.ValueGroup := Valued.mk' B.valuation
  obtain ⟨L', _, _, hTR, hPol, hAC, hCZ, hcard, hnd, hpow⟩ :=
    OMAScratch.key_of_valued (K := K) (Γ₀ := B.ValueGroup) t ht0 ht1 htb
  have hℵ : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := L') hℵ
    (Cardinal.eq.mp hcard.symm)
  letI tt : TopologicalSpace ℂ := TopologicalSpace.induced e inferInstance
  have hind : IsInducing (e : ℂ → L') := ⟨rfl⟩
  let h : ℂ ≃ₜ L' := e.toEquiv.toHomeomorphOfIsInducing hind
  have hce : Continuous (e : ℂ → L') := continuous_induced_dom
  have hadd : ContinuousAdd ℂ := ⟨by
    apply continuous_induced_rng.2
    simp only [Function.comp_def, map_add]
    exact (hce.comp continuous_fst).add (hce.comp continuous_snd)⟩
  have hmul : ContinuousMul ℂ := ⟨by
    apply continuous_induced_rng.2
    simp only [Function.comp_def, map_mul]
    exact (hce.comp continuous_fst).mul (hce.comp continuous_snd)⟩
  have hpol : PolishSpace ℂ := h.isClosedEmbedding.polishSpace
  obtain ⟨v, hv⟩ := hmain tt hadd hmul hpol
  have hnd' : ¬ IsOpen ({0} : Set ℂ) := by
    intro ho
    apply hnd
    have := h.isOpen_image.mpr ho
    rwa [Set.image_singleton, show h 0 = 0 from map_zero e] at this
  have hy : ∃ y : ℂ, y ≠ 0 ∧ v y < 1 := by
    by_contra hne
    push_neg at hne
    apply hnd'
    rw [hv]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, one_pos, fun y hy => ?_⟩
    by_contra hy0
    rw [sub_zero] at hy
    exact absurd (hne y hy0) (not_le.mpr hy)
  obtain ⟨y, hy0, hy1⟩ := hy
  obtain ⟨U, hU, hUn⟩ := hpow (e y) (by simpa using hy0)
  have hW : (e : ℂ → L') ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
    apply hce.continuousAt.preimage_mem_nhds
    rwa [map_zero]
  obtain ⟨W, hWs, hWo, h0W⟩ := mem_nhds_iff.mp hW
  obtain ⟨r, hr, hrW⟩ := (hv W).mp hWo 0 h0W
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hy1
  apply hUn n
  have : y ^ n ∈ W := hrW _ (by rw [sub_zero, map_pow]; exact hn)
  have := hWs this
  simpa using this
