import OMAStatements.S_mo_34023
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_34023 Module LinearMap

namespace X148C

theorem dim_split {V W : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (Z : Submodule ℚ V) (din : W →ₗ[ℚ] V) (P : V →ₗ[ℚ] V) (S : V → W)
    (hP : P ∘ₗ P = P) (hPd : P ∘ₗ din = 0) (hRZ : range P ≤ Z) (hBZ : range din ≤ Z)
    (hZ : ∀ z ∈ Z, z = P z + din (S z)) :
    finrank ℚ Z - finrank ℚ (range din) = finrank ℚ (range P) := by
  have hsup : range P ⊔ range din = Z := by
    apply le_antisymm (sup_le hRZ hBZ)
    intro z hz
    rw [hZ z hz]
    exact Submodule.add_mem_sup (mem_range_self P z) (mem_range_self din (S z))
  have hinf : range P ⊓ range din = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨v, rfl⟩, ⟨w, hw⟩⟩
    have h1 : P (P v) = P v := congrArg (fun f => f v) hP
    have h2 : P (din w) = 0 := congrArg (fun f => f w) hPd
    rw [Submodule.mem_bot, ← h1, ← hw, h2]
  have := Submodule.finrank_sup_add_finrank_inf_eq (range P) (range din)
  rw [hsup, hinf, finrank_bot] at this
  omega

theorem rank_eq_trace {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : V →ₗ[ℚ] V) (hP : P ∘ₗ P = P) : (finrank ℚ (range P) : ℚ) = trace ℚ V P := by
  have he : IsIdempotentElem P := hP
  rw [he.isProj_range.trace]

theorem gen_inv {V W : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (d : W →ₗ[ℚ] V) (R : Submodule ℚ V) (hR : Disjoint R (range d)) :
    ∃ g : V →ₗ[ℚ] W, d ∘ₗ g ∘ₗ d = d ∧ (∀ r ∈ R, g r = 0) ∧ Disjoint (range g) (ker d) := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (ker d)
  obtain ⟨K0, hK0⟩ := Submodule.exists_isCompl (range d ⊔ R)
  have hK : IsCompl (range d) (K0 ⊔ R) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxK
      obtain ⟨k, hk, r, hr, rfl⟩ := Submodule.mem_sup.1 hxK
      have hk' : k ∈ range d ⊔ R := by
        have : k = (k + r) - r := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hr)
      have hk0 : k = 0 := by
        have := hK0.1
        rw [Submodule.disjoint_def] at this
        exact this k hk' hk
      subst hk0
      rw [zero_add] at hx ⊢
      have := hR
      rw [Submodule.disjoint_def] at this
      exact this r hr hx
    · rw [codisjoint_iff]
      calc range d ⊔ (K0 ⊔ R) = (range d ⊔ R) ⊔ K0 := by ac_rfl
        _ = ⊤ := codisjoint_iff.1 hK0.2
  -- d restricted to W' is an iso onto range d
  have hinj : Function.Injective (d ∘ₗ W'.subtype) := by
    intro a b hab
    simp only [coe_comp, Function.comp_apply, Submodule.coe_subtype] at hab
    apply Subtype.ext
    have h1 : (a : W) - b ∈ ker d := by simp [mem_ker, map_sub, hab]
    have h2 : (a : W) - b ∈ W' := sub_mem a.2 b.2
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 hW'.1 _ h1 h2)
  have hrange : range (d ∘ₗ W'.subtype) = range d := by
    apply le_antisymm (range_comp_le_range _ _)
    rintro _ ⟨w, rfl⟩
    have hw : w ∈ ker d ⊔ W' := by rw [hW'.2.eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    refine ⟨⟨b, hb⟩, ?_⟩
    simp [mem_ker.1 ha]
  let e : W' ≃ₗ[ℚ] range d := (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)
  let π := Submodule.linearProjOfIsCompl (range d) (K0 ⊔ R) hK
  refine ⟨W'.subtype ∘ₗ e.symm.toLinearMap ∘ₗ π, ?_, ?_, ?_⟩
  · ext w
    simp only [coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
    have h1 : π (d w) = ⟨d w, mem_range_self d w⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hK ⟨d w, mem_range_self d w⟩
    rw [h1]
    have h2 := e.apply_symm_apply ⟨d w, mem_range_self d w⟩
    have h3 : (e (e.symm ⟨d w, mem_range_self d w⟩) : V) = d (e.symm ⟨d w, mem_range_self d w⟩) := rfl
    rw [← h3, h2]
  · intro r hr
    have : π r = 0 := Submodule.linearProjOfIsCompl_apply_right' hK (Submodule.mem_sup_right hr)
    simp [this]
  · rw [Submodule.disjoint_def]
    rintro x ⟨v, rfl⟩ hx
    have hx' : (e.symm (π v) : W) ∈ W' := (e.symm (π v)).2
    have := hW'.1
    rw [Submodule.disjoint_def] at this
    exact this _ hx hx'


theorem expand {ι κ : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (x : ι → ℚ) (k : κ) : f x k = ∑ a, x a * f (Pi.single a 1) k := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [show Pi.single a (x a) = x a • (Pi.single a (1:ℚ) : ι → ℚ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]

section T
variable {dC dD : ℕ → ℕ}

def acc {n : ℕ} (x : TensorIdx dC dD n → ℚ) (p q : ℕ) (h : p + q = n) (i : Fin (dC p))
    (j : Fin (dD q)) : ℚ :=
  x ⟨⟨p, by omega⟩, (i, j.cast (congrArg dD (by simp only; omega)))⟩

def build {n : ℕ} (F : (p q : ℕ) → p + q = n → Fin (dC p) → Fin (dD q) → ℚ) :
    TensorIdx dC dD n → ℚ :=
  fun s => F s.1.val (n - s.1.val) (by omega) s.2.1 s.2.2

theorem build_congr {n : ℕ} (F : (p q : ℕ) → p + q = n → Fin (dC p) → Fin (dD q) → ℚ)
    (p q q' : ℕ) (e : q' = q) (h : p + q = n) (h' : p + q' = n) (i : Fin (dC p)) (j : Fin (dD q)) :
    F p q' h' i (j.cast (congrArg dD e.symm)) = F p q h i j := by
  subst e; rfl

theorem acc_build {n : ℕ} (F : (p q : ℕ) → p + q = n → Fin (dC p) → Fin (dD q) → ℚ)
    (p q : ℕ) (h : p + q = n) (i : Fin (dC p)) (j : Fin (dD q)) :
    acc (build F) p q h i j = F p q h i j :=
  build_congr F p q (n - p) (by omega) h _ i j

theorem build_acc {n : ℕ} (x : TensorIdx dC dD n → ℚ) : build (acc x) = x := by
  funext ⟨⟨p, hp⟩, i, j⟩
  rfl

theorem ext_acc {n : ℕ} {x y : TensorIdx dC dD n → ℚ}
    (h : ∀ p q (h : p + q = n) i j, acc x p q h i j = acc y p q h i j) : x = y := by
  rw [← build_acc x, ← build_acc y]
  funext s
  exact h _ _ _ _ _

variable (C : AugChainComplex (fun n => Fin (dC n))) (D : AugChainComplex (fun n => Fin (dD n)))

theorem dT_acc (n : ℕ) (x : TensorIdx dC dD (n+1) → ℚ) (p q : ℕ) (h : p + q = n) (i : Fin (dC p))
    (j : Fin (dD q)) :
    acc (tensorDiffMap C D n x) p q h i j =
      (∑ a : Fin (dC (p+1)), acc x (p+1) q (by omega) a j * C.d p (Pi.single a 1) i) +
      ((-1 : ℚ) ^ p) * (∑ b : Fin (dD (q+1)), acc x p (q+1) (by omega) i b *
        D.d q (Pi.single b 1) j) := by
  obtain rfl : q = n - p := by omega
  rfl

theorem comp_entry {ι κ μ : Type} [Fintype κ] [DecidableEq κ] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (g : (κ → ℚ) →ₗ[ℚ] (μ → ℚ)) (v : ι → ℚ) (i : μ) :
    ∑ a, f v a * g (Pi.single a 1) i = (g ∘ₗ f) v i := by
  rw [LinearMap.comp_apply, expand g]

theorem dT_sq (n : ℕ) : (tensorDiffMap C D n).comp (tensorDiffMap C D (n+1)) = 0 := by
  apply LinearMap.ext
  intro x
  apply ext_acc
  intro p q h i j
  rw [LinearMap.comp_apply, dT_acc]
  simp only [LinearMap.zero_apply]
  show _ = (0 : ℚ)
  simp only [dT_acc]
  simp only [add_mul, Finset.sum_add_distrib, mul_add]
  have S1 : ∑ a : Fin (dC (p+1)), (∑ a' : Fin (dC (p+1+1)), acc x (p+1+1) q (by omega) a' j *
      C.d (p+1) (Pi.single a' 1) a) * C.d p (Pi.single a 1) i = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a' _
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [comp_entry, C.d_comp_d]
    simp
  have S4 : ∑ b : Fin (dD (q+1)), ((-1 : ℚ) ^ p * ∑ b' : Fin (dD (q+1+1)),
      acc x p (q+1+1) (by omega) i b' * D.d (q+1) (Pi.single b' 1) b) * D.d q (Pi.single b 1) j
      = 0 := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b' _
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [comp_entry, D.d_comp_d]
    simp
  rw [S1, S4, mul_zero, add_zero, zero_add]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro a _
  ring

theorem expand1 {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] ℚ)
    (x : ι → ℚ) : f x = ∑ a, x a * f (Pi.single a 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [show Pi.single a (x a) = x a • (Pi.single a (1:ℚ) : ι → ℚ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

theorem tAug_d : (tensorAugMap C D).comp (tensorDiffMap C D 0) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, tensorAugMap, LinearMap.coe_mk,
    AddHom.coe_mk]
  have e : ∀ i j, (tensorDiffMap C D 0 x) ⟨⟨0, by omega⟩, (i, j)⟩ =
      acc (tensorDiffMap C D 0 x) 0 0 rfl i j := fun i j => rfl
  simp only [e, dT_acc]
  simp only [add_mul, Finset.sum_add_distrib]
  have hC : ∀ a : Fin (dC 1), ∑ i : Fin (dC 0), C.d 0 (Pi.single a 1) i * C.aug (Pi.single i 1) = 0 := by
    intro a
    rw [← expand1, ← LinearMap.comp_apply, C.aug_comp_d]; rfl
  have hD : ∀ b : Fin (dD 1), ∑ j : Fin (dD 0), D.d 0 (Pi.single b 1) j * D.aug (Pi.single j 1) = 0 := by
    intro b
    rw [← expand1, ← LinearMap.comp_apply, D.aug_comp_d]; rfl
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0:ℚ))
  · rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro a _
    calc _ = acc x (0 + 1) 0 (by omega) a j * D.aug (Pi.single j 1) *
          ∑ i, C.d 0 (Pi.single a 1) i * C.aug (Pi.single i 1) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := by rw [hC a, mul_zero]
  · apply Finset.sum_eq_zero; intro i _
    simp only [pow_zero, one_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro b _
    calc _ = acc x 0 (0 + 1) (by omega) i b * C.aug (Pi.single i 1) *
          ∑ j, D.d 0 (Pi.single b 1) j * D.aug (Pi.single j 1) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = 0 := by rw [hD b, mul_zero]

theorem tAug_surj : Function.Surjective (tensorAugMap C D) := by
  intro r
  obtain ⟨u, hu⟩ := C.aug_surj 1
  obtain ⟨w, hw⟩ := D.aug_surj 1
  let F : (p q : ℕ) → p + q = 0 → Fin (dC p) → Fin (dD q) → ℚ := fun p q _ i j =>
    match p, q, i, j with
    | 0, 0, i, j => r * u i * w j
    | _, _, _, _ => 0
  refine ⟨build F, ?_⟩
  simp only [tensorAugMap, LinearMap.coe_mk, AddHom.coe_mk]
  have e : ∀ i j, (build F) ⟨⟨0, by omega⟩, (i, j)⟩ = acc (build F) 0 0 rfl i j := fun i j => rfl
  simp only [e, acc_build, F]
  rw [expand1 C.aug u] at hu
  rw [expand1 D.aug w] at hw
  calc _ = ∑ i, ∑ j, (r * (u i * C.aug (Pi.single i 1))) * (w j * D.aug (Pi.single j 1)) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring
    _ = (∑ i, r * (u i * C.aug (Pi.single i 1))) * (∑ j, w j * D.aug (Pi.single j 1)) := by
        rw [Finset.sum_mul_sum]
    _ = r := by rw [← Finset.mul_sum, hu, hw]; ring

def tensorC : AugChainComplex (TensorIdx dC dD) where
  d := tensorDiffMap C D
  d_comp_d := dT_sq C D
  aug := tensorAugMap C D
  aug_comp_d := tAug_d C D
  aug_surj := tAug_surj C D

end T

section H
variable {dC : ℕ → ℕ} (C : AugChainComplex (fun n => Fin (dC n)))

theorem dd_disj (n : ℕ) (g : (Fin (dC n) → ℚ) →ₗ[ℚ] (Fin (dC (n+1)) → ℚ))
    (hg : Disjoint (range g) (ker (C.d n))) : Disjoint (range g) (range (C.d (n+1))) :=
  hg.mono_right (LinearMap.range_le_ker_iff.2 (C.d_comp_d n))

noncomputable def gseq : (n : ℕ) → {g : (Fin (dC n) → ℚ) →ₗ[ℚ] (Fin (dC (n+1)) → ℚ) //
    C.d n ∘ₗ g ∘ₗ C.d n = C.d n ∧ Disjoint (range g) (ker (C.d n))}
  | 0 => ⟨Classical.choose (gen_inv (C.d 0) ⊥ disjoint_bot_left),
      (Classical.choose_spec (gen_inv (C.d 0) ⊥ disjoint_bot_left)).1,
      (Classical.choose_spec (gen_inv (C.d 0) ⊥ disjoint_bot_left)).2.2⟩
  | n+1 => ⟨Classical.choose (gen_inv (C.d (n+1)) (range (gseq n).1) (dd_disj C n _ (gseq n).2.2)),
      (Classical.choose_spec (gen_inv (C.d (n+1)) (range (gseq n).1)
        (dd_disj C n _ (gseq n).2.2))).1,
      (Classical.choose_spec (gen_inv (C.d (n+1)) (range (gseq n).1)
        (dd_disj C n _ (gseq n).2.2))).2.2⟩

noncomputable def gC (n : ℕ) : (Fin (dC n) → ℚ) →ₗ[ℚ] (Fin (dC (n+1)) → ℚ) := (gseq C n).1

theorem g_dgd (n : ℕ) : C.d n ∘ₗ gC C n ∘ₗ C.d n = C.d n := (gseq C n).2.1

theorem g_dgd' (n : ℕ) : (C.d n ∘ₗ gC C n) ∘ₗ C.d n = C.d n := by
  rw [LinearMap.comp_assoc]; exact g_dgd C n

theorem g_gg (n : ℕ) : gC C (n+1) ∘ₗ gC C n = 0 := by
  apply LinearMap.ext; intro v
  have := (Classical.choose_spec (gen_inv (C.d (n+1)) (range (gseq C n).1)
        (dd_disj C n _ (gseq C n).2.2))).2.1 (gC C n v) (mem_range_self _ v)
  exact this

noncomputable def GD : (n : ℕ) → (Fin (dC n) → ℚ) →ₗ[ℚ] (Fin (dC n) → ℚ)
  | 0 => 0
  | m+1 => gC C m ∘ₗ C.d m

noncomputable def PC (n : ℕ) : (Fin (dC n) → ℚ) →ₗ[ℚ] (Fin (dC n) → ℚ) :=
  LinearMap.id - C.d n ∘ₗ gC C n - GD C n

theorem GD_d (n : ℕ) : GD C n ∘ₗ C.d n = 0 := by
  cases n with
  | zero => rfl
  | succ m => simp only [GD]; rw [LinearMap.comp_assoc, C.d_comp_d, LinearMap.comp_zero]

theorem P_d (n : ℕ) : PC C n ∘ₗ C.d n = 0 := by
  simp only [PC, LinearMap.sub_comp, LinearMap.id_comp, GD_d]
  rw [LinearMap.comp_assoc, g_dgd]; simp

theorem d_P (m : ℕ) : C.d m ∘ₗ PC C (m+1) = 0 := by
  simp only [PC, GD, LinearMap.comp_sub, LinearMap.comp_id]
  rw [← LinearMap.comp_assoc, C.d_comp_d, LinearMap.zero_comp, ← LinearMap.comp_assoc, g_dgd']
  simp

theorem P_P (n : ℕ) : PC C n ∘ₗ PC C n = PC C n := by
  have ee : (C.d n ∘ₗ gC C n) ∘ₗ (C.d n ∘ₗ gC C n) = C.d n ∘ₗ gC C n := by
    rw [← LinearMap.comp_assoc, g_dgd']
  have ff : GD C n ∘ₗ GD C n = GD C n := by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [GD]
      rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (C.d m), g_dgd']
  have ef : (C.d n ∘ₗ gC C n) ∘ₗ GD C n = 0 := by
    cases n with
    | zero => show _ ∘ₗ 0 = 0; simp
    | succ m =>
      simp only [GD]
      rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (C.d m) (gC C m) (gC C (m+1)), g_gg]; simp
  have fe : GD C n ∘ₗ (C.d n ∘ₗ gC C n) = 0 := by
    rw [← LinearMap.comp_assoc, GD_d]; simp
  simp only [PC, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp, LinearMap.comp_id,
    ee, ff, ef, fe]
  abel

theorem betti_trace (n : ℕ) : (betti C n : ℚ) = trace ℚ _ (PC C n) := by
  have hRZ : range (PC C n) ≤ cycles C n := by
    cases n with
    | zero => exact le_top
    | succ m => exact LinearMap.range_le_ker_iff.2 (d_P C m)
  have hBZ : range (C.d n) ≤ cycles C n := by
    cases n with
    | zero => exact le_top
    | succ m => exact LinearMap.range_le_ker_iff.2 (C.d_comp_d m)
  have hZ : ∀ z ∈ cycles C n, z = PC C n z + C.d n (gC C n z) := by
    intro z hz
    have hG : GD C n z = 0 := by
      cases n with
      | zero => rfl
      | succ m =>
        simp only [GD, LinearMap.comp_apply]
        rw [show C.d m z = 0 from hz, map_zero]
    simp only [PC, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hG]
    abel
  have h := dim_split (cycles C n) (C.d n) (PC C n) (gC C n) (P_P C n) (P_d C n) hRZ hBZ hZ
  rw [betti, boundaries, h]
  exact rank_eq_trace _ (P_P C n)

theorem id_entry (p : ℕ) (w : Fin (dC p) → ℚ) (i : Fin (dC p)) :
    ∑ a, (PC C p (Pi.single a 1) i + (C.d p ∘ₗ gC C p) (Pi.single a 1) i +
      GD C p (Pi.single a 1) i) * w a = w i := by
  have hid : PC C p + C.d p ∘ₗ gC C p + GD C p = LinearMap.id := by
    simp only [PC]; abel
  calc _ = ∑ a, w a * (PC C p + C.d p ∘ₗ gC C p + GD C p) (Pi.single a 1) i := by
        apply Finset.sum_congr rfl; intro a _
        simp only [LinearMap.add_apply, Pi.add_apply]; ring
    _ = (PC C p + C.d p ∘ₗ gC C p + GD C p) w i := (expand _ w i).symm
    _ = w i := by rw [hid]; rfl

theorem GD_zero : GD C 0 = 0 := rfl

end H

section TT
variable {dC dD : ℕ → ℕ} (C : AugChainComplex (fun n => Fin (dC n)))
  (D : AugChainComplex (fun n => Fin (dD n)))

noncomputable def PT (n : ℕ) : (TensorIdx dC dD n → ℚ) →ₗ[ℚ] (TensorIdx dC dD n → ℚ) where
  toFun x := build (fun p q h i j => ∑ a, ∑ b, PC C p (Pi.single a 1) i * PC D q (Pi.single b 1) j *
    acc x p q h a b)
  map_add' x y := by
    funext s
    simp only [build, acc, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext s
    simp only [build, acc, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring

theorem PT_acc (n : ℕ) (x : TensorIdx dC dD n → ℚ) (p q : ℕ) (h : p + q = n) (i : Fin (dC p))
    (j : Fin (dD q)) : acc (PT C D n x) p q h i j =
      ∑ a, ∑ b, PC C p (Pi.single a 1) i * PC D q (Pi.single b 1) j * acc x p q h a b := by
  simp only [PT, LinearMap.coe_mk, AddHom.coe_mk]
  exact acc_build _ p q h i j

noncomputable def STc {n : ℕ} (x : TensorIdx dC dD n → ℚ) :
    (p q : ℕ) → p + q = n + 1 → Fin (dC p) → Fin (dD q) → ℚ
  | 0, _, _, _, _ => 0
  | p+1, q, h, i, j => ∑ a, gC C p (Pi.single a 1) i * acc x p q (by omega) a j

noncomputable def STd {n : ℕ} (x : TensorIdx dC dD n → ℚ) :
    (p q : ℕ) → p + q = n + 1 → Fin (dC p) → Fin (dD q) → ℚ
  | _, 0, _, _, _ => 0
  | p, q+1, h, i, j => ∑ a, ∑ b, PC C p (Pi.single a 1) i * gC D q (Pi.single b 1) j *
      acc x p q (by omega) a b

noncomputable def ST (n : ℕ) (x : TensorIdx dC dD n → ℚ) : TensorIdx dC dD (n+1) → ℚ :=
  build (fun p q h i j => STc C x p q h i j + (-1 : ℚ) ^ p * STd C D x p q h i j)

theorem ST_acc (n : ℕ) (x : TensorIdx dC dD n → ℚ) (p q : ℕ) (h : p + q = n + 1)
    (i : Fin (dC p)) (j : Fin (dD q)) :
    acc (ST C D n x) p q h i j = STc C x p q h i j + (-1 : ℚ) ^ p * STd C D x p q h i j :=
  acc_build _ p q h i j

theorem swap4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℚ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
        apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
        apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm

theorem sum_sum_mul {α β : Type} [Fintype α] [Fintype β] (A : α → ℚ) (B : β → ℚ) (t : ℚ) :
    ∑ a, ∑ b, A a * B b * t = (∑ a, A a) * (∑ b, B b) * t := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul]

theorem PT_PT (n : ℕ) : PT C D n ∘ₗ PT C D n = PT C D n := by
  apply LinearMap.ext; intro x
  apply ext_acc; intro p q h i j
  rw [LinearMap.comp_apply, PT_acc, PT_acc]
  simp only [PT_acc, Finset.mul_sum]
  rw [swap4]
  apply Finset.sum_congr rfl; intro a' _
  apply Finset.sum_congr rfl; intro b' _
  conv_rhs => rw [← P_P C p, ← P_P D q, LinearMap.comp_apply, LinearMap.comp_apply,
    expand (PC C p), expand (PC D q), ← sum_sum_mul]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem rot3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℚ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  exact Finset.sum_comm

theorem PT_dT (n : ℕ) : PT C D n ∘ₗ tensorDiffMap C D n = 0 := by
  apply LinearMap.ext; intro x
  apply ext_acc; intro p q h i j
  rw [LinearMap.comp_apply, PT_acc]
  simp only [dT_acc, LinearMap.zero_apply]
  show _ = (0 : ℚ)
  have hC : ∀ a'', ∑ a, C.d p (Pi.single a'' 1) a * PC C p (Pi.single a 1) i = 0 := by
    intro a''; rw [comp_entry, P_d]; rfl
  have hD : ∀ b'', ∑ b, D.d q (Pi.single b'' 1) b * PC D q (Pi.single b 1) j = 0 := by
    intro b''; rw [comp_entry, P_d]; rfl
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0:ℚ))
  · rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro a'' _
    rw [← mul_zero (PC D q (Pi.single b 1) j * acc x (p + 1) q (by omega) a'' b), ← hC a'',
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  · apply Finset.sum_eq_zero; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro b'' _
    rw [← mul_zero (PC C p (Pi.single a 1) i * (-1) ^ p * acc x p (q + 1) (by omega) a b''),
      ← hD b'', Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; ring

theorem dT_PT (n : ℕ) : tensorDiffMap C D n ∘ₗ PT C D (n+1) = 0 := by
  apply LinearMap.ext; intro x
  apply ext_acc; intro p q h i j
  rw [LinearMap.comp_apply, dT_acc]
  simp only [PT_acc, LinearMap.zero_apply]
  show _ = (0 : ℚ)
  have hC : ∀ a', ∑ a, PC C (p+1) (Pi.single a' 1) a * C.d p (Pi.single a 1) i = 0 := by
    intro a'; rw [comp_entry, d_P]; rfl
  have hD : ∀ b', ∑ b, PC D (q+1) (Pi.single b' 1) b * D.d q (Pi.single b 1) j = 0 := by
    intro b'; rw [comp_entry, d_P]; rfl
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0:ℚ))
  · rw [rot3]
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro b' _
    rw [← mul_zero (PC D q (Pi.single b' 1) j * acc x (p + 1) q (by omega) a' b'), ← hC a',
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  · rw [rot3]
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro b' _
    rw [← mul_zero ((-1) ^ p * PC C p (Pi.single a' 1) i * acc x p (q + 1) (by omega) a' b'),
      ← hD b', Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; ring

noncomputable def AC {n : ℕ} (x : TensorIdx dC dD n → ℚ) :
    (p q : ℕ) → p + q = n → Fin (dC p) → Fin (dD q) → ℚ
  | 0, _, _, _, _ => 0
  | p'+1, q, h, i, j => ∑ b, ∑ a', gC C p' (Pi.single a' 1) i * acc x p' (q+1) (by omega) a' b *
      D.d q (Pi.single b 1) j

theorem partI (n : ℕ) (x : TensorIdx dC dD n → ℚ) (p q : ℕ) (h : p + q = n) (i : Fin (dC p))
    (j : Fin (dD q)) :
    ∑ a, STc C x (p+1) q (by omega) a j * C.d p (Pi.single a 1) i =
      ∑ a', (C.d p ∘ₗ gC C p) (Pi.single a' 1) i * acc x p q h a' j := by
  show ∑ a, (∑ a', gC C p (Pi.single a' 1) a * acc x p q _ a' j) * C.d p (Pi.single a 1) i = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a' _
  rw [← comp_entry, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _; ring

theorem partII (n : ℕ) (x : TensorIdx dC dD n → ℚ) (p q : ℕ) (h : p + q = n) (i : Fin (dC p))
    (j : Fin (dD q)) :
    ∑ a, (-1 : ℚ) ^ (p+1) * STd C D x (p+1) q (by omega) a j * C.d p (Pi.single a 1) i = 0 := by
  cases q with
  | zero => apply Finset.sum_eq_zero; intro a _; simp [STd]
  | succ q' =>
    show ∑ a, (-1 : ℚ) ^ (p+1) * (∑ a', ∑ b', PC C (p+1) (Pi.single a' 1) a *
      gC D q' (Pi.single b' 1) j * acc x (p+1) q' (by omega) a' b') * C.d p (Pi.single a 1) i = 0
    have hC : ∀ a', ∑ a, PC C (p+1) (Pi.single a' 1) a * C.d p (Pi.single a 1) i = 0 := by
      intro a'; rw [comp_entry, d_P]; rfl
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [rot3]
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro b' _
    rw [← mul_zero ((-1 : ℚ) ^ (p+1) * gC D q' (Pi.single b' 1) j * acc x (p+1) q' (by omega) a' b'),
      ← hC a', Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring

theorem partIII (n : ℕ) (x : TensorIdx dC dD n → ℚ) (p q : ℕ) (h : p + q = n) (i : Fin (dC p))
    (j : Fin (dD q)) :
    (-1 : ℚ) ^ p * ∑ b, STc C x p (q+1) (by omega) i b * D.d q (Pi.single b 1) j =
      (-1 : ℚ) ^ p * AC C D x p q h i j := by
  cases p with
  | zero => simp [STc, AC]
  | succ p' =>
    congr 1
    show ∑ b, (∑ a', gC C p' (Pi.single a' 1) i * acc x p' (q+1) _ a' b) * D.d q (Pi.single b 1) j = _
    simp only [Finset.sum_mul]
    rfl

theorem partIV (n : ℕ) (x : TensorIdx dC dD n → ℚ) (p q : ℕ) (h : p + q = n) (i : Fin (dC p))
    (j : Fin (dD q)) :
    (-1 : ℚ) ^ p * ∑ b, (-1 : ℚ) ^ p * STd C D x p (q+1) (by omega) i b * D.d q (Pi.single b 1) j =
      ∑ a', ∑ b', PC C p (Pi.single a' 1) i * (D.d q ∘ₗ gC D q) (Pi.single b' 1) j *
        acc x p q h a' b' := by
  show (-1 : ℚ) ^ p * ∑ b, (-1 : ℚ) ^ p * (∑ a', ∑ b', PC C p (Pi.single a' 1) i *
      gC D q (Pi.single b' 1) b * acc x p q _ a' b') * D.d q (Pi.single b 1) j = _
  have hs : (-1 : ℚ) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [rot3]
  apply Finset.sum_congr rfl; intro a' _
  apply Finset.sum_congr rfl; intro b' _
  rw [← comp_entry, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  linear_combination (PC C p (Pi.single a' 1) i * gC D q (Pi.single b' 1) b * acc x p q h a' b' *
    D.d q (Pi.single b 1) j) * hs

theorem A_part (n : ℕ) (x : TensorIdx dC dD n → ℚ) (p q : ℕ) (h : p + q = n) (i : Fin (dC p))
    (j : Fin (dD q)) :
    acc (tensorDiffMap C D n (ST C D n x)) p q h i j =
      (∑ a', (C.d p ∘ₗ gC C p) (Pi.single a' 1) i * acc x p q h a' j) +
      (∑ a', ∑ b', PC C p (Pi.single a' 1) i * (D.d q ∘ₗ gC D q) (Pi.single b' 1) j *
        acc x p q h a' b') + (-1 : ℚ) ^ p * AC C D x p q h i j := by
  rw [dT_acc]
  simp only [ST_acc, add_mul, Finset.sum_add_distrib, mul_add]
  rw [partI C _ x p q h, partII C D _ x p q h, partIII C D _ x p q h, partIV C D _ x p q h]
  ring

theorem BC (m : ℕ) (x : TensorIdx dC dD (m+1) → ℚ) (p q : ℕ) (h : p + q = m + 1) (i : Fin (dC p))
    (j : Fin (dD q)) :
    STc C (tensorDiffMap C D m x) p q h i j =
      (∑ a'', GD C p (Pi.single a'' 1) i * acc x p q h a'' j) - (-1 : ℚ) ^ p * AC C D x p q h i j := by
  cases p with
  | zero => simp [STc, AC, GD]
  | succ p' =>
    show ∑ a, gC C p' (Pi.single a 1) i * acc (tensorDiffMap C D m x) p' q _ a j = _
    simp only [dT_acc, mul_add, Finset.sum_add_distrib, GD, AC]
    have e1 : ∑ a, gC C p' (Pi.single a 1) i * ∑ a'', acc x (p' + 1) q (by omega) a'' j *
        C.d p' (Pi.single a'' 1) a = ∑ a'', (gC C p' ∘ₗ C.d p') (Pi.single a'' 1) i *
          acc x (p' + 1) q h a'' j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a'' _
      rw [← comp_entry, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [e1]
    have e2 : ∑ a, gC C p' (Pi.single a 1) i * ((-1 : ℚ) ^ p' * ∑ b, acc x p' (q + 1) (by omega) a b *
        D.d q (Pi.single b 1) j) = - ((-1 : ℚ) ^ (p' + 1) * ∑ b, ∑ a', gC C p' (Pi.single a' 1) i *
          acc x p' (q + 1) (by omega) a' b * D.d q (Pi.single b 1) j) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    rw [e2]; ring

theorem BD (m : ℕ) (x : TensorIdx dC dD (m+1) → ℚ) (p q : ℕ) (h : p + q = m + 1) (i : Fin (dC p))
    (j : Fin (dD q)) :
    (-1 : ℚ) ^ p * STd C D (tensorDiffMap C D m x) p q h i j =
      ∑ a, ∑ b'', PC C p (Pi.single a 1) i * GD D q (Pi.single b'' 1) j * acc x p q h a b'' := by
  cases q with
  | zero => simp [STd, GD]
  | succ q' =>
    show (-1 : ℚ) ^ p * ∑ a, ∑ b, PC C p (Pi.single a 1) i * gC D q' (Pi.single b 1) j *
      acc (tensorDiffMap C D m x) p q' _ a b = _
    simp only [dT_acc, mul_add, Finset.sum_add_distrib, GD]
    have hC : ∀ a'', ∑ a, C.d p (Pi.single a'' 1) a * PC C p (Pi.single a 1) i = 0 := by
      intro a''; rw [comp_entry, P_d]; rfl
    have z1 : ∑ a, ∑ b, PC C p (Pi.single a 1) i * gC D q' (Pi.single b 1) j *
        ∑ a'', acc x (p + 1) q' (by omega) a'' b * C.d p (Pi.single a'' 1) a = 0 := by
      simp only [Finset.mul_sum]
      rw [rot3]
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro a'' _
      rw [← mul_zero (gC D q' (Pi.single b 1) j * acc x (p + 1) q' (by omega) a'' b), ← hC a'',
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [z1, mul_zero, zero_add]
    have hs : (-1 : ℚ) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b'' _
    rw [LinearMap.comp_apply, expand (gC D q'), Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    linear_combination (PC C p (Pi.single a 1) i * gC D q' (Pi.single b 1) j * acc x p (q' + 1) h a b'' *
      D.d q' (Pi.single b'' 1) b) * hs

@[simp] theorem acc_zero {n : ℕ} (p q : ℕ) (h : p + q = n) (i : Fin (dC p)) (j : Fin (dD q)) :
    acc (0 : TensorIdx dC dD n → ℚ) p q h i j = 0 := rfl

theorem ST_zero (m : ℕ) : ST C D m 0 = 0 := by
  apply ext_acc; intro p q h i j
  rw [ST_acc]
  cases p <;> cases q <;> simp [STc, STd]

theorem combine (p q : ℕ) (X : Fin (dC p) → Fin (dD q) → ℚ) (i : Fin (dC p)) (j : Fin (dD q)) :
    X i j = (∑ a, ∑ b, PC C p (Pi.single a 1) i * PC D q (Pi.single b 1) j * X a b) +
      (∑ a, ∑ b, PC C p (Pi.single a 1) i * (D.d q ∘ₗ gC D q) (Pi.single b 1) j * X a b) +
      (∑ a, ∑ b, PC C p (Pi.single a 1) i * GD D q (Pi.single b 1) j * X a b) +
      (∑ a, (C.d p ∘ₗ gC C p) (Pi.single a 1) i * X a j) +
      (∑ a, GD C p (Pi.single a 1) i * X a j) := by
  have hC := id_entry C p (fun a => X a j) i
  have hD : ∀ a, ∑ b, (PC D q (Pi.single b 1) j + (D.d q ∘ₗ gC D q) (Pi.single b 1) j +
      GD D q (Pi.single b 1) j) * X a b = X a j := fun a => id_entry D q (fun b => X a b) j
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  conv_lhs => rw [← hC]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have : ∑ b, (PC C p (Pi.single a 1) i * PC D q (Pi.single b 1) j * X a b +
      PC C p (Pi.single a 1) i * (D.d q ∘ₗ gC D q) (Pi.single b 1) j * X a b +
      PC C p (Pi.single a 1) i * GD D q (Pi.single b 1) j * X a b) =
      PC C p (Pi.single a 1) i * X a j := by
    rw [← hD a, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
  rw [this]; ring

theorem homotopy_succ (m : ℕ) (x : TensorIdx dC dD (m+1) → ℚ) :
    x = PT C D (m+1) x + tensorDiffMap C D (m+1) (ST C D (m+1) x) +
      ST C D m (tensorDiffMap C D m x) := by
  apply ext_acc; intro p q h i j
  show acc x p q h i j = acc (PT C D (m+1) x) p q h i j +
    acc (tensorDiffMap C D (m+1) (ST C D (m+1) x)) p q h i j +
    acc (ST C D m (tensorDiffMap C D m x)) p q h i j
  rw [PT_acc, A_part, ST_acc, BC, BD]
  conv_lhs => rw [combine C D p q (acc x p q h) i j]
  ring

theorem homotopy_zero (x : TensorIdx dC dD 0 → ℚ) :
    x = PT C D 0 x + tensorDiffMap C D 0 (ST C D 0 x) := by
  apply ext_acc; intro p q h i j
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
  show acc x 0 0 h i j = acc (PT C D 0 x) 0 0 h i j +
    acc (tensorDiffMap C D 0 (ST C D 0 x)) 0 0 h i j
  rw [PT_acc, A_part]
  conv_lhs => rw [combine C D 0 0 (acc x 0 0 h) i j]
  simp [GD, AC]; ring

theorem betti_T (n : ℕ) : (betti (tensorC C D) n : ℚ) = trace ℚ _ (PT C D n) := by
  have hRZ : range (PT C D n) ≤ cycles (tensorC C D) n := by
    cases n with
    | zero => exact le_top
    | succ m => exact LinearMap.range_le_ker_iff.2 (dT_PT C D m)
  have hBZ : range ((tensorC C D).d n) ≤ cycles (tensorC C D) n := by
    cases n with
    | zero => exact le_top
    | succ m => exact LinearMap.range_le_ker_iff.2 (dT_sq C D m)
  have hZ : ∀ z ∈ cycles (tensorC C D) n, z = PT C D n z + (tensorC C D).d n (ST C D n z) := by
    intro z hz
    cases n with
    | zero => exact homotopy_zero C D z
    | succ m =>
      have h0 : tensorDiffMap C D m z = 0 := hz
      have := homotopy_succ C D m z
      rw [h0, ST_zero, add_zero] at this
      exact this
  have h := dim_split (cycles (tensorC C D) n) ((tensorC C D).d n) (PT C D n) (ST C D n)
    (PT_PT C D n) (PT_dT C D n) hRZ hBZ hZ
  rw [betti, boundaries, h]
  exact rank_eq_trace _ (PT_PT C D n)

theorem trace_pi {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)) :
    trace ℚ _ f = ∑ i, f (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ ι), Matrix.trace]
  apply Finset.sum_congr rfl; intro i _
  simp

theorem trace_PT (n : ℕ) : trace ℚ _ (PT C D n) =
    ∑ p ∈ Finset.range (n+1), trace ℚ _ (PC C p) * trace ℚ _ (PC D (n - p)) := by
  rw [trace_pi, Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun p => trace ℚ _ (PC C p) * trace ℚ _ (PC D (n - p))) (n+1)]
  apply Finset.sum_congr rfl; intro p _
  rw [Fintype.sum_prod_type, trace_pi, trace_pi, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change acc (PT C D n (Pi.single (M := fun _ => ℚ) (⟨p, (i, j)⟩ : TensorIdx dC dD n) (1:ℚ))) p.val (n - p.val)
    (by omega) i j = _
  rw [PT_acc]
  have e : ∀ a b, acc (Pi.single (M := fun _ => ℚ) (⟨p, (i, j)⟩ : TensorIdx dC dD n) (1:ℚ)) p.val (n - p.val)
      (by omega) a b = if a = i ∧ b = j then 1 else 0 := by
    intro a b
    change Pi.single (M := fun _ => ℚ) (⟨p, (i, j)⟩ : TensorIdx dC dD n) (1:ℚ) ⟨p, (a, b)⟩ = _
    rw [Pi.single_apply]
    congr 1
    simp
  simp only [e, ite_and]
  simp [Finset.sum_ite_eq']

theorem kunneth (n : ℕ) : betti (tensorC C D) n =
    ∑ p ∈ Finset.range (n+1), betti C p * betti D (n - p) := by
  have h := betti_T C D n
  rw [trace_PT] at h
  have h2 : ((∑ p ∈ Finset.range (n+1), betti C p * betti D (n - p) : ℕ) : ℚ) =
      ∑ p ∈ Finset.range (n+1), trace ℚ _ (PC C p) * trace ℚ _ (PC D (n - p)) := by
    push_cast
    apply Finset.sum_congr rfl; intro p _
    rw [betti_trace, betti_trace]
  exact_mod_cast h.trans h2.symm

end TT

theorem red0 {idx : ℕ → Type} [Fintype (idx 0)] (X : AugChainComplex idx) :
    redBetti X 0 + 1 = betti X 0 ∧ 1 ≤ betti X 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker X.aug
  rw [LinearMap.range_eq_top.2 X.aug_surj, finrank_top, finrank_self] at h1
  have h2 : finrank ℚ (range (X.d 0)) ≤ finrank ℚ (ker X.aug) :=
    Submodule.finrank_mono (LinearMap.range_le_ker_iff.2 X.aug_comp_d)
  have e1 : redBetti X 0 = finrank ℚ (ker X.aug) - finrank ℚ (range (X.d 0)) := rfl
  have e2 : betti X 0 = finrank ℚ (⊤ : Submodule ℚ (idx 0 → ℚ)) - finrank ℚ (range (X.d 0)) := rfl
  rw [finrank_top] at e2
  constructor <;> omega

theorem red_succ {idx : ℕ → Type} (X : AugChainComplex idx) (k : ℕ) :
    redBetti X (k+1) = betti X (k+1) := rfl

theorem red_pos {idx : ℕ → Type} (X : AugChainComplex idx) (k : ℕ) (hk : 1 ≤ k) :
    redBetti X k = betti X k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rfl

theorem hred {dC dD : ℕ → ℕ} (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) (n : ℕ) :
    redBetti (tensorC C D) n = redBetti C n + redBetti D n + naiveRedSerreDim C D n := by
  obtain ⟨hC0, _⟩ := red0 C
  obtain ⟨hD0, _⟩ := red0 D
  obtain ⟨hT0, _⟩ := red0 (tensorC C D)
  cases n with
  | zero =>
    have hk := kunneth C D 0
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero] at hk
    simp only [naiveRedSerreDim, zero_add, Finset.sum_range_one, Nat.sub_zero]
    rw [← hC0, ← hD0] at hk
    have : (redBetti C 0 + 1) * (redBetti D 0 + 1) =
      redBetti C 0 * redBetti D 0 + redBetti C 0 + redBetti D 0 + 1 := by ring
    omega
  | succ m =>
    rw [red_succ, red_succ, red_succ, kunneth]
    unfold naiveRedSerreDim
    rw [Finset.sum_range_succ', Finset.sum_range_succ,
      Finset.sum_range_succ' (fun p => redBetti C p * redBetti D (m + 1 - p)), Finset.sum_range_succ]
    have hmid : ∑ p ∈ Finset.range m, betti C (p + 1) * betti D (m + 1 - (p + 1)) =
        ∑ p ∈ Finset.range m, redBetti C (p + 1) * redBetti D (m + 1 - (p + 1)) := by
      apply Finset.sum_congr rfl; intro p hp
      rw [Finset.mem_range] at hp
      rw [red_succ, red_pos D _ (by omega)]
    rw [hmid]
    simp only [Nat.sub_self, Nat.sub_zero, red_succ]
    rw [← hC0, ← hD0]
    ring

theorem part1 : ∀ (dC dD : ℕ → ℕ)
      (C : AugChainComplex (fun n => Fin (dC n)))
      (D : AugChainComplex (fun n => Fin (dD n))),
      ∃ T : AugChainComplex (TensorIdx dC dD),
        (∀ n, T.d n = tensorDiffMap C D n) ∧
        T.aug = tensorAugMap C D ∧
        (∀ n, betti T n = ∑ p ∈ Finset.range (n + 1), betti C p * betti D (n - p)) ∧
        (∀ n, redBetti T n =
          redBetti C n + redBetti D n + naiveRedSerreDim C D n) ∧
        (∀ n, naiveRedSerreDim C D n = redBetti T n ↔
          redBetti C n = 0 ∧ redBetti D n = 0) ∧
        (betti C 0 = 1 → betti D 0 = 1 →
          ∀ n, redBetti T n = trueRedSerreDim C D n) := by
  intro dC dD C D
  refine ⟨tensorC C D, fun n => rfl, rfl, kunneth C D, hred C D, ?_, ?_⟩
  · intro n
    have := hred C D n
    omega
  · intro h1 h2 n
    cases n with
    | zero =>
      obtain ⟨hT0, _⟩ := red0 (tensorC C D)
      have hk := kunneth C D 0
      simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, h1, h2] at hk
      unfold trueRedSerreDim
      rw [if_pos rfl]
      omega
    | succ m =>
      simp only [trueRedSerreDim, if_neg (Nat.succ_ne_zero m)]
      rw [red_succ, kunneth]

theorem betti_dim0 {dX : ℕ → ℕ} (X : AugChainComplex (fun n => Fin (dX n))) (k : ℕ)
    (hk : dX k = 0) : betti X k = 0 := by
  have h1 : finrank ℚ (cycles X k) ≤ dX k := by
    have := Submodule.finrank_le (cycles X k)
    rwa [Module.finrank_fin_fun] at this
  unfold betti
  apply Nat.sub_eq_zero_of_le
  exact le_trans h1 (by rw [hk]; exact Nat.zero_le _)

theorem pt_betti0 : betti pointComplex 0 = 1 := by
  have e : boundaries pointComplex 0 = ⊥ := by
    unfold boundaries; rw [LinearMap.range_eq_bot]; rfl
  unfold betti
  rw [e, finrank_bot]
  show finrank ℚ (⊤ : Submodule ℚ (Fin 1 → ℚ)) - 0 = 1
  rw [finrank_top, Module.finrank_fin_fun]

theorem pt_red (k : ℕ) : redBetti pointComplex k = 0 := by
  cases k with
  | zero => have := (red0 pointComplex).1; rw [pt_betti0] at this; omega
  | succ k => rw [red_succ]; exact betti_dim0 pointComplex (k+1) rfl

theorem circ_ker : finrank ℚ (ker circleDiff) = 1 := by
  have e : ker circleDiff = Submodule.span ℚ {fun _ => (1:ℚ)} := by
    ext v
    rw [mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [circleDiff] at h0 h1
      refine ⟨v 0, ?_⟩
      funext k
      fin_cases k <;> simp <;> linarith
    · rintro ⟨a, rfl⟩
      funext k
      fin_cases k <;> simp [circleDiff]
  rw [e, finrank_span_singleton]
  intro h
  have := congrFun h 0
  simp at this

theorem circ_betti0 : betti circleComplex 0 = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker circleDiff
  rw [circ_ker, Module.finrank_fin_fun] at h
  unfold betti
  show finrank ℚ (⊤ : Submodule ℚ (Fin 3 → ℚ)) - finrank ℚ (range circleDiff) = 1
  rw [finrank_top, Module.finrank_fin_fun]
  omega

theorem circ_betti1 : betti circleComplex 1 = 1 := by
  have e : boundaries circleComplex 1 = ⊥ := by
    unfold boundaries; rw [LinearMap.range_eq_bot]; rfl
  unfold betti
  rw [e, finrank_bot]
  show finrank ℚ (ker circleDiff) - 0 = 1
  rw [circ_ker]

theorem circ_red0 : redBetti circleComplex 0 = 0 := by
  have := (red0 circleComplex).1; rw [circ_betti0] at this; omega

theorem part2 : ∃ T₁ : AugChainComplex (TensorIdx circleDim pointDim),
      (∀ n, T₁.d n = tensorDiffMap circleComplex pointComplex n) ∧
      T₁.aug = tensorAugMap circleComplex pointComplex ∧
      (∀ n, naiveRedSerreDim circleComplex pointComplex n = 0) ∧
      redBetti T₁ 1 = 1 := by
  refine ⟨tensorC circleComplex pointComplex, fun n => rfl, rfl, ?_, ?_⟩
  · intro n
    unfold naiveRedSerreDim
    apply Finset.sum_eq_zero; intro p _
    rw [pt_red, mul_zero]
  · rw [red_succ, kunneth]
    simp [Finset.sum_range_succ, circ_betti1, pt_betti0, betti_dim0 pointComplex 1 rfl]

theorem part3 : ∃ T₂ : AugChainComplex (TensorIdx circleDim circleDim),
      (∀ n, T₂.d n = tensorDiffMap circleComplex circleComplex n) ∧
      T₂.aug = tensorAugMap circleComplex circleComplex ∧
      naiveRedSerreDim circleComplex circleComplex 1 = 0 ∧
      redBetti T₂ 1 = 2 := by
  refine ⟨tensorC circleComplex circleComplex, fun n => rfl, rfl, ?_, ?_⟩
  · unfold naiveRedSerreDim
    simp [Finset.sum_range_succ, circ_red0]
  · rw [red_succ, kunneth]
    simp [Finset.sum_range_succ, circ_betti1, circ_betti0]

end X148C

theorem OMA.solution : type_of% @OMA.S_mo_34023.main :=
  ⟨X148C.part1, X148C.part2, X148C.part3⟩
