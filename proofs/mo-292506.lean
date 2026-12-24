import OMAStatements.S_mo_292506
import Mathlib

namespace OMA.W276B
open Classical

variable {F E K : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E] [Fintype E]
  [Field K] [Algebra F K] {t : ℕ}

noncomputable def S (ℓ : Fin t → E →ₗ[F] K) (V : Submodule F E) (i : Fin t → ℕ) : K :=
  ∑ x ∈ Finset.univ.filter (fun x => x ∈ V), ∏ h, ℓ h x ^ i h

theorem S_split (ℓ : Fin t → E →ₗ[F] K) (U V W : Submodule F E) (hd : U ⊓ W = ⊥)
    (hs : U ⊔ W = V) (i : Fin t → ℕ) :
    S ℓ V i = ∑ a ∈ Fintype.piFinset (fun h => Finset.range (i h + 1)),
      (∏ h, ((i h).choose (a h) : K)) * S ℓ U a * S ℓ W (fun h => i h - a h) := by
  have e1 : S ℓ V i = ∑ p ∈ (Finset.univ.filter (fun x => x ∈ U)) ×ˢ
      (Finset.univ.filter (fun x => x ∈ W)), ∏ h, ℓ h (p.1 + p.2) ^ i h := by
    unfold S
    symm
    refine Finset.sum_nbij (fun p : E × E => p.1 + p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← hs]; exact Submodule.add_mem_sup hp.1 hp.2
    · intro p hp p' hp' he
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_prod, Set.mem_ofPred_eq] at hp hp'
      have h1 : p.1 - p'.1 ∈ U ⊓ W := by
        refine ⟨U.sub_mem hp.1 hp'.1, ?_⟩
        have : p.1 - p'.1 = p'.2 - p.2 := by
          simp only at he; rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
        rw [this]; exact W.sub_mem hp'.2 hp.2
      rw [hd, Submodule.mem_bot, sub_eq_zero] at h1
      simp only at he
      rw [h1] at he
      exact Prod.ext h1 (add_left_cancel he)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      rw [← hs, Submodule.mem_sup] at hx
      obtain ⟨u, hu, w, hw, rfl⟩ := hx
      refine ⟨(u, w), ?_, rfl⟩
      simp [hu, hw]
    · intro p _; rfl
  rw [e1, Finset.sum_product]
  simp_rw [map_add, add_pow, Finset.prod_univ_sum]
  simp only [S, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => ?_))
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun h _ => ?_)
  ring

theorem S_line (ℓ : Fin t → E →ₗ[F] K) (e : E) (he : e ≠ 0) (a : Fin t → ℕ)
    (ha : ∑ h, a h < Fintype.card F - 1) : S ℓ (Submodule.span F {e}) a = 0 := by
  have e1 : S ℓ (Submodule.span F {e}) a = ∑ c : F, ∏ h, ℓ h (c • e) ^ a h := by
    unfold S
    symm
    refine Finset.sum_nbij (fun c : F => c • e) ?_ ?_ ?_ ?_
    · intro c _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self e)
    · intro c _ c' _ hc
      exact smul_left_injective F he hc
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨c, by simp, rfl⟩
    · intro c _; rfl
  rw [e1]
  have e2 : ∀ c : F, ∏ h, ℓ h (c • e) ^ a h =
      algebraMap F K (c ^ (∑ h, a h)) * ∏ h, ℓ h e ^ a h := by
    intro c
    simp_rw [map_smul, Algebra.smul_def, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, map_pow]
  simp_rw [e2]
  rw [← Finset.sum_mul, ← map_sum, FiniteField.sum_pow_lt_card_sub_one F _ ha, map_zero, zero_mul]

theorem exists_rel_compl (A V : Submodule F E) (hA : A ≤ V) :
    ∃ U : Submodule F E, U ≤ V ∧ A ⊓ U = ⊥ ∧ A ⊔ U = V := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl A
  refine ⟨C ⊓ V, inf_le_right, ?_, ?_⟩
  · apply le_bot_iff.mp
    calc A ⊓ (C ⊓ V) ≤ A ⊓ C := inf_le_inf_left _ inf_le_left
      _ = ⊥ := hC.inf_eq_bot
  · rw [← sup_inf_assoc_of_le C hA, hC.sup_eq_top, top_inf_eq]

theorem S_vanish (ℓ : Fin t → E →ₗ[F] K) : ∀ d : ℕ, ∀ V : Submodule F E,
    Module.finrank F V = d → ∀ b : Fin t → ℕ,
    ∑ h, b h < (Fintype.card F - 1) * d → S ℓ V b = 0 := by
  intro d
  induction d with
  | zero => intro V _ b hb; simp at hb
  | succ d ih =>
    intro V hV b hb
    have hne : V ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hV; omega
    obtain ⟨e, heV, he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hle : Submodule.span F {e} ≤ V := (Submodule.span_singleton_le_iff_mem e V).mpr heV
    obtain ⟨W, _, hd, hs⟩ := exists_rel_compl _ V hle
    have hW : Module.finrank F W = d := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {e}) W
      rw [hs, hd, finrank_bot, finrank_span_singleton he, hV] at h1
      omega
    rw [S_split ℓ _ V W hd hs b]
    refine Finset.sum_eq_zero (fun a ha => ?_)
    by_cases hsa : ∑ h, a h < Fintype.card F - 1
    · rw [S_line ℓ e he a hsa]; ring
    · rw [ih W hW (fun h => b h - a h) ?_]
      · ring
      have hab : ∀ h, a h ≤ b h := by
        intro h
        have := Fintype.mem_piFinset.mp ha h
        rw [Finset.mem_range] at this; omega
      have hsum : ∑ h, (b h - a h) + ∑ h, a h = ∑ h, b h := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun h _ => Nat.sub_add_cancel (hab h))
      rw [Nat.mul_succ] at hb
      omega

open OMA.S_mo_292506

theorem mem_level (v : AddValuation K (WithTop ℤ)) (ℓ : Fin t → E →ₗ[F] K) (j : ℕ) (x : E) :
    x ∈ level v ℓ j ↔ ∀ h, (((j : ℕ) : ℤ) : WithTop ℤ) ≤ v (ℓ h x) := Iff.rfl

theorem level_anti (v : AddValuation K (WithTop ℤ)) (ℓ : Fin t → E →ₗ[F] K) {j k : ℕ}
    (hjk : j ≤ k) : level v ℓ k ≤ level v ℓ j := by
  intro x hx
  rw [mem_level] at hx ⊢
  intro h
  refine le_trans ?_ (hx h)
  exact_mod_cast hjk

theorem prod_nonneg' {ι : Type*} (v : AddValuation K (WithTop ℤ)) (s : Finset ι) (f : ι → K)
    (hf : ∀ i, 0 ≤ v (f i)) : 0 ≤ v (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [v.map_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, v.map_mul]; exact add_nonneg (hf a) ih

theorem S_nonneg (v : AddValuation K (WithTop ℤ)) (ℓ : Fin t → E →ₗ[F] K) (V : Submodule F E)
    (hV : ∀ x ∈ V, ∀ h, 0 ≤ v (ℓ h x)) (i : Fin t → ℕ) : 0 ≤ v (S ℓ V i) := by
  unfold S
  apply v.map_le_sum
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  apply prod_nonneg'
  intro h
  rw [v.map_pow]
  exact nsmul_nonneg (hV x hx h) _

theorem natCast_nonneg' (v : AddValuation K (WithTop ℤ)) (n : ℕ) : 0 ≤ v (n : K) := by
  induction n with
  | zero => simp [v.map_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_le_add ih (by rw [v.map_one])

theorem bound (v : AddValuation K (WithTop ℤ)) (π : K) (hπ : v π = 1) : ∀ n : ℕ,
    ∀ (ℓ : Fin t → E →ₗ[F] K) (V : Submodule F E), (∀ x ∈ V, ∀ h, 0 ≤ v (ℓ h x)) →
    ∀ i : Fin t → ℕ,
    ((((Fintype.card F - 1) * ∑ j ∈ Finset.range n,
      Module.finrank F (V ⊓ level v ℓ (j + 1) : Submodule F E) : ℕ) : ℤ) : WithTop ℤ) ≤
      v (S ℓ V i) := by
  have hπ0 : π ≠ 0 := by
    intro h; rw [h, v.map_zero] at hπ; exact WithTop.top_ne_coe hπ
  intro n
  induction n with
  | zero => intro ℓ V hV i; simpa using S_nonneg v ℓ V hV i
  | succ n ih =>
    intro ℓ V hV i
    set V1 := V ⊓ level v ℓ 1 with hV1
    obtain ⟨U, hUV, hd, hs⟩ := exists_rel_compl V1 V inf_le_left
    rw [inf_comm] at hd
    rw [sup_comm] at hs
    rw [S_split ℓ U V V1 hd hs i]
    apply v.map_le_sum
    intro a _
    rw [v.map_mul, v.map_mul]
    have h1 : 0 ≤ v (∏ h, ((i h).choose (a h) : K)) :=
      prod_nonneg' v _ _ (fun h => natCast_nonneg' v _)
    have h2 : 0 ≤ v (S ℓ U a) := S_nonneg v ℓ U (fun x hx => hV x (hUV hx)) a
    suffices h3 : ((((Fintype.card F - 1) * ∑ j ∈ Finset.range (n + 1),
        Module.finrank F (V ⊓ level v ℓ (j + 1) : Submodule F E) : ℕ) : ℤ) : WithTop ℤ) ≤
        v (S ℓ V1 (fun h => i h - a h)) by
      calc _ = 0 + 0 + ((((Fintype.card F - 1) * ∑ j ∈ Finset.range (n + 1),
            Module.finrank F (V ⊓ level v ℓ (j + 1) : Submodule F E) : ℕ) : ℤ) : WithTop ℤ) := by
              simp
        _ ≤ _ := add_le_add (add_le_add h1 h2) h3
    generalize (fun h => i h - a h) = b
    by_cases hb : ∑ h, b h < (Fintype.card F - 1) * Module.finrank F V1
    · rw [S_vanish ℓ _ V1 rfl b hb, v.map_zero]; exact le_top
    push Not at hb
    let ℓ' : Fin t → E →ₗ[F] K := fun h => (LinearMap.mulLeft F π⁻¹) ∘ₗ ℓ h
    have hℓ : ∀ h x, ℓ h x = π * ℓ' h x := by
      intro h x
      simp only [ℓ', LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [mul_inv_cancel_left₀ hπ0]
    have hS : S ℓ V1 b = π ^ (∑ h, b h) * S ℓ' V1 b := by
      unfold S
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp_rw [hℓ _ x, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hlev : ∀ j : ℕ, level v ℓ' j = level v ℓ (j + 1) := by
      intro j
      ext x
      rw [mem_level, mem_level]
      refine forall_congr' (fun h => ?_)
      rw [hℓ h x, v.map_mul, hπ]
      push_cast
      rw [add_comm (j : WithTop ℤ) 1, WithTop.add_le_add_iff_left WithTop.one_ne_top]
    have hpos : ∀ x ∈ V1, ∀ h, 0 ≤ v (ℓ' h x) := by
      intro x hx h
      have hx2 : x ∈ level v ℓ' 0 := by rw [hlev 0]; exact hx.2
      simpa using hx2 h
    have IH := ih ℓ' V1 hpos b
    have hlev2 : ∀ j : ℕ, V1 ⊓ level v ℓ' (j + 1) = V ⊓ level v ℓ (j + 1 + 1) := by
      intro j
      rw [hlev, hV1, inf_assoc, inf_eq_right.mpr (level_anti v ℓ (by omega))]
    have hsum : ∑ j ∈ Finset.range n, Module.finrank F (V1 ⊓ level v ℓ' (j + 1) : Submodule F E) =
        ∑ j ∈ Finset.range n, Module.finrank F (V ⊓ level v ℓ (j + 1 + 1) : Submodule F E) :=
      Finset.sum_congr rfl (fun j _ => by rw [hlev2 j])
    rw [hsum] at IH
    rw [hS, v.map_mul, v.map_pow, hπ]
    refine le_trans ?_ (add_le_add le_rfl IH)
    rw [nsmul_one, ← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_le_coe,
      Finset.sum_range_succ']
    push_cast
    have : ((Module.finrank F V1 : ℕ) : ℤ) * ((Fintype.card F - 1 : ℕ) : ℤ) ≤ ((∑ h, b h : ℕ) : ℤ) := by
      rw [mul_comm]; exact_mod_cast hb
    rw [hV1] at this
    push_cast at this
    rw [mul_add]
    linarith

end OMA.W276B

open OMA.S_mo_292506 in
theorem OMA.solution : type_of% @OMA.S_mo_292506.main := by
  intro F J K _ _ _ _ _ _ W _ t L v hv hpos i inst
  obtain ⟨π, hπ⟩ := hv 1
  unfold weightedDimension
  apply ciSup_le
  intro n
  have key := OMA.W276B.bound v π hπ n (fun h => (L h).comp W.subtype) ⊤
    (fun x _ h => le_of_lt (hpos x h)) i
  have hsum : ∑ j ∈ Finset.range n,
      Module.finrank F ((⊤ : Submodule F W) ⊓ level v (fun h => (L h).comp W.subtype) (j + 1) :
        Submodule F W) =
      ∑ j ∈ Finset.range n, Module.finrank F (level v (fun h => (L h).comp W.subtype) (j + 1)) :=
    Finset.sum_congr rfl (fun j _ => by rw [top_inf_eq])
  rw [hsum] at key
  refine le_trans key (le_of_eq ?_)
  unfold OMA.W276B.S
  simp only [Submodule.mem_top, LinearMap.comp_apply, Submodule.subtype_apply]
  rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
