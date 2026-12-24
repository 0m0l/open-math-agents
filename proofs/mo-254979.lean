import OMAStatements.S_mo_254979
import Mathlib

namespace OMA_H_S
open OMA.S_mo_254979 MvPolynomial

lemma inv_part (n : ℕ) (k : Type) [Field k] [CharZero k] (q : Coinv n k)
    (hq : ∀ σ : Equiv.Perm (Fin n), coinvAct n k σ q = q) :
    ∃ c : k, q = algebraMap k (Coinv n k) c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  set N : k := (Fintype.card (Equiv.Perm (Fin n)) : k) with hN
  have hN0 : N ≠ 0 := by
    rw [hN]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set s : MvPolynomial (Fin n) k := N⁻¹ • ∑ σ : Equiv.Perm (Fin n), rename σ p with hs
  have hsym : s.IsSymmetric := by
    intro τ
    rw [hs, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
    rw [rename_rename]; rfl
  have hmk : Ideal.Quotient.mkₐ k (coinvIdeal n k) s = Ideal.Quotient.mk (coinvIdeal n k) p := by
    rw [hs, map_smul, map_sum]
    have : ∀ σ : Equiv.Perm (Fin n), Ideal.Quotient.mkₐ k (coinvIdeal n k) (rename σ p)
        = Ideal.Quotient.mk (coinvIdeal n k) p := fun σ => hq σ
    simp only [this]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, ← hN, smul_smul,
      inv_mul_cancel₀ hN0, one_smul]
  obtain ⟨r, hr⟩ := (esymmAlgHom_fin_bijective (R := k) n).2 ⟨s, hsym⟩
  have hr' : aeval (fun i : Fin n => esymm (Fin n) k (i.val+1)) r = s := by
    have := congrArg Subtype.val hr
    rw [esymmAlgHom_apply] at this
    exact this
  refine ⟨constantCoeff r, ?_⟩
  rw [← hmk, ← hr', ← AlgHom.comp_apply, comp_aeval]
  have : (fun i : Fin n => Ideal.Quotient.mkₐ k (coinvIdeal n k) (esymm (Fin n) k (i.val+1)))
      = fun _ => 0 := by
    funext i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [this]
  change aeval (0 : Fin n → Coinv n k) r = _
  rw [aeval_zero]

lemma alg_inj (n : ℕ) (k : Type) [Field k] : Function.Injective (algebraMap k (Coinv n k)) := by
  have hI : ∀ a ∈ coinvIdeal n k, constantCoeff a = 0 := by
    intro a ha
    have : coinvIdeal n k ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin n) k →+* k) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change constantCoeff (esymm (Fin n) k (i.val+1)) = 0
      rw [esymm, map_sum]
      refine Finset.sum_eq_zero (fun t ht => ?_)
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [ht.2]; omega : 0 < t.card)
      rw [map_prod]
      exact Finset.prod_eq_zero hx (constantCoeff_X _ _)
    exact this ha
  intro a b h
  have h' : (C a - C b : MvPolynomial (Fin n) k) ∈ coinvIdeal n k :=
    Ideal.Quotient.eq.mp h
  have := hI _ h'
  rw [map_sub, constantCoeff_C, constantCoeff_C] at this
  exact sub_eq_zero.mp this

lemma e1 (k : Type) [CommRing k] : esymm (Fin 2) k 1 = X 0 + X 1 := by
  have : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0},{1}} := by decide
  rw [esymm, this, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp
lemma e2 (k : Type) [CommRing k] : esymm (Fin 2) k 2 = X 0 * X 1 := by
  have : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {{0,1}} := by decide
  rw [esymm, this, Finset.sum_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]

lemma sum01 (k : Type) [CommRing k] :
    Ideal.Quotient.mk (coinvIdeal 2 k) (X 1) = - Ideal.Quotient.mk (coinvIdeal 2 k) (X 0) := by
  have h : (X 0 + X 1 : MvPolynomial (Fin 2) k) ∈ coinvIdeal 2 k := by
    rw [← e1]; exact Ideal.subset_span ⟨0, rfl⟩
  have := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_add] at this
  exact eq_neg_of_add_eq_zero_right this

noncomputable abbrev J2 (k : Type) [CommRing k] : Ideal (Polynomial k) :=
  Ideal.span {(Polynomial.X : Polynomial k) ^ 2}
noncomputable abbrev xx (k : Type) [CommRing k] : Polynomial k ⧸ J2 k :=
  Ideal.Quotient.mk (J2 k) Polynomial.X

lemma xx2 (k : Type) [CommRing k] : xx k ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

noncomputable def fwd (k : Type) [CommRing k] : Coinv 2 k →ₐ[k] (Polynomial k ⧸ J2 k) :=
  Ideal.Quotient.liftₐ (coinvIdeal 2 k) (aeval ![xx k, -xx k]) (by
    intro a ha
    have : coinvIdeal 2 k ≤ RingHom.ker (aeval ![xx k, -xx k] : MvPolynomial (Fin 2) k →ₐ[k] _) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change aeval ![xx k, -xx k] (esymm (Fin 2) k (i.val+1)) = 0
      fin_cases i
      · change aeval ![xx k, -xx k] (esymm (Fin 2) k 1) = 0
        rw [e1]; simp
      · change aeval ![xx k, -xx k] (esymm (Fin 2) k 2) = 0
        rw [e2, map_mul, aeval_X, aeval_X]
        change xx k * -xx k = 0
        linear_combination (-1 : Polynomial k ⧸ J2 k) * xx2 k
    exact this ha)

lemma fwd0 (k : Type) [CommRing k] : fwd k (Ideal.Quotient.mk (coinvIdeal 2 k) (X 0)) = xx k := by
  change aeval ![xx k, -xx k] (X 0 : MvPolynomial (Fin 2) k) = _
  simp
lemma fwd1 (k : Type) [CommRing k] : fwd k (Ideal.Quotient.mk (coinvIdeal 2 k) (X 1)) = -xx k := by
  change aeval ![xx k, -xx k] (X 1 : MvPolynomial (Fin 2) k) = _
  simp

noncomputable def bwd (k : Type) [CommRing k] : (Polynomial k ⧸ J2 k) →ₐ[k] Coinv 2 k :=
  Ideal.Quotient.liftₐ (J2 k) (Polynomial.aeval (Ideal.Quotient.mk (coinvIdeal 2 k) (X 0))) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have h : (Ideal.Quotient.mk (coinvIdeal 2 k) (X 0)) ^ 2 = 0 := by
      have h2 : Ideal.Quotient.mk (coinvIdeal 2 k) (X 0 * X 1) = 0 := by
        rw [← e2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)
      rw [map_mul, sum01] at h2
      linear_combination (-1 : Coinv 2 k) * h2
    rw [map_mul, map_pow, Polynomial.aeval_X, h, zero_mul])

noncomputable def eqv (k : Type) [CommRing k] : Coinv 2 k ≃ₐ[k] (Polynomial k ⧸ J2 k) :=
  AlgEquiv.ofAlgHom (fwd k) (bwd k)
    (by
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      change fwd k (Polynomial.aeval (Ideal.Quotient.mk (coinvIdeal 2 k) (X 0)) Polynomial.X) = xx k
      rw [Polynomial.aeval_X, fwd0])
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change bwd k (fwd k (Ideal.Quotient.mk (coinvIdeal 2 k) (X i))) = Ideal.Quotient.mk (coinvIdeal 2 k) (X i)
      have hb : bwd k (xx k) = Ideal.Quotient.mk (coinvIdeal 2 k) (X 0) := by
        change Polynomial.aeval (Ideal.Quotient.mk (coinvIdeal 2 k) (X 0)) Polynomial.X = _
        rw [Polynomial.aeval_X]
      fin_cases i
      · change bwd k (fwd k (Ideal.Quotient.mk (coinvIdeal 2 k) (X 0))) = Ideal.Quotient.mk (coinvIdeal 2 k) (X 0)
        rw [fwd0, hb]
      · change bwd k (fwd k (Ideal.Quotient.mk (coinvIdeal 2 k) (X 1))) = Ideal.Quotient.mk (coinvIdeal 2 k) (X 1)
        rw [fwd1, map_neg, hb, sum01])

lemma xx_ne (k : Type) [Field k] (c : k) : xx k ≠ algebraMap k (Polynomial k ⧸ J2 k) c := by
  intro h
  have h' : (Polynomial.X - Polynomial.C c : Polynomial k) ∈ J2 k := Ideal.Quotient.eq.mp h
  have hd := Polynomial.natDegree_le_of_dvd (Ideal.mem_span_singleton.mp h')
    (Polynomial.X_sub_C_ne_zero c)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_sub_C] at hd
  omega

lemma card_le {n : ℕ} {k : Type} [Field k] (V : Submodule k (Fin n → k)) (S : Finset (Fin n))
    (h : ∀ j ∈ S, Pi.single j 1 ∈ V) : S.card ≤ Module.finrank k V := by
  have li : LinearIndependent k (fun j : S => (⟨Pi.single j.1 1, h j.1 j.2⟩ : V)) := by
    apply LinearIndependent.of_comp V.subtype
    have := (Pi.basisFun k (Fin n)).linearIndependent.comp (fun j : S => j.1) Subtype.val_injective
    convert this using 1
    funext j
    simp [Pi.basisFun_apply]
  simpa using li.fintype_card_le_finrank

lemma mem_of_supp {n : ℕ} {k : Type} [Field k] (V : Submodule k (Fin n → k)) (v : Fin n → k)
    (h : ∀ j, v j ≠ 0 → Pi.single j 1 ∈ V) : v ∈ V := by
  rw [pi_eq_sum_univ' v]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases hj : v j = 0
  · simp [hj]
  · exact V.smul_mem _ (h j hj)

lemma diag_single {n : ℕ} {k : Type} [Field k] (d : Fin n → k) (hd : Function.Injective d)
    (V : Submodule k (Fin n → k)) (hV : ∀ v ∈ V, (Matrix.diagonal d).mulVec v ∈ V)
    (v : Fin n → k) (hv : v ∈ V) (j : Fin n) (hj : v j ≠ 0) : Pi.single j 1 ∈ V := by
  classical
  induction hm : (Finset.univ.filter (fun i => v i ≠ 0)).card using Nat.strong_induction_on
    generalizing v with
  | _ m ih =>
    by_cases h : ∃ a, a ≠ j ∧ v a ≠ 0
    · obtain ⟨a, haj, ha⟩ := h
      set w := (Matrix.diagonal d).mulVec v - d a • v with hw
      have hwi : ∀ i, w i = (d i - d a) * v i := by
        intro i; simp [hw, Matrix.mulVec_diagonal, sub_mul]
      refine ih _ ?_ w (V.sub_mem (hV v hv) (V.smul_mem _ hv)) ?_ rfl
      · rw [← hm]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwi] at hi ⊢
          exact right_ne_zero_of_mul hi
        · intro hc
          have := hc (show a ∈ Finset.univ.filter (fun i => v i ≠ 0) by simpa using ha)
          simp [hwi] at this
      · rw [hwi]
        exact mul_ne_zero (sub_ne_zero.mpr (fun e => haj (hd e).symm)) hj
    · have : v = v j • Pi.single j 1 := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · have : v i = 0 := by
            by_contra c; exact h ⟨i, hi, c⟩
          simp [hi, this]
      have h2 := V.smul_mem (v j)⁻¹ hv
      rw [this, smul_smul] at h2
      rwa [show (v j • Pi.single j (1:k) : Fin n → k) j = v j by simp, inv_mul_cancel₀ hj, one_smul] at h2

lemma flag_ext {n : ℕ} {k : Type} [Field k] (F G : FullFlag n k)
    (h : ∀ i, F.subspace i = G.subspace i) : F = G := by
  cases F; cases G
  have := funext h
  subst this
  rfl

lemma mem_perm {n : ℕ} {k : Type} [Field k] (σ : Equiv.Perm (Fin n)) (i : Fin (n+1)) (v : Fin n → k) :
    v ∈ (permFlag n k σ).subspace i ↔ ∀ j : Fin n, i.val ≤ (σ.symm j).val → v j = 0 := Iff.rfl

lemma perm_stable {n : ℕ} {k : Type} [Field k] (d : Fin n → k) (σ : Equiv.Perm (Fin n)) :
    ∀ i : Fin (n + 1), ∀ v ∈ (permFlag n k σ).subspace i,
      (Matrix.diagonal d).mulVec v ∈ (permFlag n k σ).subspace i := by
  intro i v hv
  rw [mem_perm] at hv ⊢
  intro j hj
  rw [Matrix.mulVec_diagonal, hv j hj, mul_zero]

lemma perm_inj {n : ℕ} {k : Type} [Field k] (σ τ : Equiv.Perm (Fin n))
    (h : permFlag n k σ = permFlag n k τ) : σ = τ := by
  have le : ∀ t : Fin n, (τ.symm (σ t)).val ≤ t.val := by
    intro t
    have hm : (Pi.single (σ t) 1 : Fin n → k) ∈ (permFlag n k σ).subspace ⟨t.val+1, by omega⟩ := by
      rw [mem_perm]
      intro j hj
      refine Pi.single_eq_of_ne ?_ _
      rintro rfl
      simp at hj
    rw [h, mem_perm] at hm
    by_contra c
    have := hm (σ t) (by simp only; omega)
    simp at this
  have id : ∀ t : Fin n, τ.symm (σ t) = t := by
    intro t
    induction hm : t.val using Nat.strong_induction_on generalizing t with
    | _ m ih =>
      rcases lt_or_eq_of_le (le t) with hlt | heq
      · have := ih _ (hm ▸ hlt) (τ.symm (σ t)) rfl
        exact σ.injective (τ.symm.injective this)
      · exact Fin.ext heq
  ext t : 1
  have := congrArg τ (id t)
  simpa using this

lemma perm_surj {n : ℕ} {k : Type} [Field k] (d : Fin n → k) (hd : Function.Injective d)
    (F : FullFlag n k)
    (hF : ∀ i : Fin (n + 1), ∀ v ∈ F.subspace i, (Matrix.diagonal d).mulVec v ∈ F.subspace i) :
    ∃ σ : Equiv.Perm (Fin n), permFlag n k σ = F := by
  classical
  set S : Fin (n+1) → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun j => Pi.single j 1 ∈ F.subspace i) with hS
  have memS : ∀ i j, j ∈ S i ↔ Pi.single j 1 ∈ F.subspace i := by
    intro i j; simp [hS]
  have cardS : ∀ i, (S i).card = i.val := by
    intro i
    refine le_antisymm ?_ ?_
    · rw [← F.rank_eq i]
      exact card_le _ _ (fun j hj => (memS i j).mp hj)
    · have hle : F.subspace i ≤ Submodule.span k
          (Set.range (fun j : S i => (Pi.single j.1 1 : Fin n → k))) := by
        intro v hv
        refine mem_of_supp _ v (fun j hj => Submodule.subset_span ⟨⟨j, ?_⟩, rfl⟩)
        exact (memS i j).mpr (diag_single d hd _ (hF i) v hv j hj)
      have h1 := Submodule.finrank_mono hle
      have h2 := finrank_range_le_card (R := k) (fun j : S i => (Pi.single j.1 1 : Fin n → k))
      rw [F.rank_eq] at h1
      unfold Set.finrank at h2
      rw [Fintype.card_coe] at h2
      omega
  have monoS : ∀ i j, i ≤ j → S i ⊆ S j := by
    intro i j hij x hx
    exact (memS j x).mpr (F.mono i j hij ((memS i x).mp hx))
  have ex : ∀ t : Fin n, ∃ x, x ∈ S t.succ ∧ x ∉ S t.castSucc := by
    intro t
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [cardS, cardS]; simp
  choose f hf1 hf2 using ex
  have finj : Function.Injective f := by
    have key : ∀ a b : Fin n, a < b → f a ≠ f b := by
      intro a b hab e
      apply hf2 b
      rw [← e]
      refine monoS _ _ ?_ (hf1 a)
      exact Fin.le_def.mpr (by simp; omega)
    intro a b e
    rcases lt_trichotomy a b with h | h | h
    · exact absurd e (key a b h)
    · exact h
    · exact absurd e.symm (key b a h)
  set σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj) with hσ
  refine ⟨σ, flag_ext _ _ (fun i => ?_)⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [F.rank_eq, (permFlag n k σ).rank_eq])
  intro v hv
  rw [mem_perm] at hv
  refine mem_of_supp _ v (fun j hj => ?_)
  have hlt : (σ.symm j).val < i.val := by
    by_contra c
    exact hj (hv j (by omega))
  have h1 := hf1 (σ.symm j)
  have e : f (σ.symm j) = j := σ.apply_symm_apply j
  rw [e] at h1
  exact (memS i j).mp (monoS _ _ (Fin.le_def.mpr (by simp; omega)) h1)

lemma jmul {n : ℕ} {k : Type} [Field k] (v : Fin n → k) (j : Fin n) :
    (jordanBlock n k).mulVec v j = if h : j.val + 1 < n then v ⟨j.val+1, h⟩ else 0 := by
  unfold Matrix.mulVec dotProduct jordanBlock
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val+1, h⟩]
    · simp
    · intro b _ hb
      dsimp only
      rw [if_neg, zero_mul]
      intro c; exact hb (Fin.ext c.symm)
    · simp
  · refine Finset.sum_eq_zero (fun b _ => ?_)
    dsimp only
    rw [if_neg, zero_mul]
    have := b.isLt
    omega

lemma jchain {n : ℕ} {k : Type} [Field k] (V : Submodule k (Fin n → k))
    (hV : ∀ v ∈ V, (jordanBlock n k).mulVec v ∈ V) (t : ℕ) :
    ∀ (ht : t < n) (v : Fin n → k), v ∈ V → v ⟨t, ht⟩ ≠ 0 → (∀ j : Fin n, t < j.val → v j = 0) →
      ∀ s : Fin n, s.val ≤ t → Pi.single s 1 ∈ V := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht v hv hvt htop
    have low : ∀ s : Fin n, s.val < t → Pi.single s 1 ∈ V := by
      intro s hs
      refine ih (t-1) (by omega) (by omega) _ (hV v hv) ?_ ?_ s (by omega)
      · rw [jmul, dif_pos (show t - 1 + 1 < n by omega)]
        have : (⟨t-1+1, by omega⟩ : Fin n) = ⟨t, ht⟩ := Fin.ext (by simp; omega)
        rwa [this]
      · intro j hj
        rw [jmul]
        split_ifs
        · exact htop _ (by simp; omega)
        · rfl
    have top : Pi.single (⟨t, ht⟩ : Fin n) 1 ∈ V := by
      have hw : v - v ⟨t, ht⟩ • Pi.single ⟨t, ht⟩ 1 ∈ V := by
        refine mem_of_supp _ _ (fun j hj => low j ?_)
        rcases lt_trichotomy j.val t with h | h | h
        · exact h
        · have : j = ⟨t, ht⟩ := Fin.ext h
          subst this; simp at hj
        · have hne : j ≠ ⟨t, ht⟩ := fun e => by subst e; exact lt_irrefl _ h
          simp [hne, htop j h] at hj
      have := V.sub_mem hv hw
      rw [sub_sub_cancel] at this
      have := V.smul_mem (v ⟨t, ht⟩)⁻¹ this
      rwa [smul_smul, inv_mul_cancel₀ hvt, one_smul] at this
    intro s hs
    rcases lt_or_eq_of_le hs with h | h
    · exact low s h
    · have : s = ⟨t, ht⟩ := Fin.ext h
      rw [this]; exact top

lemma juniq {n : ℕ} {k : Type} [Field k] (F : FullFlag n k)
    (hF : ∀ i : Fin (n + 1), ∀ v ∈ F.subspace i, (jordanBlock n k).mulVec v ∈ F.subspace i) :
    F = stdFlag n k := by
  classical
  refine flag_ext _ _ (fun i => ?_)
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [F.rank_eq, (stdFlag n k).rank_eq])
  intro v hv
  change ∀ j : Fin n, i.val ≤ j.val → v j = 0
  intro j hj
  by_contra c
  set T := Finset.univ.filter (fun a : Fin n => v a ≠ 0) with hT
  have ne : T.Nonempty := ⟨j, by simp [hT, c]⟩
  set t := T.max' ne with ht
  have htv : v t ≠ 0 := by
    have := T.max'_mem ne
    rw [← ht] at this
    simpa [hT] using this
  have htop : ∀ a : Fin n, t.val < a.val → v a = 0 := by
    intro a ha
    by_contra c'
    have : a ≤ t := T.le_max' a (by simp [hT, c'])
    exact absurd (Fin.le_def.mp this) (by omega)
  have all := jchain _ (hF i) t.val t.isLt v hv htv htop
  have := card_le (F.subspace i) (Finset.Iic t) (fun s hs =>
    all s (Fin.le_def.mp (Finset.mem_Iic.mp hs)))
  rw [Fin.card_Iic, F.rank_eq] at this
  have : j ≤ t := T.le_max' j (by simp [hT, c])
  have := Fin.le_def.mp this
  omega

end OMA_H_S

open OMA.S_mo_254979 OMA_H_S MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_254979.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k _ _
    have hiff : ∀ q : Coinv n k,
        (∀ σ : Equiv.Perm (Fin n), coinvAct n k σ q = q) ↔
        ∃ c : k, q = algebraMap k (Coinv n k) c := by
      intro q
      constructor
      · exact inv_part n k q
      · rintro ⟨c, rfl⟩ σ
        exact (coinvAct n k σ).commutes c
    refine ⟨?_, ?_, alg_inj n k, hiff, ?_⟩
    · intro σ τ
      apply Ideal.Quotient.algHom_ext
      apply AlgHom.ext
      intro p
      change Ideal.Quotient.mk (coinvIdeal n k) (rename (σ * τ) p)
        = Ideal.Quotient.mk (coinvIdeal n k) (rename σ (rename τ p))
      rw [rename_rename]; rfl
    · apply Ideal.Quotient.algHom_ext
      apply AlgHom.ext
      intro p
      change Ideal.Quotient.mk (coinvIdeal n k) (rename (1 : Equiv.Perm (Fin n)) p)
        = Ideal.Quotient.mk (coinvIdeal n k) p
      rw [Equiv.Perm.coe_one, rename_id_apply]
    · let f : k →ₐ[k] coinvInvariants n k := Algebra.ofId k _
      have bij : Function.Bijective f := by
        constructor
        · intro a b h
          exact alg_inj n k (congrArg Subtype.val h)
        · rintro ⟨q, hq⟩
          obtain ⟨c, hc⟩ := (hiff q).mp hq
          exact ⟨c, Subtype.ext hc.symm⟩
      exact ⟨AlgEquiv.ofBijective f bij, fun c => rfl⟩
  · intro k _ _
    refine ⟨⟨eqv k, fwd0 k, fwd1 k⟩, ?_, ?_, ?_⟩
    · rw [(eqv k).toLinearEquiv.finrank_eq, finrank_quotient_span_eq_natDegree,
        Polynomial.natDegree_X_pow]
    · intro h
      have := congrArg (fwd k) h
      rw [fwd0, map_zero] at this
      exact xx_ne k 0 (by rw [map_zero]; exact this)
    · change Ideal.Quotient.mk (coinvIdeal 2 k) (rename (Equiv.swap (0 : Fin 2) 1) (X 0)) = _
      rw [rename_X, Equiv.swap_apply_left, sum01]
  · constructor
    · intro σ
      change Ideal.Quotient.mk (coinvIdeal 2 (ZMod 2)) (rename σ (X 0)) = _
      rw [rename_X]
      generalize σ 0 = a
      fin_cases a
      · rfl
      · change Ideal.Quotient.mk (coinvIdeal 2 (ZMod 2)) (X 1) = _
        rw [sum01, neg_eq_iff_add_eq_zero, ← map_add, CharTwo.add_self_eq_zero, map_zero]
    · rintro ⟨c, hc⟩
      have := congrArg (fwd (ZMod 2)) hc
      rw [fwd0, AlgHom.commutes] at this
      exact xx_ne (ZMod 2) c this
  · intro n k _ d hd
    let g : Equiv.Perm (Fin n) → gsFiber n k (Matrix.diagonal d) :=
      fun σ => ⟨permFlag n k σ, perm_stable d σ⟩
    have bij : Function.Bijective g := by
      constructor
      · intro a b h
        exact perm_inj a b (congrArg Subtype.val h)
      · rintro ⟨F, hF⟩
        obtain ⟨σ, hσ⟩ := perm_surj d hd F hF
        exact ⟨σ, Subtype.ext hσ⟩
    refine ⟨Equiv.ofBijective g bij, fun σ => rfl, fun f => ?_⟩
    constructor
    · intro h
      refine ⟨f (Equiv.ofBijective g bij 1), fun F => ?_⟩
      have := h ((Equiv.ofBijective g bij).symm F) 1
      rwa [mul_one, Equiv.apply_symm_apply] at this
    · rintro ⟨c, hc⟩ τ σ
      rw [hc, hc]
  · intro n k _
    have st : ∀ i : Fin (n + 1), ∀ v ∈ (stdFlag n k).subspace i,
        (jordanBlock n k).mulVec v ∈ (stdFlag n k).subspace i := by
      intro i v hv
      change ∀ j : Fin n, i.val ≤ j.val → (jordanBlock n k).mulVec v j = 0
      intro j hj
      rw [jmul]
      split_ifs with h
      · exact hv ⟨j.val+1, h⟩ (show i.val ≤ j.val + 1 by omega)
      · rfl
    refine ⟨fun F => juniq F.val F.property, ⟨?_⟩⟩
    exact
      { toFun := fun _ => ()
        invFun := fun _ => ⟨stdFlag n k, st⟩
        left_inv := fun F => Subtype.ext (juniq F.val F.property).symm
        right_inv := fun _ => rfl }
  · intro W X k _ _ _ _ h f
    constructor
    · intro hf
      obtain ⟨x0⟩ := ‹Nonempty X›
      refine ⟨f x0, fun x => ?_⟩
      obtain ⟨w, rfl⟩ := h.exists_smul_eq x0 x
      exact hf w x0
    · rintro ⟨c, hc⟩ w x
      rw [hc, hc]
