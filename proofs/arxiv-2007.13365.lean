import OMAStatements.S_arxiv_2007_13365
import Mathlib
namespace OMA_H_O
open OMA.S_arxiv_2007_13365

theorem card_sh (p q : ℕ) [DecidablePred (IsShuffle p q)] :
    (Finset.univ.filter (IsShuffle p q)).card = (p + q).choose p := by
  have h0 : ((Finset.univ : Finset (Fin (p+q))).powersetCard p).card = (p+q).choose p := by simp
  rw [← h0]
  have hinj : ∀ σ : Equiv.Perm (Fin (p+q)), Function.Injective (fun a : Fin p => σ (Fin.castAdd q a)) :=
    fun σ => σ.injective.comp (Fin.castAdd_injective p q)
  have hcard : ∀ σ : Equiv.Perm (Fin (p+q)),
      (Finset.univ.image (fun a : Fin p => σ (Fin.castAdd q a))).card = p := fun σ => by
    rw [Finset.card_image_of_injective _ (hinj σ)]; simp
  refine Finset.card_bij (fun σ _ => Finset.univ.image (fun a : Fin p => σ (Fin.castAdd q a))) ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hcard σ⟩
  · intro σ hσ τ hτ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ
    have h1 := Finset.orderEmbOfFin_unique (hcard σ) (f := fun a : Fin p => σ (Fin.castAdd q a))
      (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hσ.1
    have h2 := Finset.orderEmbOfFin_unique (hcard σ) (f := fun a : Fin p => τ (Fin.castAdd q a))
      (fun a => by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) hτ.1
    have hc : ((Finset.univ.image (fun a : Fin p => σ (Fin.castAdd q a)))ᶜ).card = q := by
      rw [Finset.card_compl, hcard]; simp
    have hn : ∀ (ρ : Equiv.Perm (Fin (p+q))) (b : Fin q),
        ρ (Fin.natAdd p b) ∈ (Finset.univ.image (fun a : Fin p => ρ (Fin.castAdd q a)))ᶜ := by
      intro ρ b
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a ha
      have := congrArg Fin.val (ρ.injective ha)
      simp at this
      omega
    have h3 := Finset.orderEmbOfFin_unique hc (f := fun b : Fin q => σ (Fin.natAdd p b)) (hn σ) hσ.2
    have h4 := Finset.orderEmbOfFin_unique hc (f := fun b : Fin q => τ (Fin.natAdd p b))
      (fun b => by rw [h]; exact hn τ b) hτ.2
    ext1 a
    refine Fin.addCases (fun a => ?_) (fun b => ?_) a
    · exact congrFun (h1.trans h2.symm) a
    · exact congrFun (h3.trans h4.symm) b
  · intro S hS
    have hS1 := (Finset.mem_powersetCard.1 hS).2
    have hS2 : Sᶜ.card = q := by rw [Finset.card_compl, hS1]; simp
    let e : Equiv.Perm (Fin (p+q)) := finSumFinEquiv.symm.trans (finSumEquivOfFinset hS1 hS2)
    have e1 : ∀ a, e (Fin.castAdd q a) = S.orderEmbOfFin hS1 a := fun a => by simp [e]
    have e2 : ∀ b, e (Fin.natAdd p b) = Sᶜ.orderEmbOfFin hS2 b := fun a => by simp [e]
    refine ⟨e, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · simp only [e1]; exact (S.orderEmbOfFin hS1).strictMono
      · simp only [e2]; exact (Sᶜ.orderEmbOfFin hS2).strictMono
    · simp only [e1]
      ext z
      have := Finset.range_orderEmbOfFin S hS1
      rw [← Finset.mem_coe (s := S), ← this]
      simp

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] (ζ : I → I → K → K → Kˣ)

theorem card_Sh (v₁ v₂ : I → ℕ) : (Shuffles v₁ v₂).card = ∏ i, (v₁ i + v₂ i).choose (v₁ i) := by
  classical
  have : Shuffles v₁ v₂ = Fintype.piFinset (fun i => Finset.univ.filter (IsShuffle (v₁ i) (v₂ i))) := by
    ext σ
    simp [Shuffles, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ => card_sh _ _

theorem altsum (v : I → ℕ) [Fintype (splitSub v)] :
    ∑ s : splitSub v, ((Shuffles s.1 (v - s.1)).card : K) * (-1) ^ totalDeg s.1 = if v = 0 then 1 else 0 := by
  classical
  let E : (∀ i : I, Fin (v i + 1)) ≃ splitSub v :=
    { toFun := fun g => ⟨fun i => (g i).val, fun i => Nat.le_of_lt_succ (g i).isLt⟩
      invFun := fun s i => ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
      left_inv := fun g => by funext i; exact Fin.ext rfl
      right_inv := fun s => Subtype.ext (by funext i; rfl) }
  rw [← E.sum_comp]
  have h1 : ∀ g : (∀ i : I, Fin (v i + 1)), ((Shuffles (E g).1 (v - (E g).1)).card : K) * (-1) ^ totalDeg (E g).1
      = ∏ i, ((-1 : K) ^ (g i).val * ((v i).choose (g i).val : K)) := by
    intro g
    rw [card_Sh, totalDeg, ← Finset.prod_pow_eq_pow_sum, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (E g).1 i + (v - (E g).1) i = v i := by
      have := (E g).2 i
      simp only [Pi.sub_apply]; omega
    rw [this, mul_comm]
    rfl
  rw [Finset.sum_congr rfl fun g _ => h1 g]
  have h2 := Finset.prod_univ_sum (fun i : I => (Finset.univ : Finset (Fin (v i + 1))))
    (fun i k => ((-1 : K) ^ k.val * ((v i).choose k.val : K)))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ i, ∑ k : Fin (v i + 1), ((-1 : K) ^ k.val * ((v i).choose k.val : K)) = if v i = 0 then 1 else 0 := by
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun k => ((-1 : K) ^ k * ((v i).choose k : K)))]
    have := congrArg (Int.cast : ℤ → K) (Int.alternating_sum_range_choose (n := v i))
    push_cast at this
    exact this
  rw [Finset.prod_congr rfl fun i _ => h3 i]
  by_cases hv : v = 0
  · simp [hv]
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

variable {v v₁ v₂ : I → ℕ}

theorem chi_zero (t : Vars K v) : chi ζ 0 t = 1 := by simp [chi]
theorem chi_add (m n : CartanMon I K) (t : Vars K v) : chi ζ (m + n) t = chi ζ m t * chi ζ n t := by
  unfold chi
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)
theorem chi_neg (m : CartanMon I K) (t : Vars K v) : chi ζ (-m) t = (chi ζ m t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← chi_add, neg_add_cancel, chi_zero]
theorem chi_single (i : I) (z : K) (t : Vars K v) : chi ζ (Finsupp.single (i, z) 1) t = psiRatio ζ i z t := by
  unfold chi
  rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
theorem chi_sum {J : Type} (s : Finset J) (m : J → CartanMon I K) (t : Vars K v) :
    chi ζ (∑ j ∈ s, m j) t = ∏ j ∈ s, chi ζ (m j) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]
theorem chi_empty (m : CartanMon I K) (t : Vars K (0 : I → ℕ)) : chi ζ m t = 1 := by
  unfold chi
  refine Finset.prod_eq_one fun p _ => ?_
  have : psiRatio ζ p.1 p.2 t = 1 := by
    unfold psiRatio pairFac1L pairFac1R
    have : ∀ j : I, IsEmpty (Fin ((0 : I → ℕ) j)) := fun j => by
      change IsEmpty (Fin 0); infer_instance
    simp
  simp only [this, one_zpow]

theorem chi_psi (t₁ : Vars K v₁) (t₂ : Vars K v₂) :
    chi ζ (psiDeg t₂) t₁ = pairFac ζ t₂ t₁ * (pairFac ζ t₁ t₂)⁻¹ := by
  unfold psiDeg
  simp only [chi_sum, chi_single, psiRatio, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  congr 1
  · unfold pairFac pairFac1L
    exact Finset.prod_congr rfl fun i _ => Finset.prod_comm
  · congr 1
    unfold pairFac pairFac1R
    rw [Finset.prod_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_comm]

theorem tw_single (t : Vars K v) (m : CartanMon I K) (c : K) :
    twist ζ t (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single m (((chi ζ m t)⁻¹ : Kˣ) * c : K) := by
  unfold twist
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rfl

theorem ap_single (t : Vars K v) (m : CartanMon I K) (c : K) :
    antipodePt ζ v t (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (-(psiDeg t) - m) ((-1) ^ totalDeg v * ((chi ζ m t : K) * c)) := by
  unfold antipodePt
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.smul_single, one_mul, smul_eq_mul, sub_eq_add_neg]

theorem ap_add (t : Vars K v) (x y : AddMonoidAlgebra K (CartanMon I K)) :
    antipodePt ζ v t (x + y) = antipodePt ζ v t x + antipodePt ζ v t y := by
  unfold antipodePt
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by
    intro a b c; rw [mul_add, AddMonoidAlgebra.single_add]), mul_add, smul_add]

theorem ap_sum {J : Type} (s : Finset J) (t : Vars K v) (x : J → AddMonoidAlgebra K (CartanMon I K)) :
    antipodePt ζ v t (∑ j ∈ s, x j) = ∑ j ∈ s, antipodePt ζ v t (x j) :=
  map_sum (AddMonoidHom.mk' (antipodePt ζ v t) (ap_add ζ t)) x s

theorem psi_split (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) (t : Vars K (v₁ + v₂)) :
    psiDeg t = psiDeg (leftPart σ t) + psiDeg (rightPart σ t) := by
  unfold psiDeg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ a : Fin (v₁ i + v₂ i), Finsupp.single (i, t i a) (1:ℤ) = _
  rw [← Equiv.sum_comp (σ i) (fun a => Finsupp.single (i, t i a) (1:ℤ)), Fin.sum_univ_add]
  rfl

theorem deg_add : totalDeg (v₁ + v₂) = totalDeg v₁ + totalDeg v₂ := Finset.sum_add_distrib

def fl (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) : ∀ i : I, Equiv.Perm (Fin (v₂ i + v₁ i)) :=
  fun i => finAddFlip.trans ((σ i).trans (finCongr (Nat.add_comm _ _)))

theorem fl_mem (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) (h : σ ∈ Shuffles v₁ v₂) :
    fl σ ∈ Shuffles v₂ v₁ := by
  classical
  simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  intro i
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · have := (h i).2 hab
    simpa [fl] using this
  · have := (h i).1 hab
    simpa [fl] using this

theorem fl_fl (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) : fl (fl σ) = σ := by
  funext i
  ext a
  refine Fin.addCases (fun a => ?_) (fun b => ?_) a <;> simp [fl]

theorem p1 (f : Vars K v₁ → K) (g : Vars K v₂ → K) (t : Vars K (v₁ + v₂)) :
    antipode ζ (v₁ + v₂) (shMul ζ (ofH v₁ f) (ofH v₂ g)) t =
      shMul ζ (antipode ζ v₂ (ofH v₂ g)) (antipode ζ v₁ (ofH v₁ f)) (castVarsAdd t) := by
  unfold antipode shMul ofH
  rw [ap_sum]
  refine Finset.sum_nbij' fl fl (fun σ h => fl_mem σ h) (fun σ h => fl_mem σ h) (fun σ _ => fl_fl σ)
    (fun σ _ => fl_fl σ) ?_
  intro σ _
  have hl : leftPart (fl σ) (castVarsAdd t) = rightPart σ t := by
    funext i a; simp [leftPart, rightPart, castVarsAdd, fl]
  have hr : rightPart (fl σ) (castVarsAdd t) = leftPart σ t := by
    funext i a; simp [leftPart, rightPart, castVarsAdd, fl]
  rw [hl, hr]
  simp only [tw_single, ap_single, AddMonoidAlgebra.single_mul_single, chi_zero, add_zero, sub_zero]
  rw [psi_split σ t, chi_neg, inv_inv, chi_psi, deg_add]
  congr 1
  · abel
  · have := (pairFac ζ (rightPart σ t) (leftPart σ t)).ne_zero
    push_cast
    field_simp
    ring

theorem psi_empty (t : Vars K (0 : I → ℕ)) : psiDeg t = 0 := by
  unfold psiDeg
  refine Finset.sum_eq_zero fun i _ => ?_
  change ∑ a : Fin 0, _ = _
  simp
theorem fac_l (t : Vars K (0 : I → ℕ)) (t' : Vars K v) : pairFac ζ t t' = 1 := by
  unfold pairFac
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  change ∏ a : Fin 0, _ = _
  simp
theorem fac_r (t : Vars K (0 : I → ℕ)) (t' : Vars K v) : pairFac ζ t' t = 1 := by
  unfold pairFac
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun a _ => ?_
  change ∏ a : Fin 0, _ = _
  simp
theorem deg0 : totalDeg (0 : I → ℕ) = 0 := by simp [totalDeg]

theorem p2 (i : I) (z : K) (f : Vars K v → K) (t : Vars K (0 + v + 0)) :
    antipode ζ (0 + v + 0)
      (shMul ζ (shMul ζ (ofPsi i z) (ofH v f)) (ofPsiInv i z)) t =
    shMul ζ (shMul ζ (antipode ζ 0 (ofPsiInv i z))
      (antipode ζ v (ofH v f))) (antipode ζ 0 (ofPsi i z)) t := by
  unfold antipode shMul ofH ofPsi ofPsiInv
  rw [ap_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ap_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hm : (Finsupp.single (i, z) (-1:ℤ) : CartanMon I K) = - Finsupp.single (i, z) 1 := by simp
  simp only [tw_single, ap_single, AddMonoidAlgebra.single_mul_single, hm]
  rw [psi_split σ t, psi_split τ (leftPart σ t)]
  simp only [psi_empty, fac_l, fac_r, chi_empty, chi_zero, chi_neg, deg_add, deg0, neg_zero, zero_sub,
    add_zero, sub_zero, zero_add, neg_neg, inv_inv, Units.val_one, mul_one, one_mul, pow_zero, inv_one,
    add_neg_cancel]
  congr 1
  · abel
  · ring

theorem Sh0 : (Shuffles (0 : I → ℕ) (0 : I → ℕ)).card = 1 := by
  rw [card_Sh]; simp

theorem p3 (i : I) (z : K) (t : Vars K (0 + 0)) :
    shMul ζ (antipode ζ 0 (ofPsi i z)) (ofPsi i z) t = AddMonoidAlgebra.single 0 (1 : K) ∧
    shMul ζ (ofPsi i z) (antipode ζ 0 (ofPsi i z)) t = AddMonoidAlgebra.single 0 (1 : K) := by
  unfold antipode shMul ofPsi
  simp only [tw_single, ap_single, AddMonoidAlgebra.single_mul_single, psi_empty, fac_l, chi_empty, deg0,
    neg_zero, zero_sub, add_zero, Units.val_one, mul_one, pow_zero, inv_one, neg_add_cancel, add_neg_cancel,
    Finset.sum_const, Sh0, one_smul, and_self]

theorem psi_cast {w v : I → ℕ} (h : w = v) (t : Vars K v) :
    psiDeg (K := K) (v := w) (fun i a => t i (a.cast (congrFun h i))) = psiDeg t := by
  subst h; rfl

theorem split_eq {v₁ : I → ℕ} (hs : ∀ i, v₁ i ≤ v i) (hadd : v₁ + (v - v₁) = v) (f : Vars K v → K)
    (hf : IsSym v f) (t : Vars K v) (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + (v - v₁) i))) :
    splitF hs f (leftPart σ (fun i a => t i (a.cast (congrFun hadd i))))
      (rightPart σ (fun i a => t i (a.cast (congrFun hadd i)))) = f t := by
  unfold splitF
  rw [← hf (fun i => (finCongr (congrFun hadd i).symm).trans ((σ i).trans (finCongr (congrFun hadd i)))) t]
  congr 1
  funext i a
  have key : ∀ b : Fin (v₁ i + (v - v₁) i), joinVars (leftPart σ (fun i a => t i (a.cast (congrFun hadd i))))
      (rightPart σ (fun i a => t i (a.cast (congrFun hadd i)))) i b = t i ((σ i b).cast (congrFun hadd i)) := by
    intro b
    refine Fin.addCases (fun a => ?_) (fun b => ?_) b
    · simp [joinVars, leftPart]
    · simp [joinVars, rightPart]
  exact key _

theorem p4 (f : Vars K v → K) (hf : IsSym v f) (t : Vars K v) :
    muSLeftCoprod ζ v f t = (if v = 0 then AddMonoidAlgebra.single 0 (f t) else 0) ∧
    muSRightCoprod ζ v f t = (if v = 0 then AddMonoidAlgebra.single 0 (f t) else 0) := by
  have hadd : ∀ s : splitSub v, s.1 + (v - s.1) = v := fun s => by
    funext i; change s.1 i + (v i - s.1 i) = v i; have := s.2 i; omega
  have hsum : ∀ (m : CartanMon I K) (s : splitSub v) (c : K),
      ∑ _σ ∈ Shuffles s.1 (v - s.1), AddMonoidAlgebra.single m c =
        AddMonoidAlgebra.single m (((Shuffles s.1 (v - s.1)).card : K) * c) := by
    intro m s c
    rw [Finset.sum_const, AddMonoidAlgebra.smul_single, nsmul_eq_mul]
  have hs2 : ∀ {J : Type} (s : Finset J) (m : CartanMon I K) (c : J → K),
      ∑ j ∈ s, AddMonoidAlgebra.single m (c j) = AddMonoidAlgebra.single m (∑ j ∈ s, c j) := by
    intro J s m c
    exact (map_sum (AddMonoidHom.mk' (fun c : K => AddMonoidAlgebra.single m c)
      (fun a b => AddMonoidAlgebra.single_add m a b)) c s).symm
  constructor
  · unfold muSLeftCoprod
    simp only
    letI : Fintype (splitSub v) := Fintype.ofEquiv (∀ i : I, Fin (v i + 1))
      { toFun := fun g => ⟨fun i => (g i).val, fun i => Nat.le_of_lt_succ (g i).isLt⟩
        invFun := fun s i => ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
        left_inv := fun g => by funext i; exact Fin.ext rfl
        right_inv := fun s => Subtype.ext (by funext i; rfl) }
    trans ∑ s : splitSub v, AddMonoidAlgebra.single (-(psiDeg t))
        (((Shuffles s.1 (v - s.1)).card : K) * ((-1) ^ totalDeg s.1 * f t))
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hsum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [split_eq s.2 (hadd s) f hf t σ, tw_single, ap_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, chi_psi, chi_zero, ← psi_cast (hadd s) t, psi_split σ]
      congr 1
      · abel
      · push_cast
        field_simp
    rw [hs2]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, altsum]
    split_ifs with hv
    · subst hv; rw [psi_empty]; simp
    · simp
  · unfold muSRightCoprod
    simp only
    letI : Fintype (splitSub v) := Fintype.ofEquiv (∀ i : I, Fin (v i + 1))
      { toFun := fun g => ⟨fun i => (g i).val, fun i => Nat.le_of_lt_succ (g i).isLt⟩
        invFun := fun s i => ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
        left_inv := fun g => by funext i; exact Fin.ext rfl
        right_inv := fun s => Subtype.ext (by funext i; rfl) }
    trans ∑ s : splitSub v, AddMonoidAlgebra.single (0 : CartanMon I K)
        (((Shuffles s.1 (v - s.1)).card : K) * ((-1) ^ totalDeg s.1 * ((-1) ^ totalDeg v * f t)))
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hsum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hd : (-1 : K) ^ totalDeg (v - s.1) = (-1) ^ totalDeg s.1 * (-1) ^ totalDeg v := by
        have : totalDeg v = totalDeg s.1 + totalDeg (v - s.1) := by rw [← deg_add, hadd s]
        rw [this, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [split_eq s.2 (hadd s) f hf t σ, ap_single, tw_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, sub_zero, chi_neg, inv_inv, chi_psi, chi_zero, hd]
      congr 1
      · abel
      · push_cast
        field_simp
    rw [hs2]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, altsum]
    split_ifs with hv
    · subst hv; rw [deg0]; simp
    · simp
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_13365.main := by
  intro I _ _ K _ _ ζ
  exact ⟨fun _ _ f g t => OMA_H_O.p1 ζ f g t, fun i z _ f t => OMA_H_O.p2 ζ i z f t,
    fun i z t => OMA_H_O.p3 ζ i z t, fun _ f hf t => OMA_H_O.p4 ζ f hf t⟩
