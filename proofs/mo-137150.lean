import OMAStatements.S_mo_137150

namespace OMA.Sol_mo_137150

open OMA.S_mo_137150

section
variable {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
  [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)

private def dHom : C →+ C := AddMonoidHom.mk' M.d M.d_add
private def iHom (a : Fin n) : C →+ C := AddMonoidHom.mk' (M.ι a) (M.ι_add a)

private lemma i_zero (a : Fin n) : M.ι a 0 = 0 := (iHom M a).map_zero
private lemma d_sub (x y : C) : M.d (x - y) = M.d x - M.d y := (dHom M).map_sub x y
private lemma i_sub (a : Fin n) (x y : C) : M.ι a (x - y) = M.ι a x - M.ι a y :=
  (iHom M a).map_sub x y
private lemma i_zsmul (a : Fin n) (k : ℤ) (x : C) : M.ι a (k • x) = k • M.ι a x :=
  (iHom M a).map_zsmul k x
private lemma d_sum {α : Type*} (s : Finset α) (f : α → C) :
    M.d (∑ i ∈ s, f i) = ∑ i ∈ s, M.d (f i) := map_sum (dHom M) f s
private lemma i_sum {α : Type*} (a : Fin n) (s : Finset α) (f : α → C) :
    M.ι a (∑ i ∈ s, f i) = ∑ i ∈ s, M.ι a (f i) := map_sum (iHom M a) f s

private lemma i_swap (a b : Fin n) (x : C) :
    M.ι a (M.ι b x) = -M.ι b (M.ι a x) :=
  eq_neg_of_add_eq_zero_left (M.ι_anticomm a b x)

private lemma sum_skew_zero {α G : Type*} [DecidableEq α] [AddCommGroup G]
    (s : Finset α) (f : α → α → G)
    (hdiag : ∀ a, f a a = 0) (hskew : ∀ a b, f a b + f b a = 0) :
    ∑ a ∈ s, ∑ b ∈ s, f a b = 0 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    rw [hdiag, zero_add, Finset.sum_add_distrib, ih, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun b _ => hskew a b

private lemma cartan_sq (x : C) :
    dCartan M (dCartan M x) =
      -∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • lieA M a x := by
  unfold dCartan lieA
  rw [d_sub, M.d_sq, zero_sub, d_sum]
  simp_rw [M.d_smul, i_sub, i_sum, M.ι_smul, smul_sub, Finset.smul_sum, smul_smul]
  have hskew : ∑ b : Fin n, ∑ a : Fin n,
      ((MvPolynomial.X b : MvPolynomial (Fin n) R) * MvPolynomial.X a) •
        M.ι b (M.ι a x) = 0 := by
    apply sum_skew_zero
    · intro a
      rw [M.ι_sq, smul_zero]
    · intro a b
      rw [mul_comm (MvPolynomial.X b) (MvPolynomial.X a), ← smul_add, M.ι_anticomm, smul_zero]
  rw [Finset.sum_sub_distrib, hskew, sub_zero, ← neg_add', ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => (smul_add _ _ _).symm

private lemma cartan_sq_invariant (x : C) (h : ∀ a : Fin n, lieTot M a x = 0) :
    dCartan M (dCartan M x) = 0 := by
  rw [cartan_sq]
  have hL : ∀ a : Fin n, lieA M a x = -M.L_sym a x := fun a =>
    eq_neg_of_add_eq_zero_right (h a)
  simp_rw [hL, smul_neg, Finset.sum_neg_distrib, neg_neg, M.L_sym_coadj]

end

section
variable {n : ℕ}

private lemma sign_sq (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma ext_sq (a : Fin n) (I : Finset (Fin n)) :
    extSign a I * extSign a I = 1 := sign_sq _

private lemma ext_insert_ge {a b : Fin n} (I : Finset (Fin n)) (h : b ≤ a) :
    extSign b (insert a I) = extSign b I := by
  unfold extSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hj, hj'⟩
    · exact (not_lt_of_ge h hj').elim
    · exact ⟨hj, hj'⟩
  · rintro ⟨hj, hj'⟩
    exact ⟨Or.inr hj, hj'⟩

private lemma ext_insert_lt {a b : Fin n} (I : Finset (Fin n)) (ha : a ∉ I) (hab : a < b) :
    extSign b (insert a I) = -extSign b I := by
  unfold extSign
  have hf : (insert a I).filter (· < b) = insert a (I.filter (· < b)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hj, hj'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hj, hj'⟩
    · rintro (rfl | ⟨hj, hj'⟩)
      · exact ⟨Or.inl rfl, hab⟩
      · exact ⟨Or.inr hj, hj'⟩
  have hm : a ∉ I.filter (· < b) := fun h => ha (Finset.mem_filter.mp h).1
  rw [hf, Finset.card_insert_of_notMem hm, pow_succ]
  ring

private lemma ext_erase_ge {a b : Fin n} (I : Finset (Fin n)) (ha : a ∈ I) (h : b ≤ a) :
    extSign b (I.erase a) = extSign b I := by
  simpa only [Finset.insert_erase ha] using (ext_insert_ge (I.erase a) h).symm

private lemma ext_erase_lt {a b : Fin n} (I : Finset (Fin n)) (ha : a ∈ I) (h : a < b) :
    extSign b (I.erase a) = -extSign b I := by
  have he := ext_insert_lt (I.erase a) (Finset.notMem_erase a I) h
  rw [Finset.insert_erase ha] at he
  rw [he, neg_neg]

end
section
variable {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
  [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)

private def kTerm (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) : C :=
  wedgeGen M a (contrA M a ω) I

private lemma k_apply (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    kTerm M a ω I =
      if a ∈ I then (extSign a I * (-1 : ℤ) ^ (I.erase a).card) • M.ι a (ω (I.erase a)) else 0 := by
  unfold kTerm wedgeGen contrA
  split_ifs
  · rw [smul_smul]
  · rfl

private def kHom (a : Fin n) : (Finset (Fin n) → C) →+ (Finset (Fin n) → C) :=
  AddMonoidHom.mk' (kTerm M a) (by
    intro ω η
    funext I
    change kTerm M a (ω + η) I = kTerm M a ω I + kTerm M a η I
    simp only [k_apply]
    split_ifs <;> simp [M.ι_add, smul_add])

private lemma k_add (a : Fin n) (ω η : Finset (Fin n) → C) (I : Finset (Fin n)) :
    kTerm M a (ω + η) I = kTerm M a ω I + kTerm M a η I :=
  congrFun ((kHom M a).map_add ω η) I

private lemma k_zsmul (a : Fin n) (s : ℤ) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    kTerm M a (fun J => s • ω J) I = s • kTerm M a ω I :=
  congrFun ((kHom M a).map_zsmul s ω) I

private lemma k_sq (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    kTerm M a (kTerm M a ω) I = 0 := by
  by_cases ha : a ∈ I <;> simp [k_apply, ha, i_zero]

private lemma k_comm {a b : Fin n} (hab : a ≠ b) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    kTerm M a (kTerm M b ω) I = kTerm M b (kTerm M a ω) I := by
  simp only [k_apply]
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
  · have hba : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hab_mem : a ∈ I.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    simp only [ha, hb, hba, hab_mem, ↓reduceIte]
    rw [i_zsmul, i_zsmul, smul_smul, smul_smul, Finset.erase_right_comm]
    have hcard : (I.erase a).card = (I.erase b).card := by
      have h₁ := Finset.card_erase_add_one ha
      have h₂ := Finset.card_erase_add_one hb
      omega
    rw [i_swap M a b, smul_neg, ← neg_smul, hcard]
    congr 1
    rcases lt_or_gt_of_ne hab with h | h
    · rw [ext_erase_lt I ha h, ext_erase_ge I hb h.le]
      ring
    · rw [ext_erase_ge I ha h.le, ext_erase_lt I hb h]
      ring
  · simp [ha, hb, Finset.mem_erase, i_zero]
  · simp [ha, hb, Finset.mem_erase, i_zero]
  · simp [ha, hb]

private lemma step_zero (a : Fin n) (s : ℤ) : kalkmanStep M a s 0 = 0 := by
  funext I
  change 0 + s • kTerm M a 0 I = 0
  have h : kTerm M a 0 I = 0 := congrFun (kHom M a).map_zero I
  simp [h]

private lemma step_cancel (a : Fin n) (s : ℤ) (ω : Finset (Fin n) → C) :
    kalkmanStep M a s (kalkmanStep M a (-s) ω) = ω := by
  funext I
  change (ω I + (-s) • kTerm M a ω I) +
    s • kTerm M a (ω + fun J => (-s) • kTerm M a ω J) I = ω I
  rw [k_add, k_zsmul, k_sq, smul_zero, add_zero, neg_smul]
  abel

private lemma step_comm {a b : Fin n} (hab : a ≠ b) (s t : ℤ) (ω : Finset (Fin n) → C) :
    kalkmanStep M a s (kalkmanStep M b t ω) = kalkmanStep M b t (kalkmanStep M a s ω) := by
  funext I
  change (ω I + t • kTerm M b ω I) + s • kTerm M a (ω + fun J => t • kTerm M b ω J) I =
    (ω I + s • kTerm M a ω I) + t • kTerm M b (ω + fun J => s • kTerm M a ω J) I
  rw [k_add, k_zsmul, k_add, k_zsmul, k_comm M hab, smul_add, smul_add,
    smul_smul, smul_smul, mul_comm s t]
  abel

private lemma step_fold_comm (a : Fin n) (s t : ℤ) :
    ∀ (k : ℕ) (hk : k ≤ n), k ≤ a.val → ∀ ω : Finset (Fin n) → C,
      kalkmanStep M a s (kalkmanFold M t k hk ω) =
        kalkmanFold M t k hk (kalkmanStep M a s ω)
  | 0, _, _, _ => rfl
  | k + 1, hk, ha, ω => by
    have hne : a ≠ ⟨k, by omega⟩ := fun h => by
      have : a.val = k := congrArg Fin.val h
      omega
    dsimp [kalkmanFold]
    rw [step_comm M hne, step_fold_comm a s t k (by omega) (by omega) ω]

private lemma fold_inv (s : ℤ) : ∀ (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C),
    kalkmanFold M s k hk (kalkmanFold M (-s) k hk ω) = ω
  | 0, _, _ => rfl
  | k + 1, hk, ω => by
    dsimp [kalkmanFold]
    rw [← step_fold_comm M ⟨k, by omega⟩ (-s) s k (by omega) le_rfl,
      step_cancel, fold_inv s k (by omega) ω]

private lemma map_inv_right (ω : Finset (Fin n) → C) :
    kalkmanMap M 1 (kalkmanMap M (-1) ω) = ω :=
  fold_inv M 1 n le_rfl ω

private lemma map_inv_left (ω : Finset (Fin n) → C) :
    kalkmanMap M (-1) (kalkmanMap M 1 ω) = ω := by
  simpa [kalkmanMap] using fold_inv M (-1) n le_rfl ω

private def derivHom (a : Fin n) : (Finset (Fin n) → C) →+ (Finset (Fin n) → C) :=
  AddMonoidHom.mk' (derivTheta M a) (by
    intro ω η
    funext I
    change derivTheta M a (ω + η) I = derivTheta M a ω I + derivTheta M a η I
    unfold derivTheta
    split_ifs <;> simp [smul_add])

private def contrHom (a : Fin n) : (Finset (Fin n) → C) →+ (Finset (Fin n) → C) :=
  AddMonoidHom.mk' (contrA M a) (by
    intro ω η
    funext I
    simp [contrA, M.ι_add, smul_add])

private lemma deriv_k_ne {a b : Fin n} (hab : a ≠ b) (ω : Finset (Fin n) → C) :
    derivTheta M a (kTerm M b ω) = kTerm M b (derivTheta M a ω) := by
  funext I
  unfold derivTheta
  simp only [k_apply]
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
  · have he : a ∈ I.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    simp [ha, hb, he, i_zero]
  · simp [ha, hb]
  · have hi : b ∈ insert a I := Finset.mem_insert_of_mem hb
    have hc : ((insert a I).erase b).card = I.card := by
      rw [Finset.card_erase_of_mem hi, Finset.card_insert_of_notMem ha]
      omega
    have he : (insert a I).erase b = insert a (I.erase b) := Finset.erase_insert_of_ne hab
    have hn : a ∉ I.erase b := fun h => ha (Finset.mem_erase.mp h).2
    have hc₁ : (insert a (I.erase b)).card = I.card := by simpa only [he] using hc
    simp only [ha, hb, hi, hn, ↓reduceIte, not_false_eq_true, he, hc₁]
    rw [i_zsmul, smul_smul, smul_smul]
    congr 1
    have hc' : I.card = (I.erase b).card + 1 := (Finset.card_erase_add_one hb).symm
    rcases lt_or_gt_of_ne hab with h | h
    · rw [ext_insert_lt I ha h, ext_erase_ge I hb h.le, hc', pow_succ]
      ring
    · rw [ext_insert_ge I h.le, ext_erase_lt I hb h, hc', pow_succ]
      ring
  · have hi : b ∉ insert a I := by simp [Finset.mem_insert, hab.symm, hb]
    simp [ha, hb, hi]

private lemma contr_k (a b : Fin n) (ω : Finset (Fin n) → C) :
    contrA M a (kTerm M b ω) = kTerm M b (contrA M a ω) := by
  funext I
  unfold contrA
  simp only [k_apply]
  split_ifs with hb
  · rw [i_zsmul, i_zsmul, smul_smul, smul_smul, i_swap M a b, smul_neg, ← neg_smul,
      ← Finset.card_erase_add_one hb, pow_succ]
    congr 1
    ring
  · simp [i_zero]

private lemma deriv_step_ne {a b : Fin n} (hab : a ≠ b) (s : ℤ) (ω : Finset (Fin n) → C) :
    derivTheta M a (kalkmanStep M b s ω) = kalkmanStep M b s (derivTheta M a ω) := by
  change derivHom M a (ω + s • kTerm M b ω) =
    derivTheta M a ω + s • kTerm M b (derivTheta M a ω)
  rw [map_add, map_zsmul]
  change derivTheta M a ω + s • derivTheta M a (kTerm M b ω) = _
  rw [deriv_k_ne M hab]

private lemma horiz_step_ne {a b : Fin n} (hab : a ≠ b) (s : ℤ) (ω : Finset (Fin n) → C) :
    horizContr M a (kalkmanStep M b s ω) = kalkmanStep M b s (horizContr M a ω) := by
  have hc : contrA M a (kalkmanStep M b s ω) = kalkmanStep M b s (contrA M a ω) := by
    change contrHom M a (ω + s • kTerm M b ω) =
      contrA M a ω + s • kTerm M b (contrA M a ω)
    rw [map_add, map_zsmul]
    change contrA M a ω + s • contrA M a (kTerm M b ω) = _
    rw [contr_k]
  funext I
  change derivTheta M a (kalkmanStep M b s ω) I + contrA M a (kalkmanStep M b s ω) I =
    (derivTheta M a ω I + contrA M a ω I) +
      s • kTerm M b (derivTheta M a ω + contrA M a ω) I
  rw [deriv_step_ne M hab, hc, k_add, smul_add]
  change (derivTheta M a ω I + s • kTerm M b (derivTheta M a ω) I) +
    (contrA M a ω I + s • kTerm M b (contrA M a ω) I) = _
  abel

private lemma deriv_step_self (a : Fin n) (ω : Finset (Fin n) → C) :
    derivTheta M a (kalkmanStep M a 1 ω) = kalkmanStep M a 1 (horizContr M a ω) := by
  funext I
  change derivTheta M a (fun J => ω J + (1 : ℤ) • kTerm M a ω J) I =
    horizContr M a ω I + (1 : ℤ) • kTerm M a (horizContr M a ω) I
  simp only [one_smul, horizContr, derivTheta, k_apply, contrA]
  by_cases ha : a ∈ I
  · simp only [ha, Finset.notMem_erase, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, Finset.insert_erase ha, zero_add]
    rw [M.ι_add, i_zsmul, i_zsmul, M.ι_sq, smul_zero, add_zero, smul_smul,
      ext_erase_ge I ha le_rfl, mul_right_comm, ext_sq, one_mul,
      ← Finset.card_erase_add_one ha, pow_succ, mul_neg, mul_one, neg_smul, neg_add_cancel]
  · simp only [ha, not_false_eq_true, ↓reduceIte, Finset.mem_insert_self,
      Finset.erase_insert ha, add_zero, smul_add, smul_smul, ext_insert_ge I le_rfl,
      ← mul_assoc, ext_sq, one_mul]

private lemma horiz_fold (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n), k ≤ a.val → ∀ ω : Finset (Fin n) → C,
      horizContr M a (kalkmanFold M 1 k hk ω) = kalkmanFold M 1 k hk (horizContr M a ω)
  | 0, _, _, _ => rfl
  | k + 1, hk, ha, ω => by
    have hne : a ≠ ⟨k, by omega⟩ := fun h => by
      have : a.val = k := congrArg Fin.val h
      omega
    dsimp [kalkmanFold]
    rw [horiz_step_ne M hne, horiz_fold a k (by omega) (by omega) ω]

private lemma deriv_fold (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n), a.val < k → ∀ ω : Finset (Fin n) → C,
      derivTheta M a (kalkmanFold M 1 k hk ω) = kalkmanFold M 1 k hk (horizContr M a ω)
  | 0, _, ha, _ => (Nat.not_lt_zero _ ha).elim
  | k + 1, hk, ha, ω => by
    dsimp [kalkmanFold]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hlt | heq
    · have hne : a ≠ ⟨k, by omega⟩ := fun h => by
        have : a.val = k := congrArg Fin.val h
        omega
      rw [deriv_step_ne M hne, deriv_fold a k (by omega) hlt ω]
    · have he : (⟨k, by omega⟩ : Fin n) = a := Fin.ext heq.symm
      rw [he, deriv_step_self, horiz_fold M a k (by omega) (by omega) ω]

private lemma deriv_map (a : Fin n) (ω : Finset (Fin n) → C) :
    derivTheta M a (kalkmanMap M 1 ω) = kalkmanMap M 1 (horizContr M a ω) :=
  deriv_fold M a n le_rfl a.isLt ω

private lemma fold_zero (s : ℤ) : ∀ (k : ℕ) (hk : k ≤ n), kalkmanFold M s k hk 0 = 0
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp [kalkmanFold]
    rw [fold_zero s k (by omega), step_zero]

private lemma map_zero (s : ℤ) : kalkmanMap M s 0 = 0 :=
  fold_zero M s n le_rfl

private lemma fold_empty (s : ℤ) : ∀ (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C),
    kalkmanFold M s k hk ω ∅ = ω ∅
  | 0, _, _ => rfl
  | k + 1, hk, ω => by
    simp [kalkmanFold, kalkmanStep, wedgeGen, fold_empty s k (by omega) ω]

private lemma map_empty (s : ℤ) (ω : Finset (Fin n) → C) :
    kalkmanMap M s ω ∅ = ω ∅ :=
  fold_empty M s n le_rfl ω

private lemma pure_of_deriv_zero (η : Finset (Fin n) → C)
    (h : ∀ a : Fin n, derivTheta M a η = 0) : η = pureZero M (η ∅) := by
  funext I
  by_cases hI : I = ∅
  · simp [pureZero, hI]
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    have h₀ : derivTheta M a η (I.erase a) = (0 : C) := congrFun (h a) (I.erase a)
    simp only [derivTheta, Finset.notMem_erase, not_false_eq_true, ↓reduceIte,
      Finset.insert_erase ha] at h₀
    have he := congrArg (fun z : C => extSign a (I.erase a) • z) h₀
    simpa only [smul_smul, ext_sq, one_smul, smul_zero, pureZero, hI, ↓reduceIte] using he

private lemma horiz_left (ω : Finset (Fin n) → C) (h : ∀ a, horizContr M a ω = 0) :
    kalkmanMap M (-1) (pureZero M (ω ∅)) = ω := by
  have hd : ∀ a, derivTheta M a (kalkmanMap M 1 ω) = 0 := fun a => by
    rw [deriv_map, h a, map_zero]
  have hp := pure_of_deriv_zero M (kalkmanMap M 1 ω) hd
  rw [map_empty] at hp
  rw [← hp, map_inv_left]

private lemma deriv_pure (a : Fin n) (x : C) : derivTheta M a (pureZero M x) = 0 := by
  funext I
  change derivTheta M a (pureZero M x) I = 0
  simp [derivTheta, pureZero, Finset.insert_ne_empty]

private lemma horiz_right (x : C) :
    (∀ a, horizContr M a (kalkmanMap M (-1) (pureZero M x)) = 0) ∧
    kalkmanMap M (-1) (pureZero M x) ∅ = x := by
  refine ⟨fun a => ?_, ?_⟩
  · have h : kalkmanMap M 1 (horizContr M a (kalkmanMap M (-1) (pureZero M x))) = 0 := by
      rw [← deriv_map, map_inv_right, deriv_pure]
    have he := congrArg (kalkmanMap M (-1)) h
    simpa only [map_inv_left, map_zero] using he
  · simp [map_empty, pureZero]

private noncomputable def cartanHom : C →+ C := AddMonoidHom.mk' (dCartan M) (by
  intro x y
  simp only [dCartan, M.d_add, M.ι_add, smul_add, Finset.sum_add_distrib]
  abel)

private lemma cartan_anti (a : Fin n) (x : C) :
    dCartan M (M.ι a x) + M.ι a (dCartan M x) = lieA M a x := by
  unfold dCartan lieA
  rw [i_sub, i_sum]
  simp_rw [M.ι_smul, i_swap M a, smul_neg, Finset.sum_neg_distrib]
  abel

private noncomputable def signedCartan (ω : Finset (Fin n) → C) (I : Finset (Fin n)) : C :=
  (-1 : ℤ) ^ I.card • dCartan M (ω I)

private lemma horizontal_relation (ω : Finset (Fin n) → C) (h : ∀ a, horizContr M a ω = 0)
    (a : Fin n) (I : Finset (Fin n)) :
    derivTheta M a ω I = -((-1 : ℤ) ^ I.card • M.ι a (ω I)) := by
  have he : horizContr M a ω I = (0 : C) := congrFun (h a) I
  exact eq_neg_of_add_eq_zero_left he

private lemma weil_eq_signed (ω : Finset (Fin n) → C) (h : ∀ a, horizContr M a ω = 0) :
    weilDiff M ω = signedCartan M ω := by
  funext I
  unfold weilDiff signedCartan dCartan
  rw [smul_sub, sub_eq_add_neg]
  simp_rw [horizontal_relation M ω h, smul_neg, Finset.sum_neg_distrib]
  congr 2
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

private lemma deriv_signed (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    derivTheta M a (signedCartan M ω) I =
      -((-1 : ℤ) ^ I.card • dCartan M (derivTheta M a ω I)) := by
  have h₀ : dCartan M 0 = 0 := (cartanHom M).map_zero
  have hs (s : ℤ) (x : C) : dCartan M (s • x) = s • dCartan M x :=
    (cartanHom M).map_zsmul s x
  by_cases ha : a ∈ I
  · simp [derivTheta, ha, h₀]
  · simp only [derivTheta, ha, not_false_eq_true, ↓reduceIte, signedCartan,
      Finset.card_insert_of_notMem ha, pow_succ, mul_neg, mul_one, neg_smul, smul_neg, hs]
    rw [smul_comm (extSign a I)]

private lemma weil_intertwine (ω : Finset (Fin n) → C) (h : ∀ a, horizContr M a ω = 0) :
    kalkmanMap M 1 (weilDiff M ω) ∅ = dCartan M (kalkmanMap M 1 ω ∅) := by
  simp [map_empty, weil_eq_signed M ω h, signedCartan]

private lemma weil_horizontal (ω : Finset (Fin n) → C) (h : ∀ a, horizContr M a ω = 0)
    (hi : ∀ a I, lieA M a (ω I) = 0) (a : Fin n) : horizContr M a (weilDiff M ω) = 0 := by
  have hs (s : ℤ) (x : C) : dCartan M (s • x) = s • dCartan M x :=
    (cartanHom M).map_zsmul s x
  have hn (x : C) : dCartan M (-x) = -dCartan M x := (cartanHom M).map_neg x
  rw [weil_eq_signed M ω h]
  funext I
  change derivTheta M a (signedCartan M ω) I + contrA M a (signedCartan M ω) I = 0
  rw [deriv_signed, horizontal_relation M ω h, hn, smul_neg, neg_neg, hs]
  simp only [contrA, signedCartan, i_zsmul, smul_smul, sign_sq, one_smul]
  rw [cartan_anti, hi]

end

private lemma witness :
    ∃ (_M : GStarModule 1 ℤ (MvPolynomial (Fin 1) ℤ)) (f : ℕ → MvPolynomial (Fin 1) ℤ),
      Function.Injective f := by
  refine ⟨?_, fun k => MvPolynomial.C (k : ℤ), fun a b h => ?_⟩
  · exact {
      d := fun _ => 0
      ι := fun _ _ => 0
      L_sym := fun _ _ => 0
      d_add := by simp
      d_smul := by simp
      d_sq := by simp
      ι_add := by simp
      ι_smul := by simp
      ι_sq := by simp
      ι_anticomm := by simp
      L_sym_coadj := by simp }
  · exact Nat.cast_injective (MvPolynomial.C_injective (Fin 1) ℤ h)

end OMA.Sol_mo_137150

open OMA.Sol_mo_137150 in
theorem OMA.solution : type_of% @OMA.S_mo_137150.main := by
  refine ⟨fun {n R C} _ _ _ M => ?_, witness⟩
  exact ⟨cartan_sq M, cartan_sq_invariant M,
    fun ω => ⟨map_inv_right M ω, map_inv_left M ω⟩,
    deriv_map M, horiz_left M, horiz_right M,
    fun ω h => ⟨weil_intertwine M ω h, weil_horizontal M ω h⟩⟩
