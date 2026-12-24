import OMAStatements.S_mo_320362

open OMA.S_mo_320362

namespace OMA.P_mo_320362

noncomputable section

universe u

/-! ### Section 1: Arens product properties -/

private lemma arensMulCLM_apply {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (F G : Bidual A) (f : StrongDual ℂ A) :
    (arensMulCLM A F G).toDual f = F.toDual (bidualAct G f) := rfl

private lemma evalBidual_mul {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] (a b : A) :
    arensMulCLM A (evalBidual A a) (evalBidual A b) = evalBidual A (a * b) := by
  change (arensMulCLM A (evalBidual A a) (evalBidual A b)).toDual = (evalBidual A (a * b)).toDual
  ext f
  rfl

private lemma leftDualAct_leftDualAct {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (f : StrongDual ℂ A) (a b : A) :
    leftDualAct (leftDualAct f a) b = leftDualAct f (a * b) := by
  ext c
  change f (a * (b * c)) = f (a * b * c)
  rw [mul_assoc]

private lemma bidualAct_leftDualAct {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (H : Bidual A) (f : StrongDual ℂ A) (a : A) :
    bidualAct H (leftDualAct f a) = leftDualAct (bidualAct H f) a := by
  ext b
  change H.toDual (leftDualAct (leftDualAct f a) b) = H.toDual (leftDualAct f (a * b))
  rw [leftDualAct_leftDualAct]

private lemma bidualAct_arensMul {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (G H : Bidual A) (f : StrongDual ℂ A) :
    bidualAct (arensMulCLM A G H) f = bidualAct G (bidualAct H f) := by
  ext a
  change G.toDual (bidualAct H (leftDualAct f a)) = G.toDual (leftDualAct (bidualAct H f) a)
  rw [bidualAct_leftDualAct]

private lemma arensMul_assoc {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (F G H : Bidual A) :
    arensMulCLM A (arensMulCLM A F G) H = arensMulCLM A F (arensMulCLM A G H) := by
  change (arensMulCLM A (arensMulCLM A F G) H).toDual =
    (arensMulCLM A F (arensMulCLM A G H)).toDual
  ext f
  change F.toDual (bidualAct G (bidualAct H f)) = F.toDual (bidualAct (arensMulCLM A G H) f)
  rw [bidualAct_arensMul]

private lemma extChar_arensMul {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χ : ContinuousChar A) (F G : Bidual A) :
    extChar χ (arensMulCLM A F G) = extChar χ F * extChar χ G := by
  have h1 : ∀ a : A, leftDualAct χ.toCLM a = χ.toCLM a • χ.toCLM := fun a => by
    ext b
    change χ.toCLM (a * b) = χ.toCLM a * χ.toCLM b
    exact χ.map_mul' a b
  have h2 : bidualAct G χ.toCLM = G.toDual χ.toCLM • χ.toCLM := by
    ext a
    change G.toDual (leftDualAct χ.toCLM a) = G.toDual χ.toCLM * χ.toCLM a
    rw [h1 a, map_smul, smul_eq_mul, mul_comm]
  change F.toDual (bidualAct G χ.toCLM) = F.toDual χ.toCLM * G.toDual χ.toCLM
  rw [h2, map_smul, smul_eq_mul, mul_comm]

/-! ### Section 2: General `δ² = 0` for associative `mul` and multiplicative `χL, χR` -/

private def faceVal {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) {n : ℕ}
    (φ : Cochain B n) (k : Fin (n + 2)) (x : Fin (n + 1) → B) : ℂ :=
  if h0 : k.1 = 0 then
    χL (x 0) * φ.toCMM (Fin.tail x)
  else if hl : k.1 = n + 1 then
    φ.toCMM (Fin.init x) * χR (x (Fin.last n))
  else
    φ.toCMM (mergeVec mul ⟨k.1 - 1, by omega⟩ x)

private lemma hochschildDiff_eq_sum_faceVal {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) (n : ℕ)
    (φ : Cochain B n) (x : Fin (n + 1) → B) :
    (hochschildDiff mul χL χR n φ).toCMM x =
      ∑ k : Fin (n + 2), (-1 : ℂ) ^ k.1 * faceVal mul χL χR φ k x := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (-1 : ℂ) ^ (0 : Fin (n + 2)).1 * faceVal mul χL χR φ 0 x =
      χL (x 0) * φ.toCMM (Fin.tail x) := by
    simp [faceVal]
  have hl : (-1 : ℂ) ^ (Fin.last n).succ.1 * faceVal mul χL χR φ (Fin.last n).succ x =
      (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n)) := by
    simp [faceVal, mul_assoc]
  have hmid : ∑ i : Fin n, (-1 : ℂ) ^ i.castSucc.succ.1 * faceVal mul χL χR φ i.castSucc.succ x =
      ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hne0 : i.castSucc.succ.1 ≠ 0 := by simp
    have hnel : i.castSucc.succ.1 ≠ n + 1 := by simp; omega
    unfold faceVal
    rw [dif_neg hne0, dif_neg hnel]
    simp only [Fin.val_succ, Fin.val_castSucc]
    congr 2
  rw [h0, hl, hmid]
  change χL (x 0) * φ.toCMM (Fin.tail x) +
      ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x) +
      (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n)) = _
  ring

private def faceVec {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) {n : ℕ} (k : Fin (n + 2)) (x : Fin (n + 1) → B) : Fin n → B :=
  if h0 : k.1 = 0 then Fin.tail x
  else if hl : k.1 = n + 1 then Fin.init x
  else mergeVec mul ⟨k.1 - 1, by omega⟩ x

private def faceCoeff {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (χL χR : StrongDual ℂ B) {n : ℕ} (k : Fin (n + 2)) (x : Fin (n + 1) → B) : ℂ :=
  if k.1 = 0 then χL (x 0)
  else if k.1 = n + 1 then χR (x (Fin.last n))
  else 1

private lemma faceVal_eq {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) {n : ℕ}
    (φ : Cochain B n) (k : Fin (n + 2)) (x : Fin (n + 1) → B) :
    faceVal mul χL χR φ k x = faceCoeff χL χR k x * φ.toCMM (faceVec mul k x) := by
  unfold faceVal faceCoeff faceVec
  split_ifs <;> ring

private lemma faceVec_apply {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) {n : ℕ} (k : Fin (n + 2)) (y : Fin (n + 1) → B) (r : Fin n) :
    faceVec mul k y r =
      if r.1 + 1 < k.1 then y r.castSucc
      else if r.1 + 1 = k.1 then mul (y r.castSucc) (y r.succ)
      else y r.succ := by
  unfold faceVec
  split_ifs with h0 hl h1 h2 h3 h4
  · exfalso; omega
  · exfalso; omega
  · rfl
  · rfl
  · exfalso; omega
  · exfalso; omega
  · unfold mergeVec; dsimp only; rw [if_pos (by omega)]
  · unfold mergeVec; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
    have heq : (⟨k.1 - 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp only; omega)
    rw [heq]
  · unfold mergeVec; dsimp only; rw [if_neg (by omega), if_neg (by omega)]

private lemma faceVec_faceVec {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (hmul : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 2)) (hij : i.1 ≤ j.1) (x : Fin (n + 2) → B) :
    faceVec mul i (faceVec mul j.succ x) = faceVec mul j (faceVec mul i.castSucc x) := by
  ext m
  simp only [faceVec_apply, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> try (exfalso; omega)
  all_goals
    try rfl
    try (rw [hmul, Fin.castSucc_succ])

private lemma faceCoeff_faceCoeff {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B)
    (hχL : ∀ a b, χL (mul a b) = χL a * χL b) (hχR : ∀ a b, χR (mul a b) = χR a * χR b)
    {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 2)) (hij : i.1 ≤ j.1) (x : Fin (n + 2) → B) :
    faceCoeff χL χR j.succ x * faceCoeff χL χR i (faceVec mul j.succ x) =
      faceCoeff χL χR i.castSucc x * faceCoeff χL χR j (faceVec mul i.castSucc x) := by
  have h1 : faceCoeff χL χR j.succ x = if j.1 = n + 1 then χR (x (Fin.last (n + 1))) else 1 := by
    unfold faceCoeff; simp only [Fin.val_succ]; rw [if_neg (by omega)]; split_ifs <;> first | rfl | omega
  have h2 : faceCoeff χL χR i.castSucc x = if i.1 = 0 then χL (x 0) else 1 := by
    unfold faceCoeff; simp only [Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  rw [h1, h2]
  by_cases hi0 : i.1 = 0 <;> by_cases hjlast : j.1 = n + 1
  · rw [if_pos hjlast, if_pos hi0]
    unfold faceCoeff
    rw [if_pos hi0, if_neg (by omega : j.1 ≠ 0), if_pos hjlast, faceVec_apply, faceVec_apply]
    rw [if_pos (by change 0 + 1 < j.1 + 1; omega), if_neg (by simp; omega), if_neg (by simp; omega), mul_comm]
    congr 1 <;> congr 1 <;> exact Fin.ext (by simp)
  · rw [if_neg hjlast, if_pos hi0, one_mul]
    unfold faceCoeff
    rw [if_pos hi0, if_neg hjlast]
    by_cases hj0 : j.1 = 0
    · rw [if_pos hj0, faceVec_apply, faceVec_apply]
      rw [if_neg (by change ¬ (0 + 1 < j.1 + 1); omega), if_pos (by change 0 + 1 = j.1 + 1; omega),
        if_neg (by change ¬ (0 + 1 < i.1); omega), if_neg (by change ¬ (0 + 1 = i.1); omega), hχL]
      rfl
    · rw [if_neg hj0, mul_one, faceVec_apply]
      rw [if_pos (by change 0 + 1 < j.1 + 1; omega)]
      rfl
  · rw [if_pos hjlast, if_neg hi0, one_mul]
    unfold faceCoeff
    rw [if_neg hi0, if_neg (by omega : j.1 ≠ 0), if_pos hjlast]
    by_cases hilast : i.1 = n + 1
    · rw [if_pos hilast, faceVec_apply, faceVec_apply]
      rw [if_pos (by simp; omega), if_neg (by simp; omega),
        if_pos (by simp; omega), hχR, mul_comm]
      rfl
    · rw [if_neg hilast, mul_one, faceVec_apply]
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]
      rfl
  · rw [if_neg hjlast, if_neg hi0, one_mul, one_mul]
    unfold faceCoeff
    rw [if_neg hi0, if_neg (by omega : i.1 ≠ n + 1), if_neg (by omega : j.1 ≠ 0), if_neg hjlast]

private lemma hochschildDiff_comp_self {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B)
    (hmul : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hχL : ∀ a b, χL (mul a b) = χL a * χL b) (hχR : ∀ a b, χR (mul a b) = χR a * χR b)
    (n : ℕ) :
    (hochschildDiff mul χL χR (n + 1)).comp (hochschildDiff mul χL χR n) = 0 := by
  ext φ
  refine ContinuousMultilinearMap.ext (fun x => ?_)
  change (hochschildDiff mul χL χR (n + 1) (hochschildDiff mul χL χR n φ)).toCMM x = 0
  rw [hochschildDiff_eq_sum_faceVal]
  have hterm : ∀ k : Fin (n + 3),
      (-1 : ℂ) ^ k.1 * faceVal mul χL χR (hochschildDiff mul χL χR n φ) k x =
        ∑ i : Fin (n + 2), (-1 : ℂ) ^ (k.1 + i.1) *
          (faceCoeff χL χR k x * faceCoeff χL χR i (faceVec mul k x) *
            φ.toCMM (faceVec mul i (faceVec mul k x))) := by
    intro k
    rw [faceVal_eq, hochschildDiff_eq_sum_faceVal, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [faceVal_eq, pow_add]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_product']
  -- Split `Fin (n + 3) × Fin (n + 2)` into `i.1 < k.1` and `k.1 ≤ i.1`
  let f : Fin (n + 3) × Fin (n + 2) → ℂ := fun p =>
    (-1 : ℂ) ^ (p.1.1 + p.2.1) *
      (faceCoeff χL χR p.1 x * faceCoeff χL χR p.2 (faceVec mul p.1 x) *
        φ.toCMM (faceVec mul p.2 (faceVec mul p.1 x)))
  change ∑ p ∈ (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2))), f p = 0
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2)))
    (fun p => p.2.1 < p.1.1)]
  have hbij : ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1), f p =
      - ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => ¬ p.2.1 < p.1.1), f p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, ⟨p.1.1 - 1, by
        have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
        omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
      omega
    · intro p₁ hp₁ p₂ hp₂ h
      have hlt1 : p₁.2.1 < p₁.1.1 := (Finset.mem_filter.mp hp₁).2
      have hlt2 : p₂.2.1 < p₂.1.1 := (Finset.mem_filter.mp hp₂).2
      have h1 := congrArg (fun q => q.1.1) h
      have h2 := congrArg (fun q => q.2.1) h
      simp only [Fin.val_castSucc] at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h1)
    · intro q hq
      have hle : q.1.1 ≤ q.2.1 := by
        have := (Finset.mem_filter.mp hq).2; omega
      refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
      · ext <;> simp
    · rintro ⟨k, i⟩ hp
      have hlt : i.1 < k.1 := (Finset.mem_filter.mp hp).2
      obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 2), k = j.succ :=
        ⟨⟨k.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hij : i.1 ≤ j.1 := by simp only [Fin.val_succ] at hlt; omega
      dsimp only [f]
      have hjeq : (⟨j.succ.1 - 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by simp)
      rw [hjeq, faceVec_faceVec mul hmul i j hij x,
        faceCoeff_faceCoeff mul χL χR hχL hχR i j hij x]
      have hpow : (-1 : ℂ) ^ (j.succ.1 + i.1) = - (-1 : ℂ) ^ (i.castSucc.1 + j.1) := by
        have heq : j.succ.1 + i.1 = (i.castSucc.1 + j.1) + 1 := by simp; omega
        rw [heq, pow_succ]
        ring
      have hjval : j.succ.1 - 1 = j.1 := by simp
      rw [hpow, hjval]
      ring
  rw [hbij, neg_add_cancel]

/-! ### Section 3: Restriction commutes with `hochschildDiff` -/

private lemma restrictCochain_hochschildDiff {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) (Φ : Cochain (Bidual A) n) :
    restrictCochain A (n + 1) (hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n Φ) =
      hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n (restrictCochain A n Φ) := by
  change (ContinuousMultilinearMap.compContinuousLinearMap _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
    (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n (restrictCochain A n Φ)).toCMM
  ext x
  change extChar χL (evalBidual A (x 0)) * Φ.toCMM (Fin.tail (fun i => evalBidual A (x i))) +
      ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * Φ.toCMM (mergeVec (arensMulCLM A) i (fun j => evalBidual A (x j))) +
      (-1 : ℂ) ^ (n + 1) * Φ.toCMM (Fin.init (fun i => evalBidual A (x i))) *
        extChar χR (evalBidual A (x (Fin.last n))) =
    χL.toCLM (x 0) * Φ.toCMM (fun i => evalBidual A (Fin.tail x i)) +
      ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * Φ.toCMM (fun j => evalBidual A (mergeVec (mulCLM A) i x j)) +
      (-1 : ℂ) ^ (n + 1) * Φ.toCMM (fun i => evalBidual A (Fin.init x i)) * χR.toCLM (x (Fin.last n))
  have hmerge : ∀ i : Fin n,
      mergeVec (arensMulCLM A) i (fun j => evalBidual A (x j)) =
        fun j => evalBidual A (mergeVec (mulCLM A) i x j) := by
    intro i; ext j
    unfold mergeVec
    split_ifs
    · rfl
    · exact evalBidual_mul (x i.castSucc) (x i.succ)
    · rfl
  simp_rw [hmerge]
  rfl

/-! ### Section 4: Weak*-continuous extension `extCochain` and uniqueness -/

private lemma eq_of_isWeakStarCont_restrict_eq {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] :
    ∀ {n : ℕ} {Φ₁ Φ₂ : Cochain (Bidual A) n},
      IsWeakStarCont Φ₁ → IsWeakStarCont Φ₂ →
      restrictCochain A n Φ₁ = restrictCochain A n Φ₂ → Φ₁ = Φ₂
  | 0, Φ₁, Φ₂, _, _, hres => by
      change Φ₁.toCMM = Φ₂.toCMM
      ext x
      have hx : x = fun i : Fin 0 => evalBidual A (Fin.elim0 i) := funext (fun i => Fin.elim0 i)
      rw [hx]
      exact congrArg (fun φ => φ.toCMM Fin.elim0) hres
  | m + 1, Φ₁, Φ₂, h₁, h₂, hres => by
      have hcurry : ∀ a : A,
          (Φ₁.toCMM.curryLeft (evalBidual A a) : Cochain (Bidual A) m) =
            (Φ₂.toCMM.curryLeft (evalBidual A a) : Cochain (Bidual A) m) := by
        intro a
        refine eq_of_isWeakStarCont_restrict_eq (h₁.2 a) (h₂.2 a) ?_
        change (restrictCochain A m _).toCMM = (restrictCochain A m _).toCMM
        ext y
        have h := congrArg (fun φ => φ.toCMM (Fin.cons a y)) hres
        have hcons : (fun i => evalBidual A (Fin.cons (α := fun _ => A) a y i)) =
            Fin.cons (α := fun _ => Bidual A) (evalBidual A a) (fun j => evalBidual A (y j)) := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        change Φ₁.toCMM (Fin.cons (evalBidual A a) (fun j => evalBidual A (y j))) =
          Φ₂.toCMM (Fin.cons (evalBidual A a) (fun j => evalBidual A (y j)))
        rw [← hcons]
        exact h
      change Φ₁.toCMM = Φ₂.toCMM
      ext x
      have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      rw [hx]
      rcases h₁.1 (Fin.tail x) with ⟨ψ₁, hψ₁⟩
      rcases h₂.1 (Fin.tail x) with ⟨ψ₂, hψ₂⟩
      rw [hψ₁, hψ₂]
      have hψ : ψ₁ = ψ₂ := by
        ext a
        have ha1 := hψ₁ (evalBidual A a)
        have ha2 := hψ₂ (evalBidual A a)
        have hc := congrArg (fun φ => φ (Fin.tail x)) (hcurry a)
        change Φ₁.toCMM (Fin.cons (evalBidual A a) (Fin.tail x)) =
          Φ₂.toCMM (Fin.cons (evalBidual A a) (Fin.tail x)) at hc
        rw [ha1, ha2] at hc
        exact hc
      rw [hψ]

private def extCochainAux {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] :
    ∀ n : ℕ, { E : Cochain A n →ₗ[ℂ] Cochain (Bidual A) n //
      (∀ φ, ‖(E φ).toCMM‖ ≤ ‖φ.toCMM‖) ∧
      (∀ φ, IsWeakStarCont (E φ)) ∧
      (∀ φ, restrictCochain A n (E φ) = φ) }
  | 0 =>
      ⟨{ toFun := fun φ =>
            (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 => Bidual A) (φ.toCMM Fin.elim0) :
              Cochain (Bidual A) 0)
         map_add' := fun _ _ => by
           change (ContinuousMultilinearMap.constOfIsEmpty _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
             (ContinuousMultilinearMap.constOfIsEmpty _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) +
             (ContinuousMultilinearMap.constOfIsEmpty _ _ _ : ContinuousMultilinearMap ℂ _ ℂ)
           ext x; rfl
         map_smul' := fun _ _ => by
           change (ContinuousMultilinearMap.constOfIsEmpty _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
             _ • (ContinuousMultilinearMap.constOfIsEmpty _ _ _ : ContinuousMultilinearMap ℂ _ ℂ)
           ext x; rfl },
       ⟨fun φ => by
          refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (fun x => ?_)
          simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
          have h := φ.toCMM.le_opNorm Fin.elim0
          simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
          exact h,
        fun _ => trivial,
        fun φ => by
          change (restrictCochain A 0 _).toCMM = φ.toCMM
          ext x
          have hx : x = Fin.elim0 := funext (fun i => Fin.elim0 i)
          rw [hx]; rfl⟩⟩
  | m + 1 =>
      let ⟨Em, hEm_norm, hEm_ws, hEm_res⟩ := extCochainAux (A := A) m
      let ψof (φ : Cochain A (m + 1)) (y : Fin m → Bidual A) : StrongDual ℂ A :=
        LinearMap.mkContinuous
          ({ toFun := fun a => (Em (φ.toCMM.curryLeft a : Cochain A m)).toCMM y
             map_add' := fun a₁ a₂ => by
               let c1 : Cochain A m := φ.toCMM.curryLeft a₁
               let c2 : Cochain A m := φ.toCMM.curryLeft a₂
               let c12 : Cochain A m := φ.toCMM.curryLeft (a₁ + a₂)
               have h : c12 = c1 + c2 := ContinuousMultilinearMap.ext (fun z => by
                 simp [c12, c1, c2, ContinuousMultilinearMap.curryLeft_apply]; rfl)
               change (Em c12).toCMM y = (Em c1).toCMM y + (Em c2).toCMM y
               rw [h, Em.map_add]; rfl
             map_smul' := fun c a => by
               let c1 : Cochain A m := φ.toCMM.curryLeft a
               let c2 : Cochain A m := φ.toCMM.curryLeft (c • a)
               have h : c2 = c • c1 := ContinuousMultilinearMap.ext (fun z => by
                 simp [c2, c1, ContinuousMultilinearMap.curryLeft_apply]; rfl)
               change (Em c2).toCMM y = c * (Em c1).toCMM y
               rw [h, Em.map_smul]; rfl } : A →ₗ[ℂ] ℂ)
          (‖φ.toCMM‖ * ∏ j : Fin m, ‖y j‖)
          (fun a => by
            have h1 : ‖(Em (φ.toCMM.curryLeft a : Cochain A m)).toCMM y‖ ≤
                ‖(Em (φ.toCMM.curryLeft a : Cochain A m)).toCMM‖ * ∏ j : Fin m, ‖y j‖ :=
              ContinuousMultilinearMap.le_opNorm _ y
            have h2 : ‖(Em (φ.toCMM.curryLeft a : Cochain A m)).toCMM‖ ≤
                ‖φ.toCMM.curryLeft a‖ := hEm_norm _
            have h3 : ‖φ.toCMM.curryLeft a‖ ≤ ‖φ.toCMM‖ * ‖a‖ := by
              refine ContinuousMultilinearMap.opNorm_le_bound
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun z => ?_)
              have hle := φ.toCMM.le_opNorm (Fin.cons a z)
              rw [Fin.prod_univ_succ] at hle
              simpa [ContinuousMultilinearMap.curryLeft_apply, mul_assoc] using hle
            calc ‖(Em (φ.toCMM.curryLeft a : Cochain A m)).toCMM y‖
                ≤ ‖(Em (φ.toCMM.curryLeft a : Cochain A m)).toCMM‖ * ∏ j : Fin m, ‖y j‖ := h1
              _ ≤ (‖φ.toCMM‖ * ‖a‖) * ∏ j : Fin m, ‖y j‖ :=
                  mul_le_mul_of_nonneg_right (le_trans h2 h3)
                    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
              _ = ‖φ.toCMM‖ * (∏ j : Fin m, ‖y j‖) * ‖a‖ := by ring)
      let Efun (φ : Cochain A (m + 1)) : Cochain (Bidual A) (m + 1) :=
        (MultilinearMap.mkContinuous
          ({ toFun := fun x => (x 0).toDual (ψof φ (Fin.tail x))
             map_update_add' := fun x k u v => by
               refine Fin.cases ?_ ?_ k
               · have htail : ∀ w, Fin.tail (Function.update x 0 w) = Fin.tail x := fun w => by
                   ext j; simp [Fin.tail]
                 simp only [Function.update_self, htail]
                 rfl
               · intro j
                 have htail : ∀ w, Fin.tail (Function.update x j.succ w) =
                     Function.update (Fin.tail x) j w := fun w => by
                   ext i
                   by_cases hi : i = j
                   · subst hi; simp [Fin.tail]
                   · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                         Function.update_of_ne hi]; rfl
                 have hψ : ψof φ (Function.update (Fin.tail x) j (u + v)) =
                     ψof φ (Function.update (Fin.tail x) j u) +
                     ψof φ (Function.update (Fin.tail x) j v) := by
                   ext a
                   exact (Em (φ.toCMM.curryLeft a : Cochain A m)).toCMM.map_update_add
                     (Fin.tail x) j u v
                 simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail, hψ, map_add]
             map_update_smul' := fun x k c u => by
               refine Fin.cases ?_ ?_ k
               · have htail : ∀ w, Fin.tail (Function.update x 0 w) = Fin.tail x := fun w => by
                   ext j; simp [Fin.tail]
                 simp only [Function.update_self, htail]
                 rfl
               · intro j
                 have htail : ∀ w, Fin.tail (Function.update x j.succ w) =
                     Function.update (Fin.tail x) j w := fun w => by
                   ext i
                   by_cases hi : i = j
                   · subst hi; simp [Fin.tail]
                   · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                         Function.update_of_ne hi]; rfl
                 have hψ : ψof φ (Function.update (Fin.tail x) j (c • u)) =
                     c • ψof φ (Function.update (Fin.tail x) j u) := by
                   ext a
                   exact (Em (φ.toCMM.curryLeft a : Cochain A m)).toCMM.map_update_smul
                     (Fin.tail x) j c u
                 simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail, hψ, map_smul] } :
            MultilinearMap ℂ (fun _ : Fin (m + 1) => Bidual A) ℂ)
          ‖φ.toCMM‖
          (fun x => by
            have hψ_norm : ‖ψof φ (Fin.tail x)‖ ≤ ‖φ.toCMM‖ * ∏ j : Fin m, ‖Fin.tail x j‖ :=
              LinearMap.mkContinuous_norm_le _
                (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))) _
            rw [Fin.prod_univ_succ]
            calc ‖(x 0).toDual (ψof φ (Fin.tail x))‖
                ≤ ‖x 0‖ * ‖ψof φ (Fin.tail x)‖ := (x 0).toDual.le_opNorm _
              _ ≤ ‖x 0‖ * (‖φ.toCMM‖ * ∏ j : Fin m, ‖x j.succ‖) :=
                  mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg _)
              _ = ‖φ.toCMM‖ * (‖x 0‖ * ∏ j : Fin m, ‖x j.succ‖) := by ring) :
          Cochain (Bidual A) (m + 1))
      ⟨{ toFun := Efun
         map_add' := fun φ₁ φ₂ => by
           change (Efun (φ₁ + φ₂)).toCMM = (Efun φ₁).toCMM + (Efun φ₂).toCMM
           ext x
           have hψ : ψof (φ₁ + φ₂) (Fin.tail x) = ψof φ₁ (Fin.tail x) + ψof φ₂ (Fin.tail x) := by
             ext a
             let c1 : Cochain A m := φ₁.toCMM.curryLeft a
             let c2 : Cochain A m := φ₂.toCMM.curryLeft a
             let c12 : Cochain A m := (φ₁ + φ₂).toCMM.curryLeft a
             have hc : c12 = c1 + c2 := ContinuousMultilinearMap.ext (fun _ => rfl)
             change (Em c12).toCMM (Fin.tail x) =
               (Em c1).toCMM (Fin.tail x) + (Em c2).toCMM (Fin.tail x)
             rw [hc, Em.map_add]; rfl
           change (x 0).toDual (ψof (φ₁ + φ₂) (Fin.tail x)) =
             (x 0).toDual (ψof φ₁ (Fin.tail x)) + (x 0).toDual (ψof φ₂ (Fin.tail x))
           rw [hψ, map_add]
         map_smul' := fun c φ => by
           change (Efun (c • φ)).toCMM = c • (Efun φ).toCMM
           ext x
           have hψ : ψof (c • φ) (Fin.tail x) = c • ψof φ (Fin.tail x) := by
             ext a
             let c1 : Cochain A m := φ.toCMM.curryLeft a
             let c2 : Cochain A m := (c • φ).toCMM.curryLeft a
             have hc : c2 = c • c1 := ContinuousMultilinearMap.ext (fun _ => rfl)
             change (Em c2).toCMM (Fin.tail x) = c * (Em c1).toCMM (Fin.tail x)
             rw [hc, Em.map_smul]; rfl
           change (x 0).toDual (ψof (c • φ) (Fin.tail x)) =
             c * (x 0).toDual (ψof φ (Fin.tail x))
           rw [hψ, map_smul, smul_eq_mul] },
       ⟨fun φ => ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (fun x => by
          have hψ_norm : ‖ψof φ (Fin.tail x)‖ ≤ ‖φ.toCMM‖ * ∏ j : Fin m, ‖Fin.tail x j‖ :=
            LinearMap.mkContinuous_norm_le _
              (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))) _
          rw [Fin.prod_univ_succ]
          calc ‖(x 0).toDual (ψof φ (Fin.tail x))‖
              ≤ ‖x 0‖ * ‖ψof φ (Fin.tail x)‖ := (x 0).toDual.le_opNorm _
            _ ≤ ‖x 0‖ * (‖φ.toCMM‖ * ∏ j : Fin m, ‖x j.succ‖) :=
                mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg _)
            _ = ‖φ.toCMM‖ * (‖x 0‖ * ∏ j : Fin m, ‖x j.succ‖) := by ring),
        fun φ => ⟨fun y => ⟨ψof φ y, fun F => rfl⟩, fun a => by
          have hc : ((Efun φ).toCMM.curryLeft (evalBidual A a) : Cochain (Bidual A) m) =
              Em (φ.toCMM.curryLeft a : Cochain A m) :=
            ContinuousMultilinearMap.ext (fun _ => rfl)
          change IsWeakStarCont ((Efun φ).toCMM.curryLeft (evalBidual A a) : Cochain (Bidual A) m)
          rw [hc]
          exact hEm_ws _⟩,
        fun φ => by
          change (restrictCochain A (m + 1) (Efun φ)).toCMM = φ.toCMM
          ext x
          have h := congrArg (fun g => g.toCMM (Fin.tail x)) (hEm_res (φ.toCMM.curryLeft (x 0) : Cochain A m))
          change (Em (φ.toCMM.curryLeft (x 0) : Cochain A m)).toCMM (fun j => evalBidual A (x j.succ)) =
            φ.toCMM x
          exact h.trans (congrArg φ.toCMM (Fin.cons_self_tail x))⟩⟩

private def extCochain (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] (n : ℕ) :
    Cochain A n →ₗ[ℂ] Cochain (Bidual A) n :=
  (extCochainAux (A := A) n).1

private lemma extCochain_isWeakStarCont {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (n : ℕ) (φ : Cochain A n) : IsWeakStarCont (extCochain A n φ) :=
  (extCochainAux (A := A) n).2.2.1 φ

private lemma restrictCochain_extCochain {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (n : ℕ) (φ : Cochain A n) : restrictCochain A n (extCochain A n φ) = φ :=
  (extCochainAux (A := A) n).2.2.2 φ

private lemma extCochain_restrictCochain {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {n : ℕ} {Φ : Cochain (Bidual A) n} (hΦ : IsWeakStarCont Φ) :
    extCochain A n (restrictCochain A n Φ) = Φ :=
  eq_of_isWeakStarCont_restrict_eq (extCochain_isWeakStarCont n _) hΦ
    (restrictCochain_extCochain n _)

/-! ### Section 5: `hochschildDiff` preserves `IsWeakStarCont` -/

private lemma hochschildDiff_isWeakStarCont {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) :
    ∀ {n : ℕ} {Φ : Cochain (Bidual A) n},
      IsWeakStarCont Φ →
      IsWeakStarCont (hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n Φ)
  | 0, Φ, _ => by
      refine ⟨fun y => ⟨(Φ.toCMM Fin.elim0) • χL.toCLM - (Φ.toCMM Fin.elim0) • χR.toCLM, fun F => ?_⟩,
        fun _ => trivial⟩
      change extChar χL F * Φ.toCMM (Fin.tail (Fin.cons (α := fun _ => Bidual A) F y)) +
          ∑ i : Fin 0, (-1 : ℂ) ^ (i.1 + 1) * Φ.toCMM (mergeVec (arensMulCLM A) i (Fin.cons (α := fun _ => Bidual A) F y)) +
          (-1 : ℂ) ^ (0 + 1) * Φ.toCMM (Fin.init (Fin.cons (α := fun _ => Bidual A) F y)) *
            extChar χR (Fin.cons (α := fun _ => Bidual A) F y (Fin.last 0)) =
        F.toDual ((Φ.toCMM Fin.elim0) • χL.toCLM - (Φ.toCMM Fin.elim0) • χR.toCLM)
      have h1 : Fin.tail (Fin.cons (α := fun _ => Bidual A) F y) = Fin.elim0 :=
        funext (fun i => Fin.elim0 i)
      have h2 : Fin.init (Fin.cons (α := fun _ => Bidual A) F y) = Fin.elim0 :=
        funext (fun i => Fin.elim0 i)
      rw [h1, h2, Finset.univ_eq_empty, Finset.sum_empty, map_sub, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
      change F.toDual χL.toCLM * Φ.toCMM Fin.elim0 + 0 +
        (-1 : ℂ) ^ 1 * Φ.toCMM Fin.elim0 * F.toDual χR.toCLM = _
      ring
  | m + 1, Φ, hΦ => by
      refine ⟨fun y => ?_, fun a => ?_⟩
      · -- First slot weak*-continuous for every tail `y : Fin (m + 1) → Bidual A`
        rcases hΦ.1 (Fin.tail y) with ⟨ψ0, hψ0⟩
        have hmid : ∀ j : Fin m, ∃ ψ : StrongDual ℂ A, ∀ F : Bidual A,
            Φ.toCMM (mergeVec (arensMulCLM A) j.succ (Fin.cons F y)) = F.toDual ψ := by
          intro j
          rcases hΦ.1 (mergeVec (arensMulCLM A) j y) with ⟨ψ, hψ⟩
          refine ⟨ψ, fun F => ?_⟩
          have hm : mergeVec (arensMulCLM A) j.succ (Fin.cons F y) =
              Fin.cons F (mergeVec (arensMulCLM A) j y) := by
            ext k
            refine Fin.cases ?_ ?_ k
            · simp [mergeVec]
            · intro i
              simp only [mergeVec, Fin.cons_succ, Fin.val_succ, Nat.add_right_cancel_iff]
              split_ifs <;> try (exfalso; omega)
              · change Fin.cons (α := fun _ => Bidual A) F y i.castSucc.succ = y i.castSucc; simp
              · change arensMulCLM A (Fin.cons (α := fun _ => Bidual A) F y j.castSucc.succ)
                    (Fin.cons (α := fun _ => Bidual A) F y j.succ.succ) =
                  arensMulCLM A (y j.castSucc) (y j.succ); simp
              · rfl
          rw [hm, hψ]
        choose ψmid hψmid using hmid
        rcases hΦ.1 (Fin.init y) with ⟨ψlast, hψlast⟩
        refine ⟨Φ.toCMM y • χL.toCLM - bidualAct (y 0) ψ0 +
            ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 2) • ψmid j +
            ((-1 : ℂ) ^ (m + 2) * extChar χR (y (Fin.last m))) • ψlast, fun F => ?_⟩
        change extChar χL F * Φ.toCMM (Fin.tail (Fin.cons (α := fun _ => Bidual A) F y)) +
            ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i.1 + 1) *
              Φ.toCMM (mergeVec (arensMulCLM A) i (Fin.cons (α := fun _ => Bidual A) F y)) +
            (-1 : ℂ) ^ (m + 2) * Φ.toCMM (Fin.init (Fin.cons (α := fun _ => Bidual A) F y)) *
              extChar χR (Fin.cons (α := fun _ => Bidual A) F y (Fin.last (m + 1))) = _
        rw [Fin.sum_univ_succ]
        have hm0 : mergeVec (arensMulCLM A) 0 (Fin.cons F y) =
            Fin.cons (arensMulCLM A F (y 0)) (Fin.tail y) := by
          ext k
          refine Fin.cases ?_ ?_ k
          · simp [mergeVec]
          · intro i; simp [mergeVec, Fin.tail]
        have hinit : Fin.init (Fin.cons (α := fun _ => Bidual A) F y) =
            Fin.cons (α := fun _ => Bidual A) F (Fin.init y) := by
          ext k; refine Fin.cases rfl (fun i => rfl) k
        have hlast : Fin.cons (α := fun _ => Bidual A) F y (Fin.last (m + 1)) = y (Fin.last m) := rfl
        rw [Fin.tail_cons, hm0, hψ0, hinit, hψlast, hlast]
        simp_rw [hψmid, Fin.val_succ]
        rw [map_add, map_add, map_sub, map_sum, map_smul, map_smul]
        simp only [map_smul, smul_eq_mul]
        change F.toDual χL.toCLM * Φ.toCMM y +
            ((-1 : ℂ) ^ (0 + 1) * F.toDual (bidualAct (y 0) ψ0) +
              ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 1 + 1) * F.toDual (ψmid j)) +
            (-1 : ℂ) ^ (m + 2) * F.toDual ψlast * extChar χR (y (Fin.last m)) = _
        ring
      · -- Currying first slot at `evalBidual A a` is `IsWeakStarCont`
        -- Decompose `(δ Φ).curryLeft (evalBidual A a)` as sum of 3 normal cochains!
        let Ψ₁ : Cochain (Bidual A) (m + 1) := χL.toCLM a • Φ
        let Ψ₂ : Cochain (Bidual A) (m + 1) :=
          (MultilinearMap.mkContinuous
            ({ toFun := fun y =>
                - Φ.toCMM (Fin.cons (arensMulCLM A (evalBidual A a) (y 0)) (Fin.tail y))
               map_update_add' := fun y k u v => by
                 refine Fin.cases ?_ ?_ k
                 · have htail : ∀ w, Fin.tail (Function.update y 0 w) = Fin.tail y := fun w => by
                     ext j; simp [Fin.tail]
                   have hcons0 : ∀ w, Fin.cons w (Fin.tail y) =
                       Function.update (Fin.cons (0 : Bidual A) (Fin.tail y)) 0 w := fun w => by
                     ext i; refine Fin.cases (by simp) (fun j => by simp) i
                   rw [Function.update_self, Function.update_self, Function.update_self,
                     htail, htail, htail, map_add, hcons0, Φ.toCMM.map_update_add,
                     ← hcons0, ← hcons0, neg_add]
                 · intro j
                   have htail : ∀ w, Fin.tail (Function.update y j.succ w) =
                       Function.update (Fin.tail y) j w := fun w => by
                     ext i
                     by_cases hi : i = j
                     · subst hi; simp [Fin.tail]
                     · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                           Function.update_of_ne hi]; rfl
                   have hcons : ∀ w, Fin.cons (arensMulCLM A (evalBidual A a) (y 0))
                       (Function.update (Fin.tail y) j w) =
                       Function.update (Fin.cons (arensMulCLM A (evalBidual A a) (y 0)) (Fin.tail y))
                         j.succ w := fun w => by
                     ext i; refine Fin.cases ?_ ?_ i
                     · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
                     · intro l
                       by_cases hl : l = j
                       · subst hl; simp
                       · simp [Function.update_of_ne hl,
                           Function.update_of_ne (fun h => hl (Fin.succ_injective _ h))]
                   simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail, hcons,
                     Φ.toCMM.map_update_add, neg_add]
               map_update_smul' := fun y k c u => by
                 refine Fin.cases ?_ ?_ k
                 · have htail : ∀ w, Fin.tail (Function.update y 0 w) = Fin.tail y := fun w => by
                     ext j; simp [Fin.tail]
                   have hcons0 : ∀ w, Fin.cons w (Fin.tail y) =
                       Function.update (Fin.cons (0 : Bidual A) (Fin.tail y)) 0 w := fun w => by
                     ext i; refine Fin.cases (by simp) (fun j => by simp) i
                   rw [Function.update_self, Function.update_self, htail, htail,
                     map_smul, hcons0, Φ.toCMM.map_update_smul, ← hcons0, smul_eq_mul, smul_eq_mul,
                     mul_neg]
                 · intro j
                   have htail : ∀ w, Fin.tail (Function.update y j.succ w) =
                       Function.update (Fin.tail y) j w := fun w => by
                     ext i
                     by_cases hi : i = j
                     · subst hi; simp [Fin.tail]
                     · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                           Function.update_of_ne hi]; rfl
                   have hcons : ∀ w, Fin.cons (arensMulCLM A (evalBidual A a) (y 0))
                       (Function.update (Fin.tail y) j w) =
                       Function.update (Fin.cons (arensMulCLM A (evalBidual A a) (y 0)) (Fin.tail y))
                         j.succ w := fun w => by
                     ext i; refine Fin.cases ?_ ?_ i
                     · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
                     · intro l
                       by_cases hl : l = j
                       · subst hl; simp
                       · simp [Function.update_of_ne hl,
                           Function.update_of_ne (fun h => hl (Fin.succ_injective _ h))]
                   simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail, hcons,
                     Φ.toCMM.map_update_smul, smul_eq_mul, mul_neg] } :
              MultilinearMap ℂ (fun _ : Fin (m + 1) => Bidual A) ℂ)
            (‖Φ.toCMM‖ * ‖arensMulCLM A (evalBidual A a)‖)
            (fun y => by
              change ‖- Φ.toCMM (Fin.cons (arensMulCLM A (evalBidual A a) (y 0)) (Fin.tail y))‖ ≤ _
              rw [norm_neg, Fin.prod_univ_succ]
              have hle := Φ.toCMM.le_opNorm (Fin.cons (arensMulCLM A (evalBidual A a) (y 0)) (Fin.tail y))
              rw [Fin.prod_univ_succ] at hle
              simp only [Fin.cons_zero, Fin.cons_succ] at hle
              have hmul_le := (arensMulCLM A (evalBidual A a)).le_opNorm (y 0)
              calc ‖Φ.toCMM (Fin.cons (arensMulCLM A (evalBidual A a) (y 0)) (Fin.tail y))‖
                  ≤ ‖Φ.toCMM‖ * (‖arensMulCLM A (evalBidual A a) (y 0)‖ * ∏ j : Fin m, ‖y j.succ‖) := hle
                _ ≤ ‖Φ.toCMM‖ * ((‖arensMulCLM A (evalBidual A a)‖ * ‖y 0‖) * ∏ j : Fin m, ‖y j.succ‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hmul_le (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
                      (norm_nonneg _)
                _ = ‖Φ.toCMM‖ * ‖arensMulCLM A (evalBidual A a)‖ * (‖y 0‖ * ∏ j : Fin m, ‖y j.succ‖) := by
                    ring) : Cochain (Bidual A) (m + 1))
        let Ψ₃ : Cochain (Bidual A) (m + 1) :=
          - (hochschildDiff (arensMulCLM A) (0 : StrongDual ℂ (Bidual A)) (extChar χR) m
              (Φ.toCMM.curryLeft (evalBidual A a) : Cochain (Bidual A) m))
        have heq : ((hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) (m + 1) Φ).toCMM.curryLeft
            (evalBidual A a) : Cochain (Bidual A) (m + 1)) = Ψ₁ + Ψ₂ + Ψ₃ := by
          refine ContinuousMultilinearMap.ext (fun y => ?_)
          change extChar χL (evalBidual A a) *
                Φ.toCMM (Fin.tail (Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y)) +
              ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i.1 + 1) *
                Φ.toCMM (mergeVec (arensMulCLM A) i (Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y)) +
              (-1 : ℂ) ^ (m + 2) *
                Φ.toCMM (Fin.init (Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y)) *
                extChar χR (Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y (Fin.last (m + 1))) =
            χL.toCLM a * Φ.toCMM y +
              (- Φ.toCMM (Fin.cons (arensMulCLM A (evalBidual A a) (y 0)) (Fin.tail y))) +
              - (0 * Φ.toCMM (Fin.cons (evalBidual A a) (Fin.tail y)) +
                ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 1) *
                  Φ.toCMM (Fin.cons (evalBidual A a) (mergeVec (arensMulCLM A) j y)) +
                (-1 : ℂ) ^ (m + 1) * Φ.toCMM (Fin.cons (evalBidual A a) (Fin.init y)) *
                  extChar χR (y (Fin.last m)))
          rw [Fin.sum_univ_succ, Fin.tail_cons]
          have hm0 : mergeVec (arensMulCLM A) 0 (Fin.cons (evalBidual A a) y) =
              Fin.cons (arensMulCLM A (evalBidual A a) (y 0)) (Fin.tail y) := by
            ext k; refine Fin.cases (by simp [mergeVec]) (fun i => by simp [mergeVec, Fin.tail]) k
          have hms : ∀ j : Fin m, mergeVec (arensMulCLM A) j.succ (Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y) =
              Fin.cons (α := fun _ => Bidual A) (evalBidual A a) (mergeVec (arensMulCLM A) j y) := by
            intro j; ext k; refine Fin.cases (by simp [mergeVec]) (fun i => by
              simp only [mergeVec, Fin.cons_succ, Fin.val_succ, Nat.add_right_cancel_iff]
              split_ifs <;> try (exfalso; omega)
              · change Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y i.castSucc.succ = y i.castSucc; simp
              · change arensMulCLM A (Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y j.castSucc.succ)
                    (Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y j.succ.succ) =
                  arensMulCLM A (y j.castSucc) (y j.succ); simp
              · rfl) k
          have hinit : Fin.init (Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y) =
              Fin.cons (α := fun _ => Bidual A) (evalBidual A a) (Fin.init y) := by
            ext k; refine Fin.cases rfl (fun i => rfl) k
          have hsum : ∑ j : Fin m, (-1 : ℂ) ^ (j.succ.1 + 1) *
                Φ.toCMM (Fin.cons (evalBidual A a) (mergeVec (arensMulCLM A) j y)) =
              - ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 1) *
                Φ.toCMM (Fin.cons (evalBidual A a) (mergeVec (arensMulCLM A) j y)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Fin.val_succ, pow_succ]; ring
          simp_rw [hm0, hms, hinit]
          rw [hsum]
          have hpow : (-1 : ℂ) ^ (m + 2) = - (-1 : ℂ) ^ (m + 1) := by rw [pow_succ]; ring
          have hlast : Fin.cons (α := fun _ => Bidual A) (evalBidual A a) y (Fin.last (m + 1)) =
              y (Fin.last m) := rfl
          have hL : extChar χL (evalBidual A a) = χL.toCLM a := rfl
          rw [hpow, hlast, hL]
          simp only [Fin.val_zero]
          ring
        rw [heq]
        have hΨ₁ : Ψ₁ ∈ normalCochains A (m + 1) := (normalCochains A (m + 1)).smul_mem _ hΦ
        have hΨ₂ : Ψ₂ ∈ normalCochains A (m + 1) := by
          refine ⟨fun y' => ?_, fun b => ?_⟩
          · rcases hΦ.1 y' with ⟨ψ, hψ⟩
            refine ⟨- leftDualAct ψ a, fun G => ?_⟩
            change - Φ.toCMM (Fin.cons (arensMulCLM A (evalBidual A a) G)
                (Fin.tail (Fin.cons G y' : Fin (m + 1) → Bidual A))) =
              G.toDual (- leftDualAct ψ a)
            rw [Fin.tail_cons, hψ, map_neg]
            rfl
          · have hc : (Ψ₂.toCMM.curryLeft (evalBidual A b) : Cochain (Bidual A) m) =
                - (Φ.toCMM.curryLeft (evalBidual A (a * b)) : Cochain (Bidual A) m) := by
              change (ContinuousMultilinearMap.curryLeft _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
                - (ContinuousMultilinearMap.curryLeft _ _ : ContinuousMultilinearMap ℂ _ ℂ)
              ext y'
              change - Φ.toCMM (Fin.cons (arensMulCLM A (evalBidual A a) (evalBidual A b))
                  (Fin.tail (Fin.cons (evalBidual A b) y' : Fin (m + 1) → Bidual A))) =
                - Φ.toCMM (Fin.cons (evalBidual A (a * b)) y')
              rw [Fin.tail_cons, evalBidual_mul]
            rw [hc]
            exact (normalCochains A m).neg_mem (hΦ.2 (a * b))
        have hΨ₃ : Ψ₃ ∈ normalCochains A (m + 1) := by
          let zeroChar : ContinuousChar A := ⟨0, fun _ _ => by simp⟩
          have h0 : extChar zeroChar = (0 : StrongDual ℂ (Bidual A)) := by
            ext F; change F.toDual 0 = 0; simp
          have h := hochschildDiff_isWeakStarCont zeroChar χR (hΦ.2 a)
          rw [h0] at h
          exact (normalCochains A (m + 1)).neg_mem h
        exact (normalCochains A (m + 1)).add_mem ((normalCochains A (m + 1)).add_mem hΨ₁ hΨ₂) hΨ₃

private lemma hochschildDiff_extCochain {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) (φ : Cochain A n) :
    hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n (extCochain A n φ) =
      extCochain A (n + 1) (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n φ) := by
  refine eq_of_isWeakStarCont_restrict_eq
    (hochschildDiff_isWeakStarCont χL χR (extCochain_isWeakStarCont n φ))
    (extCochain_isWeakStarCont (n + 1) _) ?_
  rw [restrictCochain_hochschildDiff, restrictCochain_extCochain, restrictCochain_extCochain]

/-! ### Section 6: Assemble Parts 3, 4, 5 -/

private theorem main_proof
    (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [CStarRing A] [CompleteSpace A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM (n + 1)).comp
      (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n) = 0 ∧
    (hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) (n + 1)).comp
      (hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n) = 0 ∧
    (∀ Φ : HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n,
      restrictCochain A n Φ.1 ∈ HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n) ∧
    (∃ (ι : HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ]
            HochschildCohomology (arensMulCLM A) (extChar χL) (extChar χR) n)
       (ρ : HochschildCohomology (arensMulCLM A) (extChar χL) (extChar χR) n →ₗ[ℂ]
            HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n),
      (∀ (Φ : HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n)
         (h : restrictCochain A n Φ.1 ∈ HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n),
        ρ (Submodule.Quotient.mk Φ) = Submodule.Quotient.mk ⟨restrictCochain A n Φ.1, h⟩) ∧
      (∀ c, ρ (ι c) = c)) ∧
    (∃ e : HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n ≃ₗ[ℂ]
           NormalHochschildCohomology A χL χR n,
      ∀ (Φ : NormalCocycles A χL χR n)
        (h : restrictCochain A n Φ.1 ∈ HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n),
        e.symm (Submodule.Quotient.mk Φ) = Submodule.Quotient.mk ⟨restrictCochain A n Φ.1, h⟩) := by
  have hres_cocycle : ∀ Φ : HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n,
      restrictCochain A n Φ.1 ∈ HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n := by
    intro Φ
    rw [HochschildCocycles, LinearMap.mem_ker, ← restrictCochain_hochschildDiff]
    have hΦ : hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n Φ.1 = 0 := Φ.2
    rw [hΦ, map_zero]
  have hext_cocycle : ∀ φ : HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n,
      extCochain A n φ.1 ∈ HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n := by
    intro φ
    rw [HochschildCocycles, LinearMap.mem_ker, hochschildDiff_extCochain]
    have hφ : hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n φ.1 = 0 := φ.2
    rw [hφ, map_zero]
  -- Linear maps on cocycles
  let resZ : HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n →ₗ[ℂ]
      HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n :=
    { toFun := fun Φ => ⟨restrictCochain A n Φ.1, hres_cocycle Φ⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let extZ : HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ]
      HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n :=
    { toFun := fun φ => ⟨extCochain A n φ.1, hext_cocycle φ⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let extNZ : HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ] NormalCocycles A χL χR n :=
    { toFun := fun φ => ⟨extCochain A n φ.1, ⟨hext_cocycle φ, extCochain_isWeakStarCont n φ.1⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let resNZ : NormalCocycles A χL χR n →ₗ[ℂ]
      HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n :=
    { toFun := fun Φ => ⟨restrictCochain A n Φ.1, hres_cocycle ⟨Φ.1, Φ.2.1⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  -- Induced maps on cohomology
  let ρ : HochschildCohomology (arensMulCLM A) (extChar χL) (extChar χR) n →ₗ[ℂ]
      HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n :=
    Submodule.mapQ _ _ resZ (by
      cases n with
      | zero => simp [HochschildCoboundaries]
      | succ m =>
        intro Φ hΦ
        rcases hΦ with ⟨Ψ, hΨ⟩
        refine ⟨restrictCochain A m Ψ, ?_⟩
        change hochschildDiff (mulCLM A) χL.toCLM χR.toCLM m (restrictCochain A m Ψ) =
          restrictCochain A (m + 1) Φ.1
        rw [← restrictCochain_hochschildDiff, hΨ]; rfl)
  let ι : HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ]
      HochschildCohomology (arensMulCLM A) (extChar χL) (extChar χR) n :=
    Submodule.mapQ _ _ extZ (by
      cases n with
      | zero => simp [HochschildCoboundaries]
      | succ m =>
        intro φ hφ
        rcases hφ with ⟨ψ, hψ⟩
        refine ⟨extCochain A m ψ, ?_⟩
        change hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) m (extCochain A m ψ) =
          extCochain A (m + 1) φ.1
        rw [hochschildDiff_extCochain, hψ]; rfl)
  let eFun : HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ]
      NormalHochschildCohomology A χL χR n :=
    Submodule.mapQ _ _ extNZ (by
      cases n with
      | zero => simp [HochschildCoboundaries, NormalCoboundaries]
      | succ m =>
        intro φ hφ
        rcases hφ with ⟨ψ, hψ⟩
        refine ⟨extCochain A m ψ, extCochain_isWeakStarCont m ψ, ?_⟩
        change hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) m (extCochain A m ψ) =
          extCochain A (m + 1) φ.1
        rw [hochschildDiff_extCochain, hψ]; rfl)
  let eInv : NormalHochschildCohomology A χL χR n →ₗ[ℂ]
      HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n :=
    Submodule.mapQ _ _ resNZ (by
      cases n with
      | zero => simp [HochschildCoboundaries, NormalCoboundaries]
      | succ m =>
        intro Φ hΦ
        rcases hΦ with ⟨Ψ, _, hΨ⟩
        refine ⟨restrictCochain A m Ψ, ?_⟩
        change hochschildDiff (mulCLM A) χL.toCLM χR.toCLM m (restrictCochain A m Ψ) =
          restrictCochain A (m + 1) Φ.1
        rw [← restrictCochain_hochschildDiff, hΨ]; rfl)
  refine ⟨hochschildDiff_comp_self (mulCLM A) χL.toCLM χR.toCLM
      (fun a b c => mul_assoc a b c) χL.map_mul' χR.map_mul' n,
    hochschildDiff_comp_self (arensMulCLM A) (extChar χL) (extChar χR)
      arensMul_assoc (extChar_arensMul χL) (extChar_arensMul χR) n,
    hres_cocycle,
    ⟨ι, ρ, fun Φ h => rfl, fun c => by
      induction c using Submodule.Quotient.induction_on with | _ φ =>
      change Submodule.Quotient.mk ⟨restrictCochain A n (extCochain A n φ.1), _⟩ =
        Submodule.Quotient.mk φ
      congr 1
      exact Subtype.ext (restrictCochain_extCochain n φ.1)⟩,
    ⟨LinearEquiv.ofLinearMap eFun eInv
      (by
        ext Φ
        change Submodule.Quotient.mk ⟨extCochain A n (restrictCochain A n Φ.1), _⟩ =
          Submodule.Quotient.mk Φ
        congr 1
        exact Subtype.ext (extCochain_restrictCochain Φ.2.2))
      (by
        ext φ
        change Submodule.Quotient.mk ⟨restrictCochain A n (extCochain A n φ.1), _⟩ =
          Submodule.Quotient.mk φ
        congr 1
        exact Subtype.ext (restrictCochain_extCochain n φ.1)),
      fun Φ h => rfl⟩⟩

end

end OMA.P_mo_320362

theorem OMA.solution : type_of% @OMA.S_mo_320362.main :=
  fun A _ _ _ _ _ χL χR n => OMA.P_mo_320362.main_proof A χL χR n
