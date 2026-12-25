import OMAStatements.S_mo_233594

open OMA.S_mo_233594

namespace OMA.P_mo_233594

universe u

/-! ### Helper lemmas on coface and codegeneracy maps -/

lemma coface_val (q : ℕ) (i : Fin (q + 2)) (k : Fin (q + 1)) :
    (coface q i k).val = if k.val < i.val then k.val else k.val + 1 := by
  change (i.succAbove k).val = _
  unfold Fin.succAbove
  by_cases h : k.val < i.val
  · have hlt : k.castSucc < i := Fin.lt_def.mpr (by simpa using h)
    simp [hlt, h]
  · have hnlt : ¬ k.castSucc < i := fun hc => h (by simpa [Fin.lt_def] using hc)
    simp [hnlt, h]

lemma codegen_val (q : ℕ) (i : Fin (q + 1)) (k : Fin (q + 2)) :
    (codegen q i k).val = if k.val ≤ i.val then k.val else k.val - 1 := by
  change (if h : k.val ≤ i.val then (⟨k.val, _⟩ : Fin (q + 1)) else ⟨k.val - 1, _⟩).val = _
  split_ifs <;> rfl

lemma cg_cf_lt {q : ℕ} {i : Fin (q + 3)} {j : Fin (q + 2)} (hij : i.val < j.val) :
    (codegen (q + 1) j).comp (coface (q + 1) i) =
      (coface q ⟨i.val, by omega⟩).comp (codegen q ⟨j.val - 1, by omega⟩) := by
  ext k
  change (codegen (q + 1) j (coface (q + 1) i k)).val =
    (coface q ⟨i.val, by omega⟩ (codegen q ⟨j.val - 1, by omega⟩ k)).val
  simp only [codegen_val, coface_val]
  split_ifs <;> omega

lemma cg_cf_left {q : ℕ} (j : Fin (q + 1)) :
    (codegen q j).comp (coface q j.castSucc) = OrderHom.id := by
  ext k
  change (codegen q j (coface q j.castSucc k)).val = k.val
  simp only [codegen_val, coface_val, Fin.val_castSucc]
  split_ifs <;> omega

lemma cg_cf_right {q : ℕ} (j : Fin (q + 1)) :
    (codegen q j).comp (coface q j.succ) = OrderHom.id := by
  ext k
  change (codegen q j (coface q j.succ k)).val = k.val
  simp only [codegen_val, coface_val, Fin.val_succ]
  split_ifs <;> omega

lemma cg_cf_gt {q : ℕ} {i : Fin (q + 3)} {j : Fin (q + 2)} (hij : j.val + 1 < i.val) :
    (codegen (q + 1) j).comp (coface (q + 1) i) =
      (coface q ⟨i.val - 1, by omega⟩).comp (codegen q ⟨j.val, by omega⟩) := by
  ext k
  change (codegen (q + 1) j (coface (q + 1) i k)).val =
    (coface q ⟨i.val - 1, by omega⟩ (codegen q ⟨j.val, by omega⟩ k)).val
  simp only [codegen_val, coface_val]
  split_ifs <;> omega

lemma cg_cg {q : ℕ} {i j : Fin (q + 1)} (hij : i.val ≤ j.val) :
    (codegen q i).comp (codegen (q + 1) j.succ) =
      (codegen q j).comp (codegen (q + 1) i.castSucc) := by
  ext k
  change (codegen q i (codegen (q + 1) j.succ k)).val =
    (codegen q j (codegen (q + 1) i.castSucc k)).val
  simp only [codegen_val, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

lemma cf_cf_lt {q : ℕ} {i : Fin (q + 2)} {j : Fin (q + 3)} (hij : i.val < j.val) :
    (coface (q + 1) j).comp (coface q i) =
      (coface (q + 1) i.castSucc).comp (coface q (j.pred (by intro h; simp [h] at hij))) := by
  ext k
  change (coface (q + 1) j (coface q i k)).val =
    (coface (q + 1) i.castSucc (coface q (j.pred (by intro h; simp [h] at hij)) k)).val
  simp only [coface_val, Fin.val_castSucc, Fin.val_pred]
  split_ifs <;> omega

lemma not_strictMono_adj {r q : ℕ} (f : Fin (r + 2) →o Fin (q + 1)) (hf : ¬ StrictMono f) :
    ∃ j : Fin (r + 1), f j.castSucc = f j.succ := by
  by_contra h
  push Not at h
  apply hf
  intro a b hab
  have hstep : ∀ k : ℕ, (hk : k < r + 1) → f ⟨k, by omega⟩ < f ⟨k + 1, by omega⟩ := by
    intro k hk
    exact lt_of_le_of_ne (f.monotone (by simp [Fin.le_def])) (h ⟨k, hk⟩)
  have hind : ∀ d : ℕ, (hd : a.val + d + 1 < r + 2) → f a < f ⟨a.val + d + 1, hd⟩ := by
    intro d
    induction d with
    | zero => intro hd; exact hstep a.val (by omega)
    | succ d ih => intro hd; exact lt_trans (ih (by omega)) (hstep (a.val + d + 1) (by omega))
  have hb : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := by ext; simp; omega
  rw [hb]
  exact hind (b.val - a.val - 1) (by omega)

lemma factor_codegen {r q : ℕ} (f : Fin (r + 2) →o Fin (q + 1)) (j : Fin (r + 1))
    (hj : f j.castSucc = f j.succ) :
    f = (f.comp (coface r j.castSucc)).comp (codegen r j) := by
  ext k
  change (f k).val = (f (coface r j.castSucc (codegen r j k))).val
  by_cases hk : k.val < j.val
  · have h1 : coface r j.castSucc (codegen r j k) = k := by
      ext; simp only [coface_val, codegen_val, Fin.val_castSucc]; split_ifs <;> omega
    rw [h1]
  · by_cases hkeq : k.val = j.val
    · have h1 : coface r j.castSucc (codegen r j k) = j.succ := by
        ext; simp only [coface_val, codegen_val, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
      have h2 : k = j.castSucc := Fin.ext (by simp [hkeq])
      rw [h1, h2, hj]
    · have h1 : coface r j.castSucc (codegen r j k) = k := by
        ext; simp only [coface_val, codegen_val, Fin.val_castSucc]; split_ifs <;> omega
      rw [h1]

lemma not_strictMono_codegen (q : ℕ) (j : Fin (q + 1)) : ¬ StrictMono (codegen q j) := by
  intro hsm
  have hlt : j.castSucc < j.succ := by simp [Fin.lt_def]
  have hne := ne_of_lt (hsm hlt)
  apply hne
  ext; simp only [codegen_val, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega

/-! ### Helper lemmas on `SimplicialChainComplex` -/

section SimplicialHelpers

variable {R : Type u} [CommRing R] (C : SimplicialChainComplex R)

lemma objCast_rfl (p q : ℕ) (x : C.obj p q) : C.objCast p rfl x = x := rfl

lemma objCast_trans (p : ℕ) {q₁ q₂ q₃ : ℕ} (h₁ : q₁ = q₂) (h₂ : q₂ = q₃) (x : C.obj p q₁) :
    C.objCast p h₂ (C.objCast p h₁ x) = C.objCast p (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma dv_cast (p : ℕ) {q₁ q₂ : ℕ} (h : q₁ = q₂) (x : C.obj (p + 1) q₁) :
    C.dv p q₂ (C.objCast (p + 1) h x) = C.objCast p h (C.dv p q₁ x) := by
  subst h; rfl

lemma dh_cast (p : ℕ) {q₁ q₂ : ℕ} (h : q₁ = q₂) (x : C.obj p (q₁ + 1)) :
    C.dh p q₂ (C.objCast p (congrArg (· + 1) h) x) = C.objCast p h (C.dh p q₁ x) := by
  subst h; rfl

lemma map_cast (p : ℕ) {m n₁ n₂ : ℕ} (h : n₁ = n₂) (f : Fin (m + 1) →o Fin (n₁ + 1))
    (x : C.obj p n₁) :
    C.map p f x = C.map p (h ▸ f) (C.objCast p h x) := by
  subst h; rfl

lemma face_degen_lt (p q : ℕ) {i : Fin (q + 3)} {j : Fin (q + 2)} (hij : i.val < j.val) :
    (C.face p (q + 1) i).comp (C.degen p (q + 1) j) =
      (C.degen p q ⟨j.val - 1, by omega⟩).comp (C.face p q ⟨i.val, by omega⟩) := by
  simp only [SimplicialChainComplex.face, SimplicialChainComplex.degen, ← C.map_comp]
  exact congrArg (C.map p) (cg_cf_lt hij)

lemma face_degen_left (p q : ℕ) (j : Fin (q + 1)) :
    (C.face p q j.castSucc).comp (C.degen p q j) = LinearMap.id := by
  simp only [SimplicialChainComplex.face, SimplicialChainComplex.degen, ← C.map_comp]
  rw [cg_cf_left, C.map_id]

lemma face_degen_right (p q : ℕ) (j : Fin (q + 1)) :
    (C.face p q j.succ).comp (C.degen p q j) = LinearMap.id := by
  simp only [SimplicialChainComplex.face, SimplicialChainComplex.degen, ← C.map_comp]
  rw [cg_cf_right, C.map_id]

lemma face_degen_gt (p q : ℕ) {i : Fin (q + 3)} {j : Fin (q + 2)} (hij : j.val + 1 < i.val) :
    (C.face p (q + 1) i).comp (C.degen p (q + 1) j) =
      (C.degen p q ⟨j.val, by omega⟩).comp (C.face p q ⟨i.val - 1, by omega⟩) := by
  simp only [SimplicialChainComplex.face, SimplicialChainComplex.degen, ← C.map_comp]
  exact congrArg (C.map p) (cg_cf_gt hij)

lemma degen_degen (p q : ℕ) {i j : Fin (q + 1)} (hij : i.val ≤ j.val) :
    (C.degen p (q + 1) j.succ).comp (C.degen p q i) =
      (C.degen p (q + 1) i.castSucc).comp (C.degen p q j) := by
  simp only [SimplicialChainComplex.degen, ← C.map_comp]
  exact congrArg (C.map p) (cg_cg hij)

lemma dh_comp_dh (p q : ℕ) : (C.dh p q).comp (C.dh p (q + 1)) = 0 := by
  ext x
  simp only [SimplicialChainComplex.dh, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, LinearMap.zero_apply]
  have hpush :
      ∑ j : Fin (q + 3), (-1 : R) ^ j.val •
        ∑ i : Fin (q + 2), (-1 : R) ^ i.val • C.face p q i (C.face p (q + 1) j x) =
      ∑ i : Fin (q + 2), ∑ j : Fin (q + 3),
        (-1 : R) ^ (i.val + j.val) • C.face p q i (C.face p (q + 1) j x) := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← pow_add]
  rw [hpush]
  have hsplit :
      ∑ i : Fin (q + 2), ∑ j : Fin (q + 3),
        (-1 : R) ^ (i.val + j.val) • C.face p q i (C.face p (q + 1) j x) =
      (∑ i : Fin (q + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 3) => i.val < j.val),
        (-1 : R) ^ (i.val + j.val) • C.face p q i (C.face p (q + 1) j x)) +
      (∑ i : Fin (q + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 3) => ¬ i.val < j.val),
        (-1 : R) ^ (i.val + j.val) • C.face p q i (C.face p (q + 1) j x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (q + 3) => i.val < j.val)]
  rw [hsplit, Finset.sum_sigma', Finset.sum_sigma']
  refine add_eq_zero_iff_eq_neg.mpr ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun s hs =>
      ⟨s.2.pred (by
        have hlt := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
        intro h; simp [h] at hlt),
       s.1.castSucc⟩)
    (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ h => ?_) (fun t ht => ?_) (fun s hs => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
      Fin.val_pred, Fin.val_castSucc] at hs ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs₁ hs₂
    have h1 := congrArg Sigma.fst h
    have h2 := congrArg Sigma.snd h
    simp only [Fin.ext_iff, Fin.val_pred, Fin.val_castSucc] at h1 h2
    exact Sigma.ext (Fin.ext h2) (heq_of_eq (Fin.ext (by omega)))
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ht
    have hle : t.2.val ≤ t.1.val := Nat.le_of_not_lt ht
    have hlt : t.2.val < q + 2 := Nat.lt_of_le_of_lt hle t.1.isLt
    refine ⟨⟨⟨t.2.val, hlt⟩, t.1.succ⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.val_succ]
      omega
    · exact Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext (by simp)))
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
    have hface : C.face p q s.1 (C.face p (q + 1) s.2 x) =
        C.face p q (s.2.pred (by intro h; simp [h] at hs)) (C.face p (q + 1) s.1.castSucc x) := by
      simp only [SimplicialChainComplex.face]
      have h1 := LinearMap.congr_fun (C.map_comp p (coface (q + 1) s.2) (coface q s.1)) x
      have h2 := LinearMap.congr_fun (C.map_comp p (coface (q + 1) s.1.castSucc)
        (coface q (s.2.pred (by intro h; simp [h] at hs)))) x
      simp only [LinearMap.comp_apply] at h1 h2
      rw [← h1, ← h2, cf_cf_lt hs]
    rw [hface]
    have hval : s.1.val + s.2.val =
        (s.2.pred (by intro h; simp [h] at hs)).val + s.1.castSucc.val + 1 := by
      simp only [Fin.val_pred, Fin.val_castSucc]; omega
    rw [hval, pow_succ, mul_neg_one, neg_smul]

lemma dv_dh (p q : ℕ) : (C.dv p q).comp (C.dh (p + 1) q) = (C.dh p q).comp (C.dv p (q + 1)) := by
  ext x
  simp only [SimplicialChainComplex.dh, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact LinearMap.congr_fun (C.dv_map p (coface q i)) x

lemma degen_mem_cast (p : ℕ) {q₁ q₂ : ℕ} (h : q₁ = q₂) {z : C.obj p q₁}
    (hz : z ∈ degenComponent C p q₁) : C.objCast p h z ∈ degenComponent C p q₂ := by
  subst h; exact hz

lemma degen_dv_mem (p q : ℕ) {z : C.obj (p + 1) q} (hz : z ∈ degenComponent C (p + 1) q) :
    C.dv p q z ∈ degenComponent C p q := by
  cases q with
  | zero =>
      have : z = 0 := hz
      subst this; simp
  | succ q' =>
      have hle : degenComponent C (p + 1) (q' + 1) ≤
          (degenComponent C p (q' + 1)).comap (C.dv p (q' + 1)) := by
        refine iSup_le fun i => ?_
        rintro _ ⟨y, rfl⟩
        change C.dv p (q' + 1) (C.degen (p + 1) q' i y) ∈ degenComponent C p (q' + 1)
        have h := LinearMap.congr_fun (C.dv_map p (codegen q' i)) y
        change C.dv p (q' + 1) (C.degen (p + 1) q' i y) =
          C.degen p q' i (C.dv p q' y) at h
        rw [h]
        exact Submodule.mem_iSup_of_mem i ⟨C.dv p q' y, rfl⟩
      exact hle hz

/-! ### Part 1 & 2: Exact chain isomorphisms `Tot2Fat ≅ Tot1Fat` and `Tot2Norm ≅ Tot1Norm` -/

def idSimplex (r : ℕ) : SimplexBasis r r := ⟨OrderHom.id, strictMono_id⟩

def tot2Single {n : ℕ} (p : Fin (n + 1)) : C.obj p.val (n - p.val) →ₗ[R] Tot2Obj C n where
  toFun x p' := if h : p' = p then h ▸ x else 0
  map_add' x y := by
    funext p'; by_cases h : p' = p
    · subst h; simp
    · simp only [dif_neg h, Pi.add_apply, add_zero]
  map_smul' r x := by
    funext p'; by_cases h : p' = p
    · subst h; simp
    · simp only [dif_neg h, Pi.smul_apply, smul_zero, RingHom.id_apply]

lemma tot2Single_apply_self {n : ℕ} (p : Fin (n + 1)) (x : C.obj p.val (n - p.val)) :
    tot2Single C p x p = x := by
  simp [tot2Single]

lemma tot2Single_apply_ne {n : ℕ} {p p' : Fin (n + 1)} (h : p' ≠ p)
    (x : C.obj p.val (n - p.val)) : tot2Single C p x p' = 0 := by
  simp [tot2Single, h]

lemma tot2Single_mem_degen {n : ℕ} (p : Fin (n + 1)) {x : C.obj p.val (n - p.val)}
    (hx : x ∈ degenComponent C p.val (n - p.val)) :
    tot2Single C p x ∈ DegenSubmodule C n := by
  intro p'
  by_cases h : p' = p
  · subst h; rw [tot2Single_apply_self]; exact hx
  · rw [tot2Single_apply_ne C h]; exact Submodule.zero_mem _

def toPreTot1 (n : ℕ) : Tot2Obj C n →ₗ[R] PreTot1Obj C n :=
  ∑ p : Fin (n + 1),
    (pureTensor C (n - p.val) p.val (n - p.val)
      (Nat.add_sub_cancel' (Nat.le_of_lt_succ p.isLt)) (idSimplex (n - p.val))).comp
      (LinearMap.proj p)

def fromPreTot1 (n : ℕ) : PreTot1Obj C n →ₗ[R] Tot2Obj C n :=
  DFinsupp.lsum R fun idx =>
    (tot2Single C ⟨idx.p, by have := idx.hpr; omega⟩).comp
      ((C.objCast idx.p (show idx.r = n - idx.p by have := idx.hpr; omega)).toLinearMap.comp
        (C.map idx.p idx.σ.1))

lemma fromPreTot1_pure {n q p r : ℕ} (hpr : p + r = n) (σ : SimplexBasis r q) (x : C.obj p q) :
    fromPreTot1 C n (pureTensor C q p r hpr σ x) =
      tot2Single C ⟨p, by omega⟩ (C.objCast p (by dsimp; omega) (C.map p σ.1 x)) := by
  simp [fromPreTot1, pureTensor]

lemma fromPreTot1_comp_toPreTot1 (n : ℕ) (x : Tot2Obj C n) :
    fromPreTot1 C n (toPreTot1 C n x) = x := by
  funext p'
  simp only [toPreTot1, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sum, fromPreTot1_pure, idSimplex, C.map_id, LinearMap.id_apply, objCast_rfl]
  rw [Finset.sum_apply, Finset.sum_eq_single p']
  · simp [tot2Single]
  · intro p _ hp
    simp [tot2Single, hp.symm]
  · intro hp'; exact absurd (Finset.mem_univ p') hp'

lemma fromPreTot1_comm (n : ℕ) :
    (tot2Diff C n).comp (fromPreTot1 C (n + 1)) = (fromPreTot1 C n).comp (preTot1Diff C n) := by
  refine DFinsupp.lhom_ext' fun idx => LinearMap.ext fun x => ?_
  rcases idx with ⟨q, p, r, hpr, σ⟩
  change tot2Diff C n (fromPreTot1 C (n + 1) (pureTensor C q p r hpr σ x)) =
    fromPreTot1 C n (preTot1Dv C n (pureTensor C q p r hpr σ x) +
      preTot1Dh C n (pureTensor C q p r hpr σ x))
  rw [fromPreTot1_pure, map_add]
  have hdv_eq :
      (fun p' : Fin (n + 1) =>
        C.dv p'.val (n - p'.val)
          (C.objCast (p'.val + 1) (Nat.succ_sub_succ n p'.val)
            (tot2Single C ⟨p, by omega⟩
              (C.objCast p (by dsimp; omega) (C.map p σ.1 x)) p'.succ))) =
      fromPreTot1 C n (preTot1Dv C n (pureTensor C q p r hpr σ x)) := by
    cases p with
    | zero =>
        have hzero : preTot1Dv C n (pureTensor C q 0 r hpr σ x) = 0 := by
          simp [preTot1Dv, pureTensor]
        rw [hzero, map_zero]
        funext p'
        have hne : p'.succ ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        rw [tot2Single_apply_ne C hne, map_zero, map_zero, Pi.zero_apply]
    | succ p₀ =>
        have hdvS : preTot1Dv C n (pureTensor C q (p₀ + 1) r hpr σ x) =
            pureTensor C q p₀ r (by omega) σ (C.dv p₀ q x) := by
          simp [preTot1Dv, pureTensor]
        rw [hdvS, fromPreTot1_pure]
        funext p'
        by_cases hp' : p' = ⟨p₀, by omega⟩
        · subst hp'
          have h1 : (tot2Single C ⟨p₀ + 1, by omega⟩ (C.objCast (p₀ + 1) (by dsimp; omega) (C.map (p₀ + 1) σ.1 x)))
              (⟨p₀, by omega⟩ : Fin (n + 1)).succ =
              C.objCast (p₀ + 1) (by dsimp; omega) (C.map (p₀ + 1) σ.1 x) :=
            tot2Single_apply_self C ⟨p₀ + 1, by omega⟩ _
          rw [h1, tot2Single_apply_self, objCast_trans, dv_cast]
          congr 1
          exact LinearMap.congr_fun (C.dv_map p₀ σ.1) x
        · have hne : p'.succ ≠ ⟨p₀ + 1, by omega⟩ := by
            intro h; apply hp'; ext; have := congrArg Fin.val h; simp at this; exact this
          rw [tot2Single_apply_ne C hne, tot2Single_apply_ne C hp', map_zero, map_zero]
  have hdh_eq :
      (fun p' : Fin (n + 1) =>
        (-1 : R) ^ p'.val • C.dh p'.val (n - p'.val)
          (C.objCast p'.val (Nat.sub_add_comm (Nat.le_of_lt_succ p'.isLt))
            (tot2Single C ⟨p, by omega⟩
              (C.objCast p (by dsimp; omega) (C.map p σ.1 x)) p'.castSucc))) =
      fromPreTot1 C n (preTot1Dh C n (pureTensor C q p r hpr σ x)) := by
    cases r with
    | zero =>
        have hzero : preTot1Dh C n (pureTensor C q p 0 hpr σ x) = 0 := by
          simp [preTot1Dh, pureTensor]
        rw [hzero, map_zero]
        funext p'
        have hne : p'.castSucc ≠ ⟨p, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [tot2Single_apply_ne C hne, map_zero, map_zero, smul_zero, Pi.zero_apply]
    | succ r₀ =>
        have hdhS : preTot1Dh C n (pureTensor C q p (r₀ + 1) hpr σ x) =
            (-1 : R) ^ p • ∑ a : Fin (r₀ + 2), (-1 : R) ^ a.val •
              pureTensor C q p r₀ (by omega)
                ⟨σ.1.comp (coface r₀ a), σ.2.comp a.strictMono_succAbove⟩ x := by
          simp [preTot1Dh, pureTensor]
        rw [hdhS, map_smul, map_sum]
        simp_rw [map_smul, fromPreTot1_pure]
        funext p'
        by_cases hp' : p' = ⟨p, by omega⟩
        · subst hp'
          have h1 : (tot2Single C ⟨p, by omega⟩ (C.objCast p (by dsimp; omega) (C.map p σ.1 x)))
              (⟨p, by omega⟩ : Fin (n + 1)).castSucc =
              C.objCast p (by dsimp; omega) (C.map p σ.1 x) :=
            tot2Single_apply_self C ⟨p, by omega⟩ _
          rw [h1, objCast_trans]
          have hr : r₀ = n - p := by omega
          have hsum :
              ((-1 : R) ^ p • ∑ a : Fin (r₀ + 2), (-1 : R) ^ a.val •
                tot2Single C ⟨p, by omega⟩
                  (C.objCast p hr (C.map p (σ.1.comp (coface r₀ a)) x))) ⟨p, by omega⟩ =
              (-1 : R) ^ p • ∑ a : Fin (r₀ + 2), (-1 : R) ^ a.val •
                C.objCast p hr (C.map p (σ.1.comp (coface r₀ a)) x) := by
            simp [Pi.smul_apply, Finset.sum_apply, tot2Single]
          rw [hsum]
          congr 1
          have hcast_eq :
              C.dh p (n - p) (C.objCast p (congrArg (· + 1) hr) (C.map p σ.1 x)) =
                C.objCast p hr (C.dh p r₀ (C.map p σ.1 x)) :=
            dh_cast C p hr (C.map p σ.1 x)
          rw [show (C.objCast p _ (C.map p σ.1 x)) =
              C.objCast p (congrArg (· + 1) hr) (C.map p σ.1 x) from rfl, hcast_eq]
          simp only [SimplicialChainComplex.dh, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul, SimplicialChainComplex.face]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 2
          exact (LinearMap.congr_fun (C.map_comp p σ.1 (coface r₀ a)) x).symm
        · have hne : p'.castSucc ≠ ⟨p, by omega⟩ := by
            intro h; apply hp'; ext; have := congrArg Fin.val h; simp at this; exact this
          rw [tot2Single_apply_ne C hne, map_zero, map_zero, smul_zero]
          simp [Pi.smul_apply, Finset.sum_apply, tot2Single, hp']
  funext p'
  have h1 := congrFun hdv_eq p'
  have h2 := congrFun hdh_eq p'
  change C.dv p'.val (n - p'.val)
        (C.objCast (p'.val + 1) (Nat.succ_sub_succ n p'.val)
          (tot2Single C ⟨p, by omega⟩ (C.objCast p (by dsimp; omega) (C.map p σ.1 x)) p'.succ)) +
      (-1 : R) ^ p'.val • C.dh p'.val (n - p'.val)
        (C.objCast p'.val (Nat.sub_add_comm (Nat.le_of_lt_succ p'.isLt))
          (tot2Single C ⟨p, by omega⟩ (C.objCast p (by dsimp; omega) (C.map p σ.1 x)) p'.castSucc)) =
    fromPreTot1 C n (preTot1Dv C n (pureTensor C q p r hpr σ x)) p' +
      fromPreTot1 C n (preTot1Dh C n (pureTensor C q p r hpr σ x)) p'
  rw [h1, h2]

lemma fromPreTot1_kills_fat (n : ℕ) : FatCoendRel C n ≤ LinearMap.ker (fromPreTot1 C n) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q', q, p, r, hpr, α, hα, σ, x, rfl⟩
  change fromPreTot1 C n (pureTensor C q' p r hpr σ (C.map p α x) -
    pureTensor C q p r hpr ⟨α.comp σ.1, hα.comp σ.2⟩ x) = 0
  rw [map_sub, fromPreTot1_pure, fromPreTot1_pure]
  have h := LinearMap.congr_fun (C.map_comp p α σ.1) x
  simp only [LinearMap.comp_apply] at h
  rw [h, sub_self]

lemma toPreTot1_fromPreTot1_sub_mem_fat (n : ℕ) (z : PreTot1Obj C n) :
    toPreTot1 C n (fromPreTot1 C n z) - z ∈ FatCoendRel C n := by
  have hle : (⊤ : Submodule R (PreTot1Obj C n)) ≤
      (FatCoendRel C n).comap ((toPreTot1 C n).comp (fromPreTot1 C n) - LinearMap.id) := by
    intro w _
    induction w using DFinsupp.induction with
    | h0 => simp
    | ha idx x w _ _ ih =>
        have h1 : toPreTot1 C n (fromPreTot1 C n (pureTensor C idx.q idx.p idx.r idx.hpr idx.σ x)) -
            pureTensor C idx.q idx.p idx.r idx.hpr idx.σ x ∈ FatCoendRel C n := by
          rcases idx with ⟨q, p, r, hpr, σ⟩
          change toPreTot1 C n (fromPreTot1 C n (pureTensor C q p r hpr σ x)) -
            pureTensor C q p r hpr σ x ∈ FatCoendRel C n
          rw [fromPreTot1_pure]
          have heval : toPreTot1 C n
              (tot2Single C ⟨p, by omega⟩ (C.objCast p (by dsimp; omega) (C.map p σ.1 x))) =
              pureTensor C r p r hpr (idSimplex r) (C.map p σ.1 x) := by
            simp only [toPreTot1, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
            rw [Finset.sum_eq_single ⟨p, by omega⟩]
            · rw [tot2Single_apply_self]
              have hr : n - p = r := by omega
              cases hr
              rfl
            · intro p' _ hp'
              rw [tot2Single_apply_ne C hp', map_zero]
            · intro hp; exact absurd (Finset.mem_univ _) hp
          rw [heval]
          exact Submodule.subset_span ⟨r, q, p, r, hpr, σ.1, σ.2, idSimplex r, x, rfl⟩
        exact Submodule.add_mem _ h1 (ih trivial)
  exact hle trivial

noncomputable def chainIsoFromBij {X Y : ChainComplex R} (φ : ChainMap X Y)
    (hbij : ∀ n, Function.Bijective (φ.f n)) : ChainIso X Y :=
  let e : ∀ n, X.obj n ≃ₗ[R] Y.obj n := fun n => LinearEquiv.ofBijective (φ.f n) (hbij n)
  { toFun := φ
    invFun :=
      { f := fun n => (e n).symm.toLinearMap
        comm := fun n => LinearMap.ext fun y => by
          apply (e n).injective
          change φ.f n (X.d n ((e (n + 1)).symm y)) = φ.f n ((e n).symm (Y.d n y))
          have h1 : φ.f n ((e n).symm (Y.d n y)) = Y.d n y := (e n).apply_symm_apply _
          have h2 : φ.f n (X.d n ((e (n + 1)).symm y)) = Y.d n (φ.f (n + 1) ((e (n + 1)).symm y)) :=
            (LinearMap.congr_fun (φ.comm n) _).symm
          have h3 : φ.f (n + 1) ((e (n + 1)).symm y) = y := (e (n + 1)).apply_symm_apply _
          rw [h1, h2, h3] }
    left_inv := fun n x => (e n).symm_apply_apply x
    right_inv := fun n y => (e n).apply_symm_apply y }

noncomputable def fatIso : ChainIso (Tot1Fat C) (Tot2Fat C) :=
  chainIsoFromBij
    { f := fun n => Submodule.liftQ (FatCoendRel C n) (fromPreTot1 C n) (fromPreTot1_kills_fat C n)
      comm := fun n => Submodule.linearMap_qext _ (fromPreTot1_comm C n) }
    (fun n =>
      ⟨by
        intro a b hab
        refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
        change fromPreTot1 C n x = fromPreTot1 C n y at hxy
        have h1 := toPreTot1_fromPreTot1_sub_mem_fat C n x
        have h2 := toPreTot1_fromPreTot1_sub_mem_fat C n y
        rw [hxy] at h1
        have hsub : x - y ∈ FatCoendRel C n := by
          have := Submodule.sub_mem _ h2 h1
          simpa [sub_sub_sub_cancel_left] using this
        exact (Submodule.Quotient.eq _).mpr hsub,
       fun x => ⟨Submodule.Quotient.mk (toPreTot1 C n x), fromPreTot1_comp_toPreTot1 C n x⟩⟩)

def chainIsoSymm {X Y : ChainComplex R} (e : ChainIso X Y) : ChainIso Y X :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

theorem tot2Fat_iso_tot1Fat : Nonempty (ChainIso (Tot2Fat C) (Tot1Fat C)) :=
  ⟨chainIsoSymm (fatIso C)⟩

lemma fat_le_full (n : ℕ) : FatCoendRel C n ≤ FullCoendRel C n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q', q, p, r, hpr, α, hα, σ, x, rfl⟩
  have hpush : pushSimplex C α p r hpr σ x =
      pureTensor C q p r hpr ⟨α.comp σ.1, hα.comp σ.2⟩ x := by
    classical
    unfold pushSimplex
    have hsm : StrictMono (α.comp σ.1) := hα.comp σ.2
    simp only [hsm, ↓reduceDIte]
  rw [← hpush]
  exact Submodule.subset_span ⟨q', q, p, r, hpr, α, σ, x, rfl⟩

lemma fromPreTot1Norm_kills_full (n : ℕ) :
    FullCoendRel C n ≤ LinearMap.ker ((Submodule.mkQ (DegenSubmodule C n)).comp (fromPreTot1 C n)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q', q, p, r, hpr, α, σ, x, rfl⟩
  change Submodule.mkQ (DegenSubmodule C n)
    (fromPreTot1 C n (pureTensor C q' p r hpr σ (C.map p α x) - pushSimplex C α p r hpr σ x)) = 0
  rw [map_sub]
  classical
  unfold pushSimplex
  by_cases hsm : StrictMono (α.comp σ.1)
  · simp only [hsm, ↓reduceDIte]
    rw [fromPreTot1_pure, fromPreTot1_pure]
    have h := LinearMap.congr_fun (C.map_comp p α σ.1) x
    simp only [LinearMap.comp_apply] at h
    rw [h, sub_self, map_zero]
  · simp only [hsm, ↓reduceDIte, map_zero, sub_zero]
    rw [fromPreTot1_pure, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine tot2Single_mem_degen C ⟨p, by omega⟩ ?_
    refine degen_mem_cast C p (by dsimp; omega) ?_
    cases r with
    | zero =>
        exfalso; apply hsm; intro a b hab; omega
    | succ r₀ =>
        obtain ⟨j, hj⟩ := not_strictMono_adj (α.comp σ.1) hsm
        have hfac := factor_codegen (α.comp σ.1) j hj
        have hmap := LinearMap.congr_fun (C.map_comp p α σ.1) x
        simp only [LinearMap.comp_apply] at hmap
        rw [← hmap, hfac, C.map_comp]
        exact Submodule.mem_iSup_of_mem j ⟨C.map p ((α.comp σ.1).comp (coface r₀ j.castSucc)) x, rfl⟩

lemma toPreTot1_kills_degen (n : ℕ) :
    DegenSubmodule C n ≤ (FullCoendRel C n).comap (toPreTot1 C n) := by
  intro x hx
  change toPreTot1 C n x ∈ FullCoendRel C n
  simp only [toPreTot1, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Submodule.sum_mem _ fun p _ => ?_
  have hxp : x p ∈ degenComponent C p.val (n - p.val) := hx p
  have hmem_aux : ∀ (q : ℕ) (hq : n - p.val = q) (z : C.obj p.val q),
      z ∈ degenComponent C p.val q →
      pureTensor C q p.val q (by omega) (idSimplex q) z ∈ FullCoendRel C n := by
    intro q hq z hz
    cases q with
    | zero =>
        have : z = 0 := hz
        rw [this, map_zero]; exact Submodule.zero_mem _
    | succ q₀ =>
        have hpr : p.val + (q₀ + 1) = n := by omega
        have hle : degenComponent C p.val (q₀ + 1) ≤
            (FullCoendRel C n).comap
              (pureTensor C (q₀ + 1) p.val (q₀ + 1) hpr (idSimplex (q₀ + 1))) := by
          refine iSup_le fun j => ?_
          rintro _ ⟨y, rfl⟩
          change pureTensor C (q₀ + 1) p.val (q₀ + 1) hpr (idSimplex (q₀ + 1))
            (C.map p.val (codegen q₀ j) y) ∈ FullCoendRel C n
          have hpush : pushSimplex C (codegen q₀ j) p.val (q₀ + 1) hpr (idSimplex (q₀ + 1)) y = 0 := by
            classical
            unfold pushSimplex
            have hns : ¬ StrictMono ((codegen q₀ j).comp (idSimplex (q₀ + 1)).1) :=
              not_strictMono_codegen q₀ j
            simp only [hns, ↓reduceDIte]
          have hmem : pureTensor C (q₀ + 1) p.val (q₀ + 1) hpr (idSimplex (q₀ + 1))
              (C.map p.val (codegen q₀ j) y) -
              pushSimplex C (codegen q₀ j) p.val (q₀ + 1) hpr (idSimplex (q₀ + 1)) y ∈
              FullCoendRel C n :=
            Submodule.subset_span ⟨q₀ + 1, q₀, p.val, q₀ + 1, hpr, codegen q₀ j,
              idSimplex (q₀ + 1), y, rfl⟩
          rw [hpush, sub_zero] at hmem
          exact hmem
        exact hle hz
  exact hmem_aux (n - p.val) rfl (x p) hxp

noncomputable def normIso : ChainIso (Tot1Norm C) (Tot2Norm C) :=
  chainIsoFromBij
    { f := fun n => Submodule.liftQ (FullCoendRel C n)
        ((Submodule.mkQ (DegenSubmodule C n)).comp (fromPreTot1 C n))
        (fromPreTot1Norm_kills_full C n)
      comm := fun n => Submodule.linearMap_qext _ (LinearMap.ext fun x => by
        change Submodule.Quotient.mk (tot2Diff C n (fromPreTot1 C (n + 1) x)) =
          Submodule.Quotient.mk (fromPreTot1 C n (preTot1Diff C n x))
        rw [show tot2Diff C n (fromPreTot1 C (n + 1) x) = fromPreTot1 C n (preTot1Diff C n x) from
          LinearMap.congr_fun (fromPreTot1_comm C n) x]) }
    (fun n =>
      ⟨by
        intro a b hab
        refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
        change Submodule.Quotient.mk (fromPreTot1 C n x) =
          Submodule.Quotient.mk (fromPreTot1 C n y) at hxy
        have hdiff : fromPreTot1 C n (x - y) ∈ DegenSubmodule C n := by
          rw [map_sub]
          exact (Submodule.Quotient.eq _).mp hxy
        have h1 : toPreTot1 C n (fromPreTot1 C n (x - y)) ∈ FullCoendRel C n :=
          toPreTot1_kills_degen C n hdiff
        have h2 : toPreTot1 C n (fromPreTot1 C n (x - y)) - (x - y) ∈ FullCoendRel C n :=
          fat_le_full C n (toPreTot1_fromPreTot1_sub_mem_fat C n (x - y))
        have hsub : x - y ∈ FullCoendRel C n := by
          have := Submodule.sub_mem _ h1 h2
          simpa using this
        exact (Submodule.Quotient.eq _).mpr hsub,
       by
        intro y
        refine Quotient.inductionOn y fun x => ?_
        refine ⟨Submodule.Quotient.mk (toPreTot1 C n x), ?_⟩
        change Submodule.Quotient.mk (fromPreTot1 C n (toPreTot1 C n x)) =
          Submodule.Quotient.mk x
        rw [fromPreTot1_comp_toPreTot1]⟩)

theorem tot2Norm_iso_tot1Norm : Nonempty (ChainIso (Tot2Norm C) (Tot1Norm C)) :=
  ⟨chainIsoSymm (normIso C)⟩

/-! ### Part 3: Acyclicity of `DegenComplex C` via explicit Dold-Kan contracting homotopy -/

def hSigma (p k m : ℕ) : C.obj p m →ₗ[R] C.obj p (m + 1) :=
  if h : m < k then 0
  else ((-1 : R) ^ (m - k)) • C.degen p m ⟨m - k, by omega⟩

lemma hSigma_eq_zero (p : ℕ) {k m : ℕ} (h : m < k) : hSigma C p k m = 0 := by
  simp [hSigma, h]

lemma hSigma_eq (p : ℕ) {k m a : ℕ} (ha : m = a + k) :
    hSigma C p k m = ((-1 : R) ^ a) • C.degen p m ⟨a, by omega⟩ := by
  have hnot : ¬ m < k := by omega
  have hsub : m - k = a := by omega
  simp only [hSigma, hnot, ↓reduceDIte]
  congr 1
  · rw [hsub]
  · congr 1; exact Fin.ext hsub

lemma hSigma_mem_degen (p k m : ℕ) (x : C.obj p m) :
    hSigma C p k m x ∈ degenComponent C p (m + 1) := by
  unfold hSigma
  split_ifs with h
  · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ⟨m - k, by omega⟩ ⟨x, rfl⟩)

lemma dv_hSigma (p k m : ℕ) :
    (C.dv p (m + 1)).comp (hSigma C (p + 1) k m) =
      (hSigma C p k m).comp (C.dv p m) := by
  unfold hSigma
  split_ifs with h
  · simp
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
    congr 1
    exact LinearMap.congr_fun (C.dv_map p (codegen m ⟨m - k, by omega⟩)) x

def HSigma (p k : ℕ) : ∀ m, C.obj p m →ₗ[R] C.obj p m
  | 0 => 0
  | m + 1 => (C.dh p (m + 1)).comp (hSigma C p k (m + 1)) +
             (hSigma C p k m).comp (C.dh p m)

lemma dh_hSigma_zero (p k : ℕ) : (C.dh p 0).comp (hSigma C p k 0) = HSigma C p k 0 := by
  cases k with
  | zero =>
      ext x
      rw [hSigma_eq C p (show 0 = 0 + 0 by rfl)]
      simp only [HSigma, LinearMap.comp_apply, LinearMap.smul_apply, pow_zero, one_smul,
        LinearMap.zero_apply, SimplicialChainComplex.dh, LinearMap.sum_apply]
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
      have h0 := LinearMap.congr_fun (face_degen_left C p 0 0) x
      have h1 := LinearMap.congr_fun (face_degen_right C p 0 0) x
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h0 h1
      change C.face p 0 (0 : Fin 1).castSucc (C.degen p 0 0 x) +
        -C.face p 0 (0 : Fin 1).succ (C.degen p 0 0 x) = 0
      rw [h0, h1, add_neg_cancel]
  | succ k' =>
      rw [hSigma_eq_zero C p (Nat.succ_pos k')]
      simp [HSigma]

lemma dh_HSigma (p k m : ℕ) :
    (C.dh p m).comp (HSigma C p k (m + 1)) = (HSigma C p k m).comp (C.dh p m) := by
  cases m with
  | zero =>
      simp only [HSigma, LinearMap.comp_add, ← LinearMap.comp_assoc, dh_comp_dh,
        LinearMap.zero_comp, zero_add, LinearMap.comp_zero]
      rw [dh_hSigma_zero, HSigma, LinearMap.zero_comp]
  | succ m' =>
      ext x
      simp only [HSigma, LinearMap.comp_apply, LinearMap.add_apply, map_add]
      have h1 : C.dh p (m' + 1) (C.dh p (m' + 1 + 1) (hSigma C p k (m' + 1 + 1) x)) = 0 :=
        LinearMap.congr_fun (dh_comp_dh C p (m' + 1)) (hSigma C p k (m' + 1 + 1) x)
      have h2 : C.dh p m' (C.dh p (m' + 1) x) = 0 :=
        LinearMap.congr_fun (dh_comp_dh C p m') x
      rw [h1, h2, map_zero, zero_add, add_zero]

lemma dv_HSigma (p k m : ℕ) :
    (C.dv p m).comp (HSigma C (p + 1) k m) = (HSigma C p k m).comp (C.dv p m) := by
  cases m with
  | zero => simp [HSigma]
  | succ m' =>
      simp only [HSigma, LinearMap.comp_add, LinearMap.add_comp]
      congr 1
      · rw [← LinearMap.comp_assoc, dv_dh, LinearMap.comp_assoc, dv_hSigma, ← LinearMap.comp_assoc]
      · rw [← LinearMap.comp_assoc, dv_hSigma, LinearMap.comp_assoc, dv_dh, ← LinearMap.comp_assoc]

def dkP (p k m : ℕ) : C.obj p m →ₗ[R] C.obj p m :=
  match k with
  | 0 => LinearMap.id
  | k + 1 => (LinearMap.id + HSigma C p k m).comp (dkP p k m)

def dkQ (p k m : ℕ) : C.obj p m →ₗ[R] C.obj p m := LinearMap.id - dkP C p k m

lemma dkP_add_dkQ (p k m : ℕ) : dkP C p k m + dkQ C p k m = LinearMap.id := add_sub_cancel _ _

lemma dkP_zero_deg (p k : ℕ) : dkP C p k 0 = LinearMap.id := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dkP, HSigma, ih]

lemma dkQ_zero_deg (p k : ℕ) : dkQ C p k 0 = 0 := by
  simp [dkQ, dkP_zero_deg]

lemma dh_dkP (p k m : ℕ) :
    (C.dh p m).comp (dkP C p k (m + 1)) = (dkP C p k m).comp (C.dh p m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext x
      simp only [dkP, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add]
      have h1 := LinearMap.congr_fun ih x
      have h2 := LinearMap.congr_fun (dh_HSigma C p k m) (dkP C p k (m + 1) x)
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2, h1]

lemma dv_dkP (p k m : ℕ) :
    (C.dv p m).comp (dkP C (p + 1) k m) = (dkP C p k m).comp (C.dv p m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext x
      simp only [dkP, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add]
      have h1 := LinearMap.congr_fun ih x
      have h2 := LinearMap.congr_fun (dv_HSigma C p k m) (dkP C (p + 1) k m x)
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2, h1]

def HigherFacesVanish {M : Type u} [AddCommGroup M] [Module R M]
    (p q n : ℕ) (φ : M →ₗ[R] C.obj p (n + 1)) : Prop :=
  ∀ j : Fin (n + 1), n + 1 ≤ j.val + q → (C.face p n j.succ).comp φ = 0

lemma hfv_face_zero {M : Type u} [AddCommGroup M] [Module R M]
    {p q n : ℕ} {φ : M →ₗ[R] C.obj p (n + 1)} (v : HigherFacesVanish C p q n φ)
    (j : Fin (n + 2)) (hj₁ : j ≠ 0) (hj₂ : n + 2 ≤ j.val + q) :
    (C.face p n j).comp φ = 0 := by
  obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj₁
  exact v i (by simp only [Fin.val_succ] at hj₂; omega)

lemma hfv_comp_HSigma_eq_zero {M : Type u} [AddCommGroup M] [Module R M]
    {p q n : ℕ} {φ : M →ₗ[R] C.obj p (n + 1)} (v : HigherFacesVanish C p q n φ)
    (hqn : n < q) : (HSigma C p q (n + 1)).comp φ = 0 := by
  simp only [HSigma, LinearMap.add_comp]
  rw [hSigma_eq_zero C p hqn, LinearMap.zero_comp, LinearMap.zero_comp, add_zero]
  by_cases hqn' : n + 1 < q
  · rw [hSigma_eq_zero C p hqn', LinearMap.comp_zero, LinearMap.zero_comp]
  · rw [hSigma_eq C p (show n + 1 = 0 + q by omega)]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, pow_zero, one_smul,
      SimplicialChainComplex.dh, LinearMap.sum_apply, map_sum, map_smul, LinearMap.zero_apply]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest :
        ∑ j : Fin (n + 1), (-1 : R) ^ j.succ.succ.val •
          C.face p (n + 1) j.succ.succ (C.degen p (n + 1) ⟨0, by omega⟩ (φ x)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hgt : (⟨0, by omega⟩ : Fin (n + 2)).val + 1 < j.succ.succ.val := by simp
      have hfd := LinearMap.congr_fun (face_degen_gt C p n hgt) (φ x)
      simp only [LinearMap.comp_apply] at hfd
      rw [hfd]
      have hfz : C.face p n ⟨j.succ.succ.val - 1, by omega⟩ (φ x) = 0 := by
        have hv := LinearMap.congr_fun
          (hfv_face_zero C v ⟨j.succ.succ.val - 1, by omega⟩
            (by intro h; have := congrArg Fin.val h; exact absurd this (by change j.succ.succ.val - 1 ≠ 0; simp))
            (by simp; omega)) x
        simpa using hv
      rw [hfz, map_zero, smul_zero]
    rw [hrest, add_zero]
    have h0 := LinearMap.congr_fun (face_degen_left C p (n + 1) ⟨0, by omega⟩) (φ x)
    have h1 := LinearMap.congr_fun (face_degen_right C p (n + 1) ⟨0, by omega⟩) (φ x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h0 h1
    have hc0 : (0 : Fin (n + 3)) = (⟨0, by omega⟩ : Fin (n + 2)).castSucc := rfl
    have hc1 : Fin.succ (0 : Fin (n + 2)) = (⟨0, by omega⟩ : Fin (n + 2)).succ := rfl
    rw [hc0, hc1, h0, h1]
    simp only [Fin.val_castSucc, Fin.val_succ, zero_add, pow_zero, one_smul, pow_one, neg_one_smul, add_neg_cancel]

lemma hfv_comp_HSigma_eq {M : Type u} [AddCommGroup M] [Module R M]
    {p q n a : ℕ} {φ : M →ₗ[R] C.obj p (n + 1)} (v : HigherFacesVanish C p q n φ)
    (hnaq : n = a + q) :
    (HSigma C p q (n + 1)).comp φ =
      -(C.degen p n ⟨a, by omega⟩).comp ((C.face p n ⟨a + 1, by omega⟩).comp φ) := by
  ext x
  simp only [HSigma, LinearMap.add_comp, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.neg_apply]
  rw [hSigma_eq C p hnaq, hSigma_eq C p (show n + 1 = (a + 1) + q by omega)]
  simp only [LinearMap.smul_apply, SimplicialChainComplex.dh, LinearMap.sum_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hsum2 :
      ∑ j : Fin (n + 3), ((-1 : R) ^ (a + 1) * (-1 : R) ^ j.val) •
        C.face p (n + 1) j (C.degen p (n + 1) ⟨a + 1, by omega⟩ (φ x)) =
      ∑ j : Fin (a + 3), ((-1 : R) ^ (a + 1) * (-1 : R) ^ j.val) •
        C.face p (n + 1) ⟨j.val, by omega⟩ (C.degen p (n + 1) ⟨a + 1, by omega⟩ (φ x)) := by
    have hkill : ∀ j : Fin (n + 3), ¬ j.val < a + 3 →
        C.face p (n + 1) j (C.degen p (n + 1) ⟨a + 1, by omega⟩ (φ x)) = 0 := by
      intro j hj
      have hgt : (⟨a + 1, by omega⟩ : Fin (n + 2)).val + 1 < j.val := by simp; omega
      have hfd := LinearMap.congr_fun (face_degen_gt C p n hgt) (φ x)
      simp only [LinearMap.comp_apply] at hfd
      rw [hfd]
      have hfz : C.face p n ⟨j.val - 1, by omega⟩ (φ x) = 0 := by
        have hv := LinearMap.congr_fun
          (hfv_face_zero C v ⟨j.val - 1, by omega⟩
            (by intro h; have := congrArg Fin.val h; simp at this; omega)
            (by simp; omega)) x
        simpa using hv
      rw [hfz, map_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin (n + 3) => j.val < a + 3))]
    · refine (Finset.sum_bij (fun (j : Fin (a + 3)) _ => (⟨j.val, by omega⟩ : Fin (n + 3)))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b hb => ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).symm
    · intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hkill j hj, smul_zero]
  have hsum1' :
      ∑ i : Fin (n + 2), ((-1 : R) ^ i.val * (-1 : R) ^ a) •
        C.degen p n ⟨a, by omega⟩ (C.face p n i (φ x)) =
      ∑ i : Fin (a + 2), ((-1 : R) ^ i.val * (-1 : R) ^ a) •
        C.degen p n ⟨a, by omega⟩ (C.face p n ⟨i.val, by omega⟩ (φ x)) := by
    have hkill : ∀ i : Fin (n + 2), ¬ i.val < a + 2 → C.face p n i (φ x) = 0 := by
      intro i hi
      have hv := LinearMap.congr_fun
        (hfv_face_zero C v i
          (by intro h; have := congrArg Fin.val h; change i.val = 0 at this; omega)
          (by omega)) x
      simpa using hv
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : Fin (n + 2) => i.val < a + 2))]
    · refine (Finset.sum_bij (fun (i : Fin (a + 2)) _ => (⟨i.val, by omega⟩ : Fin (n + 2)))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b hb => ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).symm
    · intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hkill i hi, map_zero, smul_zero]
  rw [hsum2, hsum1']
  conv_lhs =>
    arg 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  conv_lhs =>
    arg 2
    rw [Fin.sum_univ_castSucc]
  have hpair :
      ((-1 : R) ^ (a + 1) * (-1 : R) ^ (Fin.last (a + 1)).castSucc.val) •
        C.face p (n + 1) ⟨(Fin.last (a + 1)).castSucc.val, by omega⟩
          (C.degen p (n + 1) ⟨a + 1, by omega⟩ (φ x)) +
      ((-1 : R) ^ (a + 1) * (-1 : R) ^ (Fin.last (a + 2)).val) •
        C.face p (n + 1) ⟨(Fin.last (a + 2)).val, by omega⟩
          (C.degen p (n + 1) ⟨a + 1, by omega⟩ (φ x)) = 0 := by
    have hL : (⟨(Fin.last (a + 1)).castSucc.val, by omega⟩ : Fin (n + 3)) =
        (⟨a + 1, by omega⟩ : Fin (n + 2)).castSucc := by ext; simp
    have hR : (⟨(Fin.last (a + 2)).val, by omega⟩ : Fin (n + 3)) =
        (⟨a + 1, by omega⟩ : Fin (n + 2)).succ := by ext; simp
    rw [hL, hR]
    have h0 := LinearMap.congr_fun (face_degen_left C p (n + 1) ⟨a + 1, by omega⟩) (φ x)
    have h1 := LinearMap.congr_fun (face_degen_right C p (n + 1) ⟨a + 1, by omega⟩) (φ x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h0 h1
    rw [h0, h1, ← add_smul]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    have : (-1 : R) ^ a * (-1) * ((-1 : R) ^ a * (-1)) +
        (-1 : R) ^ a * (-1) * ((-1 : R) ^ a * (-1) * (-1)) = 0 := by ring
    rw [this, zero_smul]
  have hcancel :
      (∑ i : Fin (a + 1), ((-1 : R) ^ (a + 1) * (-1 : R) ^ i.castSucc.castSucc.val) •
        C.face p (n + 1) ⟨i.castSucc.castSucc.val, by omega⟩
          (C.degen p (n + 1) ⟨a + 1, by omega⟩ (φ x))) +
      (∑ i : Fin (a + 1), ((-1 : R) ^ i.castSucc.val * (-1 : R) ^ a) •
        C.degen p n ⟨a, by omega⟩ (C.face p n ⟨i.castSucc.val, by omega⟩ (φ x))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hlt : (⟨i.castSucc.castSucc.val, by omega⟩ : Fin (n + 3)).val <
        (⟨a + 1, by omega⟩ : Fin (n + 2)).val := by simp
    have hfd := LinearMap.congr_fun (face_degen_lt C p n hlt) (φ x)
    simp only [LinearMap.comp_apply] at hfd
    rw [hfd]
    have hidx : (⟨a + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨a, by omega⟩ := Fin.ext rfl
    have hfi : (⟨i.castSucc.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ : Fin (n + 2)) =
        ⟨i.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ := Fin.ext rfl
    rw [hidx, hfi, ← add_smul]
    have hs : (-1 : R) ^ (a + 1) * (-1 : R) ^ i.castSucc.castSucc.val +
        (-1 : R) ^ i.castSucc.val * (-1 : R) ^ a = 0 := by
      simp only [Fin.val_castSucc, pow_succ]; ring
    rw [hs, zero_smul]
  have hlast :
      ((-1 : R) ^ (Fin.last (a + 1)).val * (-1 : R) ^ a) •
        C.degen p n ⟨a, by omega⟩ (C.face p n ⟨(Fin.last (a + 1)).val, by omega⟩ (φ x)) =
      -C.degen p n ⟨a, by omega⟩ (C.face p n ⟨a + 1, by omega⟩ (φ x)) := by
    simp only [Fin.val_last]
    have hs : (-1 : R) ^ (a + 1) * (-1 : R) ^ a = (-1 : R) := by
      have hsq : (-1 : R) ^ a * (-1 : R) ^ a = 1 := by
        rw [← pow_add, show a + a = 2 * a by omega, pow_mul, neg_one_sq, one_pow]
      rw [pow_succ, mul_comm ((-1 : R) ^ a) (-1), mul_assoc, hsq, mul_one]
    rw [hs, neg_one_smul]
  rw [show ∀ (A B C' D E : C.obj p (n + 1)),
      ((A + B + C') + (D + E)) = (A + D) + (B + C') + E by intros; abel]
  rw [hcancel, hpair, hlast, zero_add, zero_add]

lemma hfv_of_dkP (p q n : ℕ) : HigherFacesVanish C p q n (dkP C p q (n + 1)) := by
  induction q with
  | zero => intro j hj; omega
  | succ q ih =>
      by_cases hqn : n < q
      · intro j _
        have heq : dkP C p (q + 1) (n + 1) = dkP C p q (n + 1) := by
          simp only [dkP, LinearMap.add_comp, LinearMap.id_comp]
          rw [hfv_comp_HSigma_eq_zero C ih hqn, add_zero]
        rw [heq]
        exact ih j (by omega)
      · obtain ⟨a, ha⟩ : ∃ a, n = a + q := ⟨n - q, by omega⟩
        have heq : dkP C p (q + 1) (n + 1) =
            dkP C p q (n + 1) -
              (C.degen p n ⟨a, by omega⟩).comp ((C.face p n ⟨a + 1, by omega⟩).comp (dkP C p q (n + 1))) := by
          simp only [dkP, LinearMap.add_comp, LinearMap.id_comp, sub_eq_add_neg]
          rw [hfv_comp_HSigma_eq C ih ha]
        rw [heq]
        intro j hj
        rw [LinearMap.comp_sub]
        by_cases hja : j.val = a
        · have hj' : j.succ = ⟨a + 1, by omega⟩ := by ext; simp [hja]
          ext x
          simp only [LinearMap.comp_apply, LinearMap.sub_apply]
          rw [hj']
          have hfd := LinearMap.congr_fun (face_degen_right C p n ⟨a, by omega⟩)
            (C.face p n ⟨a + 1, by omega⟩ (dkP C p q (n + 1) x))
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at hfd
          change C.face p n (⟨a, by omega⟩ : Fin (n + 1)).succ (dkP C p q (n + 1) x) -
            C.face p n (⟨a, by omega⟩ : Fin (n + 1)).succ
              (C.degen p n ⟨a, by omega⟩ (C.face p n ⟨a + 1, by omega⟩ (dkP C p q (n + 1) x))) = 0
          rw [hfd]
          exact sub_self _
        · have hgt : (⟨a, by omega⟩ : Fin (n + 1)).val + 1 < j.succ.val := by simp; omega
          rw [ih j (by omega), zero_sub, neg_eq_zero]
          ext x
          simp only [LinearMap.comp_apply, LinearMap.zero_apply]
          have hv : C.face p n j.succ (dkP C p q (n + 1) x) = 0 :=
            LinearMap.congr_fun (ih j (by omega)) x
          cases n with
          | zero => omega
          | succ m =>
              have hfd := LinearMap.congr_fun (face_degen_gt C p m hgt)
                (C.face p (m + 1) ⟨a + 1, by omega⟩ (dkP C p q (m + 2) x))
              simp only [LinearMap.comp_apply] at hfd
              have hcomm : C.face p m ⟨j.succ.val - 1, by omega⟩
                  (C.face p (m + 1) ⟨a + 1, by omega⟩ (dkP C p q (m + 2) x)) =
                  C.face p m ⟨a + 1, by omega⟩
                  (C.face p (m + 1) j.succ (dkP C p q (m + 2) x)) := by
                simp only [SimplicialChainComplex.face]
                have h1 := LinearMap.congr_fun
                  (C.map_comp p (coface (m + 1) ⟨a + 1, by omega⟩) (coface m ⟨j.succ.val - 1, by omega⟩))
                  (dkP C p q (m + 2) x)
                have h2 := LinearMap.congr_fun
                  (C.map_comp p (coface (m + 1) j.succ) (coface m ⟨a + 1, by omega⟩))
                  (dkP C p q (m + 2) x)
                simp only [LinearMap.comp_apply] at h1 h2
                rw [← h1, ← h2]
                have hcf := cf_cf_lt (q := m) (i := ⟨a + 1, by omega⟩) (j := j.succ) (by simp; omega)
                rw [hcf]
                rfl
              change C.face p (m + 1) j.succ
                (C.degen p (m + 1) ⟨a, by omega⟩
                  (C.face p (m + 1) ⟨a + 1, by omega⟩ (dkP C p q (m + 2) x))) = 0
              rw [hfd, hcomm, hv, map_zero, map_zero]

lemma hfv_comp_dkP_eq_self {M : Type u} [AddCommGroup M] [Module R M]
    {p q n : ℕ} {φ : M →ₗ[R] C.obj p (n + 1)} (v : HigherFacesVanish C p q n φ) :
    (dkP C p q (n + 1)).comp φ = φ := by
  induction q with
  | zero => rfl
  | succ q ih =>
      have vq : HigherFacesVanish C p q n φ := fun j hj => v j (by omega)
      simp only [dkP, LinearMap.comp_assoc, ih vq, LinearMap.add_comp, LinearMap.id_comp]
      by_cases hqn : n < q
      · rw [hfv_comp_HSigma_eq_zero C vq hqn, add_zero]
      · have hnaq : n = (n - q) + q := by omega
        rw [hfv_comp_HSigma_eq C vq hnaq]
        have hzero : (C.face p n ⟨n - q + 1, by omega⟩).comp φ = 0 :=
          hfv_face_zero C v ⟨n - q + 1, by omega⟩
            (by intro h; have := congrArg Fin.val h; simp at this)
            (by simp; omega)
        rw [hzero, LinearMap.comp_zero, neg_zero, add_zero]

lemma hfv_comp_degen {M : Type u} [AddCommGroup M] [Module R M]
    {p q n b : ℕ} {φ : M →ₗ[R] C.obj p (n + 1)} (v : HigherFacesVanish C p q n φ)
    (hnbq : n + 1 = b + q) :
    HigherFacesVanish C p q (n + 1) ((C.degen p (n + 1) ⟨b, by omega⟩).comp φ) := by
  intro j hj
  have hgt : (⟨b, by omega⟩ : Fin (n + 2)).val + 1 < j.succ.val := by simp; omega
  ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hfd := LinearMap.congr_fun (face_degen_gt C p n hgt) (φ x)
  simp only [LinearMap.comp_apply] at hfd
  rw [hfd]
  have hfz : C.face p n ⟨j.succ.val - 1, by omega⟩ (φ x) = 0 := by
    have hv := LinearMap.congr_fun
      (hfv_face_zero C v ⟨j.succ.val - 1, by omega⟩
        (by intro h; have := congrArg Fin.val h; exact absurd this (by change j.succ.val - 1 ≠ 0; simp only [Fin.val_succ]; omega))
        (by simp; omega)) x
    simpa using hv
  rw [hfz, map_zero]

lemma dkQ_eventually_const (p n q : ℕ) (hq : n + 1 ≤ q) :
    dkQ C p (q + 1) (n + 1) = dkQ C p q (n + 1) := by
  have heq : dkP C p (q + 1) (n + 1) = dkP C p q (n + 1) := by
    simp only [dkP, LinearMap.add_comp, LinearMap.id_comp]
    rw [hfv_comp_HSigma_eq_zero C (hfv_of_dkP C p q n) (by omega), add_zero]
  simp [dkQ, heq]

lemma decomposition_dkQ (p n q : ℕ) :
    dkQ C p q (n + 1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < q),
        (C.degen p n i.rev).comp ((C.face p n i.rev.succ).comp (dkP C p i.val (n + 1))) := by
  induction q with
  | zero =>
      simp [dkQ, dkP]
  | succ q ih =>
      by_cases hqn : n < q
      · rw [dkQ_eventually_const C p n q (by omega), ih]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · let q' : Fin (n + 1) := ⟨q, by omega⟩
        have hstep : dkQ C p (q + 1) (n + 1) =
            dkQ C p q (n + 1) - (HSigma C p q (n + 1)).comp (dkP C p q (n + 1)) := by
          simp only [dkQ, dkP, LinearMap.add_comp, LinearMap.id_comp]; abel
        rw [hstep, ih]
        have hnaq : n = (n - q) + q := by omega
        rw [hfv_comp_HSigma_eq C (hfv_of_dkP C p q n) hnaq, sub_neg_eq_add]
        have hq'rev : q'.rev = ⟨n - q, by omega⟩ := by ext; simp [Fin.val_rev, q']
        have hmem : q' ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < q + 1) := by
          simp [q']
        symm
        rw [← Finset.sum_erase_add _ _ hmem]
        congr 1
        · congr 1
          ext i
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff, q']
          omega
        · have h1 : q'.val = q := rfl
          have h2 : q'.rev.succ = ⟨n - q + 1, by omega⟩ := by ext; simp [Fin.val_rev, q']
          congr 1
          · exact congrArg (C.degen p n) hq'rev
          · congr 1
            · exact congrArg (C.face p n) h2

lemma dkP_comp_degen_eq_zero (p n q : ℕ) (i : Fin (n + 1)) (hi : n + 1 ≤ i.val + q) :
    (dkP C p q (n + 1)).comp (C.degen p n i) = 0 := by
  induction q generalizing i with
  | zero => omega
  | succ q ih =>
      by_cases h : n + 1 ≤ i.val + q
      · rw [dkP, LinearMap.comp_assoc, ih i h, LinearMap.comp_zero]
      · have hni : n = i.val + q := by omega
        cases n with
        | zero =>
            have hi0 : i = 0 := Fin.ext (by omega)
            have hq0 : q = 0 := by omega
            subst hi0; subst hq0
            ext x
            have h := LinearMap.congr_fun
              (hfv_comp_HSigma_eq C (hfv_of_dkP C p 0 0) (show 0 = 0 + 0 by rfl))
            have hP1 : dkP C p 1 1 =
                LinearMap.id - (C.degen p 0 0).comp (C.face p 0 1) := by
              have hhs := hfv_comp_HSigma_eq C (hfv_of_dkP C p 0 0) (show 0 = 0 + 0 by rfl)
              simp only [dkP, LinearMap.comp_id, sub_eq_add_neg]
              rw [show HSigma C p 0 1 = (HSigma C p 0 1).comp (dkP C p 0 1) from
                (LinearMap.comp_id _).symm, hhs]
              rfl
            have h1 := LinearMap.congr_fun hP1 (C.degen p 0 0 x)
            have hfd := LinearMap.congr_fun (face_degen_right C p 0 0) x
            simp only [LinearMap.comp_apply, LinearMap.id_apply] at hfd
            change dkP C p 1 1 (C.degen p 0 0 x) = 0
            rw [h1]
            simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
            change C.degen p 0 0 x - C.degen p 0 0 (C.face p 0 (0 : Fin 1).succ (C.degen p 0 0 x)) = 0
            rw [hfd, sub_self]
        | succ m =>
            have hsplit : (dkP C p (q + 1) (m + 2)).comp (C.degen p (m + 1) i) =
                (dkP C p (q + 1) (m + 2)).comp
                  ((C.degen p (m + 1) i).comp (dkP C p q (m + 1))) +
                (dkP C p (q + 1) (m + 2)).comp
                  ((C.degen p (m + 1) i).comp (dkQ C p q (m + 1))) := by
              rw [← LinearMap.comp_add, ← LinearMap.comp_add, dkP_add_dkQ, LinearMap.comp_id]
            rw [hsplit]
            have hpart1 : (dkP C p (q + 1) (m + 2)).comp
                ((C.degen p (m + 1) i).comp (dkP C p q (m + 1))) = 0 := by
              have v : HigherFacesVanish C p q (m + 1)
                  ((C.degen p (m + 1) i).comp (dkP C p q (m + 1))) :=
                hfv_comp_degen C (hfv_of_dkP C p q m) (by omega)
              rw [dkP, LinearMap.comp_assoc, hfv_comp_dkP_eq_self C v,
                LinearMap.add_comp, LinearMap.id_comp, hfv_comp_HSigma_eq C v hni]
              have hfd : (C.face p (m + 1) ⟨i.val + 1, by omega⟩).comp
                  ((C.degen p (m + 1) ⟨i.val, by omega⟩).comp (dkP C p q (m + 1))) =
                  dkP C p q (m + 1) := by
                rw [← LinearMap.comp_assoc,
                  show (⟨i.val + 1, by omega⟩ : Fin (m + 3)) =
                    (⟨i.val, by omega⟩ : Fin (m + 2)).succ from rfl,
                  face_degen_right, LinearMap.id_comp]
              rw [hfd, add_neg_cancel]
            have hpart2 : (dkP C p (q + 1) (m + 2)).comp
                ((C.degen p (m + 1) i).comp (dkQ C p q (m + 1))) = 0 := by
              ext x
              rw [decomposition_dkQ C p m q]
              simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
              refine Finset.sum_eq_zero fun j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hle : i.val ≤ j.rev.val := by simp [Fin.val_rev]; omega
              have hdd := LinearMap.congr_fun
                (degen_degen C p m (i := ⟨i.val, by omega⟩) (j := j.rev) hle)
                (C.face p m j.rev.succ (dkP C p j.val (m + 1) x))
              have hi_eq : i = (⟨i.val, by omega⟩ : Fin (m + 1)).castSucc := by ext; simp
              have hcomm :
                  C.degen p (m + 1) i (C.degen p m j.rev (C.face p m j.rev.succ (dkP C p j.val (m + 1) x))) =
                  C.degen p (m + 1) j.rev.succ (C.degen p m ⟨i.val, by omega⟩ (C.face p m j.rev.succ (dkP C p j.val (m + 1) x))) := by
                have hci : (⟨i.val, by omega⟩ : Fin (m + 1)).castSucc = i := by ext; simp
                have hdd' : C.degen p (m + 1) j.rev.succ (C.degen p m ⟨i.val, by omega⟩
                      (C.face p m j.rev.succ (dkP C p j.val (m + 1) x))) =
                    C.degen p (m + 1) ((⟨i.val, by omega⟩ : Fin (m + 1)).castSucc)
                      (C.degen p m j.rev (C.face p m j.rev.succ (dkP C p j.val (m + 1) x))) := hdd
                rw [hci] at hdd'
                exact hdd'.symm
              rw [hcomm]
              have hkill := LinearMap.congr_fun
                (ih j.rev.succ (by simp [Fin.val_rev]; omega))
                (C.degen p m ⟨i.val, by omega⟩ (C.face p m j.rev.succ (dkP C p j.val (m + 1) x)))
              simp only [dkP, LinearMap.comp_apply, LinearMap.zero_apply] at hkill ⊢
              rw [hkill, map_zero]
            rw [hpart1, hpart2, add_zero]

def dkH (p m : ℕ) : C.obj p m →ₗ[R] C.obj p (m + 1) :=
  - ∑ k ∈ Finset.range (m + 1), (hSigma C p k m).comp (dkP C p k m)

lemma dkH_mem_degen (p m : ℕ) (x : C.obj p m) : dkH C p m x ∈ degenComponent C p (m + 1) := by
  simp only [dkH, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ => hSigma_mem_degen C p k m _)

lemma dv_dkH (p m : ℕ) :
    (C.dv p (m + 1)).comp (dkH C (p + 1) m) = (dkH C p m).comp (C.dv p m) := by
  ext x
  simp only [dkH, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sum_apply, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := LinearMap.congr_fun (dv_hSigma C p k m) (dkP C (p + 1) k m x)
  have h2 := LinearMap.congr_fun (dv_dkP C p k m) x
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h1, h2]

lemma dh_dkH_zero (p : ℕ) : (C.dh p 0).comp (dkH C p 0) = 0 := by
  ext x
  simp only [dkH, LinearMap.comp_apply, LinearMap.neg_apply, map_neg, LinearMap.zero_apply]
  rw [Finset.sum_range_one, LinearMap.comp_apply]
  have h0 := LinearMap.congr_fun (dh_hSigma_zero C p 0) (dkP C p 0 0 x)
  simp only [HSigma, LinearMap.comp_apply, LinearMap.zero_apply] at h0
  rw [h0, neg_zero]

lemma dh_dkH_add_dkH_dh (p m : ℕ) :
    (C.dh p (m + 1)).comp (dkH C p (m + 1)) + (dkH C p m).comp (C.dh p m) =
      dkQ C p (m + 2) (m + 1) := by
  have hsum_extend :
      dkH C p m = - ∑ k ∈ Finset.range (m + 2), (hSigma C p k m).comp (dkP C p k m) := by
    simp only [dkH, Finset.sum_range_succ]
    rw [hSigma_eq_zero C p (Nat.lt_succ_self m), LinearMap.zero_comp, add_zero]
  ext x
  rw [hsum_extend]
  simp only [dkH, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    LinearMap.sum_apply, map_neg, map_sum, ← neg_add, ← Finset.sum_add_distrib]
  have hterm : ∀ k,
      C.dh p (m + 1) (hSigma C p k (m + 1) (dkP C p k (m + 1) x)) +
      hSigma C p k m (dkP C p k m (C.dh p m x)) =
      dkP C p (k + 1) (m + 1) x - dkP C p k (m + 1) x := by
    intro k
    have hdh := LinearMap.congr_fun (dh_dkP C p k m) x
    simp only [LinearMap.comp_apply] at hdh
    rw [← hdh]
    change HSigma C p k (m + 1) (dkP C p k (m + 1) x) = _
    simp only [dkP, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]; abel
  simp_rw [hterm, Finset.sum_range_sub (fun k => dkP C p k (m + 1) x) (m + 2)]
  simp [dkQ, dkP]

lemma dh_dkH_add_dkH_dh_degen (p m : ℕ) {x : C.obj p (m + 1)}
    (hx : x ∈ degenComponent C p (m + 1)) :
    C.dh p (m + 1) (dkH C p (m + 1) x) + dkH C p m (C.dh p m x) = x := by
  have h := LinearMap.congr_fun (dh_dkH_add_dkH_dh C p m) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, dkQ, LinearMap.sub_apply,
    LinearMap.id_apply] at h
  rw [h]
  have hkill : dkP C p (m + 2) (m + 1) x = 0 := by
    have hle : degenComponent C p (m + 1) ≤ LinearMap.ker (dkP C p (m + 2) (m + 1)) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨y, rfl⟩
      exact LinearMap.congr_fun (dkP_comp_degen_eq_zero C p m (m + 2) i (by omega)) y
    exact hle hx
  rw [hkill, sub_zero]

def degenContract (n : ℕ) : DegenSubmodule C n →ₗ[R] DegenSubmodule C (n + 1) where
  toFun x :=
    ⟨fun p =>
      if h : p.val < n + 1 then
        (-1 : R) ^ p.val •
          C.objCast p.val (by omega) (dkH C p.val (n - p.val) (x.1 ⟨p.val, h⟩))
      else 0,
     fun p => by
      by_cases h : p.val < n + 1
      · simp only [h, ↓reduceDIte]
        exact Submodule.smul_mem _ _ (degen_mem_cast C p.val (by omega) (dkH_mem_degen C p.val (n - p.val) _))
      · simp only [h, ↓reduceDIte]; exact Submodule.zero_mem _⟩
  map_add' x y := by
    refine Subtype.ext (funext fun p => ?_)
    by_cases h : p.val < n + 1
    · simp only [h, ↓reduceDIte, Submodule.coe_add, Pi.add_apply, map_add, smul_add]
    · simp only [h, ↓reduceDIte, Submodule.coe_add, Pi.add_apply, add_zero]
  map_smul' r x := by
    refine Subtype.ext (funext fun p => ?_)
    by_cases h : p.val < n + 1
    · simp only [h, ↓reduceDIte, SetLike.val_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
      rw [smul_comm]
    · simp only [h, ↓reduceDIte, SetLike.val_smul, Pi.smul_apply, smul_zero, RingHom.id_apply]

lemma degenContract_spec_zero (x : DegenSubmodule C 0) : x = 0 := by
  refine Subtype.ext (funext fun p => ?_)
  have hp : p = 0 := Fin.ext (by omega)
  subst hp
  exact x.2 0

lemma degenContract_spec_succ (m : ℕ) (x : DegenSubmodule C (m + 1)) :
    degenDiff C (m + 1) (degenContract C (m + 1) x) +
      degenContract C m (degenDiff C m x) = x := by
  refine Subtype.ext (funext fun p => ?_)
  change (C.dv p.val (m + 1 - p.val)
            (C.objCast (p.val + 1) (Nat.succ_sub_succ (m + 1) p.val)
              ((degenContract C (m + 1) x).1 p.succ)) +
          (-1 : R) ^ p.val • C.dh p.val (m + 1 - p.val)
            (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))
              ((degenContract C (m + 1) x).1 p.castSucc))) +
        (degenContract C m (degenDiff C m x)).1 p = x.1 p
  by_cases hp : p.val = m + 1
  · have hplast : p = Fin.last (m + 1) := Fin.ext hp
    have hxq : x.1 p = 0 := by
      have hx := x.2 p
      have hq : m + 1 - p.val = 0 := by omega
      have hbot : degenComponent C p.val (m + 1 - p.val) = ⊥ := by rw [hq]; rfl
      rw [hbot] at hx
      exact hx
    have h1 : ¬ p.succ.val < m + 2 := by simp [hp]
    have h2 : p.castSucc.val < m + 2 := by simp [hp]
    have h3 : ¬ p.val < m + 1 := by omega
    simp only [degenContract, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, h3, ↓reduceDIte,
      map_zero, add_zero, zero_add, hxq]
    have hq : m + 1 - p.val = 0 := by omega
    rw [map_smul, map_smul, smul_smul]
    have hd : C.dh p.val (m + 1 - p.val)
        (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))
          (C.objCast p.val (by simp only [Fin.val_castSucc]; omega)
            (dkH C p.val (m + 1 - p.castSucc.val) (x.1 ⟨p.castSucc.val, h2⟩)))) = 0 := by
      have hsub : m + 1 - p.castSucc.val = 0 := by simp [hp]
      have hgen : ∀ (q₁ q₂ : ℕ) (hq1 : q₁ = 0) (hq2 : q₂ = 0) (h12 : q₂ + 1 = q₁ + 1)
          (y : C.obj p.val q₁),
          C.dh p.val q₁ (C.objCast p.val h12 (dkH C p.val q₂ (C.objCast p.val (hq1.trans hq2.symm) y))) = 0 := by
        intro q₁ q₂ hq1 hq2 h12 y
        subst hq1; subst hq2
        exact LinearMap.congr_fun (dh_dkH_zero C p.val) y
      rw [objCast_trans]
      exact hgen (m + 1 - p.val) (m + 1 - p.castSucc.val) hq hsub _ (x.1 p)
    exact (congrArg (fun t => ((-1 : R) ^ p.val * (-1 : R) ^ p.castSucc.val) • t) hd).trans (smul_zero _)
  · have hplt : p.val < m + 1 := by omega
    have h1 : p.succ.val < m + 2 := by simp only [Fin.val_succ]; omega
    have h2 : p.castSucc.val < m + 2 := p.isLt
    have hq : m + 1 - p.val = (m - p.val) + 1 := by omega
    have hcancel :
        C.dv p.val (m + 1 - p.val)
          (C.objCast (p.val + 1) (Nat.succ_sub_succ (m + 1) p.val)
            ((-1 : R) ^ p.succ.val •
              C.objCast (p.val + 1) (by simp only [Fin.val_succ]; omega)
                (dkH C (p.val + 1) (m + 1 - p.succ.val) (x.1 ⟨p.succ.val, h1⟩)))) +
        (-1 : R) ^ p.val •
          C.objCast p.val (by omega)
            (dkH C p.val (m - p.val)
              (C.dv p.val (m - p.val)
                (C.objCast (p.val + 1) (Nat.succ_sub_succ m p.val)
                  (x.1 (⟨p.val, hplt⟩ : Fin (m + 1)).succ)))) = 0 := by
      rw [map_smul, map_smul, objCast_trans, dv_cast]
      have hdv_comm := LinearMap.congr_fun (dv_dkH C p.val (m + 1 - p.succ.val))
        (x.1 ⟨p.succ.val, h1⟩)
      simp only [LinearMap.comp_apply] at hdv_comm
      have hterm1 :
          C.objCast p.val (by show m + 1 - p.succ.val + 1 = m + 1 - p.val; simp only [Fin.val_succ]; omega)
            (C.dv p.val (m + 1 - p.succ.val + 1)
              (dkH C (p.val + 1) (m + 1 - p.succ.val) (x.1 ⟨p.succ.val, h1⟩))) =
          C.objCast p.val (by omega)
            (dkH C p.val (m - p.val)
              (C.dv p.val (m - p.val)
                (C.objCast (p.val + 1) (Nat.succ_sub_succ m p.val)
                  (x.1 (⟨p.val, hplt⟩ : Fin (m + 1)).succ)))) := by
        rw [hdv_comm]
        have hgen : ∀ (q₁ q₂ q₃ : ℕ) (h12 : q₁ = q₂) (h13 : q₁ + 1 = q₃) (h23 : q₂ + 1 = q₃)
            (y : C.obj (p.val + 1) q₁),
            C.objCast p.val h13 (dkH C p.val q₁ (C.dv p.val q₁ y)) =
            C.objCast p.val h23 (dkH C p.val q₂ (C.dv p.val q₂ (C.objCast (p.val + 1) h12 y))) := by
          intro q₁ q₂ q₃ h12 h13 h23 y; subst h12; subst h13; rfl
        exact hgen _ _ _ (Nat.succ_sub_succ m p.val) _ _ (x.1 (⟨p.val, hplt⟩ : Fin (m + 1)).succ)
      have hsign : (-1 : R) ^ p.succ.val = -((-1 : R) ^ p.val) := by
        simp [Fin.val_succ, pow_succ]
      rw [hsign, neg_smul, hterm1, neg_add_cancel]
    have hdiag :
        (-1 : R) ^ p.val • C.dh p.val (m + 1 - p.val)
          (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))
            ((-1 : R) ^ p.castSucc.val •
              C.objCast p.val (by simp only [Fin.val_castSucc]; omega)
                (dkH C p.val (m + 1 - p.castSucc.val) (x.1 ⟨p.castSucc.val, h2⟩)))) +
        (-1 : R) ^ p.val •
          C.objCast p.val (by omega)
            (dkH C p.val (m - p.val)
              ((-1 : R) ^ (⟨p.val, hplt⟩ : Fin (m + 1)).val •
                C.dh p.val (m - p.val)
                  (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ (⟨p.val, hplt⟩ : Fin (m + 1)).isLt))
                    (x.1 (⟨p.val, hplt⟩ : Fin (m + 1)).castSucc)))) = x.1 p := by
      have hsq : (-1 : R) ^ p.val * (-1 : R) ^ p.val = 1 := by
        rw [← pow_add, show p.val + p.val = 2 * p.val by omega, pow_mul, neg_one_sq, one_pow]
      have hsq' : (-1 : R) ^ p.val * (-1 : R) ^ p.castSucc.val = 1 := by
        rw [Fin.val_castSucc]; exact hsq
      rw [map_smul, map_smul, smul_smul, hsq', one_smul,
        map_smul, map_smul, smul_smul, hsq, one_smul, objCast_trans]
      have hx_mem : C.objCast p.val hq (x.1 p) ∈ degenComponent C p.val ((m - p.val) + 1) :=
        degen_mem_cast C p.val hq (x.2 p)
      have hhom := dh_dkH_add_dkH_dh_degen C p.val (m - p.val) hx_mem
      have h1_eq :
          C.dh p.val (m + 1 - p.val)
            (C.objCast p.val rfl
              (dkH C p.val (m + 1 - p.castSucc.val) (x.1 ⟨p.castSucc.val, h2⟩))) =
          C.objCast p.val hq.symm
            (C.dh p.val ((m - p.val) + 1) (dkH C p.val ((m - p.val) + 1) (C.objCast p.val hq (x.1 p)))) := by
        rw [← dh_cast C p.val hq.symm]
        have hgen : ∀ (q₁ q₂ : ℕ) (hq' : q₁ = q₂ + 1) (y : C.obj p.val q₁),
            C.dh p.val q₁ (C.objCast p.val (congrArg (· + 1) rfl) (dkH C p.val q₁ y)) =
            C.dh p.val q₁ (C.objCast p.val (congrArg (· + 1) hq'.symm) (dkH C p.val (q₂ + 1) (C.objCast p.val hq' y))) := by
          intro q₁ q₂ hq' y; subst hq'; rfl
        exact hgen _ _ hq (x.1 p)
      have h2_eq :
          C.objCast p.val (by omega)
            (dkH C p.val (m - p.val)
              (C.dh p.val (m - p.val)
                (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ (⟨p.val, hplt⟩ : Fin (m + 1)).isLt))
                  (x.1 (⟨p.val, hplt⟩ : Fin (m + 1)).castSucc)))) =
          C.objCast p.val hq.symm
            (dkH C p.val (m - p.val) (C.dh p.val (m - p.val) (C.objCast p.val hq (x.1 p)))) := rfl
      rw [h1_eq, h2_eq, ← map_add, hhom, objCast_trans, objCast_rfl]
    simp only [degenContract, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, hplt, ↓reduceDIte]
    change (C.dv p.val (m + 1 - p.val)
              (C.objCast (p.val + 1) (Nat.succ_sub_succ (m + 1) p.val)
                ((-1 : R) ^ p.succ.val •
                  C.objCast (p.val + 1) (by simp only [Fin.val_succ]; omega)
                    (dkH C (p.val + 1) (m + 1 - p.succ.val) (x.1 ⟨p.succ.val, h1⟩)))) +
            (-1 : R) ^ p.val • C.dh p.val (m + 1 - p.val)
              (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))
                ((-1 : R) ^ p.castSucc.val •
                  C.objCast p.val (by simp only [Fin.val_castSucc]; omega)
                    (dkH C p.val (m + 1 - p.castSucc.val) (x.1 ⟨p.castSucc.val, h2⟩))))) +
          (-1 : R) ^ p.val •
            C.objCast p.val (by omega)
              (dkH C p.val (m - p.val)
                (C.dv p.val (m - p.val)
                  (C.objCast (p.val + 1) (Nat.succ_sub_succ m p.val)
                    (x.1 (⟨p.val, hplt⟩ : Fin (m + 1)).succ)) +
                (-1 : R) ^ (⟨p.val, hplt⟩ : Fin (m + 1)).val •
                  C.dh p.val (m - p.val)
                    (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ (⟨p.val, hplt⟩ : Fin (m + 1)).isLt))
                      (x.1 (⟨p.val, hplt⟩ : Fin (m + 1)).castSucc)))) = x.1 p
    rw [map_add, map_add, smul_add]
    calc
      _ = (C.dv p.val (m + 1 - p.val)
            (C.objCast (p.val + 1) (Nat.succ_sub_succ (m + 1) p.val)
              ((-1 : R) ^ p.succ.val •
                C.objCast (p.val + 1) (by simp only [Fin.val_succ]; omega)
                  (dkH C (p.val + 1) (m + 1 - p.succ.val) (x.1 ⟨p.succ.val, h1⟩)))) +
          (-1 : R) ^ p.val •
            C.objCast p.val (by omega)
              (dkH C p.val (m - p.val)
                (C.dv p.val (m - p.val)
                  (C.objCast (p.val + 1) (Nat.succ_sub_succ m p.val)
                    (x.1 (⟨p.val, hplt⟩ : Fin (m + 1)).succ))))) +
          ((-1 : R) ^ p.val • C.dh p.val (m + 1 - p.val)
            (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))
              ((-1 : R) ^ p.castSucc.val •
                C.objCast p.val (by simp only [Fin.val_castSucc]; omega)
                  (dkH C p.val (m + 1 - p.castSucc.val) (x.1 ⟨p.castSucc.val, h2⟩)))) +
          (-1 : R) ^ p.val •
            C.objCast p.val (by omega)
              (dkH C p.val (m - p.val)
                ((-1 : R) ^ (⟨p.val, hplt⟩ : Fin (m + 1)).val •
                  C.dh p.val (m - p.val)
                    (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ (⟨p.val, hplt⟩ : Fin (m + 1)).isLt))
                      (x.1 (⟨p.val, hplt⟩ : Fin (m + 1)).castSucc))))) := by abel
      _ = x.1 p := by rw [hcancel, hdiag, zero_add]

theorem degen_acyclic (n : ℕ) : Subsingleton (Homology (DegenComplex C) n) := by
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun x y => ?_
  refine (Submodule.Quotient.eq _).mpr ?_
  change ∃ z : DegenSubmodule C (n + 1), degenDiff C n z = x.1 - y.1
  cases n with
  | zero =>
      refine ⟨0, ?_⟩
      change degenDiff C 0 0 = x.1 - y.1
      rw [map_zero, degenContract_spec_zero C x.1, degenContract_spec_zero C y.1]
      exact (sub_self (0 : DegenSubmodule C 0)).symm
  | succ m =>
      refine ⟨degenContract C (m + 1) (x.1 - y.1), ?_⟩
      have hspec := degenContract_spec_succ C m (x.1 - y.1)
      have hdx : degenDiff C m (x.1 - y.1) = 0 := by
        have hx : degenDiff C m x.1 = 0 := x.2
        have hy : degenDiff C m y.1 = 0 := y.2
        refine (map_sub (degenDiff C m) x.1 y.1).trans ?_
        exact sub_eq_zero.mpr (hx.trans hy.symm)
      rw [hdx, map_zero, add_zero] at hspec
      exact hspec

/-! ### Part 4 & 5: Quasi-isomorphism `Tot2Fat ↠ Tot2Norm` and four-way homology equivalence -/

lemma degen_cycle_is_boundary_zero (z : DegenSubmodule C 0) :
    ∃ w : DegenSubmodule C 1, degenDiff C 0 w = z :=
  ⟨0, by rw [map_zero, degenContract_spec_zero C z]⟩

lemma degen_cycle_is_boundary_succ (m : ℕ) (z : DegenSubmodule C (m + 1))
    (hd : degenDiff C m z = 0) :
    ∃ w : DegenSubmodule C (m + 2), degenDiff C (m + 1) w = z := by
  refine ⟨degenContract C (m + 1) z, ?_⟩
  have hspec := degenContract_spec_succ C m z
  rw [hd, map_zero, add_zero] at hspec
  exact hspec

theorem tot2NormProj_homology_bijective (n : ℕ) :
    Function.Bijective ((tot2NormProj C).homologyMap n) := by
  constructor
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
    have hsub : ((tot2NormProj C).homologyMap n) (Submodule.Quotient.mk (x - y)) = 0 := by
      have heq : (Submodule.Quotient.mk (x - y) : Homology (Tot2Fat C) n) =
          Submodule.Quotient.mk x - Submodule.Quotient.mk y := rfl
      rw [heq]
      exact (map_sub ((tot2NormProj C).homologyMap n)
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)).trans (sub_eq_zero.mpr hxy)
    change (Submodule.Quotient.mk ⟨Submodule.mkQ (DegenSubmodule C n) (x - y).1, _⟩ :
      Homology (Tot2Norm C) n) = 0 at hsub
    rw [Submodule.Quotient.mk_eq_zero] at hsub
    rcases hsub with ⟨u, hu⟩
    refine Quotient.inductionOn u (fun v hv => ?_) hu
    let dxy : Tot2Obj C n := x.1 - y.1
    have hdiff : dxy - tot2Diff C n v ∈ DegenSubmodule C n := by
      change (Submodule.Quotient.mk (tot2Diff C n v) : (Tot2Norm C).obj n) =
        Submodule.Quotient.mk dxy at hv
      exact (Submodule.Quotient.eq _).mp hv.symm
    obtain ⟨w, hw⟩ : ∃ w : DegenSubmodule C (n + 1),
        degenDiff C n w = ⟨dxy - tot2Diff C n v, hdiff⟩ := by
      cases n with
      | zero => exact degen_cycle_is_boundary_zero C ⟨dxy - tot2Diff C 0 v, hdiff⟩
      | succ m =>
          refine degen_cycle_is_boundary_succ C m ⟨dxy - tot2Diff C (m + 1) v, hdiff⟩ ?_
          refine Subtype.ext ?_
          change tot2Diff C m (dxy - tot2Diff C (m + 1) v) = 0
          rw [map_sub]
          have h1 : tot2Diff C m dxy = 0 := by
            have hx : tot2Diff C m x.1 = 0 := x.2
            have hy : tot2Diff C m y.1 = 0 := y.2
            exact (map_sub (tot2Diff C m) x.1 y.1).trans (sub_eq_zero.mpr (hx.trans hy.symm))
          have h2 : tot2Diff C m (tot2Diff C (m + 1) v) = 0 :=
            LinearMap.congr_fun ((Tot2Fat C).d_comp_d m) v
          rw [h1, h2, sub_self]
    refine (Submodule.Quotient.eq _).mpr ?_
    refine ⟨v + w.1, ?_⟩
    change tot2Diff C n (v + w.1) = dxy
    rw [map_add]
    have hw' : tot2Diff C n w.1 = dxy - tot2Diff C n v := congrArg Subtype.val hw
    rw [hw', add_sub_cancel]
  · intro b
    refine Quotient.inductionOn b fun y => ?_
    rcases y with ⟨yval, hycyc⟩
    refine Quotient.inductionOn yval (fun x hx => ?_) hycyc
    cases n with
    | zero =>
        exact ⟨Submodule.Quotient.mk ⟨x, trivial⟩, rfl⟩
    | succ m =>
        have hdx_mem : tot2Diff C m x ∈ DegenSubmodule C m := by
          change (Submodule.Quotient.mk (tot2Diff C m x) : (Tot2Norm C).obj m) = 0 at hx
          exact (Submodule.Quotient.mk_eq_zero _).mp hx
        obtain ⟨w, hw⟩ : ∃ w : DegenSubmodule C (m + 1),
            degenDiff C m w = ⟨tot2Diff C m x, hdx_mem⟩ := by
          cases m with
          | zero => exact degen_cycle_is_boundary_zero C ⟨tot2Diff C 0 x, hdx_mem⟩
          | succ m' =>
              refine degen_cycle_is_boundary_succ C m' ⟨tot2Diff C (m' + 1) x, hdx_mem⟩ ?_
              refine Subtype.ext ?_
              change tot2Diff C m' (tot2Diff C (m' + 1) x) = 0
              exact LinearMap.congr_fun ((Tot2Fat C).d_comp_d m') x
        have hw' : tot2Diff C m w.1 = tot2Diff C m x := congrArg Subtype.val hw
        have hxcyc : x - w.1 ∈ (Tot2Fat C).cycles (m + 1) := by
          change tot2Diff C m (x - w.1) = 0
          rw [map_sub, hw', sub_self]
        refine ⟨Submodule.Quotient.mk ⟨x - w.1, hxcyc⟩, ?_⟩
        change (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (x - w.1), _⟩ :
          Homology (Tot2Norm C) (m + 1)) = Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hx⟩
        congr 1
        refine Subtype.ext ?_
        change (Submodule.Quotient.mk (x - w.1) : (Tot2Norm C).obj (m + 1)) =
          Submodule.Quotient.mk x
        refine (Submodule.Quotient.eq _).mpr ?_
        simpa using Submodule.neg_mem _ w.2

def chainIsoHomologyEquiv {X Y : ChainComplex R} (e : ChainIso X Y) (n : ℕ) :
    Homology X n ≃ₗ[R] Homology Y n where
  toFun := e.toFun.homologyMap n
  invFun := e.invFun.homologyMap n
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv a := by
    refine Quotient.inductionOn a fun x => ?_
    change Submodule.Quotient.mk ⟨e.invFun.f n (e.toFun.f n x.1), _⟩ = Submodule.Quotient.mk x
    congr 1; exact Subtype.ext (e.left_inv n x.1)
  right_inv b := by
    refine Quotient.inductionOn b fun y => ?_
    change Submodule.Quotient.mk ⟨e.toFun.f n (e.invFun.f n y.1), _⟩ = Submodule.Quotient.mk y
    congr 1; exact Subtype.ext (e.right_inv n y.1)

theorem tot1Fat_homology_equiv_tot1Norm (n : ℕ) :
    Nonempty (Homology (Tot1Fat C) n ≃ₗ[R] Homology (Tot1Norm C) n) :=
  ⟨(chainIsoHomologyEquiv (fatIso C) n).trans
    ((LinearEquiv.ofBijective ((tot2NormProj C).homologyMap n)
        (tot2NormProj_homology_bijective C n)).trans
      (chainIsoHomologyEquiv (chainIsoSymm (normIso C)) n))⟩

end SimplicialHelpers

/-! ### Part 6: Concrete realization on the simplicial circle `S¹_• = Δ¹ / ∂Δ¹` over `ℚ` -/

def s1Const0 (q : ℕ) : Fin (q + 1) →o Fin 2 := OrderHom.const _ 0

def s1Edge : Fin 2 →o Fin 2 := OrderHom.id

def s1Base (q : ℕ) : S1Simplex q := Quotient.mk (s1Setoid q) (s1Const0 q)

def s1Loop : S1Simplex 1 := Quotient.mk (s1Setoid 1) s1Edge

lemma s1Base_ne_s1Loop : s1Base 1 ≠ s1Loop := by
  intro h
  have hr := Quotient.exact h
  rcases hr with heq | ⟨_, hconst⟩
  · have := congrArg (fun f : Fin 2 →o Fin 2 => (f 1).val) heq
    simp [s1Const0, s1Edge] at this
  · have := hconst 0 1
    simp [s1Edge] at this

lemma s1Simplex0_eq (s : S1Simplex 0) : s = s1Base 0 := by
  refine Quotient.inductionOn s fun f => ?_
  apply Quotient.sound
  exact Or.inr ⟨fun i j => congrArg f (Fin.ext (by omega)),
                 fun i j => congrArg (s1Const0 0) (Fin.ext (by omega))⟩

lemma s1Simplex1_cases (s : S1Simplex 1) : s = s1Base 1 ∨ s = s1Loop := by
  refine Quotient.inductionOn s fun f => ?_
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have hmono : (f 0).val ≤ (f 1).val := f.monotone (by simp [Fin.le_def])
  by_cases hc : (f 0).val = (f 1).val
  · left
    apply Quotient.sound
    refine Or.inr ⟨fun i j => ?_, fun _ _ => rfl⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact Fin.ext hc | exact Fin.ext hc.symm
  · right
    apply Quotient.sound
    left
    ext i
    fin_cases i <;> simp [s1Edge] <;> omega

noncomputable def s1Eval0 : (Tot2Obj simplicialCircle 0) →ₗ[ℚ] ℚ :=
  (Finsupp.lapply (s1Base 0)).comp (LinearMap.proj (0 : Fin 1))

noncomputable def s1Eval1 : (Tot2Obj simplicialCircle 1) →ₗ[ℚ] ℚ :=
  (Finsupp.lapply s1Loop).comp (LinearMap.proj (0 : Fin 2))

lemma s1Degen0_eq_bot : DegenSubmodule simplicialCircle 0 = ⊥ := by
  ext x
  constructor
  · intro hx
    funext p
    have hp : p = 0 := Fin.ext (by omega)
    subst hp
    exact hx 0
  · intro hx; rw [hx]; exact Submodule.zero_mem _

lemma s1Eval1_kills_degen : DegenSubmodule simplicialCircle 1 ≤ LinearMap.ker s1Eval1 := by
  intro x hx
  have hx0 : (x 0 : S1Simplex 1 →₀ ℚ) ∈ degenComponent simplicialCircle 0 1 := hx 0
  have hle : degenComponent simplicialCircle 0 1 ≤
      LinearMap.ker (Finsupp.lapply (R := ℚ) s1Loop) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨y, rfl⟩
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    let y0 : S1Simplex 0 →₀ ℚ := y
    change Finsupp.lmapDomain ℚ ℚ (s1Map (codegen 0 0)) y0 s1Loop = 0
    have hy : y0 = y0 (s1Base 0) • Finsupp.single (s1Base 0) 1 := by
      ext s
      rw [s1Simplex0_eq s]
      simp
    rw [hy, map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have hmap : s1Map (codegen 0 0) (s1Base 0) = s1Base 1 := by
      apply Quotient.sound
      exact Or.inl rfl
    rw [hmap, Finsupp.smul_apply, Finsupp.single_eq_of_ne s1Base_ne_s1Loop.symm, smul_zero]
  exact hle hx0

lemma s1Degen1_mem_of_eval_zero {x : Tot2Obj simplicialCircle 1} (hx : s1Eval1 x = 0) :
    x ∈ DegenSubmodule simplicialCircle 1 := by
  intro p
  fin_cases p
  · change (x 0 : S1Simplex 1 →₀ ℚ) ∈ degenComponent simplicialCircle 0 1
    let f : S1Simplex 1 →₀ ℚ := x 0
    have hdecomp : f =
        Finsupp.lmapDomain ℚ ℚ (s1Map (codegen 0 0))
          (Finsupp.single (s1Base 0) (f (s1Base 1))) := by
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have hmap : s1Map (codegen 0 0) (s1Base 0) = s1Base 1 := by
        apply Quotient.sound; exact Or.inl rfl
      rw [hmap]
      ext s
      rcases s1Simplex1_cases s with rfl | rfl
      · simp
      · rw [Finsupp.single_eq_of_ne s1Base_ne_s1Loop.symm]
        exact hx
    change f ∈ degenComponent simplicialCircle 0 1
    rw [hdecomp]
    exact Submodule.mem_iSup_of_mem (ι := Fin 1)
      (p := fun i => LinearMap.range (simplicialCircle.degen 0 0 i))
      (0 : Fin 1) ⟨Finsupp.single (s1Base 0) (f (s1Base 1)), rfl⟩
  · exact Submodule.zero_mem _

lemma s1Degen_ge2 (q : ℕ) : degenComponent simplicialCircle 0 (q + 2) = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  induction f using Finsupp.induction with
  | zero => exact Submodule.zero_mem _
  | single_add s c f _ _ ih =>
      refine Submodule.add_mem _ ?_ (ih trivial)
      refine Quotient.inductionOn s (fun g => ?_)
      have hns : ¬ StrictMono g := by
        intro hsm
        have h01 : (g 0).val < (g 1).val := hsm (Fin.lt_def.mpr (by change 0 < 1; omega))
        have h12 : (g 1).val < (g 2).val := hsm (Fin.lt_def.mpr (by change 1 < 2; omega))
        have h2 := (g 2).isLt
        omega
      obtain ⟨j, hj⟩ := not_strictMono_adj g hns
      have hfac := factor_codegen g j hj
      have hpre :
          (Finsupp.single (Quotient.mk (s1Setoid (q + 2)) g) c : S1Simplex (q + 2) →₀ ℚ) =
          simplicialCircle.degen 0 (q + 1) j
            (Finsupp.single (Quotient.mk (s1Setoid (q + 1)) (g.comp (coface (q + 1) j.castSucc))) c) := by
        change (Finsupp.single (Quotient.mk (s1Setoid (q + 2)) g) c : S1Simplex (q + 2) →₀ ℚ) =
          Finsupp.lmapDomain ℚ ℚ (s1Map (codegen (q + 1) j))
            (Finsupp.single (Quotient.mk (s1Setoid (q + 1)) (g.comp (coface (q + 1) j.castSucc))) c)
        rw [Finsupp.lmapDomain_apply]
        have hmd := Finsupp.mapDomain_single
          (f := s1Map (codegen (q + 1) j))
          (a := Quotient.mk (s1Setoid (q + 1)) (g.comp (coface (q + 1) j.castSucc)))
          (b := c)
        rw [hmd]
        congr 1
        apply Quotient.sound
        exact Or.inl hfac
      have hmem : simplicialCircle.degen 0 (q + 1) j
          (Finsupp.single (Quotient.mk (s1Setoid (q + 1)) (g.comp (coface (q + 1) j.castSucc))) c) ∈
          degenComponent simplicialCircle 0 (q + 2) :=
        Submodule.mem_iSup_of_mem (ι := Fin (q + 2))
          (p := fun i => LinearMap.range (simplicialCircle.degen 0 (q + 1) i))
          j ⟨_, rfl⟩
      exact hpre.symm ▸ hmem

lemma s1Tot2Norm_subsingleton (n : ℕ) :
    Subsingleton ((Tot2Norm simplicialCircle).obj (n + 2)) := by
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun x y => ?_
  refine (Submodule.Quotient.eq _).mpr ?_
  intro p
  match p with
  | ⟨0, _⟩ =>
      change ((x - y) 0 : S1Simplex (n + 2) →₀ ℚ) ∈ degenComponent simplicialCircle 0 (n + 2)
      rw [s1Degen_ge2]; trivial
  | ⟨p' + 1, hp'⟩ =>
      change (x - y) ⟨p' + 1, hp'⟩ ∈ degenComponent simplicialCircle (p' + 1) (n + 2 - (p' + 1))
      have hzero : (x - y) ⟨p' + 1, hp'⟩ = (0 : PUnit) := rfl
      rw [hzero]
      exact Submodule.zero_mem _

lemma s1Tot2Norm_d0_eq_zero : (Tot2Norm simplicialCircle).d 0 = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  change (Submodule.Quotient.mk (tot2Diff simplicialCircle 0 x) : (Tot2Norm simplicialCircle).obj 0) = 0
  rw [Submodule.Quotient.mk_eq_zero, s1Degen0_eq_bot]
  change tot2Diff simplicialCircle 0 x = 0
  funext p
  have hp : p = 0 := Fin.ext (by omega)
  subst hp
  change (0 : simplicialCircle.obj 0 0) +
    (-1 : ℚ) ^ 0 • simplicialCircle.dh 0 0 (x 0) = 0
  rw [zero_add, pow_zero, one_smul]
  let f : S1Simplex 1 →₀ ℚ := x 0
  have hdh : simplicialCircle.dh 0 0 f = 0 := by
    have hx : f =
        f (s1Base 1) • Finsupp.single (s1Base 1) 1 +
        f s1Loop • Finsupp.single s1Loop 1 := by
      ext s
      rcases s1Simplex1_cases s with rfl | rfl
      · simp [Finsupp.single_eq_of_ne s1Base_ne_s1Loop]
      · simp [Finsupp.single_eq_of_ne s1Base_ne_s1Loop.symm]
    calc
      simplicialCircle.dh 0 0 f
        = simplicialCircle.dh 0 0
            (f (s1Base 1) • Finsupp.single (s1Base 1) 1 +
             f s1Loop • Finsupp.single s1Loop 1) := congrArg (simplicialCircle.dh 0 0) hx
      _ = f (s1Base 1) • simplicialCircle.dh 0 0 (Finsupp.single (s1Base 1) 1) +
          f s1Loop • simplicialCircle.dh 0 0 (Finsupp.single s1Loop 1) := by
            have hadd := map_add (simplicialCircle.dh 0 0)
              (f (s1Base 1) • Finsupp.single (s1Base 1) 1)
              (f s1Loop • Finsupp.single s1Loop 1)
            have hs1 := map_smul (simplicialCircle.dh 0 0)
              (f (s1Base 1)) (Finsupp.single (s1Base 1) 1)
            have hs2 := map_smul (simplicialCircle.dh 0 0)
              (f s1Loop) (Finsupp.single s1Loop 1)
            exact hadd.trans (congrArg₂ (· + ·) hs1 hs2)
      _ = 0 := by
            have hkill : ∀ s : S1Simplex 1,
                simplicialCircle.dh 0 0 (Finsupp.single s 1) = 0 := by
              intro s
              simp only [SimplicialChainComplex.dh, LinearMap.sum_apply, LinearMap.smul_apply,
                SimplicialChainComplex.face]
              rw [Fin.sum_univ_two]
              simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
              change Finsupp.lmapDomain ℚ ℚ (s1Map (coface 0 0)) (Finsupp.single s 1) +
                -Finsupp.lmapDomain ℚ ℚ (s1Map (coface 0 1)) (Finsupp.single s 1) = 0
              rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
                Finsupp.mapDomain_single, Finsupp.mapDomain_single,
                s1Simplex0_eq (s1Map (coface 0 0) s), s1Simplex0_eq (s1Map (coface 0 1) s),
                add_neg_cancel]
            rw [hkill (s1Base 1), hkill s1Loop, smul_zero, smul_zero, add_zero]
  exact hdh

noncomputable def s1H0Equiv : Homology (Tot2Norm simplicialCircle) 0 ≃ₗ[ℚ] ℚ :=
  let evalQ : (Tot2Norm simplicialCircle).obj 0 →ₗ[ℚ] ℚ :=
    Submodule.liftQ (DegenSubmodule simplicialCircle 0) s1Eval0
      (by rw [s1Degen0_eq_bot]; exact bot_le)
  let h0toQ : Homology (Tot2Norm simplicialCircle) 0 →ₗ[ℚ] ℚ :=
    Submodule.liftQ ((Tot2Norm simplicialCircle).boundaries 0)
      (evalQ.comp ((Tot2Norm simplicialCircle).cycles 0).subtype)
      (by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        change (Tot2Norm simplicialCircle).d 0 y = x at hy
        rw [s1Tot2Norm_d0_eq_zero, LinearMap.zero_apply] at hy
        change evalQ x = 0
        rw [← hy, map_zero])
  LinearEquiv.ofBijective h0toQ
    ⟨by
      intro a b hab
      refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
      refine (Submodule.Quotient.eq _).mpr ?_
      refine ⟨0, ?_⟩
      change (Tot2Norm simplicialCircle).d 0 0 = (x - y).1
      rw [s1Tot2Norm_d0_eq_zero, LinearMap.zero_apply]
      have hdiff : evalQ (x.1 - y.1) = 0 := by
        change evalQ x.1 = evalQ y.1 at hxy
        rw [map_sub, hxy, sub_self]
      have hxy0 : ∀ u : (Tot2Norm simplicialCircle).obj 0, evalQ u = 0 → u = 0 := by
        intro u hu
        refine Quotient.inductionOn u (fun z hz => ?_) hu
        change (show S1Simplex 0 →₀ ℚ from z 0) (s1Base 0) = 0 at hz
        change (Submodule.mkQ (DegenSubmodule simplicialCircle 0) z) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, s1Degen0_eq_bot]
        funext p
        have hp : p = 0 := Fin.ext (by omega)
        subst hp
        let z0 : S1Simplex 0 →₀ ℚ := z 0
        change z0 = 0
        ext s
        rw [s1Simplex0_eq s]
        exact hz
      exact (hxy0 (x.1 - y.1) hdiff).symm,
     by
      intro c
      let x : Tot2Obj simplicialCircle 0 := fun p =>
        match p with
        | ⟨0, _⟩ => Finsupp.single (s1Base 0) c
      refine ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, trivial⟩, ?_⟩
      change (Finsupp.single (s1Base 0) c : S1Simplex 0 →₀ ℚ) (s1Base 0) = c
      simp⟩

noncomputable def s1H1Equiv : Homology (Tot2Norm simplicialCircle) 1 ≃ₗ[ℚ] ℚ :=
  let evalQ : (Tot2Norm simplicialCircle).obj 1 →ₗ[ℚ] ℚ :=
    Submodule.liftQ (DegenSubmodule simplicialCircle 1) s1Eval1 s1Eval1_kills_degen
  let h1toQ : Homology (Tot2Norm simplicialCircle) 1 →ₗ[ℚ] ℚ :=
    Submodule.liftQ ((Tot2Norm simplicialCircle).boundaries 1)
      (evalQ.comp ((Tot2Norm simplicialCircle).cycles 1).subtype)
      (by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        haveI := s1Tot2Norm_subsingleton 0
        have hy0 : y = 0 := Subsingleton.elim y 0
        change (Tot2Norm simplicialCircle).d 1 y = x at hy
        rw [hy0, map_zero] at hy
        change evalQ x = 0
        rw [← hy, map_zero])
  LinearEquiv.ofBijective h1toQ
    ⟨by
      intro a b hab
      refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
      refine (Submodule.Quotient.eq _).mpr ?_
      refine ⟨0, ?_⟩
      rw [map_zero]
      have hdiff : evalQ (x.1 - y.1) = 0 := by
        change evalQ x.1 = evalQ y.1 at hxy
        rw [map_sub, hxy, sub_self]
      have hxy0 : ∀ u : (Tot2Norm simplicialCircle).obj 1, evalQ u = 0 → u = 0 := by
        intro u hu
        refine Quotient.inductionOn u (fun z hz => ?_) hu
        change (Submodule.mkQ (DegenSubmodule simplicialCircle 1) z) = 0
        exact (Submodule.Quotient.mk_eq_zero (DegenSubmodule simplicialCircle 1)).mpr
          (s1Degen1_mem_of_eval_zero hz)
      exact (hxy0 (x.1 - y.1) hdiff).symm,
     by
      intro c
      let x : Tot2Obj simplicialCircle 1 := fun p =>
        match p with
        | ⟨0, _⟩ => Finsupp.single s1Loop c
        | ⟨1, _⟩ => 0
      have hxcyc : (Submodule.Quotient.mk x : (Tot2Norm simplicialCircle).obj 1) ∈
          (Tot2Norm simplicialCircle).cycles 1 := by
        change (Tot2Norm simplicialCircle).d 0 (Submodule.Quotient.mk x) = 0
        rw [s1Tot2Norm_d0_eq_zero]
        rfl
      refine ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hxcyc⟩, ?_⟩
      change (Finsupp.single s1Loop c : S1Simplex 1 →₀ ℚ) s1Loop = c
      simp⟩

theorem s1_realization :
    Nonempty (Homology (Tot1Norm simplicialCircle) 0 ≃ₗ[ℚ] ℚ) ∧
    Nonempty (Homology (Tot1Norm simplicialCircle) 1 ≃ₗ[ℚ] ℚ) ∧
    (∀ n, Subsingleton (Homology (Tot1Norm simplicialCircle) (n + 2))) ∧
    (∃ x : (DegenComplex simplicialCircle).obj 1, x ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨(chainIsoHomologyEquiv (normIso simplicialCircle) 0).trans s1H0Equiv⟩
  · exact ⟨(chainIsoHomologyEquiv (normIso simplicialCircle) 1).trans s1H1Equiv⟩
  · intro n
    have hsub : Subsingleton ((Tot2Norm simplicialCircle).obj (n + 2)) := s1Tot2Norm_subsingleton n
    have hsubH2 : Subsingleton (Homology (Tot2Norm simplicialCircle) (n + 2)) := by
      refine ⟨fun a b => ?_⟩
      refine Quotient.inductionOn₂ a b fun x y => ?_
      congr 1; exact Subtype.ext (Subsingleton.elim x.1 y.1)
    exact (chainIsoHomologyEquiv (normIso simplicialCircle) (n + 2)).toEquiv.subsingleton
  · let x : Tot2Obj simplicialCircle 1 := fun p =>
      match p with
      | ⟨0, _⟩ => Finsupp.single (s1Base 1) 1
      | ⟨1, _⟩ => 0
    have hxmem : x ∈ DegenSubmodule simplicialCircle 1 := by
      refine s1Degen1_mem_of_eval_zero ?_
      change (Finsupp.single (s1Base 1) (1 : ℚ) : S1Simplex 1 →₀ ℚ) s1Loop = 0
      exact Finsupp.single_eq_of_ne s1Base_ne_s1Loop.symm
    refine ⟨⟨x, hxmem⟩, ?_⟩
    intro h0
    have := congrArg (fun z : DegenSubmodule simplicialCircle 1 =>
      (show S1Simplex 1 →₀ ℚ from z.1 0) (s1Base 1)) h0
    change (Finsupp.single (s1Base 1) (1 : ℚ) : S1Simplex 1 →₀ ℚ) (s1Base 1) = 0 at this
    simp at this

end OMA.P_mo_233594

theorem OMA.solution : type_of% @OMA.S_mo_233594.main := by
  refine ⟨fun {R} [CommRing R] C => ?_, OMA.P_mo_233594.s1_realization⟩
  exact ⟨OMA.P_mo_233594.tot2Fat_iso_tot1Fat C,
    OMA.P_mo_233594.tot2Norm_iso_tot1Norm C,
    OMA.P_mo_233594.degen_acyclic C,
    OMA.P_mo_233594.tot2NormProj_homology_bijective C,
    OMA.P_mo_233594.tot1Fat_homology_equiv_tot1Norm C⟩
