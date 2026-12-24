import OMAStatements.S_mo_303583
import Mathlib
-- Credit: @pankajarm
namespace OMA.X151W4

open OMA.S_mo_303583

theorem finSum_eq : ∀ (n : ℕ) (a : Fin n → ℕ), finSum n a = ∑ i, a i
  | 0, a => by simp [finSum]
  | n+1, a => by rw [finSum, finSum_eq n, Fin.sum_univ_castSucc]

theorem finSumK_eq {K : Type} [Field K] : ∀ (n : ℕ) (f : Fin n → K), finSumK n f = ∑ i, f i
  | 0, a => by simp [finSumK]
  | n+1, a => by rw [finSumK, finSumK_eq n, Fin.sum_univ_castSucc]

def pre {n : ℕ} (a : Fin n → ℕ) (r : Fin n) : ℕ := ∑ i : Fin n, if i < r then a i else 0

theorem fts_lt (n : ℕ) (a : Fin (n+1) → ℕ) (u : Fin (finSum (n+1) a))
    (h : u.val < finSum n (fun i => a i.castSucc)) :
    finToSigma u = ⟨(finToSigma (a := fun i => a i.castSucc) ⟨u.val, h⟩).1.castSucc,
      (finToSigma (a := fun i => a i.castSucc) ⟨u.val, h⟩).2⟩ := by
  conv_lhs => rw [finToSigma]
  rw [dif_pos h]

theorem fts_ge (n : ℕ) (a : Fin (n+1) → ℕ) (u : Fin (finSum (n+1) a))
    (h : ¬ u.val < finSum n (fun i => a i.castSucc)) :
    (finToSigma u).1 = Fin.last n ∧
      (finToSigma u).2.val = u.val - finSum n (fun i => a i.castSucc) := by
  conv_lhs => rw [finToSigma]
  rw [dif_neg h]
  simp only [true_and]
  conv_lhs => rw [finToSigma]
  rw [dif_neg h]

theorem fts_val : ∀ (n : ℕ) (a : Fin n → ℕ) (u : Fin (finSum n a)),
    u.val = pre a (finToSigma u).1 + (finToSigma u).2.val
  | 0, a, u => u.elim0
  | n+1, a, u => by
    have IH := fts_val n (fun i => a i.castSucc)
    by_cases h : u.val < finSum n (fun i => a i.castSucc)
    · rw [fts_lt n a u h]
      have := IH ⟨u.val, h⟩
      simp only at this ⊢
      refine this.trans ?_
      congr 1
      simp only [pre]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc_lt_castSucc_iff]
      intro hh; exact absurd hh (not_lt.mpr (Fin.castSucc_lt_last _).le)
    · obtain ⟨h1, h2⟩ := fts_ge n a u h
      have hp : pre a (finToSigma u).1 = finSum n (fun i => a i.castSucc) := by
        rw [h1]
        simp only [pre]
        rw [Fin.sum_univ_castSucc]
        have : ∀ i : Fin n, (i.castSucc < Fin.last n) := fun i => Fin.castSucc_lt_last i
        simp only [this, if_true, lt_irrefl, if_false, add_zero]
        rw [← finSum_eq]
      rw [hp, h2]
      omega

theorem fts_inj (n : ℕ) (a : Fin n → ℕ) : Function.Injective (finToSigma (n := n) (a := a)) := by
  intro u v h
  apply Fin.ext
  rw [fts_val n a u, fts_val n a v, h]

theorem fts_bij (n : ℕ) (a : Fin n → ℕ) : Function.Bijective (finToSigma (n := n) (a := a)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fts_inj n a, ?_⟩
  simp [finSum_eq]

noncomputable def eS (n : ℕ) (a : Fin n → ℕ) : Fin (finSum n a) ≃ (Σ r, Fin (a r)) :=
  Equiv.ofBijective _ (fts_bij n a)

theorem eS_apply (n : ℕ) (a : Fin n → ℕ) (u) : eS n a u = finToSigma u := rfl

theorem fts_symm (n : ℕ) (a : Fin n → ℕ) (p) : finToSigma ((eS n a).symm p) = p :=
  (eS n a).apply_symm_apply p

theorem ftp_val1 {a b : ℕ} (z : Fin (a * b)) : (finToPair z).1.val = z.val / b := rfl
theorem ftp_val2 {a b : ℕ} (z : Fin (a * b)) : (finToPair z).2.val = z.val % b := rfl

theorem ftp_ptf {a b : ℕ} (x : Fin a) (y : Fin b) : finToPair (pairToFin x y) = (x, y) := by
  have hy := y.isLt
  ext
  · simp only [ftp_val1, pairToFin]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy]; simp
  · simp only [ftp_val2, pairToFin]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

theorem ptf_ftp {a b : ℕ} (z : Fin (a * b)) : pairToFin (finToPair z).1 (finToPair z).2 = z := by
  apply Fin.ext
  simp only [pairToFin, ftp_val1, ftp_val2]
  exact Nat.div_add_mod' z.val b

theorem sum_fin_sum {K : Type} [AddCommMonoid K] (n : ℕ) (a : Fin n → ℕ) (F : Fin (finSum n a) → K) :
    ∑ u, F u = ∑ r : Fin n, ∑ t : Fin (a r), F ((eS n a).symm ⟨r, t⟩) := by
  rw [← Equiv.sum_comp (eS n a).symm, Fintype.sum_sigma]

theorem sum_fin_mul {K : Type} [AddCommMonoid K] (a b : ℕ) (F : Fin (a * b) → K) :
    ∑ u, F u = ∑ x : Fin a, ∑ y : Fin b, F (pairToFin x y) := by
  rw [← Finset.sum_product']
  let e : Fin a × Fin b ≃ Fin (a * b) :=
    { toFun := fun p => pairToFin p.1 p.2, invFun := finToPair,
      left_inv := fun p => by simp [ftp_ptf], right_inv := fun z => ptf_ftp z }
  exact (Equiv.sum_comp e F).symm

/-! TwoIso facts -/

theorem vcomp_vid {K : Type} [Field K] {n m : ℕ} {φ ψ : OneCell n m} (α : TwoCell K φ ψ) :
    vcomp (vid ψ) α = α := by
  funext i j a c
  simp only [vcomp, vid, finSumK_eq]
  simp

theorem vcomp_vid' {K : Type} [Field K] {n m : ℕ} {φ ψ : OneCell n m} (α : TwoCell K φ ψ) :
    vcomp α (vid φ) = α := by
  funext i j a c
  simp only [vcomp, vid, finSumK_eq]
  simp

def isoRefl (K : Type) [Field K] {n m : ℕ} (φ : OneCell n m) : TwoIso K φ φ :=
  ⟨vid φ, vid φ, vcomp_vid _, vcomp_vid _⟩

theorem iso_of_eq (K : Type) [Field K] {n m : ℕ} {φ ψ : OneCell n m} (h : φ = ψ) :
    Nonempty (TwoIso K φ ψ) := h ▸ ⟨isoRefl K φ⟩

theorem card_le_of_mul {K : Type} [Field K] {a b : ℕ} (A : Matrix (Fin a) (Fin b) K)
    (B : Matrix (Fin b) (Fin a) K) (h : A * B = 1) : a ≤ b := by
  have h1 : (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
  have h2 : A.rank ≤ b := by simpa using Matrix.rank_le_width A
  rw [h, Matrix.rank_one] at h1
  simp at h1; omega

theorem eq_of_iso {K : Type} [Field K] {n m : ℕ} {φ ψ : OneCell n m} (I : TwoIso K φ ψ) :
    φ = ψ := by
  funext i j
  have e1 := congrFun (congrFun I.to_inv i) j
  have e2 := congrFun (congrFun I.inv_to i) j
  let A : Matrix (Fin (ψ i j)) (Fin (φ i j)) K := fun a b => I.toCell i j a b
  let B : Matrix (Fin (φ i j)) (Fin (ψ i j)) K := fun a b => I.invCell i j a b
  have hAB : A * B = 1 := by
    ext a c
    have := congrFun (congrFun e1 a) c
    simp only [vcomp, vid, finSumK_eq] at this
    rw [Matrix.mul_apply, Matrix.one_apply]; exact this
  have hBA : B * A = 1 := by
    ext a c
    have := congrFun (congrFun e2 a) c
    simp only [vcomp, vid, finSumK_eq] at this
    rw [Matrix.mul_apply, Matrix.one_apply]; exact this
  exact le_antisymm (card_le_of_mul B A hBA) (card_le_of_mul A B hAB)


/-! val-level characterisations of the structural cells -/

theorem rUI_eq {K : Type} [Field K] {n m : ℕ} (f : OneCell n m) (i : Fin m) (j : Fin n)
    (u : Fin (comp1 f (id1 n) i j)) (v : Fin (f i j)) :
    rightUnitorInv (K := K) f i j u v =
      if (finToSigma u).1 = j ∧ (finToPair (finToSigma u).2).1.val = v.val then 1 else 0 := by
  simp only [rightUnitorInv]
  generalize finToSigma u = p
  rcases p with ⟨r, t⟩
  by_cases h : r = j
  · subst h; simp [Fin.ext_iff]
  · simp [h]

theorem lU_eq {K : Type} [Field K] {n m : ℕ} (f : OneCell n m) (i : Fin m) (j : Fin n)
    (a : Fin (f i j)) (v : Fin (comp1 (id1 m) f i j)) :
    leftUnitor (K := K) f i j a v =
      if (finToSigma v).1 = i ∧ a.val = (finToPair (finToSigma v).2).2.val then 1 else 0 := by
  simp only [leftUnitor]
  generalize finToSigma v = p
  rcases p with ⟨r, t⟩
  by_cases h : r = i
  · subst h; simp [Fin.ext_iff]
  · simp [h]

theorem rU_eq {K : Type} [Field K] {n m : ℕ} (f : OneCell n m) (i : Fin m) (j : Fin n)
    (a : Fin (f i j)) (v : Fin (comp1 f (id1 n) i j)) :
    rightUnitor (K := K) f i j a v =
      if (finToSigma v).1 = j ∧ a.val = (finToPair (finToSigma v).2).1.val then 1 else 0 := by
  simp only [rightUnitor]
  generalize finToSigma v = p
  rcases p with ⟨r, t⟩
  by_cases h : r = j
  · subst h; simp [Fin.ext_iff]
  · simp [h]

theorem lUI_eq {K : Type} [Field K] {n m : ℕ} (f : OneCell n m) (i : Fin m) (j : Fin n)
    (u : Fin (comp1 (id1 m) f i j)) (b : Fin (f i j)) :
    leftUnitorInv (K := K) f i j u b =
      if (finToSigma u).1 = i ∧ (finToPair (finToSigma u).2).2.val = b.val then 1 else 0 := by
  simp only [leftUnitorInv]
  generalize finToSigma u = p
  rcases p with ⟨r, t⟩
  by_cases h : r = i
  · subst h; simp [Fin.ext_iff]
  · simp [h]

theorem ftp_cast1 {a b a' b' : ℕ} (h : a * b = a' * b') (hb : b = b') (z : Fin (a * b)) :
    (finToPair (Fin.cast h z)).1.val = (finToPair z).1.val := by
  subst hb; simp only [ftp_val1, Fin.val_cast]

theorem ftp_cast2 {a b a' b' : ℕ} (h : a * b = a' * b') (hb : b = b') (z : Fin (a * b)) :
    (finToPair (Fin.cast h z)).2.val = (finToPair z).2.val := by
  subst hb; simp only [ftp_val2, Fin.val_cast]

theorem aCI_eq {K : Type} [Field K] {n m p q : ℕ}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (u : Fin (comp1 (comp1 χ ψ) φ i j)) (v : Fin (comp1 χ (comp1 ψ φ) i j)) :
    assocCellInv (K := K) χ ψ φ i j u v =
      if (finToSigma v).1 = (finToSigma (finToPair (finToSigma u).2).1).1 ∧
         (finToSigma (finToPair (finToSigma v).2).2).1 = (finToSigma u).1 ∧
         (finToPair (finToSigma (finToPair (finToSigma u).2).1).2).1.val =
           (finToPair (finToSigma v).2).1.val ∧
         (finToPair (finToSigma (finToPair (finToSigma u).2).1).2).2.val =
           (finToPair (finToSigma (finToPair (finToSigma v).2).2).2).1.val ∧
         (finToPair (finToSigma u).2).2.val =
           (finToPair (finToSigma (finToPair (finToSigma v).2).2).2).2.val
      then 1 else 0 := by
  simp only [assocCellInv]
  generalize_proofs pf1 pf2
  revert pf1 pf2
  generalize finToSigma v = P'
  generalize finToSigma u = P
  rcases P with ⟨r, t⟩
  simp only
  generalize finToPair t = AB
  rcases AB with ⟨A, B⟩
  simp only
  generalize finToSigma A = Q
  rcases Q with ⟨s, t'⟩
  simp only
  rcases P' with ⟨s', t2⟩
  simp only
  intro pf1 pf2
  by_cases hs : s' = s
  · subst hs
    rw [dif_pos rfl]
    split_ifs with h1 h2 h3 h3 h3
    · rfl
    · exact absurd ⟨rfl, h1, congrArg Fin.val h2.1,
        (congrArg Fin.val h2.2.1).trans (ftp_cast1 _ (congrArg (fun x => φ x j) h1) _),
        (congrArg Fin.val h2.2.2).trans (ftp_cast2 _ (congrArg (fun x => φ x j) h1) _)⟩ h3
    · exact absurd ⟨Fin.ext h3.2.2.1,
        Fin.ext (h3.2.2.2.1.trans (ftp_cast1 _ (congrArg (fun x => φ x j) h1) _).symm),
        Fin.ext (h3.2.2.2.2.trans (ftp_cast2 _ (congrArg (fun x => φ x j) h1) _).symm)⟩ h2
    · rfl
    · exact absurd h3.2.1 h1
    · rfl
  · simp [hs]


def unitF (K : Type) [Field K] {n m : ℕ} (g : OneCell m n) :
    TwoCell K (id1 n) (comp1 g (op1 g)) :=
  fun i j z _ => if i = j ∧ (finToPair (finToSigma z).2).1.val = (finToPair (finToSigma z).2).2.val
    then 1 else 0

def counitF (K : Type) [Field K] {n m : ℕ} (g : OneCell m n) :
    TwoCell K (comp1 (op1 g) g) (id1 m) :=
  fun i j _ z => if i = j ∧ (finToPair (finToSigma z).2).1.val = (finToPair (finToSigma z).2).2.val
    then 1 else 0

theorem hA_eq {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin m) (j : Fin n)
    (w : Fin (comp1 (op1 g) (comp1 g (op1 g)) i j)) (u : Fin (comp1 (op1 g) (id1 n) i j)) :
    hcomp (vid (K := K) (op1 g)) (unitF K g) i j w u =
      if (finToSigma u).1 = (finToSigma w).1 ∧
        (finToPair (finToSigma w).2).1.val = (finToPair (finToSigma u).2).1.val ∧
        (finToSigma w).1 = j ∧
        (finToPair (finToSigma (finToPair (finToSigma w).2).2).2).1.val =
          (finToPair (finToSigma (finToPair (finToSigma w).2).2).2).2.val then 1 else 0 := by
  simp only [hcomp]
  generalize finToSigma u = P'
  generalize finToSigma w = P
  rcases P with ⟨r, t⟩
  rcases P' with ⟨r', t'⟩
  by_cases h : r' = r
  · subst h
    simp only [dif_pos, vid, unitF, Fin.ext_iff, true_and]
    split_ifs <;> simp_all
  · simp [h]

theorem hB_eq {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin m) (j : Fin n)
    (w1 : Fin (comp1 (id1 m) (op1 g) i j)) (w2 : Fin (comp1 (comp1 (op1 g) g) (op1 g) i j)) :
    hcomp (counitF K g) (vid (K := K) (op1 g)) i j w1 w2 =
      if (finToSigma w2).1 = (finToSigma w1).1 ∧ i = (finToSigma w1).1 ∧
        (finToPair (finToSigma (finToPair (finToSigma w2).2).1).2).1.val =
          (finToPair (finToSigma (finToPair (finToSigma w2).2).1).2).2.val ∧
        (finToPair (finToSigma w1).2).2.val = (finToPair (finToSigma w2).2).2.val then 1 else 0 := by
  simp only [hcomp]
  generalize finToSigma w1 = P
  generalize finToSigma w2 = P'
  rcases P with ⟨r, t⟩
  rcases P' with ⟨r', t'⟩
  by_cases h : r' = r
  · subst h
    simp only [dif_pos, vid, counitF, Fin.ext_iff, true_and]
    split_ifs <;> simp_all
  · simp [h]

theorem hC_eq {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin n) (j : Fin m)
    (u : Fin (comp1 g (id1 m) i j)) (v : Fin (comp1 g (comp1 (op1 g) g) i j)) :
    hcomp (vid (K := K) g) (counitF K g) i j u v =
      if (finToSigma v).1 = (finToSigma u).1 ∧
        (finToPair (finToSigma u).2).1.val = (finToPair (finToSigma v).2).1.val ∧
        (finToSigma u).1 = j ∧
        (finToPair (finToSigma (finToPair (finToSigma v).2).2).2).1.val =
          (finToPair (finToSigma (finToPair (finToSigma v).2).2).2).2.val then 1 else 0 := by
  simp only [hcomp]
  generalize finToSigma u = P
  generalize finToSigma v = P'
  rcases P with ⟨r, t⟩
  rcases P' with ⟨r', t'⟩
  by_cases h : r' = r
  · subst h
    simp only [dif_pos, vid, counitF, Fin.ext_iff, true_and]
    split_ifs <;> simp_all
  · simp [h]

theorem hD_eq {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin n) (j : Fin m)
    (u : Fin (comp1 (comp1 g (op1 g)) g i j)) (v : Fin (comp1 (id1 n) g i j)) :
    hcomp (unitF K g) (vid (K := K) g) i j u v =
      if (finToSigma v).1 = (finToSigma u).1 ∧ i = (finToSigma u).1 ∧
        (finToPair (finToSigma (finToPair (finToSigma u).2).1).2).1.val =
          (finToPair (finToSigma (finToPair (finToSigma u).2).1).2).2.val ∧
        (finToPair (finToSigma u).2).2.val = (finToPair (finToSigma v).2).2.val then 1 else 0 := by
  simp only [hcomp]
  generalize finToSigma u = P
  generalize finToSigma v = P'
  rcases P with ⟨r, t⟩
  rcases P' with ⟨r', t'⟩
  by_cases h : r' = r
  · subst h
    simp only [dif_pos, vid, unitF, Fin.ext_iff, true_and]
    split_ifs <;> simp_all
  · simp [h]


noncomputable def enc {n m p : ℕ} (ψ : OneCell m p) (φ : OneCell n m) (i : Fin p) (j : Fin n) (r : Fin m)
    (x : Fin (ψ i r)) (y : Fin (φ r j)) : Fin (comp1 ψ φ i j) :=
  (eS m (fun r => ψ i r * φ r j)).symm ⟨r, pairToFin x y⟩

theorem sum_comp1 {K : Type} [AddCommMonoid K] {n m p : ℕ} (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin p) (j : Fin n) (F : Fin (comp1 ψ φ i j) → K) :
    ∑ u, F u = ∑ r : Fin m, ∑ x : Fin (ψ i r), ∑ y : Fin (φ r j),
      F (enc ψ φ i j r x y) := by
  refine (sum_fin_sum m (fun r => ψ i r * φ r j) F).trans ?_
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [sum_fin_mul]
  rfl

/-! accessors -/

def dR {n m p : ℕ} (ψ : OneCell m p) (φ : OneCell n m) (i : Fin p) (j : Fin n)
    (u : Fin (comp1 ψ φ i j)) : Fin m := (finToSigma u).1
def dX {n m p : ℕ} (ψ : OneCell m p) (φ : OneCell n m) (i : Fin p) (j : Fin n)
    (u : Fin (comp1 ψ φ i j)) : ℕ := (finToPair (finToSigma u).2).1.val
def dY {n m p : ℕ} (ψ : OneCell m p) (φ : OneCell n m) (i : Fin p) (j : Fin n)
    (u : Fin (comp1 ψ φ i j)) : ℕ := (finToPair (finToSigma u).2).2.val

def nR {n m p q : ℕ} (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (u : Fin (comp1 χ (comp1 ψ φ) i j)) : Fin m :=
  dR ψ φ (dR χ (comp1 ψ φ) i j u) j (finToPair (finToSigma u).2).2
def nX {n m p q : ℕ} (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (u : Fin (comp1 χ (comp1 ψ φ) i j)) : ℕ :=
  dX ψ φ (dR χ (comp1 ψ φ) i j u) j (finToPair (finToSigma u).2).2
def nY {n m p q : ℕ} (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (u : Fin (comp1 χ (comp1 ψ φ) i j)) : ℕ :=
  dY ψ φ (dR χ (comp1 ψ φ) i j u) j (finToPair (finToSigma u).2).2

def mR {n m p q : ℕ} (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (u : Fin (comp1 (comp1 χ ψ) φ i j)) : Fin p :=
  dR χ ψ i (dR (comp1 χ ψ) φ i j u) (finToPair (finToSigma u).2).1
def mX {n m p q : ℕ} (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (u : Fin (comp1 (comp1 χ ψ) φ i j)) : ℕ :=
  dX χ ψ i (dR (comp1 χ ψ) φ i j u) (finToPair (finToSigma u).2).1
def mY {n m p q : ℕ} (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (u : Fin (comp1 (comp1 χ ψ) φ i j)) : ℕ :=
  dY χ ψ i (dR (comp1 χ ψ) φ i j u) (finToPair (finToSigma u).2).1

section enc
variable {n m p q : ℕ}

theorem dR_enc (ψ : OneCell m p) (φ : OneCell n m) (i : Fin p) (j : Fin n) (r : Fin m)
    (x : Fin (ψ i r)) (y : Fin (φ r j)) :
    dR ψ φ i j (enc ψ φ i j r x y) = r := by
  simp only [dR, enc]; rw [fts_symm]

theorem dX_enc (ψ : OneCell m p) (φ : OneCell n m) (i : Fin p) (j : Fin n) (r : Fin m)
    (x : Fin (ψ i r)) (y : Fin (φ r j)) :
    dX ψ φ i j (enc ψ φ i j r x y) = x.val := by
  simp only [dX, enc]; rw [fts_symm]; erw [ftp_ptf]

theorem dY_enc (ψ : OneCell m p) (φ : OneCell n m) (i : Fin p) (j : Fin n) (r : Fin m)
    (x : Fin (ψ i r)) (y : Fin (φ r j)) :
    dY ψ φ i j (enc ψ φ i j r x y) = y.val := by
  simp only [dY, enc]; rw [fts_symm]; erw [ftp_ptf]

theorem nR_enc (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (s : Fin p) (x : Fin (χ i s)) (y : Fin (comp1 ψ φ s j)) :
    nR χ ψ φ i j (enc χ (comp1 ψ φ) i j s x y) =
      dR ψ φ s j y := by
  simp only [nR, dR, enc]; rw [fts_symm]; erw [ftp_ptf]

theorem nX_enc (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (s : Fin p) (x : Fin (χ i s)) (y : Fin (comp1 ψ φ s j)) :
    nX χ ψ φ i j (enc χ (comp1 ψ φ) i j s x y) =
      dX ψ φ s j y := by
  simp only [nX, dR, dX, enc]; rw [fts_symm]; erw [ftp_ptf]

theorem nY_enc (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (s : Fin p) (x : Fin (χ i s)) (y : Fin (comp1 ψ φ s j)) :
    nY χ ψ φ i j (enc χ (comp1 ψ φ) i j s x y) =
      dY ψ φ s j y := by
  simp only [nY, dR, dY, enc]; rw [fts_symm]; erw [ftp_ptf]

theorem mR_enc (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (r : Fin m) (x : Fin (comp1 χ ψ i r)) (y : Fin (φ r j)) :
    mR χ ψ φ i j (enc (comp1 χ ψ) φ i j r x y) =
      dR χ ψ i r x := by
  simp only [mR, dR, enc]; rw [fts_symm]; erw [ftp_ptf]

theorem mX_enc (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (r : Fin m) (x : Fin (comp1 χ ψ i r)) (y : Fin (φ r j)) :
    mX χ ψ φ i j (enc (comp1 χ ψ) φ i j r x y) =
      dX χ ψ i r x := by
  simp only [mX, dR, dX, enc]; rw [fts_symm]; erw [ftp_ptf]

theorem mY_enc (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (r : Fin m) (x : Fin (comp1 χ ψ i r)) (y : Fin (φ r j)) :
    mY χ ψ φ i j (enc (comp1 χ ψ) φ i j r x y) =
      dY χ ψ i r x := by
  simp only [mY, dR, dY, enc]; rw [fts_symm]; erw [ftp_ptf]

theorem dX_lt (ψ : OneCell m p) (φ : OneCell n m) (i : Fin p) (j : Fin n) (u : Fin (comp1 ψ φ i j)) :
    dX ψ φ i j u < ψ i (dR ψ φ i j u) := (finToPair (finToSigma u).2).1.isLt

theorem dY_lt (ψ : OneCell m p) (φ : OneCell n m) (i : Fin p) (j : Fin n) (u : Fin (comp1 ψ φ i j)) :
    dY ψ φ i j u < φ (dR ψ φ i j u) j := (finToPair (finToSigma u).2).2.isLt

end enc

/-! accessor forms of the cells -/

theorem rUI' {K : Type} [Field K] {n m : ℕ} (f : OneCell n m) (i : Fin m) (j : Fin n)
    (u : Fin (comp1 f (id1 n) i j)) (v : Fin (f i j)) :
    rightUnitorInv (K := K) f i j u v =
      if dR f (id1 n) i j u = j ∧ dX f (id1 n) i j u = v.val then 1 else 0 := rUI_eq f i j u v

theorem lU' {K : Type} [Field K] {n m : ℕ} (f : OneCell n m) (i : Fin m) (j : Fin n)
    (a : Fin (f i j)) (v : Fin (comp1 (id1 m) f i j)) :
    leftUnitor (K := K) f i j a v =
      if dR (id1 m) f i j v = i ∧ a.val = dY (id1 m) f i j v then 1 else 0 := lU_eq f i j a v

theorem rU' {K : Type} [Field K] {n m : ℕ} (f : OneCell n m) (i : Fin m) (j : Fin n)
    (a : Fin (f i j)) (v : Fin (comp1 f (id1 n) i j)) :
    rightUnitor (K := K) f i j a v =
      if dR f (id1 n) i j v = j ∧ a.val = dX f (id1 n) i j v then 1 else 0 := rU_eq f i j a v

theorem lUI' {K : Type} [Field K] {n m : ℕ} (f : OneCell n m) (i : Fin m) (j : Fin n)
    (u : Fin (comp1 (id1 m) f i j)) (b : Fin (f i j)) :
    leftUnitorInv (K := K) f i j u b =
      if dR (id1 m) f i j u = i ∧ dY (id1 m) f i j u = b.val then 1 else 0 := lUI_eq f i j u b

theorem aCI' {K : Type} [Field K] {n m p q : ℕ}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (u : Fin (comp1 (comp1 χ ψ) φ i j)) (v : Fin (comp1 χ (comp1 ψ φ) i j)) :
    assocCellInv (K := K) χ ψ φ i j u v =
      if dR χ (comp1 ψ φ) i j v = mR χ ψ φ i j u ∧ nR χ ψ φ i j v = dR (comp1 χ ψ) φ i j u ∧
         mX χ ψ φ i j u = dX χ (comp1 ψ φ) i j v ∧ mY χ ψ φ i j u = nX χ ψ φ i j v ∧
         dY (comp1 χ ψ) φ i j u = nY χ ψ φ i j v then 1 else 0 := aCI_eq χ ψ φ i j u v

theorem hA' {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin m) (j : Fin n)
    (w : Fin (comp1 (op1 g) (comp1 g (op1 g)) i j)) (u : Fin (comp1 (op1 g) (id1 n) i j)) :
    hcomp (vid (K := K) (op1 g)) (unitF K g) i j w u =
      if dR (op1 g) (id1 n) i j u = dR (op1 g) (comp1 g (op1 g)) i j w ∧
        dX (op1 g) (comp1 g (op1 g)) i j w = dX (op1 g) (id1 n) i j u ∧
        dR (op1 g) (comp1 g (op1 g)) i j w = j ∧
        nX (op1 g) g (op1 g) i j w = nY (op1 g) g (op1 g) i j w then 1 else 0 := hA_eq g i j w u

theorem hB' {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin m) (j : Fin n)
    (w1 : Fin (comp1 (id1 m) (op1 g) i j)) (w2 : Fin (comp1 (comp1 (op1 g) g) (op1 g) i j)) :
    hcomp (counitF K g) (vid (K := K) (op1 g)) i j w1 w2 =
      if dR (comp1 (op1 g) g) (op1 g) i j w2 = dR (id1 m) (op1 g) i j w1 ∧
        i = dR (id1 m) (op1 g) i j w1 ∧
        mX (op1 g) g (op1 g) i j w2 = mY (op1 g) g (op1 g) i j w2 ∧
        dY (id1 m) (op1 g) i j w1 = dY (comp1 (op1 g) g) (op1 g) i j w2 then 1 else 0 :=
  hB_eq g i j w1 w2

theorem hC' {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin n) (j : Fin m)
    (u : Fin (comp1 g (id1 m) i j)) (v : Fin (comp1 g (comp1 (op1 g) g) i j)) :
    hcomp (vid (K := K) g) (counitF K g) i j u v =
      if dR g (comp1 (op1 g) g) i j v = dR g (id1 m) i j u ∧
        dX g (id1 m) i j u = dX g (comp1 (op1 g) g) i j v ∧
        dR g (id1 m) i j u = j ∧
        nX g (op1 g) g i j v = nY g (op1 g) g i j v then 1 else 0 := hC_eq g i j u v

theorem hD' {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin n) (j : Fin m)
    (u : Fin (comp1 (comp1 g (op1 g)) g i j)) (v : Fin (comp1 (id1 n) g i j)) :
    hcomp (unitF K g) (vid (K := K) g) i j u v =
      if dR (id1 n) g i j v = dR (comp1 g (op1 g)) g i j u ∧ i = dR (comp1 g (op1 g)) g i j u ∧
        mX g (op1 g) g i j u = mY g (op1 g) g i j u ∧
        dY (comp1 g (op1 g)) g i j u = dY (id1 n) g i j v then 1 else 0 := hD_eq g i j u v


theorem vcomp_apply {K : Type} [Field K] {n m : ℕ} {φ ψ χ : OneCell n m}
    (β : TwoCell K ψ χ) (α : TwoCell K φ ψ) (i j a c) :
    vcomp β α i j a c = ∑ b, β i j a b * α i j b c := by
  simp only [vcomp, finSumK_eq]

theorem sum_val {K : Type} [AddCommMonoid K] (N c : ℕ) (hc : c < N) (F : Fin N → K)
    (hF : ∀ x : Fin N, x.val ≠ c → F x = 0) : ∑ x, F x = F ⟨c, hc⟩ :=
  Finset.sum_eq_single _ (fun x _ hx => hF x (fun h => hx (Fin.ext h))) (by simp)

theorem card_id1 (m : ℕ) (i : Fin m) : (Finset.univ : Finset (Fin (id1 m i i))).card = 1 := by
  rw [Finset.card_univ, Fintype.card_fin]; simp [id1]

theorem L1 {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin m) (j : Fin n)
    (w : Fin (comp1 (op1 g) (comp1 g (op1 g)) i j)) (v : Fin (op1 g i j)) :
    vcomp (hcomp (vid (K := K) (op1 g)) (unitF K g)) (rightUnitorInv (op1 g)) i j w v =
      if dR (op1 g) (comp1 g (op1 g)) i j w = j ∧ dX (op1 g) (comp1 g (op1 g)) i j w = v.val ∧
        nX (op1 g) g (op1 g) i j w = nY (op1 g) g (op1 g) i j w then 1 else 0 := by
  rw [vcomp_apply]
  simp only [hA', rUI']
  rw [sum_comp1]
  simp only [dR_enc, dX_enc, dY_enc]
  rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (by simp)]
  rw [sum_val _ v.val v.isLt _ (fun x hx => by simp [hx])]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fin.val_mk]
  simp only [id1, if_true, one_smul]
  by_cases h : dR (op1 g) (comp1 g (op1 g)) i j w = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem L2 {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin m) (j : Fin n)
    (w2 : Fin (comp1 (comp1 (op1 g) g) (op1 g) i j)) (v : Fin (op1 g i j)) :
    vcomp (assocCellInv (op1 g) g (op1 g))
      (vcomp (hcomp (vid (K := K) (op1 g)) (unitF K g)) (rightUnitorInv (op1 g))) i j w2 v =
      if mR (op1 g) g (op1 g) i j w2 = j ∧ mX (op1 g) g (op1 g) i j w2 = v.val ∧
        mY (op1 g) g (op1 g) i j w2 = dY (comp1 (op1 g) g) (op1 g) i j w2 then 1 else 0 := by
  rw [vcomp_apply]
  simp only [L1, aCI']
  rw [sum_comp1]
  simp only [sum_comp1]
  simp only [dR_enc, dX_enc, dY_enc, nR_enc, nX_enc, nY_enc]
  rw [Finset.sum_eq_single (mR (op1 g) g (op1 g) i j w2) (fun r _ hr => by simp [hr]) (by simp)]
  rw [sum_val (op1 g i (mR (op1 g) g (op1 g) i j w2)) (mX (op1 g) g (op1 g) i j w2)
    (dX_lt (op1 g) g i (dR (comp1 (op1 g) g) (op1 g) i j w2) _) _
    (fun x hx => by simp [Ne.symm hx])]
  rw [Finset.sum_eq_single (dR (comp1 (op1 g) g) (op1 g) i j w2) (fun r _ hr => by simp [hr])
    (by simp)]
  rw [sum_val (g (mR (op1 g) g (op1 g) i j w2) (dR (comp1 (op1 g) g) (op1 g) i j w2))
    (mY (op1 g) g (op1 g) i j w2)
    (dY_lt (op1 g) g i (dR (comp1 (op1 g) g) (op1 g) i j w2) _) _
    (fun x hx => by simp [Ne.symm hx])]
  rw [sum_val (op1 g (dR (comp1 (op1 g) g) (op1 g) i j w2) j)
    (dY (comp1 (op1 g) g) (op1 g) i j w2)
    (dY_lt (comp1 (op1 g) g) (op1 g) i j w2) _
    (fun x hx => by simp [Ne.symm hx])]
  simp only [Fin.val_mk]
  split_ifs <;> simp_all


theorem L3 {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin m) (j : Fin n)
    (w1 : Fin (comp1 (id1 m) (op1 g) i j)) (v : Fin (op1 g i j)) :
    vcomp (hcomp (counitF K g) (vid (K := K) (op1 g))) (vcomp (assocCellInv (op1 g) g (op1 g))
      (vcomp (hcomp (vid (K := K) (op1 g)) (unitF K g)) (rightUnitorInv (op1 g)))) i j w1 v =
      if dR (id1 m) (op1 g) i j w1 = i ∧ dY (id1 m) (op1 g) i j w1 = v.val then 1 else 0 := by
  rw [vcomp_apply]
  simp only [L2, hB']
  rw [sum_comp1]
  simp only [sum_comp1]
  simp only [dR_enc, dX_enc, dY_enc, mR_enc, mX_enc, mY_enc]
  by_cases hR : dR (id1 m) (op1 g) i j w1 = i
  · simp only [hR]
    rw [Finset.sum_eq_single i (fun r _ hr => by simp [hr]) (by simp)]
    rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (by simp)]
    rw [sum_val (op1 g i j) v.val v.isLt _ (fun x hx => by simp [hx])]
    rw [sum_val (g j i) v.val v.isLt _ (fun x hx => by simp [Ne.symm hx])]
    rw [sum_val (op1 g i j) v.val v.isLt _ (fun x hx => by simp [Ne.symm hx])]
    simp
  · simp [hR, Ne.symm hR]

theorem L4 {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) :
    vcomp (leftUnitor (op1 g)) (vcomp (hcomp (counitF K g) (vid (K := K) (op1 g)))
      (vcomp (assocCellInv (op1 g) g (op1 g))
        (vcomp (hcomp (vid (K := K) (op1 g)) (unitF K g)) (rightUnitorInv (op1 g))))) =
      vid (op1 g) := by
  funext i j a v
  rw [vcomp_apply]
  simp only [L3, lU']
  rw [sum_comp1]
  simp only [dR_enc, dY_enc]
  rw [Finset.sum_eq_single i (fun r _ hr => by simp [hr]) (by simp)]
  simp only [Finset.sum_const, card_id1, one_smul]
  rw [sum_val (op1 g i j) a.val a.isLt _ (fun x hx => by simp [Ne.symm hx])]
  simp [vid, Fin.ext_iff, card_id1]

theorem aC' {K : Type} [Field K] {n m p q : ℕ}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) (i : Fin q) (j : Fin n)
    (v : Fin (comp1 χ (comp1 ψ φ) i j)) (u : Fin (comp1 (comp1 χ ψ) φ i j)) :
    assocCell (K := K) χ ψ φ i j v u =
      if dR χ (comp1 ψ φ) i j v = mR χ ψ φ i j u ∧ nR χ ψ φ i j v = dR (comp1 χ ψ) φ i j u ∧
         mX χ ψ φ i j u = dX χ (comp1 ψ φ) i j v ∧ mY χ ψ φ i j u = nX χ ψ φ i j v ∧
         dY (comp1 χ ψ) φ i j u = nY χ ψ φ i j v then 1 else 0 := aCI_eq χ ψ φ i j u v

theorem R1 {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin n) (j : Fin m)
    (u : Fin (comp1 (comp1 g (op1 g)) g i j)) (b : Fin (g i j)) :
    vcomp (hcomp (unitF K g) (vid (K := K) g)) (leftUnitorInv g) i j u b =
      if i = dR (comp1 g (op1 g)) g i j u ∧ mX g (op1 g) g i j u = mY g (op1 g) g i j u ∧
        dY (comp1 g (op1 g)) g i j u = b.val then 1 else 0 := by
  rw [vcomp_apply]
  simp only [hD', lUI']
  rw [sum_comp1]
  simp only [dR_enc, dY_enc]
  rw [Finset.sum_eq_single i (fun r _ hr => by simp [hr]) (by simp)]
  simp only [Finset.sum_const, card_id1, one_smul]
  rw [sum_val (g i j) b.val b.isLt _ (fun x hx => by simp [hx])]
  by_cases h : i = dR (comp1 g (op1 g)) g i j u
  · simp [h, card_id1]
  · simp [h, Ne.symm h]

theorem R2 {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin n) (j : Fin m)
    (u : Fin (comp1 g (comp1 (op1 g) g) i j)) (b : Fin (g i j)) :
    vcomp (assocCell g (op1 g) g) (vcomp (hcomp (unitF K g) (vid (K := K) g)) (leftUnitorInv g))
      i j u b =
      if i = nR g (op1 g) g i j u ∧ dX g (comp1 (op1 g) g) i j u = nX g (op1 g) g i j u ∧
        nY g (op1 g) g i j u = b.val then 1 else 0 := by
  rw [vcomp_apply]
  simp only [R1, aC']
  rw [sum_comp1]
  simp only [sum_comp1]
  simp only [dR_enc, dX_enc, dY_enc, mR_enc, mX_enc, mY_enc]
  rw [Finset.sum_eq_single (nR g (op1 g) g i j u) (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  rw [Finset.sum_eq_single (dR g (comp1 (op1 g) g) i j u) (fun r _ hr => by simp [Ne.symm hr])
    (by simp)]
  rw [sum_val (g i (dR g (comp1 (op1 g) g) i j u)) (dX g (comp1 (op1 g) g) i j u)
    (dX_lt g (comp1 (op1 g) g) i j u) _ (fun x hx => by simp [hx])]
  rw [sum_val (op1 g (dR g (comp1 (op1 g) g) i j u) (nR g (op1 g) g i j u))
    (nX g (op1 g) g i j u) (dX_lt (op1 g) g _ j _) _ (fun x hx => by simp [hx])]
  rw [sum_val (g (nR g (op1 g) g i j u) j)
    (nY g (op1 g) g i j u) (dY_lt (op1 g) g _ j _) _ (fun x hx => by simp [hx])]
  simp only [Fin.val_mk]
  by_cases h : i = nR g (op1 g) g i j u
  · simp [h]
  · simp [h]

theorem R3 {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) (i : Fin n) (j : Fin m)
    (u : Fin (comp1 g (id1 m) i j)) (b : Fin (g i j)) :
    vcomp (hcomp (vid (K := K) g) (counitF K g)) (vcomp (assocCell g (op1 g) g)
      (vcomp (hcomp (unitF K g) (vid (K := K) g)) (leftUnitorInv g))) i j u b =
      if dR g (id1 m) i j u = j ∧ dX g (id1 m) i j u = b.val then 1 else 0 := by
  rw [vcomp_apply]
  simp only [R2, hC']
  rw [sum_comp1]
  simp only [sum_comp1]
  simp only [dR_enc, dX_enc, dY_enc, nR_enc, nX_enc, nY_enc]
  by_cases hR : dR g (id1 m) i j u = j
  · have hlt : dX g (id1 m) i j u < g i j := by
      have := dX_lt g (id1 m) i j u; rw [hR] at this; exact this
    simp only [hR]
    rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (by simp)]
    rw [sum_val (g i j) (dX g (id1 m) i j u) hlt _ (fun x hx => by simp [Ne.symm hx])]
    rw [Finset.sum_eq_single i (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
    rw [sum_val (op1 g j i) (dX g (id1 m) i j u) hlt _ (fun x hx => by simp [Ne.symm hx])]
    rw [sum_val (g i j) (dX g (id1 m) i j u) hlt _ (fun x hx => by simp [Ne.symm hx])]
    simp
  · simp [hR]

theorem R4 {K : Type} [Field K] {n m : ℕ} (g : OneCell m n) :
    vcomp (rightUnitor g) (vcomp (hcomp (vid (K := K) g) (counitF K g))
      (vcomp (assocCell g (op1 g) g)
        (vcomp (hcomp (unitF K g) (vid (K := K) g)) (leftUnitorInv g)))) = vid g := by
  funext i j a b
  rw [vcomp_apply]
  simp only [R3, rU']
  rw [sum_comp1]
  simp only [dR_enc, dX_enc]
  rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (by simp)]
  simp only [Finset.sum_const, card_id1, one_smul]
  rw [sum_val (g i j) a.val a.isLt _ (fun x hx => by simp [Ne.symm hx])]
  simp [vid, Fin.ext_iff, card_id1]

def adjOf (K : Type) [Field K] {n m : ℕ} (g : OneCell m n) : TwoAdj K (op1 g) g where
  unit := unitF K g
  counit := counitF K g
  left_zig := L4 g
  right_zig := R4 g


theorem p_op1op1 {n m : ℕ} (φ : OneCell n m) : op1 (op1 φ) = φ := rfl

theorem p_opcomp {n m p : ℕ} (ψ : OneCell m p) (φ : OneCell n m) :
    op1 (comp1 ψ φ) = comp1 (op1 φ) (op1 ψ) := by
  funext j i
  simp only [op1, comp1, finSum_eq, mul_comm]

theorem p_unc {a b c : ℕ} (φ : OneCell (a * b) c) : uncurry1 (curry1 φ) = φ := by
  funext y ab
  simp only [uncurry1, curry1, ftp_ptf, ptf_ftp]

theorem p_cur {a b c : ℕ} (ψ : OneCell a (b * c)) : curry1 (uncurry1 ψ) = ψ := by
  funext bc x
  simp only [uncurry1, curry1, ftp_ptf, ptf_ftp]

theorem p_ex {K : Type} [Field K] {a b c : ℕ} (φ₁ φ₂ : OneCell (a * b) c) (α : TwoCell K φ₁ φ₂)
    (y : Fin c) (ab : Fin (a * b))
    (u : Fin (uncurry1 (curry1 φ₂) y ab)) (v : Fin (uncurry1 (curry1 φ₁) y ab)) :
    ∃ (u' : Fin (φ₂ y ab)) (v' : Fin (φ₁ y ab)),
      u'.val = u.val ∧ v'.val = v.val ∧ uncurry2 (curry2 α) y ab u v = α y ab u' v' := by
  have key : ∀ (y' : Fin c) (ab' : Fin (a * b)), y' = y → ab' = ab →
      ∀ (u : Fin (φ₂ y' ab')) (v : Fin (φ₁ y' ab')), ∃ (u' : Fin (φ₂ y ab)) (v' : Fin (φ₁ y ab)),
        u'.val = u.val ∧ v'.val = v.val ∧ α y' ab' u v = α y ab u' v' := by
    rintro y' ab' rfl rfl u v
    exact ⟨u, v, rfl, rfl, rfl⟩
  exact key (finToPair (pairToFin (finToPair ab).2 y)).2
    (pairToFin (finToPair ab).1 (finToPair (pairToFin (finToPair ab).2 y)).1)
    (by rw [ftp_ptf]) (by rw [ftp_ptf]; exact ptf_ftp ab) u v

theorem p_vect : vectEmbed1 1 = id1 vectEmbedObj := by
  funext i j
  have : i = j := Subsingleton.elim (α := Fin 1) i j
  simp [vectEmbed1, id1, this]

theorem adj_all (K : Type) [Field K] (n m Ω : ℕ) (φ : OneCell n m) :
    ∃ φ_shriek : OneCell (m * Ω) (n * Ω), Nonempty (TwoAdj K φ_shriek (phiStar φ Ω)) :=
  ⟨op1 (phiStar φ Ω), ⟨adjOf K (phiStar φ Ω)⟩⟩

theorem lun_zero (K : Type) [Field K] : IsLunaticObj K 0 := by
  refine ⟨fun n m φ => adj_all K n m 0 φ, fun n => fun i => i.elim0, fun n => fun i => i.elim0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n m φ; exact iso_of_eq K (funext fun i => i.elim0)
  · intro n; exact iso_of_eq K (funext fun i => i.elim0)
  · intro n; exact iso_of_eq K (funext fun i => i.elim0)
  · intro n; exact iso_of_eq K (funext fun i => i.elim0)
  · intro n; exact iso_of_eq K (funext fun i => i.elim0)


def etaOne (n : ℕ) : OneCell n (n * 1) := fun i j => if i.val = j.val then 1 else 0
def muOne (n : ℕ) : OneCell ((n * 1) * 1) (n * 1) := fun i j => if i.val = j.val then 1 else 0

theorem ftp1_one {a : ℕ} (z : Fin (a * 1)) : (finToPair z).1 = ⟨z.val, by simpa using z.isLt⟩ :=
  Fin.ext (by simp [ftp_val1])

theorem ftp2_one {a : ℕ} (z : Fin (a * 1)) (w : Fin 1) : (finToPair z).2 = w :=
  Subsingleton.elim _ _

theorem lun_one (K : Type) [Field K] : IsLunaticObj K 1 := by
  refine ⟨fun n m φ => adj_all K n m 1 φ, etaOne, muOne, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m φ
    apply iso_of_eq
    funext i j
    have hi : i.val < m := by simpa using i.isLt
    have hj : j.val < n * 1 := by simpa using j.isLt
    simp only [comp1, finSum_eq, etaOne]
    rw [sum_val m i.val hi _ (fun x hx => by simp [Ne.symm hx]),
      sum_val (n * 1) j.val hj _ (fun x hx => by simp [hx])]
    simp [phiStar, ihomLeft, tensor1, op1, id1, ftp1_one]
    intro h; exact absurd (Subsingleton.elim _ _) h
  · intro n
    apply iso_of_eq
    funext i j
    simp only [comp1, finSum_eq, muOne]
    rw [sum_val _ i.val (by simpa using i.isLt) _ (fun x hx => by simp [Ne.symm hx])]
    simp [phiStar, ihomLeft, tensor1, op1, id1, ftp1_one, etaOne, Fin.ext_iff]
  · intro n
    apply iso_of_eq
    funext i j
    simp only [comp1, finSum_eq, muOne, etaOne]
    rw [sum_val _ i.val (by simpa using i.isLt) _ (fun x hx => by simp [Ne.symm hx])]
    simp [id1, Fin.ext_iff]
  · intro n
    apply iso_of_eq
    funext i j
    simp only [comp1, finSum_eq, muOne]
    rw [sum_val _ i.val (by simpa using i.isLt) _ (fun x hx => by simp [Ne.symm hx]),
      sum_val _ i.val (by simpa using i.isLt) _ (fun x hx => by simp [Ne.symm hx])]
    simp [phiStar, ihomLeft, tensor1, op1, id1, ftp1_one, muOne]
    intro h; exact absurd (Subsingleton.elim _ _) h
  · intro n
    apply iso_of_eq
    funext i j
    simp [muOne, ihomLeft, tensor1, op1, id1, ftp1_one, etaOne, eq_comm]
    intro h; exact absurd (Subsingleton.elim _ _) h


theorem ftp2_small {Ω : ℕ} (x : Fin (1 * Ω)) : (finToPair x).2.val = x.val := by
  rw [ftp_val2]; apply Nat.mod_eq_of_lt; simpa using x.isLt

theorem lun_ge2 (K : Type) [Field K] (Ω : ℕ) (hΩ : 2 ≤ Ω) : ¬ IsLunaticObj K Ω := by
  rintro ⟨_, η, μ, c1, _, c3, _, c5⟩
  have H5 : μ 1 = ihomLeft (η 1) Ω := eq_of_iso (c5 1).some
  have H3 : comp1 (μ 1) (η (1 * Ω)) = id1 (1 * Ω) := eq_of_iso (c3 1).some
  have hlt : ∀ y : Fin Ω, y.val < 1 * Ω := fun y => by simpa using y.isLt
  have Heta : ∀ (r : Fin ((1 * Ω) * Ω)) (t : Fin (1 * Ω)),
      η (1 * Ω) r t = (if (finToPair r).1 = t then 1 else 0) *
        η 1 ⟨(finToPair r).2.val, hlt _⟩ 0 := by
    intro r t
    have H := congrFun (congrFun
      (eq_of_iso (c1 1 (1 * Ω) (fun x _ => if x = t then 1 else 0)).some) r) 0
    simp only [comp1, finSum_eq] at H
    rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)] at H
    simp only [if_true, mul_one] at H
    rw [H]
    rw [sum_val (1 * Ω) (finToPair r).2.val (hlt _) _ (fun x hx => by
      have : (finToPair r).2 ≠ (finToPair x).2 := fun h => hx (by rw [h, ftp2_small])
      simp [phiStar, ihomLeft, tensor1, op1, id1, this])]
    have e2 : (finToPair (⟨(finToPair r).2.val, hlt _⟩ : Fin (1 * Ω))).2 = (finToPair r).2 :=
      Fin.ext (by rw [ftp2_small])
    simp only [phiStar, ihomLeft, tensor1, op1, id1, e2, if_true, mul_one]
  have HetaP : ∀ (x : Fin (1 * Ω)) (y : Fin Ω) (t : Fin (1 * Ω)),
      η (1 * Ω) (pairToFin x y) t = (if x = t then 1 else 0) * η 1 ⟨y.val, hlt _⟩ 0 := by
    intro x y t
    rw [Heta]
    have e := ftp_ptf x y
    congr 2
    · rw [e]
    · rw [e]
  have HmuP : ∀ (i : Fin (1 * Ω)) (x : Fin (1 * Ω)) (y : Fin Ω),
      μ 1 i (pairToFin x y) = η 1 x 0 * (if (finToPair i).2 = y then 1 else 0) := by
    intro i x y
    rw [H5]
    simp only [ihomLeft, tensor1, op1, id1]
    rw [ftp_ptf]
    congr 2
    exact Subsingleton.elim _ _
  have key : ∀ i j : Fin (1 * Ω), η 1 j 0 * η 1 i 0 = if i = j then 1 else 0 := by
    intro i j
    have H := congrFun (congrFun H3 i) j
    simp only [comp1, finSum_eq] at H
    rw [sum_fin_mul] at H
    simp only [HetaP, HmuP] at H
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)] at H
    rw [Finset.sum_eq_single (finToPair i).2 (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at H
    have e1 : (⟨(finToPair i).2.val, hlt _⟩ : Fin (1 * Ω)) = i := Fin.ext (ftp2_small i)
    simp only [if_true, mul_one, one_mul, e1] at H
    rw [show (if i = j then (1:ℕ) else 0) = id1 (1 * Ω) i j from rfl, ← H]
  have h0 : (0 : ℕ) < 1 * Ω := by omega
  have h1 : (1 : ℕ) < 1 * Ω := by omega
  have k00 := key ⟨0, h0⟩ ⟨0, h0⟩
  have k11 := key ⟨1, h1⟩ ⟨1, h1⟩
  have k01 := key ⟨0, h0⟩ ⟨1, h1⟩
  simp only [if_true] at k00 k11
  rw [if_neg (by simp [Fin.ext_iff])] at k01
  have a0 := Nat.eq_one_of_mul_eq_one_right k00
  have a1 := Nat.eq_one_of_mul_eq_one_right k11
  rw [a0, a1] at k01
  exact absurd k01 (by norm_num)

theorem lun_iff (K : Type) [Field K] (Ω : ℕ) : IsLunaticObj K Ω ↔ Ω = 0 ∨ Ω = vectEmbedObj := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : 2 ≤ Ω := by
      have h1 : Ω ≠ 1 := hc.2
      omega
    exact lun_ge2 K Ω this h
  · rintro (rfl | rfl)
    · exact lun_zero K
    · exact lun_one K

theorem solution_aux : ∀ (K : Type) [Field K],
    (∀ (n m : Nat) (φ : OneCell n m), op1 (op1 φ) = φ) ∧
    (∀ (n m p : Nat) (ψ : OneCell m p) (φ : OneCell n m),
      op1 (comp1 ψ φ) = comp1 (op1 φ) (op1 ψ)) ∧
    (∀ (n m : Nat) (φ ψ : OneCell n m) (α : TwoCell K φ ψ), op2 (op2 α) = α) ∧
    (∀ (a b c : Nat),
      (∀ φ : OneCell (a * b) c, uncurry1 (curry1 φ) = φ) ∧
      (∀ ψ : OneCell a (b * c), curry1 (uncurry1 ψ) = ψ) ∧
      (∀ (φ : OneCell (a * b) c), curry2 (vid (K := K) φ) = vid (curry1 φ)) ∧
      (∀ (φ₁ φ₂ φ₃ : OneCell (a * b) c) (β : TwoCell K φ₂ φ₃) (α : TwoCell K φ₁ φ₂),
        curry2 (vcomp β α) = vcomp (curry2 β) (curry2 α)) ∧
      (∀ (φ₁ φ₂ : OneCell (a * b) c) (α : TwoCell K φ₁ φ₂),
        ∀ (y : Fin c) (ab : Fin (a * b))
          (u : Fin (uncurry1 (curry1 φ₂) y ab)) (v : Fin (uncurry1 (curry1 φ₁) y ab)),
          ∃ (u' : Fin (φ₂ y ab)) (v' : Fin (φ₁ y ab)),
            u'.val = u.val ∧ v'.val = v.val ∧
            uncurry2 (curry2 α) y ab u v = α y ab u' v')) ∧
    (∀ (n m Ω : Nat) (φ : OneCell n m),
      ∃ φ_shriek : OneCell (m * Ω) (n * Ω), Nonempty (TwoAdj K φ_shriek (phiStar φ Ω))) ∧
    (vectEmbed1 1 = id1 vectEmbedObj) ∧
    (IsLunaticObj K vectEmbedObj) ∧
    (∀ Ω : Nat, IsLunaticObj K Ω ↔ Ω = 0 ∨ Ω = vectEmbedObj) ∧
    (∀ Ω : Nat, Ω ≠ 0 → IsLunaticObj K Ω → Ω = vectEmbedObj) := by
  intro K _
  refine ⟨fun _ _ φ => p_op1op1 φ, fun _ _ _ ψ φ => p_opcomp ψ φ, fun _ _ _ _ α => rfl,
    fun a b c => ⟨p_unc, p_cur, fun φ => rfl, fun _ _ _ β α => rfl, p_ex⟩,
    adj_all K, p_vect, lun_one K, lun_iff K, ?_⟩
  intro Ω h0 hl
  rcases (lun_iff K Ω).1 hl with h | h
  · exact absurd h h0
  · exact h

end OMA.X151W4

theorem OMA.solution : type_of% @OMA.S_mo_303583.main := OMA.X151W4.solution_aux
