import OMAStatements.S_mo_440983
import Mathlib
-- Credit: @pankajarm

namespace OMA.X440983

open OMA.S_mo_440983

theorem bil_expand {n : ℕ} (A : Fin n → Fin n → ℤ) (w v : Fin n → ℤ) (c : ℤ) :
    quadForm A (fun i => w i + c * v i) =
      quadForm A w + c * bilForm A w v + c * bilForm A v w + c ^ 2 * quadForm A v := by
  have h : ∀ i j, A i j * (w i + c * v i) * (w j + c * v j) =
      A i j * w i * w j + c * (A i j * w i * v j) + c * (A i j * v i * w j) +
        c ^ 2 * (A i j * v i * v j) := by intros; ring
  simp only [quadForm, bilForm, h, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem bil_symm {n : ℕ} (A : Fin n → Fin n → ℤ) (hA : IsSymMat A) (x y : Fin n → ℤ) :
    bilForm A x y = bilForm A y x := by
  unfold bilForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hA i j]; ring

theorem bil_left {n : ℕ} (A : Fin n → Fin n → ℤ) (x y : Fin n → ℤ) :
    bilForm A x y = ∑ i, x i * ∑ j, A i j * y j := by
  unfold bilForm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem shift2 {n : ℕ} (A : Fin n → Fin n → ℤ) (hA : IsSymMat A) (w : Fin n → ℤ)
    (hw : IsCharacteristic A w) (v : Fin n → ℤ) :
    (8 : ℤ) ∣ (quadForm A (fun i => w i + 2 * v i) - quadForm A w) := by
  rw [bil_expand, bil_symm A hA v w]
  obtain ⟨t, ht⟩ := hw v
  simp only [quadForm] at ht ⊢
  refine ⟨t + bilForm A v v, ?_⟩
  linear_combination 4 * ht

theorem fk_shift (σ x K : ℤ) (hK : (2 : ℤ) ∣ K) : fkArf σ (x + 8 * K) = fkArf σ x := by
  unfold fkArf
  rw [show σ - (x + 8 * K) = (σ - x) + (-K) * 8 by ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  obtain ⟨t, rfl⟩ := hK
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

theorem part2 {n : ℕ} (A : Fin n → Fin n → ℤ) (hA : IsSymMat A) (hU : IsUnimodular A)
    (w₁ w₂ : Fin n → ℤ) (h₁ : IsCharacteristic A w₁) (h₂ : IsCharacteristic A w₂) :
    (∀ i, (2 : ℤ) ∣ (w₁ i - w₂ i)) ∧ (8 : ℤ) ∣ (quadForm A w₁ - quadForm A w₂) := by
  obtain ⟨Bm, hB, -⟩ := hU
  have H : ∀ i, (2 : ℤ) ∣ (w₁ i - w₂ i) := by
    intro k
    let x : Fin n → ℤ := fun j => Bm j k
    have e : bilForm A w₁ x - bilForm A w₂ x = w₁ k - w₂ k := by
      rw [bil_left, bil_left, ← Finset.sum_sub_distrib]
      simp only [x, hB, ← sub_mul]
      simp
    have := dvd_sub (h₁ x) (h₂ x)
    rw [show bilForm A w₁ x - quadForm A x - (bilForm A w₂ x - quadForm A x) =
      bilForm A w₁ x - bilForm A w₂ x by ring, e] at this
    exact this
  refine ⟨H, ?_⟩
  choose v hv using H
  have hw : w₁ = fun i => w₂ i + 2 * v i := by
    funext i; linear_combination hv i
  rw [hw]
  exact shift2 A hA w₂ h₂ v

theorem diag_bil {n : ℕ} (ε : Fin n → ℤ) (x y : Fin n → ℤ) :
    bilForm (diagForm ε) x y = ∑ i, ε i * x i * y i := by
  unfold bilForm diagForm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [ite_mul]

theorem part3a {n : ℕ} (ε : Fin n → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (w : Fin n → ℤ)
    (hw : IsCharacteristic (diagForm ε) w) :
    (8 : ℤ) ∣ ((∑ i : Fin n, ε i) - quadForm (diagForm ε) w) := by
  rw [quadForm, diag_bil, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have h := hw (Pi.single i 1)
  rw [quadForm, diag_bil, diag_bil] at h
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  have hodd : (2 : ℤ) ∣ (w i - 1) := by
    rcases hε i with e | e <;> rw [e] at h
    · simpa using h
    · have : (2 : ℤ) ∣ -(-1 * w i - -1) := dvd_neg.mpr h
      rw [show -(-1 * w i - -1) = w i - 1 by ring] at this
      exact this
  obtain ⟨m, hm⟩ := hodd
  have hw' : w i = 2 * m + 1 := by linear_combination hm
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self m
  rw [hw']
  refine ⟨-(ε i) * r, ?_⟩
  linear_combination (-4 * ε i) * hr

theorem hyp_bil (x y : Fin 2 → ℤ) : bilForm hypForm x y = x 0 * y 1 + x 1 * y 0 := by
  simp [bilForm, hypForm, Fin.sum_univ_two]

theorem part3b (w : Fin 2 → ℤ) (hw : IsCharacteristic hypForm w) :
    (8 : ℤ) ∣ quadForm hypForm w := by
  have h0 := hw ![1, 0]
  have h1 := hw ![0, 1]
  simp [quadForm, hyp_bil] at h0 h1
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  rw [quadForm, hyp_bil]
  exact ⟨a * b, by rw [ha, hb]; ring⟩

theorem part4 {n : ℕ} (A A' P PInv : Fin n → Fin n → ℤ) (σ : ℤ)
    (hA : IsSymMat A)
    (hP : ∀ i j, (∑ k : Fin n, P i k * PInv k j) = if i = j then 1 else 0)
    (hI : ∀ x y, bilForm A' (matVec P x) (matVec P y) = bilForm A x y)
    (w : Fin n → ℤ) :
    (IsCharacteristic A w ↔ IsCharacteristic A' (matVec P w)) ∧
      quadForm A' (matVec P w) = quadForm A w ∧
      fkArf σ (quadForm A w) = fkArf σ (quadForm A' (matVec P w)) ∧
      (IsCharacteristic A w →
        ∀ v : Fin n → ℤ,
          (8 : ℤ) ∣ (quadForm A (fun i => w i + 2 * v i) - quadForm A w) ∧
          fkArf σ (quadForm A (fun i => w i + 8 * v i)) = fkArf σ (quadForm A w)) := by
  have hQ : ∀ x, quadForm A' (matVec P x) = quadForm A x := fun x => hI x x
  have hsurj : ∀ y, matVec P (matVec PInv y) = y := by
    intro y
    funext i
    simp only [matVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hP, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨⟨fun h y => ?_, fun h x => ?_⟩, hQ w, by rw [hQ w], fun hw v => ⟨shift2 A hA w hw v, ?_⟩⟩
  · rw [← hsurj y, hI, hQ]
    exact h _
  · rw [← hI, ← hQ]
    exact h _
  · rw [bil_expand, bil_symm A hA v w,
      show quadForm A w + 8 * bilForm A w v + 8 * bilForm A w v + 8 ^ 2 * quadForm A v =
        quadForm A w + 8 * (2 * (bilForm A w v + 4 * quadForm A v)) by ring]
    exact fk_shift σ _ _ (dvd_mul_right 2 _)

def chi (a : ZMod 2) : ℤ := (-1 : ℤ) ^ a.val

theorem chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem chi_inj (a b : ZMod 2) (h : chi a = chi b) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem chi_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chi_add, ih]

theorem four (a b : ZMod 2) :
    ∑ z : Fin 2 → ZMod 2, chi (z 0 * a + z 1 * b + z 0 * z 1) = 2 * chi (a * b) := by
  rw [← (piFinTwoEquiv fun _ => ZMod 2).symm.sum_comp, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> decide


def qp (g : ℕ) (a b : Fin g → ZMod 2) (x : Fin (2 * g) → ZMod 2) : ZMod 2 :=
  ∑ k : Fin g, (x ⟨2 * k.1, by omega⟩ * a k + x ⟨2 * k.1 + 1, by omega⟩ * b k +
    x ⟨2 * k.1, by omega⟩ * x ⟨2 * k.1 + 1, by omega⟩)

theorem qp_add (g : ℕ) (a b : Fin g → ZMod 2) (u v : Fin (2 * g) → ZMod 2) :
    qp g a b (fun i => u i + v i) = qp g a b u + qp g a b v + sympForm2 g u v := by
  unfold qp sympForm2
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

theorem std_even (g : ℕ) (k k' : Fin g) :
    stdVec2 (⟨2 * k.1, by omega⟩ : Fin (2 * g)) ⟨2 * k'.1, by omega⟩ = if k' = k then 1 else 0 := by
  unfold stdVec2
  by_cases h : k' = k
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro e; apply h; apply Fin.ext; simp [Fin.ext_iff] at e; omega

theorem std_odd (g : ℕ) (k k' : Fin g) :
    stdVec2 (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) ⟨2 * k'.1 + 1, by omega⟩ =
      if k' = k then 1 else 0 := by
  unfold stdVec2
  by_cases h : k' = k
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro e; apply h; apply Fin.ext; simp [Fin.ext_iff] at e; omega

theorem std_eo (g : ℕ) (k k' : Fin g) :
    stdVec2 (⟨2 * k.1, by omega⟩ : Fin (2 * g)) ⟨2 * k'.1 + 1, by omega⟩ = 0 := by
  unfold stdVec2
  rw [if_neg]
  intro e; simp [Fin.ext_iff] at e; omega

theorem std_oe (g : ℕ) (k k' : Fin g) :
    stdVec2 (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) ⟨2 * k'.1, by omega⟩ = 0 := by
  unfold stdVec2
  rw [if_neg]
  intro e; simp [Fin.ext_iff] at e; omega

theorem formula (g : ℕ) (q : (Fin (2 * g) → ZMod 2) → ZMod 2) (hq : IsQuadRefinement g q)
    (x : Fin (2 * g) → ZMod 2) :
    q x = qp g (fun k => q (stdVec2 ⟨2 * k.1, by omega⟩))
      (fun k => q (stdVec2 ⟨2 * k.1 + 1, by omega⟩)) x := by
  set a : Fin g → ZMod 2 := fun k => q (stdVec2 ⟨2 * k.1, by omega⟩)
  set b : Fin g → ZMod 2 := fun k => q (stdVec2 ⟨2 * k.1 + 1, by omega⟩)
  let d : (Fin (2 * g) → ZMod 2) →+ ZMod 2 :=
    { toFun := fun x => q x - qp g a b x
      map_zero' := by
        rw [hq.1]; simp [qp]
      map_add' := by
        intro u v
        have := hq.2 u v
        have h2 := qp_add g a b u v
        change q (fun i => u i + v i) - qp g a b (fun i => u i + v i) = _
        rw [this, h2]; ring }
  have hd : ∀ i, d (stdVec2 i) = 0 := by
    intro i
    change q (stdVec2 i) - qp g a b (stdVec2 i) = 0
    rw [sub_eq_zero]
    obtain ⟨k, hk | hk⟩ : ∃ k : Fin g, i.1 = 2 * k.1 ∨ i.1 = 2 * k.1 + 1 :=
      ⟨⟨i.1 / 2, by omega⟩, by simp; omega⟩
    · have hi : i = ⟨2 * k.1, by omega⟩ := Fin.ext hk
      rw [hi]
      unfold qp
      simp only [std_even, std_eo, mul_zero, add_zero, zero_mul, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    · have hi : i = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext hk
      rw [hi]
      unfold qp
      simp only [std_odd, std_oe, mul_zero, add_zero, zero_mul, zero_add, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
  have key : d x = 0 := by
    change (d.toZModLinearMap 2) x = 0
    rw [(d.toZModLinearMap 2).pi_apply_eq_sum_univ x]
    apply Finset.sum_eq_zero
    intro i _
    have : (fun j => if i = j then (1 : ZMod 2) else 0) = stdVec2 i := by
      funext j; unfold stdVec2; simp [eq_comm]
    change x i • d _ = 0
    rw [this, hd, smul_zero]
  exact sub_eq_zero.mp key

theorem yfin {g : ℕ} (y : Fin g → Fin 2 → ZMod 2) (m r : ℕ) (h1 : m < g) (h2 : r < 2)
    (k : Fin g) (j : Fin 2) (e1 : m = k.1) (e2 : r = j.1) : y ⟨m, h1⟩ ⟨r, h2⟩ = y k j := by
  subst e1 e2; rfl

theorem xfin {g : ℕ} (x : Fin (2 * g) → ZMod 2) (m : ℕ) (h1 : m < 2 * g)
    (i : Fin (2 * g)) (e1 : m = i.1) : x ⟨m, h1⟩ = x i := by
  subst e1; rfl

def reidx (g : ℕ) : (Fin g → Fin 2 → ZMod 2) ≃ (Fin (2 * g) → ZMod 2) where
  toFun y i := y ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩
  invFun x k j := x ⟨2 * k.1 + j.1, by omega⟩
  left_inv y := by
    funext k j
    exact yfin y _ _ _ _ k j (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
  right_inv x := by
    funext i
    exact xfin x _ _ i (by simp only [Fin.val_mk]; omega)

theorem brown (g : ℕ) (q : (Fin (2 * g) → ZMod 2) → ZMod 2) (hq : IsQuadRefinement g q) :
    brownSum g q = (-1 : ℤ) ^ (arfInv g q).val * (2 : ℤ) ^ g := by
  have e1 : brownSum g q = ∑ x, chi (q x) := rfl
  rw [e1]
  have e3 : ∀ x, chi (q x) = ∏ k : Fin g, chi (x ⟨2 * k.1, by omega⟩ * q (stdVec2 ⟨2 * k.1, by omega⟩)
      + x ⟨2 * k.1 + 1, by omega⟩ * q (stdVec2 ⟨2 * k.1 + 1, by omega⟩) +
      x ⟨2 * k.1, by omega⟩ * x ⟨2 * k.1 + 1, by omega⟩) := fun x => by
    rw [formula g q hq x, qp, chi_sum]
  rw [Finset.sum_congr rfl (fun x _ => e3 x)]
  rw [← (reidx g).sum_comp]
  have e2 : ∀ (y : Fin g → Fin 2 → ZMod 2) (k : Fin g),
      (reidx g) y ⟨2 * k.1, by omega⟩ = y k 0 ∧ (reidx g) y ⟨2 * k.1 + 1, by omega⟩ = y k 1 := by
    intro y k
    constructor
    · exact yfin y _ _ _ _ k 0 (by simp only [Fin.val_mk]; omega) (by simp)
    · exact yfin y _ _ _ _ k 1 (by simp only [Fin.val_mk]; omega) (by simp)
  simp only [e2]
  rw [← Fintype.prod_sum (κ := fun _ : Fin g => Fin 2 → ZMod 2) (fun k (z : Fin 2 → ZMod 2) =>
    chi (z 0 * q (stdVec2 ⟨2 * k.1, by omega⟩) + z 1 * q (stdVec2 ⟨2 * k.1 + 1, by omega⟩) +
      z 0 * z 1))]
  simp only [four, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← chi_sum]
  rw [mul_comm]
  rfl

theorem part1 (g : ℕ) (q : (Fin (2 * g) → ZMod 2) → ZMod 2) (hq : IsQuadRefinement g q) :
      brownSum g q = (-1 : ℤ) ^ (arfInv g q).val * (2 : ℤ) ^ g ∧
      ∀ (T TInv : (Fin (2 * g) → ZMod 2) → (Fin (2 * g) → ZMod 2)),
        (∀ x, TInv (T x) = x) →
        (∀ x, T (TInv x) = x) →
        T 0 = 0 →
        (∀ u v, T (fun i => u i + v i) = fun i => T u i + T v i) →
        (∀ u v, sympForm2 g (T u) (T v) = sympForm2 g u v) →
        arfInv g (fun x => q (T x)) = arfInv g q := by
  refine ⟨brown g q hq, ?_⟩
  intro T TInv h1 h2 h0 hadd hsym
  have hq' : IsQuadRefinement g (fun x => q (T x)) := by
    refine ⟨by simp only [h0]; exact hq.1, fun u v => ?_⟩
    simp only
    rw [hadd, hq.2, hsym]
  have hb : brownSum g (fun x => q (T x)) = brownSum g q := by
    unfold brownSum
    exact Fintype.sum_equiv ⟨T, TInv, h1, h2⟩ _ _ (fun _ => rfl)
  rw [brown g _ hq', brown g q hq] at hb
  have := mul_right_cancel₀ (pow_ne_zero g (by norm_num : (2 : ℤ) ≠ 0)) hb
  exact chi_inj _ _ this

theorem solution' : type_of% @OMA.S_mo_440983.main :=
  ⟨part1, fun A hA hU w₁ w₂ h₁ h₂ => part2 A hA hU w₁ w₂ h₁ h₂, ⟨fun ε hε w hw => part3a ε hε w hw,
    part3b⟩, fun A A' P PInv σ hA hP hI w => part4 A A' P PInv σ hA hP hI w⟩

end OMA.X440983

theorem OMA.solution : type_of% @OMA.S_mo_440983.main := OMA.X440983.solution'
