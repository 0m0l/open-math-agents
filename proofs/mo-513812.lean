import OMAStatements.S_mo_513812
open OMA.S_mo_513812

namespace CE
open scoped BigOperators
universe u

/-- F2-symplectic space of dimension `2r`. -/
abbrev V (r : ℕ) : Type := Fin r → ZMod 2 × ZMod 2

/-- quadratic form -/
def q {r : ℕ} (t : V r) : ZMod 2 := ∑ i, (t i).1 * (t i).2
/-- symplectic form -/
def pr {r : ℕ} (z t : V r) : ZMod 2 := ∑ i, ((z i).1 * (t i).2 + (z i).2 * (t i).1)
/-- sign character -/
def chi (x : ZMod 2) : ℂ := if x = 0 then 1 else -1
/-- the characters -/
def ee {r : ℕ} (z t : V r) : ℂ := chi (pr z t)
/-- affine maps preserving `q` -/
def tv {r : ℕ} (a t : V r) : V r := t + (1 + q a + pr t a) • a
/-- weights -/
noncomputable def lam {r : ℕ} (a : V r) : ℂ := 2 / 4 ^ r - (if a = 0 then 1 else 0)

/-- atoms, and also labels of the typed basis: `(j, ⟨r, t⟩)` -/
abbrev I0 : Type := ℤ × (Σ r : ℕ, V r)

/-- type of a basis label: `0` means that the basis vector lies in `F` -/
def typ (α : I0) : ZMod 2 := if α.2.1 = 0 then (if 0 ≤ α.1 then 0 else 1) else q α.2.2

/-- embedding of the labels of block `(j, r)` in `V l` -/
def emb (l : ℕ) (j : ℤ) (r : ℕ) (t : V r) : V l :=
  if r = 0 then (if 0 ≤ j then 0 else fun i => if i.val = 0 then (1, 1) else 0)
  else fun i => if h : i.val < r then t ⟨i.val, h⟩ else 0

/-- the space `ℓ^∞(I0)` in universe `u` -/
abbrev E : Type u := lp (fun _ : ULift.{u} I0 => ℂ) ⊤

/-- evaluation functional at an atom -/
noncomputable def ev (i : I0) : E.{u} →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (f : ULift.{u} I0 → ℂ) ⟨i⟩
      map_add' := fun f g => rfl
      map_smul' := fun a f => rfl } 1
    (fun f => by rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero f ⟨i⟩)

/-- point mass at an atom -/
noncomputable def dl (i : I0) : E.{u} := lp.single ⊤ (⟨i⟩ : ULift.{u} I0) (1 : ℂ)

/-- typed basis vector -/
noncomputable def hh (α : I0) : E.{u} := ∑ z : V α.2.1, ee z α.2.2 • dl (α.1, ⟨α.2.1, z⟩)
/-- dual functional -/
noncomputable def rr (α : I0) : E.{u} →L[ℂ] ℂ :=
  (1 / 4 ^ α.2.1 : ℂ) • ∑ z : V α.2.1, ee z α.2.2 • ev (α.1, ⟨α.2.1, z⟩)

/-- the operators on `E` -/
abbrev LL : Type u := E.{u} →L[ℂ] E.{u}

/-- matrix units `f ↦ r_β(f) h_α` -/
noncomputable def Op (α β : I0) : LL.{u} := (rr β).smulRight (hh α)

/-- allowed matrix units: those preserving `F` -/
def ok (α β : I0) : Prop := typ α = 0 ∨ typ β = 1

/-- bounded approximate diagonal for the span of `G`, in dual form -/
def HasAD (S : Type u) [NormedRing S] [NormedAlgebra ℂ S] (G : Set S) : Prop :=
  ∃ C : ℝ, ∀ F : Finset S, (F : Set S) ⊆ G → ∀ ε : ℝ, 0 < ε →
    ∃ (n : Type) (_ : Fintype n) (c d : n → S) (p : S),
      (∀ Φ : S →L[ℂ] S →L[ℂ] ℂ, ‖∑ i, Φ (c i) (d i)‖ ≤ C * ‖Φ‖) ∧
      (∑ i, c i * d i = p) ∧ ‖p‖ ≤ 1 ∧ (∀ a ∈ F, p * a = a ∧ a * p = a) ∧
      ∀ a ∈ F, ∀ Φ : S →L[ℂ] S →L[ℂ] ℂ,
        ‖∑ i, (Φ (a * c i) (d i) - Φ (c i) (d i * a))‖ ≤ ε * ‖Φ‖

theorem z2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
theorem chi_zero : chi 0 = 1 := if_pos rfl
theorem chi_one : chi 1 = -1 := if_neg (by decide)
theorem chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2 x with rfl | rfl <;> rcases z2 y with rfl | rfl <;> simp [chi_zero, chi_one, h2]
theorem chi_mul_self (x : ZMod 2) : chi x * chi x = 1 := by
  rcases z2 x with rfl | rfl <;> simp [chi_zero, chi_one]
theorem chi_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem pr_add_left {r : ℕ} (z w t : V r) : pr (z + w) t = pr z t + pr w t := by
  simp only [pr, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)
theorem pr_comm {r : ℕ} (z t : V r) : pr z t = pr t z := by
  unfold pr
  exact Finset.sum_congr rfl (fun i _ => by ring)
theorem pr_add_right {r : ℕ} (z t t' : V r) : pr z (t + t') = pr z t + pr z t' := by
  rw [pr_comm, pr_add_left, pr_comm t, pr_comm t']
theorem pr_self {r : ℕ} (t : V r) : pr t t = 0 := by
  have h : ∀ x y : ZMod 2, x * y + y * x = 0 := by decide
  unfold pr
  exact Finset.sum_eq_zero (fun i _ => h _ _)
theorem pr_smul_left {r : ℕ} (c : ZMod 2) (z t : V r) : pr (c • z) t = c * pr z t := by
  simp only [pr, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)
theorem pr_smul_right {r : ℕ} (c : ZMod 2) (z t : V r) : pr z (c • t) = c * pr z t := by
  rw [pr_comm, pr_smul_left, pr_comm]
theorem q_add {r : ℕ} (t a : V r) : q (t + a) = q t + q a + pr t a := by
  simp only [q, pr, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)
theorem V_add_self {r : ℕ} (t : V r) : t + t = 0 := by
  have h : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
  exact funext (fun i => h (t i))
theorem V_add_eq_zero {r : ℕ} (t s : V r) : t + s = 0 ↔ t = s := by
  constructor
  · intro h
    have : t + s + s = s := by rw [h, zero_add]
    rwa [add_assoc, V_add_self, add_zero] at this
  · rintro rfl
    exact V_add_self t

theorem ee_comm {r : ℕ} (z t : V r) : ee z t = ee t z := by
  unfold ee; rw [pr_comm]
theorem ee_add {r : ℕ} (z w t : V r) : ee (z + w) t = ee z t * ee w t := by
  unfold ee; rw [pr_add_left, chi_add]
theorem ee_add_right {r : ℕ} (z t t' : V r) : ee z (t + t') = ee z t * ee z t' := by
  unfold ee; rw [pr_add_right, chi_add]
theorem ee_zero {r : ℕ} (t : V r) : ee 0 t = 1 := by
  have h : pr 0 t = 0 := by simp [pr]
  unfold ee; rw [h, chi_zero]
theorem norm_chi (x : ZMod 2) : ‖chi x‖ = 1 := by
  rcases z2 x with rfl | rfl
  · rw [chi_zero, norm_one]
  · rw [chi_one, norm_neg, norm_one]
theorem norm_ee {r : ℕ} (z t : V r) : ‖ee z t‖ = 1 := norm_chi _

theorem card_V (r : ℕ) : Fintype.card (V r) = 4 ^ r := by
  have h : Fintype.card (V r) = (2 * 2) ^ r := by
    rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  exact h.trans (by norm_num)
theorem sum_one_V (r : ℕ) : ∑ _z : V r, (1 : ℂ) = 4 ^ r := by
  rw [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul, mul_one]
  norm_num

theorem ex_pr {r : ℕ} (s : V r) (hs : s ≠ 0) : ∃ z0 : V r, pr z0 s = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  have key : ∀ p : ZMod 2 × ZMod 2, pr (Pi.single i p) s = p.1 * (s i).2 + p.2 * (s i).1 := by
    intro p
    unfold pr
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  have h : ∀ v : ZMod 2 × ZMod 2, v ≠ 0 → ∃ p : ZMod 2 × ZMod 2, p.1 * v.2 + p.2 * v.1 = 1 := by
    decide
  obtain ⟨p, hp⟩ := h (s i) hi
  exact ⟨Pi.single i p, by rw [key, hp]⟩

theorem ee_sum {r : ℕ} (s : V r) : ∑ z : V r, ee z s = if s = 0 then 4 ^ r else 0 := by
  by_cases h : s = 0
  · rw [if_pos h, h, ← sum_one_V r]
    exact Finset.sum_congr rfl (fun z _ => by rw [ee_comm, ee_zero])
  · rw [if_neg h]
    obtain ⟨z0, hz⟩ := ex_pr s h
    have h0 : ee z0 s = -1 := by unfold ee; rw [hz, chi_one]
    have h1 : ∑ z : V r, ee (z + z0) s = ∑ z : V r, ee z s :=
      Equiv.sum_comp (Equiv.addRight z0) (fun z => ee z s)
    have h2 : ∑ z : V r, ee (z + z0) s = - ∑ z : V r, ee z s := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun z _ => by rw [ee_add, h0]; ring)
    linear_combination (1 / 2 : ℂ) * h2 - (1 / 2 : ℂ) * h1

theorem ee_orth {r : ℕ} (t t' : V r) :
    ∑ z : V r, ee z t * ee z t' = if t = t' then 4 ^ r else 0 := by
  have h := ee_sum (t + t')
  simp only [ee_add_right, V_add_eq_zero] at h
  exact h

theorem fac2 : ∑ p : ZMod 2 × ZMod 2, chi (p.1 * p.2) = 2 := by
  rw [Fintype.sum_prod_type]
  have e : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [e, Finset.sum_pair h01, mul_zero, mul_one, chi_zero, chi_one]
  norm_num
theorem sum_prod_V (f : ZMod 2 × ZMod 2 → ℂ) (l : ℕ) :
    ∑ t : V l, ∏ i, f (t i) = (∑ p : ZMod 2 × ZMod 2, f p) ^ l :=
  (Fintype.sum_pow f l).symm
theorem sumchi (l : ℕ) : ∑ t : V l, chi (q t) = 2 ^ l := by
  have h1 := sum_prod_V (fun p : ZMod 2 × ZMod 2 => chi (p.1 * p.2)) l
  have h2 : ∀ t : V l, chi (q t) = ∏ i, chi ((t i).1 * (t i).2) :=
    fun t => by unfold q; rw [chi_sum]
  rw [fac2] at h1
  exact (Finset.sum_congr rfl (fun t _ => h2 t)).trans h1

theorem gauss {l : ℕ} (w : V l) : ‖∑ t : V l, chi (q t) * ee w t‖ ≤ 2 ^ l := by
  have h1 : ∑ t : V l, chi (q (t + w)) = 2 ^ l := by
    rw [← sumchi l]
    exact Equiv.sum_comp (Equiv.addRight w) (fun t => chi (q t))
  have h : ∑ t : V l, chi (q t) * ee w t = chi (q w) * 2 ^ l := by
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [q_add, chi_add, chi_add, ee, pr_comm w t]
    linear_combination (- chi (q t) * chi (pr t w)) * chi_mul_self (q w)
  rw [h, norm_mul, norm_chi, one_mul, norm_pow]
  norm_num

theorem q_tv {l : ℕ} (a t : V l) : q (tv a t) = q t := by
  unfold tv
  rcases z2 (1 + q a + pr t a) with h | h
  · rw [h, zero_smul, add_zero]
  · rw [h, one_smul, q_add]
    linear_combination h

theorem sum_lam (l : ℕ) : ∑ a : V l, lam a = 1 := by
  have h4 : (4 : ℂ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : ∑ a : V l, (if a = 0 then (1 : ℂ) else 0) = 1 := by simp
  have h2 : ∑ _a : V l, (2 / 4 ^ l : ℂ) = 2 := by
    have h : ∑ _a : V l, (2 / 4 ^ l : ℂ) = (2 / 4 ^ l) * ∑ _a : V l, (1 : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => (mul_one _).symm)
    rw [h, sum_one_V, div_mul_cancel₀ _ h4]
  unfold lam
  rw [Finset.sum_sub_distrib, h1, h2]
  norm_num

theorem sum_norm_lam (l : ℕ) : ∑ a : V l, ‖lam a‖ ≤ 3 := by
  have h4 : (4 : ℝ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : ∑ a : V l, (if a = 0 then (1 : ℝ) else 0) = 1 := by simp
  have h2 : ∑ _a : V l, (2 / 4 ^ l : ℝ) = 2 := by
    rw [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul]
    push_cast
    field_simp
  have h3 : ∀ a : V l, ‖lam a‖ ≤ 2 / 4 ^ l + (if a = 0 then (1 : ℝ) else 0) := by
    intro a
    unfold lam
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · rw [norm_div, norm_pow]
      norm_num
    · split_ifs <;> simp
  refine (Finset.sum_le_sum (fun a _ => h3 a)).trans ?_
  rw [Finset.sum_add_distrib, h1, h2]
  norm_num

theorem ind_sum {l : ℕ} (s : V l) :
    2 * ∑ t : V l, (if q t = q s then (1 : ℂ) else 0) = 4 ^ l + chi (q s) * 2 ^ l := by
  have h : ∀ t : V l, 2 * (if q t = q s then (1 : ℂ) else 0) = 1 + chi (q s) * chi (q t) := by
    intro t
    have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
    have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
    rcases z2 (q t) with h | h <;> rcases z2 (q s) with h' | h' <;> rw [h, h']
    · rw [if_pos rfl, chi_zero]; norm_num
    · rw [if_neg h01, chi_zero, chi_one]; norm_num
    · rw [if_neg h10, chi_zero, chi_one]; norm_num
    · rw [if_pos rfl, chi_one]; norm_num
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun t _ => h t), Finset.sum_add_distrib,
    ← Finset.mul_sum, sumchi, sum_one_V]

theorem lam_avg {l : ℕ} (s : V l) (F : V l → ℂ) :
    ‖∑ a : V l, lam a * F (tv a s) - (2 / 4 ^ l) * ∑ t : V l, (if q t = q s then F t else 0)‖
      ≤ (1 / 2 ^ l) * ‖F s‖ := by
  have hb : ∀ a : V l, F (tv a s) = (if q (a + s) = q s then F (a + s) else 0)
      + (1 - (if q (a + s) = q s then (1 : ℂ) else 0)) * F s := by
    intro a
    rcases z2 (1 + q a + pr s a) with h | h
    · have h1 : tv a s = s := by unfold tv; rw [h, zero_smul, add_zero]
      have h2 : ¬ (q (a + s) = q s) := by
        rw [q_add, pr_comm a s]
        intro h3
        have h4 : (1 : ZMod 2) = 0 := by linear_combination h - h3
        exact absurd h4 (by decide)
      rw [h1, if_neg h2, if_neg h2]; ring
    · have h1 : tv a s = a + s := by unfold tv; rw [h, one_smul, add_comm]
      have h2 : q (a + s) = q s := by rw [q_add, pr_comm a s]; linear_combination h
      rw [h1, if_pos h2, if_pos h2]; ring
  have e1 : ∑ a : V l, (if q (a + s) = q s then F (a + s) else 0)
      = ∑ t : V l, (if q t = q s then F t else 0) :=
    Equiv.sum_comp (Equiv.addRight s) (fun t => if q t = q s then F t else 0)
  have e2 : ∑ a : V l, (if q (a + s) = q s then (1 : ℂ) else 0)
      = ∑ t : V l, (if q t = q s then (1 : ℂ) else 0) :=
    Equiv.sum_comp (Equiv.addRight s) (fun t => if q t = q s then (1 : ℂ) else 0)
  have hA : ∑ a : V l, F (tv a s) = ∑ t : V l, (if q t = q s then F t else 0)
      + (4 ^ l - ∑ t : V l, (if q t = q s then (1 : ℂ) else 0)) * F s := by
    rw [Finset.sum_congr rfl (fun a _ => hb a), Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, sum_one_V, e1, e2]
  have h0 : tv 0 s = s := by unfold tv; rw [smul_zero, add_zero]
  have hL : ∑ a : V l, lam a * F (tv a s) = (2 / 4 ^ l) * ∑ a : V l, F (tv a s) - F s := by
    have h1 : ∑ a : V l, (if a = 0 then F s else 0) = F s := by simp
    have h2 : ∀ a : V l, lam a * F (tv a s)
        = (2 / 4 ^ l) * F (tv a s) - (if a = 0 then F s else 0) := by
      intro a
      unfold lam
      by_cases h : a = 0
      · rw [if_pos h, if_pos h, h, h0]; ring
      · rw [if_neg h, if_neg h]; ring
    rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_sub_distrib, h1, ← Finset.mul_sum]
  have hN := ind_sum s
  have hx : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4 : (4 : ℂ) ^ l = 2 ^ l * 2 ^ l := by rw [← mul_pow]; norm_num
  have hfin : ∑ a : V l, lam a * F (tv a s)
      - (2 / 4 ^ l) * ∑ t : V l, (if q t = q s then F t else 0)
      = chi (q s) * ((1 / 2 ^ l) * (- F s)) := by
    rw [hL, hA]
    generalize ∑ t : V l, (if q t = q s then F t else 0) = B at *
    generalize ∑ t : V l, (if q t = q s then (1 : ℂ) else 0) = N at *
    rw [h4] at hN ⊢
    generalize (2 : ℂ) ^ l = x at *
    have hN' : N = (x * x + chi (q s) * x) / 2 := by linear_combination hN / 2
    rw [hN']
    field_simp
    ring
  have hn : ‖(1 / 2 ^ l : ℂ)‖ = 1 / 2 ^ l := by
    rw [norm_div, norm_one, norm_pow]; norm_num
  rw [hfin, norm_mul, norm_chi, one_mul, norm_mul, norm_neg, hn]


theorem ext_sum {r l : ℕ} (hr : r ≤ l) (f : Fin r → ZMod 2) :
    ∑ i : Fin l, (if h : i.val < r then f ⟨i.val, h⟩ else 0) = ∑ i, f i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin r, (if h : (Fin.castAdd m i).val < r then
      f ⟨(Fin.castAdd m i).val, h⟩ else 0) = f i := fun i => dif_pos i.isLt
  have h2 : ∀ i : Fin m, (if h : (Fin.natAdd r i).val < r then
      f ⟨(Fin.natAdd r i).val, h⟩ else 0) = 0 := fun i => dif_neg (by simp)
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun i _ => h2 i),
    Finset.sum_const_zero, add_zero]

theorem q_emb {l : ℕ} (hl : 1 ≤ l) (j : ℤ) (r : ℕ) (hr : r ≤ l) (t : V r) :
    q (emb l j r t) = typ (j, ⟨r, t⟩) := by
  by_cases h0 : r = 0
  · have e1 : typ (j, ⟨r, t⟩) = if 0 ≤ j then 0 else 1 := if_pos h0
    have e2 : emb l j r t = if 0 ≤ j then 0 else fun i => if i.val = 0 then (1, 1) else 0 :=
      if_pos h0
    rw [e1, e2]
    by_cases hj : 0 ≤ j
    · rw [if_pos hj, if_pos hj]
      simp [q]
    · rw [if_neg hj, if_neg hj]
      unfold q
      rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
      · simp
      · intro b _ hb
        have hb' : ¬ (b.val = 0) := fun h => hb (Fin.ext h)
        simp [hb']
      · intro h
        exact absurd (Finset.mem_univ _) h
  · have e1 : typ (j, ⟨r, t⟩) = q t := if_neg h0
    have e2 : emb l j r t = fun i => if h : i.val < r then t ⟨i.val, h⟩ else 0 := if_neg h0
    rw [e1, e2]
    unfold q
    rw [← ext_sum hr]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i.val < r
    · simp only [dif_pos h]
    · simp only [dif_neg h]
      simp

theorem emb_inj {l : ℕ} (j : ℤ) (r : ℕ) (hr : r ≤ l) (t t' : V r)
    (h : emb l j r t = emb l j r t') : t = t' := by
  by_cases h0 : r = 0
  · subst h0
    exact Subsingleton.elim _ _
  · have e2 : ∀ t : V r, emb l j r t = fun i => if h : i.val < r then t ⟨i.val, h⟩ else 0 :=
      fun t => if_neg h0
    rw [e2, e2] at h
    funext i
    have h1 := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
    simp only [dif_pos i.isLt] at h1
    exact h1

/-- restriction to the first coordinates -/
def res {r l : ℕ} (hr : r ≤ l) (w : V l) : V r := fun i => w (Fin.castLE hr i)

theorem ee_emb {r l : ℕ} (hr : r ≤ l) (h0 : ¬ r = 0) (j : ℤ) (w : V l) (t : V r) :
    ee w (emb l j r t) = ee (res hr w) t := by
  have e2 : emb l j r t = fun i => if h : i.val < r then t ⟨i.val, h⟩ else 0 := if_neg h0
  have h1 : pr w (emb l j r t) = pr (res hr w) t := by
    rw [e2]
    unfold pr
    rw [← ext_sum hr]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i.val < r
    · simp only [dif_pos h]
      rfl
    · simp only [dif_neg h]
      simp
  unfold ee
  rw [h1]

theorem ker0 {l : ℕ} (j : ℤ) (r : ℕ) (hr : r ≤ l) (w : V l) :
    ∃ (c : ℂ) (p : V r), ‖c‖ = 1 ∧ ∀ t : V r, ee w (emb l j r t) = c * ee p t := by
  by_cases h0 : r = 0
  · subst h0
    refine ⟨ee w (emb l j 0 0), 0, norm_ee _ _, fun t => ?_⟩
    rw [Subsingleton.elim t 0, ee_zero, mul_one]
  · exact ⟨1, res hr w, norm_one, fun t => by rw [ee_emb hr h0, one_mul]⟩

theorem ee_tv {l : ℕ} (z a s : V l) :
    ee z (tv a s) = chi ((1 + q a) * pr z a) * ee (z + (pr z a) • a) s := by
  unfold ee tv
  rw [← chi_add, pr_add_right, pr_smul_right, pr_add_left, pr_smul_left, pr_comm a s]
  congr 1
  ring

theorem ker1 {l : ℕ} (j : ℤ) (r : ℕ) (hr : r ≤ l) (a : V l) :
    ∃ (c : V l → ℂ) (p : V l → V r), (∀ z, ‖c z‖ = 1) ∧
      (∀ z t, ee z (tv a (emb l j r t)) = c z * ee (p z) t) ∧
      ∀ t : V r, ∑ z : V l, ee (p z) t = if t = 0 then 4 ^ l else 0 := by
  by_cases h0 : r = 0
  · subst h0
    refine ⟨fun z => ee z (tv a (emb l j 0 0)), fun _ => 0, fun z => norm_ee _ _,
      fun z t => ?_, fun t => ?_⟩
    · rw [Subsingleton.elim t 0, ee_zero, mul_one]
    · rw [if_pos (Subsingleton.elim t 0), ← sum_one_V l]
      exact Finset.sum_congr rfl (fun z _ => ee_zero t)
  · refine ⟨fun z => chi ((1 + q a) * pr z a), fun z => res hr (z + (pr z a) • a),
      fun z => norm_chi _, fun z t => ?_, fun t => ?_⟩
    · rw [ee_tv, ee_emb hr h0]
    · have h1 : ∀ z : V l, ee (res hr (z + (pr z a) • a)) t
          = ee z (emb l j r t + (pr a (emb l j r t)) • a) := by
        intro z
        rw [← ee_emb hr h0 j]
        unfold ee
        rw [pr_add_left, pr_smul_left, pr_add_right, pr_smul_right, mul_comm]
      rw [Finset.sum_congr rfl (fun z _ => h1 z), ee_sum]
      have h2 : emb l j r (0 : V r) = 0 := by
        have e2 : emb l j r (0 : V r)
          = fun i => if h : i.val < r then (0 : V r) ⟨i.val, h⟩ else 0 := if_neg h0
        rw [e2]
        funext i
        simp
      by_cases ht : t = 0
      · rw [if_pos ht, ht, h2, if_pos]
        have h3 : pr a (0 : V l) = 0 := by simp [pr]
        rw [h3, zero_smul, add_zero]
      · rw [if_neg ht, if_neg]
        intro h3
        apply ht
        apply emb_inj j r hr
        rw [h2]
        rcases z2 (pr a (emb l j r t)) with h4 | h4
        · rwa [h4, zero_smul, add_zero] at h3
        · rw [h4, one_smul, V_add_eq_zero] at h3
          rw [h3, pr_self] at h4
          exact absurd h4 (by decide)

theorem key_D {l : ℕ} (j : ℤ) (r : ℕ) (hr : r ≤ l) (a z0 z' : V l) (g : V r → ℂ)
    (M : ℝ) (hg : ∀ z, ‖g z‖ ≤ M) :
    ‖∑ t : V r, ee z0 (emb l j r t) * ee z' (tv a (emb l j r t)) *
      ((1 / 4 ^ r) * ∑ z : V r, ee z t * g z)‖ ≤ M := by
  obtain ⟨c0, p0, hc0, h0⟩ := ker0 j r hr z0
  obtain ⟨c1, p1, hc1, h1, -⟩ := ker1 j r hr a
  have h4 : (4 : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  have key : ∑ t : V r, ee z0 (emb l j r t) * ee z' (tv a (emb l j r t)) *
      ((1 / 4 ^ r) * ∑ z : V r, ee z t * g z) = c0 * c1 z' * g (p0 + p1 z') := by
    have e1 : ∀ t : V r, ee z0 (emb l j r t) * ee z' (tv a (emb l j r t)) *
        ((1 / 4 ^ r) * ∑ z : V r, ee z t * g z)
        = ∑ z : V r, (c0 * c1 z' * (1 / 4 ^ r) * g z) * (ee t (p0 + p1 z') * ee t z) := by
      intro t
      rw [h0, h1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [ee_add_right, ee_comm t p0, ee_comm t (p1 z'), ee_comm t z]
      ring
    rw [Finset.sum_congr rfl (fun t _ => e1 t), Finset.sum_comm]
    have e2 : ∀ z : V r, ∑ t : V r, (c0 * c1 z' * (1 / 4 ^ r) * g z) *
        (ee t (p0 + p1 z') * ee t z) = if p0 + p1 z' = z then c0 * c1 z' * g z else 0 := by
      intro z
      rw [← Finset.mul_sum, ee_orth]
      by_cases h : p0 + p1 z' = z
      · rw [if_pos h, if_pos h]
        field_simp
      · rw [if_neg h, if_neg h, mul_zero]
    rw [Finset.sum_congr rfl (fun z _ => e2 z), Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [key, norm_mul, norm_mul, hc0, hc1, one_mul, one_mul]
  exact hg _

theorem key_C {l : ℕ} (j : ℤ) (r : ℕ) (hr : r ≤ l) (a z0 : V l) (z : V r) (g : V l → ℂ)
    (M : ℝ) (hg : ∀ z', ‖g z'‖ ≤ M) :
    ‖∑ t : V r, ee z0 (emb l j r t) * ee z t *
      ((1 / 4 ^ l) * ∑ z' : V l, ee z' (tv a (emb l j r t)) * g z')‖ ≤ M := by
  obtain ⟨c0, p0, hc0, h0⟩ := ker0 j r hr z0
  obtain ⟨c1, p1, hc1, h1, h2⟩ := ker1 j r hr a
  have h4 : (4 : ℝ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5 : (0 : ℝ) ≤ 1 / 4 ^ l := by positivity
  have key : ∑ t : V r, ee z0 (emb l j r t) * ee z t *
      ((1 / 4 ^ l) * ∑ z' : V l, ee z' (tv a (emb l j r t)) * g z')
      = ∑ z' : V l, (c0 * (1 / 4 ^ l) * (c1 z' * g z')) *
          ∑ t : V r, ee (p0 + z) t * ee (p1 z') t := by
    have e1 : ∀ t : V r, ee z0 (emb l j r t) * ee z t *
        ((1 / 4 ^ l) * ∑ z' : V l, ee z' (tv a (emb l j r t)) * g z')
        = ∑ z' : V l, (c0 * (1 / 4 ^ l) * (c1 z' * g z')) * (ee (p0 + z) t * ee (p1 z') t) := by
      intro t
      rw [h0, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z' _ => ?_)
      rw [h1, ee_add]
      ring
    rw [Finset.sum_congr rfl (fun t _ => e1 t), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun z' _ => (Finset.mul_sum _ _ _).symm)
  have hS : ∀ z' : V l, ((‖∑ t : V r, ee (p0 + z) t * ee (p1 z') t‖ : ℝ) : ℂ)
      = ∑ t : V r, ee (p0 + z) t * ee (p1 z') t := by
    intro z'
    have e1 : ∑ t : V r, ee (p0 + z) t * ee (p1 z') t
        = if p0 + z = p1 z' then 4 ^ r else 0 := by
      rw [← ee_orth]
      exact Finset.sum_congr rfl (fun t _ => by rw [ee_comm t, ee_comm t])
    rw [e1]
    by_cases h : p0 + z = p1 z'
    · rw [if_pos h, norm_pow]
      norm_num
    · rw [if_neg h, norm_zero, Complex.ofReal_zero]
  have hT : ∑ z' : V l, ‖∑ t : V r, ee (p0 + z) t * ee (p1 z') t‖ = 4 ^ l := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun z' _ => hS z'), Finset.sum_comm]
    have e1 : ∀ t : V r, ∑ z' : V l, ee (p0 + z) t * ee (p1 z') t
        = if t = 0 then 4 ^ l else 0 := by
      intro t
      rw [← Finset.mul_sum, h2]
      by_cases h : t = 0
      · rw [if_pos h, h, ee_comm, ee_zero, one_mul]
      · rw [if_neg h, mul_zero]
    rw [Finset.sum_congr rfl (fun t _ => e1 t), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    push_cast
    rfl
  have hn : ‖(1 / 4 ^ l : ℂ)‖ = 1 / 4 ^ l := by
    rw [norm_div, norm_one, norm_pow]; norm_num
  rw [key]
  refine (norm_sum_le _ _).trans ?_
  have h6 : ∀ z' : V l, ‖(c0 * (1 / 4 ^ l) * (c1 z' * g z')) *
      ∑ t : V r, ee (p0 + z) t * ee (p1 z') t‖
      ≤ (1 / 4 ^ l * M) * ‖∑ t : V r, ee (p0 + z) t * ee (p1 z') t‖ := by
    intro z'
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hc0, hc1, one_mul, one_mul, hn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg z') h5) (norm_nonneg _)
  refine (Finset.sum_le_sum (fun z' _ => h6 z')).trans ?_
  rw [← Finset.mul_sum, hT]
  apply le_of_eq
  field_simp


theorem ev_dl (i k : I0) : ev.{u} i (dl k) = if i = k then 1 else 0 := by
  have h : ev.{u} i (dl k) = (Pi.single (⟨k⟩ : ULift.{u} I0) (1 : ℂ) : ULift.{u} I0 → ℂ) ⟨i⟩ := rfl
  rw [h, Pi.single_apply]
  by_cases hik : i = k
  · rw [if_pos hik, if_pos (congrArg ULift.up hik)]
  · rw [if_neg hik, if_neg (fun e => hik (congrArg ULift.down e))]

theorem ev_hh (α i : I0) :
    ev.{u} i (hh α) = ∑ z : V α.2.1, ee z α.2.2 * (if i = (α.1, ⟨α.2.1, z⟩) then 1 else 0) := by
  unfold hh
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, ev_dl, smul_eq_mul]

/-- HELPER 3 (operator basics) -/
theorem hh_apply_same (j : ℤ) (r : ℕ) (t z : V r) :
    ev.{u} (j, ⟨r, z⟩) (hh (j, ⟨r, t⟩)) = ee z t := by
  rw [ev_hh]
  dsimp only
  rw [Finset.sum_eq_single z]
  · rw [if_pos rfl, mul_one]
  · intro z' _ hz
    rw [if_neg, mul_zero]
    intro e
    apply hz
    have e2 := (Prod.mk.inj e).2
    exact (eq_of_heq (Sigma.mk.inj e2).2).symm
  · intro h
    exact absurd (Finset.mem_univ z) h

theorem hh_apply_ne (α i : I0) (h : (α.1, α.2.1) ≠ (i.1, i.2.1)) : ev.{u} i (hh α) = 0 := by
  rw [ev_hh]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [if_neg, mul_zero]
  intro e
  apply h
  rw [e]

theorem rr_apply (α : I0) (f : E.{u}) :
    rr α f = (1 / 4 ^ α.2.1) * ∑ z : V α.2.1, ee z α.2.2 * ev (α.1, ⟨α.2.1, z⟩) f := by
  unfold rr
  rw [smul_apply, sum_apply, smul_eq_mul]
  rfl

theorem norm_ev_le (i : I0) (f : E.{u}) : ‖ev i f‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f ⟨i⟩

theorem norm_le_of_ev (f : E.{u}) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, ‖ev i f‖ ≤ M) : ‖f‖ ≤ M :=
  lp.norm_le_of_forall_le hM (fun i => h i.down)

theorem Op_apply (α β : I0) (f : E.{u}) : Op α β f = rr β f • hh α := rfl

theorem norm_rr_le (α : I0) (f : E.{u}) : ‖rr α f‖ ≤ ‖f‖ := by
  have h4 : (0 : ℝ) < 4 ^ α.2.1 := by positivity
  have h1 : ‖∑ z : V α.2.1, ee z α.2.2 * ev (α.1, ⟨α.2.1, z⟩) f‖ ≤ 4 ^ α.2.1 * ‖f‖ := by
    refine (norm_sum_le_of_le (f := fun z : V α.2.1 => ee z α.2.2 * ev (α.1, ⟨α.2.1, z⟩) f)
      Finset.univ (n := fun _ => ‖f‖) fun z _ => ?_).trans ?_
    · rw [norm_mul, norm_ee, one_mul]
      exact norm_ev_le _ _
    · rw [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul]
      push_cast
      exact le_rfl
  have h2 : ‖(1 / 4 ^ α.2.1 : ℂ)‖ = 1 / 4 ^ α.2.1 := by
    rw [norm_div, norm_one, norm_pow]
    norm_num
  rw [rr_apply, norm_mul, h2, one_div, inv_mul_le_iff₀ h4]
  exact h1

theorem norm_hh_le (α : I0) : ‖hh.{u} α‖ ≤ 1 := by
  refine norm_le_of_ev _ 1 zero_le_one fun i => ?_
  by_cases h : (α.1, α.2.1) = (i.1, i.2.1)
  · obtain ⟨j, r, t⟩ := α
    obtain ⟨k, s, z⟩ := i
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    dsimp only at h1 h2
    subst h1 h2
    rw [hh_apply_same, norm_ee]
  · rw [hh_apply_ne _ _ h, norm_zero]
    exact zero_le_one

theorem rr_hh (β γ : I0) : rr.{u} β (hh γ) = if β = γ then 1 else 0 := by
  rw [rr_apply]
  by_cases h : (γ.1, γ.2.1) = (β.1, β.2.1)
  · obtain ⟨j, r, t⟩ := β
    obtain ⟨k, s, t'⟩ := γ
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    dsimp only at h1 h2
    subst h1 h2
    dsimp only
    simp only [hh_apply_same]
    rw [ee_orth]
    by_cases ht : t = t'
    · subst ht
      rw [if_pos rfl, if_pos rfl, one_div, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    · rw [if_neg ht, mul_zero, if_neg]
      intro e
      have e2 := (Prod.mk.inj e).2
      exact ht (eq_of_heq (Sigma.mk.inj e2).2)
  · rw [Finset.sum_eq_zero, mul_zero, if_neg]
    · intro e
      exact h (by rw [e])
    · intro z _
      rw [hh_apply_ne γ (β.1, ⟨β.2.1, z⟩) h, mul_zero]

theorem Op_mul (α β γ δ : I0) :
    (Op α β : LL.{u}) * Op γ δ = if β = γ then Op α δ else 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [mul_apply_eq_comp, Op_apply, Op_apply, map_smul, rr_hh]
  by_cases h : β = γ
  · rw [if_pos h, if_pos h, Op_apply, smul_eq_mul, mul_one]
  · rw [if_neg h, if_neg h, smul_zero, zero_smul]
    rfl

theorem norm_Op_le (α β : I0) : ‖(Op α β : LL.{u})‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [Op_apply, norm_smul, one_mul]
  calc ‖rr β f‖ * ‖hh.{u} α‖ ≤ ‖f‖ * 1 :=
        mul_le_mul (norm_rr_le β f) (norm_hh_le α) (norm_nonneg _) (norm_nonneg _)
    _ = ‖f‖ := mul_one _


/-- HELPER 2, part two: norm bounds for the routing operators -/
theorem norm_opD (Fb : Finset (ℤ × ℕ)) (cp : ℤ × ℕ → ℤ) (hcp : Set.InjOn cp Fb) (l : ℕ)
    (hl : ∀ k ∈ Fb, k.2 ≤ l) (a z0 : V l) (s : ℤ × ℕ → ℂ) (hs : ∀ k, ‖s k‖ ≤ 1) :
    ‖∑ k ∈ Fb, ∑ t : V k.2, (s k * ee z0 (emb l k.1 k.2 t)) •
      (Op (cp k, ⟨l, tv a (emb l k.1 k.2 t)⟩) (k.1, ⟨k.2, t⟩) : LL.{u})‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => ?_)
  rw [one_mul]
  refine norm_le_of_ev _ _ (norm_nonneg f) (fun i => ?_)
  have hsum : ev.{u} i ((∑ k ∈ Fb, ∑ t : V k.2, (s k * ee z0 (emb l k.1 k.2 t)) •
      (Op (cp k, ⟨l, tv a (emb l k.1 k.2 t)⟩) (k.1, ⟨k.2, t⟩) : LL.{u})) f)
      = ∑ k ∈ Fb, ∑ t : V k.2, (s k * ee z0 (emb l k.1 k.2 t)) *
        (rr (k.1, ⟨k.2, t⟩) f * ev.{u} i (hh (cp k, ⟨l, tv a (emb l k.1 k.2 t)⟩))) := by
    simp only [sum_apply, smul_apply, Op_apply, map_sum, map_smul,
      smul_eq_mul]
  rw [hsum]
  obtain ⟨c, r', z'⟩ := i
  by_cases h : ∃ k ∈ Fb, cp k = c ∧ l = r'
  · obtain ⟨k, hk, h1, h2⟩ := h
    subst h1
    subst h2
    rw [Finset.sum_eq_single k]
    · have e1 : ∑ t : V k.2, (s k * ee z0 (emb l k.1 k.2 t)) *
          (rr (k.1, ⟨k.2, t⟩) f *
            ev.{u} (cp k, ⟨l, z'⟩) (hh (cp k, ⟨l, tv a (emb l k.1 k.2 t)⟩)))
          = s k * ∑ t : V k.2, ee z0 (emb l k.1 k.2 t) * ee z' (tv a (emb l k.1 k.2 t)) *
            ((1 / 4 ^ k.2) * ∑ z : V k.2, ee z t * ev.{u} (k.1, ⟨k.2, z⟩) f) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [hh_apply_same, rr_apply]
        ring
      rw [e1, norm_mul]
      have h3 := key_D k.1 k.2 (hl k hk) a z0 z' (fun z => ev.{u} (k.1, ⟨k.2, z⟩) f) ‖f‖
        (fun z => norm_ev_le _ f)
      calc _ ≤ 1 * ‖f‖ := mul_le_mul (hs k) h3 (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _
    · intro k' hk' hne
      refine Finset.sum_eq_zero (fun t _ => ?_)
      rw [hh_apply_ne, mul_zero, mul_zero]
      intro h3
      exact hne (hcp hk' hk (Prod.mk.inj h3).1)
    · intro h3
      exact absurd hk h3
  · rw [Finset.sum_eq_zero, norm_zero]
    · exact norm_nonneg f
    · intro k hk
      refine Finset.sum_eq_zero (fun t _ => ?_)
      rw [hh_apply_ne, mul_zero, mul_zero]
      intro h3
      exact h ⟨k, hk, (Prod.mk.inj h3).1, (Prod.mk.inj h3).2⟩

theorem norm_opC (Fb : Finset (ℤ × ℕ)) (cp : ℤ × ℕ → ℤ) (l : ℕ)
    (hl : ∀ k ∈ Fb, k.2 ≤ l) (a z0 : V l) (s : ℤ × ℕ → ℂ) (hs : ∀ k, ‖s k‖ ≤ 1) :
    ‖∑ k ∈ Fb, ∑ t : V k.2, (s k * ee z0 (emb l k.1 k.2 t)) •
      (Op (k.1, ⟨k.2, t⟩) (cp k, ⟨l, tv a (emb l k.1 k.2 t)⟩) : LL.{u})‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => ?_)
  rw [one_mul]
  refine norm_le_of_ev _ _ (norm_nonneg f) (fun i => ?_)
  have hsum : ev.{u} i ((∑ k ∈ Fb, ∑ t : V k.2, (s k * ee z0 (emb l k.1 k.2 t)) •
      (Op (k.1, ⟨k.2, t⟩) (cp k, ⟨l, tv a (emb l k.1 k.2 t)⟩) : LL.{u})) f)
      = ∑ k ∈ Fb, ∑ t : V k.2, (s k * ee z0 (emb l k.1 k.2 t)) *
        (rr (cp k, ⟨l, tv a (emb l k.1 k.2 t)⟩) f * ev.{u} i (hh (k.1, ⟨k.2, t⟩))) := by
    simp only [sum_apply, smul_apply, Op_apply, map_sum, map_smul,
      smul_eq_mul]
  rw [hsum]
  obtain ⟨j, r, z⟩ := i
  by_cases hk : (j, r) ∈ Fb
  · rw [Finset.sum_eq_single (j, r)]
    · have e1 : ∑ t : V r, (s (j, r) * ee z0 (emb l j r t)) *
          (rr (cp (j, r), ⟨l, tv a (emb l j r t)⟩) f * ev.{u} (j, ⟨r, z⟩) (hh (j, ⟨r, t⟩)))
          = s (j, r) * ∑ t : V r, ee z0 (emb l j r t) * ee z t *
            ((1 / 4 ^ l) * ∑ z' : V l, ee z' (tv a (emb l j r t)) *
              ev.{u} (cp (j, r), ⟨l, z'⟩) f) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [hh_apply_same, rr_apply]
        ring
      have h3 := key_C j r (hl (j, r) hk) a z0 z (fun z' => ev.{u} (cp (j, r), ⟨l, z'⟩) f) ‖f‖
        (fun z => norm_ev_le _ f)
      refine (le_of_eq (congrArg norm e1)).trans ?_
      rw [norm_mul]
      calc _ ≤ 1 * ‖f‖ := mul_le_mul (hs (j, r)) h3 (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _
    · intro k' hk' hne
      refine Finset.sum_eq_zero (fun t _ => ?_)
      rw [hh_apply_ne, mul_zero, mul_zero]
      intro h3
      exact hne h3
    · intro h3
      exact absurd hk h3
  · rw [Finset.sum_eq_zero, norm_zero]
    · exact norm_nonneg f
    · intro k hk'
      refine Finset.sum_eq_zero (fun t _ => ?_)
      rw [hh_apply_ne, mul_zero, mul_zero]
      intro h3
      apply hk
      have h4 : k = (j, r) := h3
      rw [← h4]
      exact hk'


theorem avg_bound {S : Type u} [NormedRing S] [NormedAlgebra ℂ S] (Φ : S →L[ℂ] S →L[ℂ] ℂ) (l : ℕ)
    (X Y : V l → S) (hX : ∀ z, ‖∑ t, ee z t • X t‖ ≤ 1)
    (hY : ∀ z, ‖∑ t, (chi (q t) * ee z t) • Y t‖ ≤ 2 ^ l) :
    ‖∑ t : V l, chi (q t) * Φ (X t) (Y t)‖ ≤ 2 ^ l * ‖Φ‖ := by
  have e : ∀ z : V l, Φ (∑ t, ee z t • X t) (∑ t, (chi (q t) * ee z t) • Y t)
      = ∑ t, ∑ t', (ee z t * ee z t') * (chi (q t') * Φ (X t) (Y t')) := by
    intro z
    rw [map_sum Φ, sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have k : ∑ z : V l, Φ (∑ t, ee z t • X t) (∑ t, (chi (q t) * ee z t) • Y t)
      = 4 ^ l * ∑ t : V l, chi (q t) * Φ (X t) (Y t) := by
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    have h1 : ∀ t' : V l, ∑ z : V l, (ee z t * ee z t') * (chi (q t') * Φ (X t) (Y t'))
        = if t = t' then 4 ^ l * (chi (q t) * Φ (X t) (Y t)) else 0 := by
      intro t'
      rw [← Finset.sum_mul, ee_orth]
      split_ifs with h
      · rw [h]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl fun t' _ => h1 t', Finset.sum_ite_eq, if_pos (Finset.mem_univ t)]
  have b : ‖∑ z : V l, Φ (∑ t, ee z t • X t) (∑ t, (chi (q t) * ee z t) • Y t)‖
      ≤ 4 ^ l * (‖Φ‖ * 1 * 2 ^ l) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => (Φ.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hX z) (ContinuousLinearMap.opNorm_nonneg Φ)) (hY z) (norm_nonneg _)
        (by positivity))).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul]
    push_cast
    ring
  rw [k, norm_mul, norm_pow, Complex.norm_ofNat] at b
  have b2 := le_of_mul_le_mul_left b (by positivity)
  rw [mul_one, mul_comm] at b2
  exact b2



theorem opX (α : I0) (c : ℤ) (l : ℕ) (z : V l) :
    ‖∑ t : V l, ee z t • (Op α (c, ⟨l, t⟩) : LL.{u})‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  have h1 : ∑ t : V l, ee z t * rr.{u} (c, ⟨l, t⟩) f = ev.{u} (c, ⟨l, z⟩) f := by
    have h2 : ∀ t : V l, ee z t * rr.{u} (c, ⟨l, t⟩) f =
        ∑ z' : V l, (1 / 4 ^ l * ev.{u} (c, ⟨l, z'⟩) f) * (ee t z * ee t z') := by
      intro t
      rw [rr_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [ee_comm t z, ee_comm t z']
      ring
    rw [Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ee_orth]
    rw [Finset.sum_eq_single z]
    · have : (4 : ℂ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [if_pos rfl]; field_simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h : (∑ t : V l, ee z t • (Op α (c, ⟨l, t⟩) : LL.{u})) f = ev.{u} (c, ⟨l, z⟩) f • hh α := by
    rw [_root_.sum_apply, ← h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [_root_.smul_apply, Op_apply, smul_smul]
  rw [h, norm_smul]
  exact mul_le_mul (norm_ev_le _ _) (norm_hh_le α) (norm_nonneg _) (norm_nonneg _) |>.trans
    (by rw [mul_one, one_mul])

theorem hhsum (c : ℤ) (l : ℕ) (z : V l) :
    ‖∑ t : V l, (chi (q t) * ee z t) • hh.{u} (c, ⟨l, t⟩)‖ ≤ 2 ^ l := by
  refine norm_le_of_ev _ _ (by positivity) fun i => ?_
  rw [map_sum]
  by_cases h : (c, l) = (i.1, i.2.1)
  · obtain ⟨j, r, w⟩ := i
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h
    have : ∀ t : V l, ev.{u} (c, ⟨l, w⟩) ((chi (q t) * ee z t) • hh.{u} (c, ⟨l, t⟩)) =
        chi (q t) * ee (z + w) t := by
      intro t
      rw [map_smul, hh_apply_same, ee_add, smul_eq_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun t _ => this t]
    exact gauss _
  · rw [Finset.sum_eq_zero]
    · rw [norm_zero]; positivity
    · intro t _
      rw [map_smul, hh_apply_ne _ _ h, smul_zero]

theorem opY (β : I0) (c : ℤ) (l : ℕ) (z : V l) :
    ‖∑ t : V l, (chi (q t) * ee z t) • (Op (c, ⟨l, t⟩) β : LL.{u})‖ ≤ 2 ^ l := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have h : (∑ t : V l, (chi (q t) * ee z t) • (Op (c, ⟨l, t⟩) β : LL.{u})) f =
      rr.{u} β f • ∑ t : V l, (chi (q t) * ee z t) • hh.{u} (c, ⟨l, t⟩) := by
    rw [_root_.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [_root_.smul_apply, Op_apply, smul_comm]
  have h1 : ‖rr.{u} β f‖ ≤ ‖f‖ := norm_rr_le β f
  rw [h, norm_smul, mul_comm]
  exact mul_le_mul (hhsum c l z) h1 (norm_nonneg _) (by positivity)

/-- the difference of the two class averages, for a scalar function on labels -/
theorem class_diff {l : ℕ} (s s' : V l) (F : V l → ℂ) (K : ℝ) (hs : ‖F s‖ ≤ K) (hs' : ‖F s'‖ ≤ K)
    (hK : 0 ≤ K)
    (hG : q s ≠ q s' → ‖∑ t : V l, chi (q t) * F t‖ ≤ 2 ^ l * K) :
    ‖∑ a : V l, lam a * (F (tv a s) - F (tv a s'))‖ ≤ 4 / 2 ^ l * K := by
  have h1 := lam_avg s F
  have h2 := lam_avg s' F
  set M := (2 / 4 ^ l : ℂ) * ∑ t : V l, (if q t = q s then F t else 0) with hM
  set M' := (2 / 4 ^ l : ℂ) * ∑ t : V l, (if q t = q s' then F t else 0) with hM'
  have hl : (0 : ℝ) < 2 ^ l := by positivity
  have h3 : ‖M - M'‖ ≤ 2 / 2 ^ l * K := by
    by_cases h : q s = q s'
    · rw [hM, hM', h, sub_self, norm_zero]; positivity
    · have h4 : M - M' = (2 / 4 ^ l : ℂ) * (chi (q s) * ∑ t : V l, chi (q t) * F t) := by
        rw [hM, hM', ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rcases z2 (q s) with e1 | e1 <;> rcases z2 (q s') with e2 | e2 <;>
          rcases z2 (q t) with e3 | e3 <;> simp_all [chi]
      have h5 : ‖chi (q s) * ∑ t : V l, chi (q t) * F t‖ ≤ 2 ^ l * K := by
        rw [norm_mul, norm_chi, one_mul]; exact hG h
      have h6 : ‖(2 / 4 ^ l : ℂ)‖ = 2 / 4 ^ l := by simp
      rw [h4, norm_mul, h6]
      calc (2 / 4 ^ l : ℝ) * _ ≤ 2 / 4 ^ l * (2 ^ l * K) := by gcongr
        _ = 2 / 2 ^ l * K := by
          have : (4 : ℝ) ^ l = 2 ^ l * 2 ^ l := by rw [← mul_pow]; norm_num
          rw [this]; field_simp
  have h7 : ∑ a : V l, lam a * (F (tv a s) - F (tv a s')) =
      (∑ a : V l, lam a * F (tv a s) - M) - (∑ a : V l, lam a * F (tv a s') - M') + (M - M') := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]; ring
  rw [h7]
  have h8 : 1 / 2 ^ l * ‖F s‖ ≤ 1 / 2 ^ l * K := by gcongr
  have h9 : 1 / 2 ^ l * ‖F s'‖ ≤ 1 / 2 ^ l * K := by gcongr
  calc _ ≤ ‖∑ a : V l, lam a * F (tv a s) - M‖ + ‖∑ a : V l, lam a * F (tv a s') - M'‖ + ‖M - M'‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 1 / 2 ^ l * K + 1 / 2 ^ l * K + 2 / 2 ^ l * K := by linarith
    _ = 4 / 2 ^ l * K := by ring

/-- labels grouped by blocks -/
abbrev Lb : Type := Σ k : ℤ × ℕ, V k.2
def lab (x : Lb) : I0 := (x.1.1, ⟨x.1.2, x.2⟩)
def unl (α : I0) : Lb := ⟨(α.1, α.2.1), α.2.2⟩
theorem lab_unl (α : I0) : lab (unl α) = α := rfl
theorem lab_inj : Function.Injective lab := fun _ _ h => congrArg unl h

/-- signs -/
def sg {m l : ℕ} (κ : ℤ × ℕ → V m) (y : V m) (z0 : V l) (x : Lb) : ℂ :=
  ee y (κ x.1) * ee z0 (emb l x.1.1 x.1.2 x.2)

theorem sg_orth {m l : ℕ} (Fb : Finset (ℤ × ℕ)) (κ : ℤ × ℕ → V m) (hκ : Set.InjOn κ Fb)
    (hl : ∀ k ∈ Fb, k.2 ≤ l) (x x' : Lb) (hx : x.1 ∈ Fb) (hx' : x'.1 ∈ Fb) :
    ∑ w : V m × V l, sg κ w.1 w.2 x * sg κ w.1 w.2 x' = if x = x' then 4 ^ m * 4 ^ l else 0 := by
  have h : ∑ w : V m × V l, sg κ w.1 w.2 x * sg κ w.1 w.2 x' =
      (∑ y : V m, ee y (κ x.1) * ee y (κ x'.1)) *
        ∑ z0 : V l, ee z0 (emb l x.1.1 x.1.2 x.2) * ee z0 (emb l x'.1.1 x'.1.2 x'.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z0 _ => ?_
    simp only [sg]; ring
  rw [h, ee_orth, ee_orth]
  by_cases h1 : x.1 = x'.1
  · obtain ⟨k, t⟩ := x
    obtain ⟨k', t'⟩ := x'
    obtain rfl : k = k' := h1
    by_cases h2 : t = t'
    · subst h2; simp
    · have h3 : ¬ emb l k.1 k.2 t = emb l k.1 k.2 t' := fun h => h2 (emb_inj _ _ (hl k hx) _ _ h)
      have h4 : ¬ (⟨k, t⟩ : Lb) = ⟨k, t'⟩ := fun h => h2 (by simpa using h)
      rw [if_neg h3, if_neg h4, mul_zero]
  · have h2 : ¬ κ x.1 = κ x'.1 := fun h => h1 (hκ hx hx' h)
    have h3 : ¬ x = x' := fun h => h1 (by rw [h])
    rw [if_neg h2, if_neg h3, zero_mul]

/-- sign averaging kills the off-diagonal terms of a bilinear map -/
theorem sg_avg {m l : ℕ} {S M : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup M] [Module ℂ M]
    (B : S →ₗ[ℂ] S →ₗ[ℂ] M) (P : Finset Lb)
    (Fb : Finset (ℤ × ℕ)) (hP : ∀ x ∈ P, x.1 ∈ Fb) (κ : ℤ × ℕ → V m) (hκ : Set.InjOn κ Fb)
    (hl : ∀ k ∈ Fb, k.2 ≤ l) (X Y : Lb → S) :
    ∑ w : V m × V l, B (∑ x ∈ P, sg κ w.1 w.2 x • X x) (∑ x ∈ P, sg κ w.1 w.2 x • Y x) =
      (4 ^ m * 4 ^ l : ℂ) • ∑ x ∈ P, B (X x) (Y x) := by
  have h1 : ∀ w : V m × V l,
      B (∑ x ∈ P, sg κ w.1 w.2 x • X x) (∑ x ∈ P, sg κ w.1 w.2 x • Y x) =
      ∑ x ∈ P, ∑ x' ∈ P, (sg κ w.1 w.2 x * sg κ w.1 w.2 x') • B (X x) (Y x') := by
    intro w
    have h0 : B (∑ x ∈ P, sg κ w.1 w.2 x • X x) = ∑ x ∈ P, sg κ w.1 w.2 x • B (X x) := by
      simp only [map_sum, map_smul]
    rw [h0, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  have h2 : ∀ x' ∈ P, ∑ w : V m × V l, (sg κ w.1 w.2 x * sg κ w.1 w.2 x') • B (X x) (Y x') =
      (if x = x' then (4 ^ m * 4 ^ l : ℂ) else 0) • B (X x) (Y x') := by
    intro x' hx'
    rw [← Finset.sum_smul, sg_orth Fb κ hκ hl x x' (hP x hx) (hP x' hx')]
  rw [Finset.sum_congr rfl h2, Finset.sum_eq_single x]
  · rw [if_pos rfl]
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_smul]
  · intro h; exact absurd hx h

theorem okr_facts (okr : I0 → I0 → Prop) (hokr : okr = ok ∨ okr = fun _ _ => True) :
    (∀ α, okr α α) ∧ (∀ α α' β, typ α = typ α' → okr α β → okr α' β) ∧
    (∀ α β β', typ β = typ β' → okr α β → okr α β') ∧
    (∀ α β γ, okr α β → okr β γ → okr α γ) ∧
    (∀ α β, okr α β → typ α ≠ typ β → ∀ γ, okr α γ ∧ okr γ β) := by
  rcases hokr with rfl | rfl
  · refine ⟨fun α => z2 _, fun α α' β h h1 => ?_, fun α β β' h h1 => ?_, fun α β γ h h1 => ?_,
      fun α β h h1 γ => ?_⟩
    · unfold ok at *; rwa [← h]
    · unfold ok at *; rwa [← h]
    · unfold ok at *
      rcases h with h | h
      · exact Or.inl h
      · rcases h1 with h1 | h1
        · rw [h] at h1; exact absurd h1 (by decide)
        · exact Or.inr h1
    · unfold ok at *
      rcases h with h | h
      · refine ⟨Or.inl h, Or.inr ?_⟩
        rcases z2 (typ β) with h2 | h2
        · exact absurd (h.trans h2.symm) h1
        · exact h2
      · refine ⟨Or.inl ?_, Or.inr h⟩
        rcases z2 (typ α) with h2 | h2
        · exact h2
        · exact absurd (h2.trans h.symm) h1
  · exact ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => ⟨trivial, trivial⟩⟩

theorem typl (l : ℕ) (hl : 1 ≤ l) (c : ℤ) (t : V l) : typ (c, ⟨l, t⟩) = q t := by
  unfold typ
  exact if_neg (by show ¬ l = 0; omega)

theorem ex_kappa (Fb : Finset (ℤ × ℕ)) : ∃ (m : ℕ) (κ : ℤ × ℕ → V m), Set.InjOn κ Fb := by
  have h : Fintype.card Fb ≤ Fintype.card (V Fb.card) := by
    rw [card_V, Fintype.card_coe]
    exact (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨Fb.card, fun k => if h : k ∈ Fb then g ⟨k, h⟩ else 0, fun x hx y hy hxy => ?_⟩
  have hx' : x ∈ Fb := hx
  have hy' : y ∈ Fb := hy
  simp only [dif_pos hx', dif_pos hy'] at hxy
  exact congrArg Subtype.val (g.injective hxy)

theorem ex_gamma (m : ℕ) : ∃ γ : V m → ℤ, Function.Injective γ :=
  ⟨fun v => ((Fintype.equivFin (V m) v : ℕ) : ℤ), fun x y h =>
    (Fintype.equivFin (V m)).injective (Fin.ext (Nat.cast_injective (R := ℤ) h))⟩

theorem ex_l (Fb : Finset (ℤ × ℕ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ l : ℕ, 1 ≤ l ∧ (∀ k ∈ Fb, k.2 ≤ l) ∧ 4 / 2 ^ l ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / ε)
  refine ⟨max (max 1 n) (Fb.sup Prod.snd), le_trans (le_max_left _ _) (le_max_left _ _),
    fun k hk => le_trans (Finset.le_sup (f := Prod.snd) hk) (le_max_right _ _), ?_⟩
  set l := max (max 1 n) (Fb.sup Prod.snd)
  have h1 : n ≤ l := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : (n : ℝ) ≤ 2 ^ l := by
    have : n ≤ 2 ^ l := h1.trans (Nat.lt_two_pow_self).le
    exact_mod_cast this
  have h3 : 4 / ε ≤ 2 ^ l := hn.le.trans h2
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at h3
  linarith

theorem wt_sum (m l : ℕ) :
    ∑ i : (V m × V l) × (V m × V l), ‖(lam i.1.2 / (4 ^ m * (4 ^ m * 4 ^ l)) : ℂ)‖ ≤ 3 := by
  have h : ∑ i : (V m × V l) × (V m × V l), ‖(lam i.1.2 / (4 ^ m * (4 ^ m * 4 ^ l)) : ℂ)‖ =
      ∑ a : V l, ‖lam a‖ := by
    have hN : ‖(4 ^ m * (4 ^ m * 4 ^ l) : ℂ)‖ = 4 ^ m * (4 ^ m * 4 ^ l) := by simp
    simp_rw [norm_div, hN]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_V]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, card_V]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
  rw [h]; exact sum_norm_lam l

theorem tot_avg {m l : ℕ} {S M : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup M] [Module ℂ M]
    (B : S →ₗ[ℂ] S →ₗ[ℂ] M) (P : Finset Lb)
    (Fb : Finset (ℤ × ℕ)) (hP : ∀ x ∈ P, x.1 ∈ Fb) (κ : ℤ × ℕ → V m) (hκ : Set.InjOn κ Fb)
    (hl : ∀ k ∈ Fb, k.2 ≤ l) (X Y : V m → V l → Lb → S) :
    ∑ i : (V m × V l) × (V m × V l),
      B ((lam i.1.2 / (4 ^ m * (4 ^ m * 4 ^ l)) : ℂ) •
          ∑ x ∈ P, sg κ i.2.1 i.2.2 x • X i.1.1 i.1.2 x)
        (∑ x ∈ P, sg κ i.2.1 i.2.2 x • Y i.1.1 i.1.2 x) =
      (1 / 4 ^ m : ℂ) • ∑ u : V m, ∑ a : V l, lam a • ∑ x ∈ P, B (X u a x) (Y u a x) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ j : V m × V l, ∑ w : V m × V l,
      B ((lam j.2 / (4 ^ m * (4 ^ m * 4 ^ l)) : ℂ) • ∑ x ∈ P, sg κ w.1 w.2 x • X j.1 j.2 x)
        (∑ x ∈ P, sg κ w.1 w.2 x • Y j.1 j.2 x) =
      (1 / 4 ^ m : ℂ) • (lam j.2 • ∑ x ∈ P, B (X j.1 j.2 x) (Y j.1 j.2 x)) := by
    intro j
    simp_rw [map_smul, LinearMap.smul_apply]
    rw [← Finset.smul_sum, sg_avg B P Fb hP κ hκ hl, smul_smul, smul_smul]
    congr 1
    have h4 : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have h5 : (4 : ℂ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.smul_sum, Fintype.sum_prod_type]

theorem hasAD {S : Type u} [NormedRing S] [NormedAlgebra ℂ S] (ι : S →ₐ[ℂ] LL.{u})
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (okr : I0 → I0 → Prop)
    (hokr : okr = ok ∨ okr = fun _ _ => True) (e : I0 → I0 → S)
    (he : ∀ α β, okr α β → ι (e α β) = Op α β) :
    HasAD S {x | ∃ α β, okr α β ∧ x = e α β} := by
  classical
  obtain ⟨R1, R2, R3, R4, R5⟩ := okr_facts okr hokr
  have inj : Function.Injective ι := fun x y h => by
    have h1 := hι (x - y)
    rw [map_sub, h, sub_self, norm_zero] at h1
    exact sub_eq_zero.1 (norm_eq_zero.1 h1.symm)
  have emul : ∀ α β γ δ, okr α β → okr γ δ → e α β * e γ δ = if β = γ then e α δ else 0 := by
    intro α β γ δ h1 h2
    apply inj
    rw [map_mul, he _ _ h1, he _ _ h2, Op_mul]
    split_ifs with h
    · subst h; rw [he _ _ (R4 _ _ _ h1 h2)]
    · rw [map_zero]
  have enorm : ∀ α β, okr α β → ‖e α β‖ ≤ 1 := by
    intro α β h; rw [← hι, he _ _ h]; exact norm_Op_le _ _
  refine ⟨3, fun F hF ε hε => ?_⟩
  choose! A B hAB using (show ∀ a ∈ F, ∃ α β, okr α β ∧ a = e α β from fun a ha => hF ha)
  obtain ⟨Fb, hFb⟩ : ∃ Fb : Finset (ℤ × ℕ), ∀ a ∈ F, (unl (A a)).1 ∈ Fb ∧ (unl (B a)).1 ∈ Fb :=
    ⟨F.image (fun a => (unl (A a)).1) ∪ F.image (fun a => (unl (B a)).1), fun a ha =>
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)⟩⟩
  obtain ⟨l, hl1, hlF, hlε⟩ := ex_l Fb ε hε
  obtain ⟨m, κ, hκ⟩ := ex_kappa Fb
  obtain ⟨γ, hγ⟩ := ex_gamma m
  obtain ⟨P, hP⟩ : ∃ P : Finset Lb, P = Fb.sigma fun _ => Finset.univ := ⟨_, rfl⟩
  have hPm : ∀ x : Lb, x ∈ P ↔ x.1 ∈ Fb := fun x => by rw [hP]; simp
  obtain ⟨em, hem⟩ : ∃ em : Lb → V l, ∀ x, em x = emb l x.1.1 x.1.2 x.2 := ⟨_, fun _ => rfl⟩
  have hemq : ∀ x ∈ P, q (em x) = typ (lab x) := fun x hx => by
    rw [hem]; exact q_emb hl1 _ _ (hlF _ ((hPm x).1 hx)) _
  obtain ⟨σ, hσ⟩ : ∃ σ : V m → V l → Lb → I0,
      ∀ u a x, σ u a x = (γ (κ x.1 + u), ⟨l, tv a (em x)⟩) := ⟨_, fun _ _ _ => rfl⟩
  have hσt : ∀ u a, ∀ x ∈ P, typ (σ u a x) = typ (lab x) := fun u a x hx => by
    rw [hσ, typl l hl1, q_tv, hemq x hx]
  have ok1 : ∀ u a, ∀ x ∈ P, okr (lab x) (σ u a x) := fun u a x hx =>
    R3 _ _ _ (hσt u a x hx).symm (R1 _)
  have ok2 : ∀ u a, ∀ x ∈ P, okr (σ u a x) (lab x) := fun u a x hx =>
    R2 _ _ _ (hσt u a x hx).symm (R1 _)
  have nC : ∀ u a (w : V m × V l),
      ‖∑ x ∈ P, sg κ w.1 w.2 x • e (lab x) (σ u a x)‖ ≤ 1 := by
    intro u a w
    have h : ι (∑ x ∈ P, sg κ w.1 w.2 x • e (lab x) (σ u a x)) =
        ∑ k ∈ Fb, ∑ t : V k.2, (ee w.1 (κ k) * ee w.2 (emb l k.1 k.2 t)) •
          (Op (k.1, ⟨k.2, t⟩) (γ (κ k + u), ⟨l, tv a (emb l k.1 k.2 t)⟩) : LL.{u}) := by
      rw [map_sum]
      have h1 : ∀ x ∈ P, ι (sg κ w.1 w.2 x • e (lab x) (σ u a x)) =
          sg κ w.1 w.2 x • (Op (lab x) (σ u a x) : LL.{u}) := fun x hx => by
        rw [map_smul, he _ _ (ok1 u a x hx)]
      rw [Finset.sum_congr rfl h1, hP, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
      rw [hσ, hem]; rfl
    rw [← hι, h]
    exact norm_opC Fb (fun k => γ (κ k + u)) l hlF a w.2 (fun k => ee w.1 (κ k))
      (fun k => (norm_ee _ _).le)
  have nD : ∀ u a (w : V m × V l),
      ‖∑ x ∈ P, sg κ w.1 w.2 x • e (σ u a x) (lab x)‖ ≤ 1 := by
    intro u a w
    have h : ι (∑ x ∈ P, sg κ w.1 w.2 x • e (σ u a x) (lab x)) =
        ∑ k ∈ Fb, ∑ t : V k.2, (ee w.1 (κ k) * ee w.2 (emb l k.1 k.2 t)) •
          (Op (γ (κ k + u), ⟨l, tv a (emb l k.1 k.2 t)⟩) (k.1, ⟨k.2, t⟩) : LL.{u}) := by
      rw [map_sum]
      have h1 : ∀ x ∈ P, ι (sg κ w.1 w.2 x • e (σ u a x) (lab x)) =
          sg κ w.1 w.2 x • (Op (σ u a x) (lab x) : LL.{u}) := fun x hx => by
        rw [map_smul, he _ _ (ok2 u a x hx)]
      rw [Finset.sum_congr rfl h1, hP, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
      rw [hσ, hem]; rfl
    rw [← hι, h]
    exact norm_opD Fb (fun k => γ (κ k + u))
      (fun x hx y hy hxy => hκ hx hy (add_right_cancel (hγ hxy))) l hlF a w.2
      (fun k => ee w.1 (κ k)) (fun k => (norm_ee _ _).le)
  have hPF : ∀ x ∈ P, x.1 ∈ Fb := fun x hx => (hPm x).1 hx
  have pdiag : ∀ u a, ∑ x ∈ P, e (lab x) (σ u a x) * e (σ u a x) (lab x) =
      ∑ x ∈ P, e (lab x) (lab x) := fun u a => by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [emul _ _ _ _ (ok1 u a x hx) (ok2 u a x hx), if_pos rfl]
  have h4m : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨(V m × V l) × (V m × V l), inferInstance,
    fun i => (lam i.1.2 / (4 ^ m * (4 ^ m * 4 ^ l)) : ℂ) •
      ∑ x ∈ P, sg κ i.2.1 i.2.2 x • e (lab x) (σ i.1.1 i.1.2 x),
    fun i => ∑ x ∈ P, sg κ i.2.1 i.2.2 x • e (σ i.1.1 i.1.2 x) (lab x),
    ∑ x ∈ P, e (lab x) (lab x), ?_, ?_, ?_, ?_, ?_⟩
  · intro Φ
    calc _ ≤ ∑ i : (V m × V l) × (V m × V l),
          ‖(lam i.1.2 / (4 ^ m * (4 ^ m * 4 ^ l)) : ℂ)‖ * ‖Φ‖ := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [map_smul, ContinuousLinearMap.smul_apply, norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (Φ.le_opNorm₂ _ _).trans ?_
          calc _ ≤ ‖Φ‖ * 1 * 1 := by
                gcongr
                · exact nC _ _ _
                · exact nD _ _ _
            _ = ‖Φ‖ := by ring
      _ ≤ 3 * ‖Φ‖ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (wt_sum m l) (norm_nonneg Φ)
  · refine (tot_avg (LinearMap.mul ℂ S) P Fb hPF κ hκ hlF
      (fun u a x => e (lab x) (σ u a x)) (fun u a x => e (σ u a x) (lab x))).trans ?_
    show (1 / 4 ^ m : ℂ) • ∑ u : V m, ∑ a : V l,
      lam a • ∑ x ∈ P, e (lab x) (σ u a x) * e (σ u a x) (lab x) = _
    simp_rw [pdiag, ← Finset.sum_smul]
    rw [sum_lam, smul_smul, Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul, mul_one]
    push_cast
    rw [one_div, inv_mul_cancel₀ h4m, one_smul]
  · have h := sg_avg (LinearMap.mul ℂ S) P Fb hPF κ hκ hlF
      (fun x => e (lab x) (σ 0 0 x)) (fun x => e (σ 0 0 x) (lab x))
    have h0 : ∑ x ∈ P, LinearMap.mul ℂ S (e (lab x) (σ 0 0 x)) (e (σ 0 0 x) (lab x)) =
        ∑ x ∈ P, e (lab x) (lab x) := pdiag 0 0
    rw [h0] at h
    have h1 : ‖(4 ^ m * 4 ^ l : ℂ) • ∑ x ∈ P, e (lab x) (lab x)‖ ≤ 4 ^ m * 4 ^ l := by
      rw [← h]
      calc _ ≤ ∑ _w : V m × V l, (1 : ℝ) := by
            refine norm_sum_le_of_le _ fun w _ => ?_
            rw [LinearMap.mul_apply']
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_one₀ (nC _ _ _) (norm_nonneg _) (nD _ _ _)
        _ = 4 ^ m * 4 ^ l := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_V, card_V]
            simp
    have h2 : ‖(4 ^ m * 4 ^ l : ℂ)‖ = 4 ^ m * 4 ^ l := by simp
    rw [norm_smul, h2] at h1
    have h3 : (0 : ℝ) < 4 ^ m * 4 ^ l := by positivity
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact h1) h3
  · intro a ha
    obtain ⟨hok, hae⟩ := hAB a ha
    obtain ⟨hA, hB⟩ := hFb a ha
    generalize A a = α at hok hae hA
    generalize B a = β at hok hae hB
    have c1 : ∀ x, e (lab x) (lab x) * a = if lab x = α then e (lab x) β else 0 := fun x => by
      rw [hae]; exact emul _ _ _ _ (R1 _) hok
    have c2 : ∀ x, a * e (lab x) (lab x) = if β = lab x then e α (lab x) else 0 := fun x => by
      rw [hae]; exact emul _ _ _ _ hok (R1 _)
    constructor
    · rw [Finset.sum_mul, Finset.sum_eq_single (unl α)]
      · rw [c1, if_pos (lab_unl α), lab_unl, hae]
      · intro x _ hx
        rw [c1, if_neg (fun h : lab x = α => hx (lab_inj h))]
      · intro h; exact absurd ((hPm _).2 hA) h
    · rw [Finset.mul_sum, Finset.sum_eq_single (unl β)]
      · rw [c2, if_pos (lab_unl β).symm, lab_unl, hae]
      · intro x _ hx
        rw [c2, if_neg (fun h => hx (lab_inj h.symm))]
      · intro h; exact absurd ((hPm _).2 hB) h
  · intro a ha Φ
    obtain ⟨hok, hae⟩ := hAB a ha
    obtain ⟨hA, hB⟩ := hFb a ha
    generalize A a = α at hok hae hA
    generalize B a = β at hok hae hB
    have hxA : unl α ∈ P := (hPm _).2 hA
    have hxB : unl β ∈ P := (hPm _).2 hB
    obtain ⟨Bi, hBi⟩ : ∃ Bi : S →ₗ[ℂ] S →ₗ[ℂ] ℂ, ∀ c d, Bi c d = Φ (a * c) d - Φ c (d * a) :=
      ⟨LinearMap.mk₂ ℂ (fun c d => Φ (a * c) d - Φ c (d * a))
        (fun c c' d => by simp only [mul_add, map_add, ContinuousLinearMap.add_apply]; ring)
        (fun s c d => by
          simp only [mul_smul_comm, map_smul, ContinuousLinearMap.smul_apply, smul_sub])
        (fun c d d' => by simp only [add_mul, map_add]; ring)
        (fun s c d => by simp only [smul_mul_assoc, map_smul, smul_sub]), fun c d => rfl⟩
    have h := tot_avg Bi P Fb hPF κ hκ hlF
      (fun u a x => e (lab x) (σ u a x)) (fun u a x => e (σ u a x) (lab x))
    simp only [hBi] at h
    rw [h]
    obtain ⟨G, hG⟩ : ∃ G : ℤ → V l → ℂ,
        ∀ c t, G c t = Φ (e α (c, ⟨l, t⟩)) (e (c, ⟨l, t⟩) β) := ⟨_, fun _ _ => rfl⟩
    have c1 : ∀ u a', ∀ x ∈ P, a * e (lab x) (σ u a' x) =
        if β = lab x then e α (σ u a' x) else 0 := fun u a' x hx => by
      rw [hae]; exact emul _ _ _ _ hok (ok1 u a' x hx)
    have c2 : ∀ u a', ∀ x ∈ P, e (σ u a' x) (lab x) * a =
        if lab x = α then e (σ u a' x) β else 0 := fun u a' x hx => by
      rw [hae]; exact emul _ _ _ _ (ok2 u a' x hx) hok
    have h1 : ∀ u a', ∑ x ∈ P, (Φ (a * e (lab x) (σ u a' x)) (e (σ u a' x) (lab x)) -
        Φ (e (lab x) (σ u a' x)) (e (σ u a' x) (lab x) * a)) =
        G (γ (κ (unl β).1 + u)) (tv a' (em (unl β))) -
          G (γ (κ (unl α).1 + u)) (tv a' (em (unl α))) := by
      intro u a'
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (unl β)]
        · rw [c1 _ _ _ hxB, if_pos (lab_unl β).symm, hG, ← hσ, lab_unl]
        · intro x hx hne
          rw [c1 _ _ _ hx, if_neg (fun h => hne (lab_inj h.symm)),
            map_zero, _root_.zero_apply]
        · intro h; exact absurd hxB h
      · rw [Finset.sum_eq_single (unl α)]
        · rw [c2 _ _ _ hxA, if_pos (lab_unl α), hG, ← hσ, lab_unl]
        · intro x hx hne
          rw [c2 _ _ _ hx, if_neg (fun h : lab x = α => hne (lab_inj h)), map_zero]
        · intro h; exact absurd hxA h
    simp_rw [h1, smul_eq_mul]
    have h2 : ∑ u : V m, ∑ a' : V l, lam a' * (G (γ (κ (unl β).1 + u)) (tv a' (em (unl β))) -
          G (γ (κ (unl α).1 + u)) (tv a' (em (unl α)))) =
        ∑ u : V m, ∑ a' : V l, lam a' * (G (γ u) (tv a' (em (unl β))) -
          G (γ u) (tv a' (em (unl α)))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · exact Equiv.sum_comp (Equiv.addLeft (κ (unl β).1))
          (fun u => ∑ a' : V l, lam a' * G (γ u) (tv a' (em (unl β))))
      · exact Equiv.sum_comp (Equiv.addLeft (κ (unl α).1))
          (fun u => ∑ a' : V l, lam a' * G (γ u) (tv a' (em (unl α))))
    rw [h2]
    have tA : ∀ c, typ (c, ⟨l, em (unl α)⟩) = typ α := fun c => by
      rw [typl l hl1, hemq _ hxA, lab_unl]
    have tB : ∀ c, typ (c, ⟨l, em (unl β)⟩) = typ β := fun c => by
      rw [typl l hl1, hemq _ hxB, lab_unl]
    have bG : ∀ c t, okr α (c, ⟨l, t⟩) → okr (c, ⟨l, t⟩) β → ‖G c t‖ ≤ ‖Φ‖ := by
      intro c t o1 o2
      rw [hG]
      refine (Φ.le_opNorm₂ _ _).trans ?_
      calc _ ≤ ‖Φ‖ * 1 * 1 := by
            gcongr
            · exact enorm _ _ o1
            · exact enorm _ _ o2
        _ = ‖Φ‖ := by ring
    have h3 : ∀ u : V m, ‖∑ a' : V l, lam a' * (G (γ u) (tv a' (em (unl β))) -
          G (γ u) (tv a' (em (unl α))))‖ ≤ 4 / 2 ^ l * ‖Φ‖ := by
      intro u
      refine class_diff _ _ (G (γ u)) ‖Φ‖ ?_ ?_ (norm_nonneg Φ) ?_
      · exact bG _ _ (R3 _ _ _ (tB _).symm hok) (R2 _ _ _ (tB _).symm (R1 _))
      · exact bG _ _ (R3 _ _ _ (tA _).symm (R1 _)) (R2 _ _ _ (tA _).symm hok)
      · intro hne
        have hne' : typ α ≠ typ β := fun h => hne (by
          rw [hemq _ hxB, hemq _ hxA, lab_unl, lab_unl, h])
        have hc := R5 α β hok hne'
        simp_rw [hG]
        refine avg_bound Φ l (fun t => e α (γ u, ⟨l, t⟩)) (fun t => e (γ u, ⟨l, t⟩) β) ?_ ?_
        · intro z
          rw [← hι, map_sum]
          have h5 : ∀ t : V l, ι (ee z t • e α (γ u, ⟨l, t⟩)) =
              ee z t • (Op α (γ u, ⟨l, t⟩) : LL.{u}) := fun t => by
            rw [map_smul, he _ _ (hc _).1]
          rw [Finset.sum_congr rfl fun t _ => h5 t]
          exact opX _ _ _ _
        · intro z
          rw [← hι, map_sum]
          have h5 : ∀ t : V l, ι ((chi (q t) * ee z t) • e (γ u, ⟨l, t⟩) β) =
              (chi (q t) * ee z t) • (Op (γ u, ⟨l, t⟩) β : LL.{u}) := fun t => by
            rw [map_smul, he _ _ (hc _).2]
          rw [Finset.sum_congr rfl fun t _ => h5 t]
          exact opY _ _ _ _
    have h6 : ‖(1 / 4 ^ m : ℂ)‖ = 1 / 4 ^ m := by simp
    rw [norm_mul, h6]
    calc (1 / 4 ^ m : ℝ) * _ ≤ 1 / 4 ^ m * ∑ _u : V m, (4 / 2 ^ l * ‖Φ‖) := by
          gcongr
          exact norm_sum_le_of_le _ fun u _ => h3 u
      _ = 4 / 2 ^ l * ‖Φ‖ := by
          rw [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul]
          push_cast
          field_simp
      _ ≤ ε * ‖Φ‖ := by gcongr

section amen
universe v

/-- pointwise bimodule and derivation identities -/
structure Bim {S : Type u} [NormedRing S] [NormedAlgebra ℂ S] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (l r : S →L[ℂ] X →L[ℂ] X) (D : S →L[ℂ] X →L[ℂ] ℂ) : Prop where
  hl : ∀ a b x, l (a * b) x = l a (l b x)
  hr : ∀ a b x, r (a * b) x = r b (r a x)
  hlr : ∀ a b x, l a (r b x) = r b (l a x)
  hD : ∀ a b x, D (a * b) x = D b (r a x) + D a (l b x)

variable {S : Type u} [NormedRing S] [NormedAlgebra ℂ S] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {l r : S →L[ℂ] X →L[ℂ] X} {D : S →L[ℂ] X →L[ℂ] ℂ}

theorem term_id (B : Bim l r D) (a c d : S) (x : X) :
    D d (r c (r a x)) - D d (r c (l a x))
      = D d (r (a * c) x) - D (d * a) (r c x) + D a (r (c * d) x) := by
  rw [B.hr a c, B.hD d a, B.hr c d, B.hlr a c]; ring

theorem lim_exists (l r : S →L[ℂ] X →L[ℂ] X) (D : S →L[ℂ] X →L[ℂ] ℂ) (T : Set S) (K : ℝ)
    (h : ∀ F : Finset S, (F : Set S) ⊆ T → ∀ ε : ℝ, 0 < ε → ∃ φ : X →L[ℂ] ℂ, ‖φ‖ ≤ K ∧
      ∀ a ∈ F, ∀ x, ‖φ (r a x) - φ (l a x) - D a (r 1 x)‖ ≤ ε * ‖x‖) :
    ∃ φ : X →L[ℂ] ℂ, ∀ a ∈ T, ∀ x, φ (r a x) - φ (l a x) = D a (r 1 x) := by
  classical
  let t : T × ℕ → Set (WeakDual ℂ X) := fun i =>
    {φ | ∀ x, ‖φ (r i.1 x) - φ (l i.1 x) - D i.1 (r 1 x)‖ ≤ (1 / ((i.2 : ℝ) + 1)) * ‖x‖}
  have hev : ∀ y : X, Continuous fun φ : WeakDual ℂ X => φ y :=
    fun y => WeakBilin.eval_continuous (topDualPairing ℂ X) y
  have htc : ∀ i, IsClosed (t i) := by
    intro i
    have : t i = ⋂ x, {φ : WeakDual ℂ X | ‖φ (r i.1 x) - φ (l i.1 x) - D i.1 (r 1 x)‖
        ≤ (1 / ((i.2 : ℝ) + 1)) * ‖x‖} := Set.ofPred_forall _
    rw [this]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    exact (((hev _).sub (hev _)).sub continuous_const).norm
  have hst : ∀ u : Finset (T × ℕ),
      ((WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ X) K) ∩
        ⋂ i ∈ u, t i).Nonempty := by
    intro u
    obtain ⟨φ, hφ, h2⟩ := h (u.image fun i => (i.1 : S))
      (by
        intro a ha
        rw [Finset.mem_coe, Finset.mem_image] at ha
        obtain ⟨i, _, rfl⟩ := ha
        exact i.1.2)
      (1 / (((u.sup Prod.snd : ℕ) : ℝ) + 1)) (by positivity)
    refine ⟨StrongDual.toWeakDual φ, ?_, ?_⟩
    · change φ ∈ Metric.closedBall (0 : StrongDual ℂ X) K
      rw [mem_closedBall_zero_iff]
      exact hφ
    · simp only [Set.mem_iInter]
      intro i hi x
      have h3 := h2 i.1 (Finset.mem_image_of_mem (fun i : T × ℕ => (i.1 : S)) hi) x
      have h4 : i.2 ≤ u.sup Prod.snd := Finset.le_sup (f := Prod.snd) hi
      have h5 : (i.2 : ℝ) ≤ ((u.sup Prod.snd : ℕ) : ℝ) := by exact_mod_cast h4
      refine le_trans h3 (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨φ, hφ⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℂ) (0 : StrongDual ℂ X) K).inter_iInter_nonempty
    t htc hst
  refine ⟨WeakDual.toStrongDual φ, fun a ha x => ?_⟩
  have h5 : ∀ n : ℕ, ‖φ (r a x) - φ (l a x) - D a (r 1 x)‖ ≤ (1 / ((n : ℝ) + 1)) * ‖x‖ := by
    intro n
    have h6 := hφ.2
    rw [Set.mem_iInter] at h6
    exact h6 (⟨a, ha⟩, n) x
  have h6 : ‖φ (r a x) - φ (l a x) - D a (r 1 x)‖ ≤ 0 := by
    have h7 : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * ‖x‖) Filter.atTop
        (nhds (0 * ‖x‖)) := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
    rw [zero_mul] at h7
    exact ge_of_tendsto' h7 h5
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h6)

theorem unit_fix (B : Bim l r D) (T : Set S) (φ : X →L[ℂ] ℂ)
    (h : ∀ a ∈ T, ∀ x, φ (r a x) - φ (l a x) = D a (r 1 x)) :
    ∃ φ' : X →L[ℂ] ℂ, ∀ a ∈ T, ∀ x, D a x = φ' (r a x) - φ' (l a x) := by
  obtain ⟨φ', hφ'⟩ : ∃ φ' : X →L[ℂ] ℂ,
      ∀ y, φ' y = φ (l 1 (r 1 y)) + D 1 (r 1 y) - D 1 (l 1 y) :=
    ⟨φ.comp ((l 1).comp (r 1)) + (D 1).comp (r 1) - (D 1).comp (l 1), fun y => rfl⟩
  refine ⟨φ', fun a ha x => ?_⟩
  have r1 : r 1 (r a x) = r a x := by rw [← B.hr, mul_one]
  have l1 : l 1 (l a x) = l a x := by rw [← B.hl, one_mul]
  have e1 := h a ha (l 1 (r 1 x))
  have s1 : r a (l 1 (r 1 x)) = l 1 (r a x) := by rw [← B.hlr, ← B.hr, one_mul]
  have s2 : l a (l 1 (r 1 x)) = l 1 (r 1 (l a x)) := by
    rw [← B.hl, mul_one, B.hlr 1 1, l1, B.hlr]
  have s3 : r 1 (l 1 (r 1 x)) = l 1 (r 1 x) := by rw [← B.hlr, ← B.hr, one_mul]
  rw [s1, s2, s3] at e1
  have d1 : ∀ y, D a y = D 1 (r a y) + D a (l 1 y) := fun y => by
    have := B.hD a 1 y
    rwa [mul_one] at this
  have d2 : ∀ y, D a y = D a (r 1 y) + D 1 (l a y) := fun y => by
    have := B.hD 1 a y
    rwa [one_mul] at this
  have A2 := d1 (l 1 x)
  rw [← B.hl 1 1, one_mul, ← B.hlr] at A2
  have A3 := d2 x
  have A4 := d2 (r 1 x)
  rw [← B.hr 1 1, one_mul, B.hlr] at A4
  have A5 := d1 (r 1 x)
  rw [← B.hr 1 a, one_mul] at A5
  rw [hφ', hφ', r1, l1]
  linear_combination A3 + A5 - e1 - A2 - A4

theorem bim_sub (B : Bim l r D) (φ : X →L[ℂ] ℂ) :
    ∃ D' : S →L[ℂ] X →L[ℂ] ℂ, Bim l r D' ∧
      ∀ a x, D' a x = D a x - (φ (r a x) - φ (l a x)) := by
  obtain ⟨D', key⟩ : ∃ D' : S →L[ℂ] X →L[ℂ] ℂ,
      ∀ a x, D' a x = D a x - (φ (r a x) - φ (l a x)) :=
    ⟨D - (((ContinuousLinearMap.compL ℂ X X ℂ) φ).comp r
      - ((ContinuousLinearMap.compL ℂ X X ℂ) φ).comp l), fun a x => rfl⟩
  refine ⟨D', ⟨B.hl, B.hr, B.hlr, fun a b x => ?_⟩, key⟩
  rw [key, key, key, B.hD, B.hl, B.hr, B.hlr b a]
  ring

theorem vanish_all (B : Bim l r D) (T : Set S) (h1 : ∀ x, D 1 x = 0)
    (hT : ∀ a ∈ T, ∀ x, D a x = 0)
    (hd : ∀ x : S, x ∈ closure ((Algebra.adjoin ℂ T : Subalgebra ℂ S) : Set S)) :
    ∀ a x, D a x = 0 := by
  intro a x
  have hcl : IsClosed {a : S | D a = 0} := isClosed_eq D.continuous continuous_const
  have hsub : ((Algebra.adjoin ℂ T : Subalgebra ℂ S) : Set S) ⊆ {a | D a = 0} := by
    intro a ha
    have ha' : a ∈ Algebra.adjoin ℂ T := ha
    clear ha
    have h3 : ∀ x, D a x = 0 := by
      induction ha' using Algebra.adjoin_induction with
      | mem a ha => exact hT a ha
      | algebraMap c =>
        intro x
        rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_apply, h1, smul_zero]
      | add a b _ _ iha ihb =>
        intro x
        rw [map_add, add_apply, iha, ihb, add_zero]
      | mul a b _ _ iha ihb =>
        intro x
        rw [B.hD, iha, ihb, add_zero]
    exact ContinuousLinearMap.ext h3
  have h2 : D a = 0 := closure_minimal hsub hcl (hd a)
  rw [h2]; rfl

theorem approx1 (hone : ‖(1 : S)‖ ≤ 1) (B : Bim l r D) (G : Set S) (hG : HasAD S G) :
    ∃ K : ℝ, ∀ F : Finset S, (F : Set S) ⊆ G → ∀ ε : ℝ, 0 < ε → ∃ φ : X →L[ℂ] ℂ, ‖φ‖ ≤ K ∧
      ∀ a ∈ F, ∀ x, ‖φ (r a x) - φ (l a x) - D a (r 1 x)‖ ≤ ε * ‖x‖ := by
  obtain ⟨C, hC⟩ := hG
  obtain ⟨M, hM⟩ : ∃ M, M = ‖D‖ * ‖r‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨(3 * |C| + 4) * M, fun F hF ε hε => ?_⟩
  obtain ⟨n, instn, c, d, p, h1, h2, h3, h4, h5⟩ := hC F hF (ε / (3 * M + 1)) (by positivity)
  have hp1 : ‖1 - p‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + (1 - p) := ⟨_, rfl⟩
  have hq3 : ‖q‖ ≤ 3 := by rw [hq]; exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : X → (S →L[ℂ] S →L[ℂ] ℂ), ∀ x s t, Ψ x s t = D (t * q) (r s x) :=
    ⟨fun x => (D.comp ((ContinuousLinearMap.mul ℂ S).flip q)).flip.comp (r.flip x),
      fun _ _ _ => rfl⟩
  have hΨn : ∀ x, ‖Ψ x‖ ≤ 3 * M * ‖x‖ := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun s t => ?_
    rw [hΨ]
    have g1 : ‖D (t * q)‖ ≤ ‖D‖ * (‖t‖ * 3) :=
      (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hq3 (norm_nonneg t))) (norm_nonneg D))
    have g2 : ‖r s x‖ ≤ ‖r‖ * ‖s‖ * ‖x‖ := r.le_opNorm₂ s x
    calc ‖D (t * q) (r s x)‖ ≤ ‖D (t * q)‖ * ‖r s x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D‖ * (‖t‖ * 3)) * (‖r‖ * ‖s‖ * ‖x‖) :=
          mul_le_mul g1 g2 (norm_nonneg _) (by positivity)
      _ = 3 * M * ‖x‖ * ‖s‖ * ‖t‖ := by rw [hM]; ring
  obtain ⟨φ, hφ⟩ : ∃ φ : X →L[ℂ] ℂ, ∀ y, φ y = ∑ i, D (d i * q) (r (c i) y)
      + D (1 - p) (r (1 - p) y) :=
    ⟨∑ i, (D (d i * q)).comp (r (c i)) + (D (1 - p)).comp (r (1 - p)), fun y => by
      simp only [add_apply, sum_apply,
        ContinuousLinearMap.comp_apply]⟩
  refine ⟨φ, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [hφ]
    have t1 : ‖∑ i, D (d i * q) (r (c i) x)‖ ≤ |C| * (3 * M * ‖x‖) := by
      have := (h1 (Ψ x)).trans
        (mul_le_mul (le_abs_self C) (hΨn x) (ContinuousLinearMap.opNorm_nonneg (Ψ x))
          (abs_nonneg C))
      simpa only [hΨ] using this
    have t2 : ‖D (1 - p) (r (1 - p) x)‖ ≤ 4 * M * ‖x‖ := by
      have g1 : ‖D (1 - p)‖ ≤ ‖D‖ * 2 :=
        (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp1 (norm_nonneg D))
      have g2 : ‖r (1 - p) x‖ ≤ ‖r‖ * 2 * ‖x‖ :=
        (r.le_opNorm₂ _ x).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp1 (norm_nonneg r)) (norm_nonneg x))
      calc ‖D (1 - p) (r (1 - p) x)‖ ≤ ‖D (1 - p)‖ * ‖r (1 - p) x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * 2) * (‖r‖ * 2 * ‖x‖) := mul_le_mul g1 g2 (norm_nonneg _) (by positivity)
        _ = 4 * M * ‖x‖ := by rw [hM]; ring
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    ring
  · intro a ha x
    have pa := (h4 a ha).1
    have ap := (h4 a ha).2
    have z1 : a * (1 - p) = 0 := by rw [mul_sub, mul_one, ap, sub_self]
    have z2 : (1 - p) * a = 0 := by rw [sub_mul, one_mul, pa, sub_self]
    have aq : a * q = a := by rw [hq, mul_add, z1, mul_one, add_zero]
    have qa : q * a = a := by rw [hq, add_mul, z2, one_mul, add_zero]
    have e0 : φ (r a x) - φ (l a x) - D a (r 1 x)
        = ∑ i, (Ψ x (a * c i) (d i) - Ψ x (c i) (d i * a)) := by
      have t : ∀ i, D (d i * q) (r (c i) (r a x)) = D (d i * q) (r (c i) (l a x))
          + (Ψ x (a * c i) (d i) - Ψ x (c i) (d i * a)) + D a (r (c i * (d i * q)) x) := by
        intro i
        have h6 := term_id B a (c i) (d i * q) x
        rw [mul_assoc (d i) q a, qa] at h6
        rw [hΨ, hΨ, mul_assoc (d i) a q, aq]
        linear_combination h6
      have s : ∑ i, D a (r (c i * (d i * q)) x) = D a (r (p * q) x) := by
        rw [← h2, Finset.sum_mul]
        simp only [map_sum, sum_apply, mul_assoc]
      have w := term_id B a (1 - p) (1 - p) x
      rw [z1, z2] at w
      simp only [map_zero, zero_apply] at w
      have w1 : p * q + (1 - p) * (1 - p) = 1 := by rw [hq]; noncomm_ring
      have w2 : D a (r 1 x) = D a (r (p * q) x) + D a (r ((1 - p) * (1 - p)) x) := by
        rw [← map_add (D a), ← add_apply, ← map_add r, w1]
      rw [hφ, hφ, Finset.sum_congr rfl fun i _ => t i, Finset.sum_add_distrib,
        Finset.sum_add_distrib, s, w2]
      linear_combination w
    rw [e0]
    refine (h5 a ha (Ψ x)).trans ?_
    calc ε / (3 * M + 1) * ‖Ψ x‖ ≤ ε / (3 * M + 1) * (3 * M * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hΨn x) (by positivity)
      _ = ε * ‖x‖ * (3 * M / (3 * M + 1)) := by ring
      _ ≤ ε * ‖x‖ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = ε * ‖x‖ := mul_one _

theorem span_left {G : Set S} {y : S} (h : ∀ x ∈ G, y * x ∈ Submodule.span ℂ G) :
    ∀ t ∈ Submodule.span ℂ G, y * t ∈ Submodule.span ℂ G := by
  intro t ht
  have h1 : Submodule.span ℂ G ≤ (Submodule.span ℂ G).comap (LinearMap.mulLeft ℂ y) :=
    Submodule.span_le.2 h
  exact h1 ht

theorem span_right {G : Set S} {y : S} (h : ∀ x ∈ G, x * y ∈ Submodule.span ℂ G) :
    ∀ t ∈ Submodule.span ℂ G, t * y ∈ Submodule.span ℂ G := by
  intro t ht
  have h1 : Submodule.span ℂ G ≤ (Submodule.span ℂ G).comap (LinearMap.mulRight ℂ y) :=
    Submodule.span_le.2 h
  exact h1 ht

theorem pow_left_mem {J : Submodule ℂ S} {y : S} (h : ∀ t ∈ J, y * t ∈ J) (n : ℕ) :
    ∀ t ∈ J, y ^ n * t ∈ J := by
  induction n with
  | zero => intro t ht; rwa [pow_zero, one_mul]
  | succ n ih => intro t ht; rw [pow_succ, mul_assoc]; exact ih _ (h t ht)

theorem pow_right_mem {J : Submodule ℂ S} {y : S} (h : ∀ t ∈ J, t * y ∈ J) (n : ℕ) :
    ∀ t ∈ J, t * y ^ n ∈ J := by
  induction n with
  | zero => intro t ht; rwa [pow_zero, mul_one]
  | succ n ih => intro t ht; rw [pow_succ, ← mul_assoc]; exact h _ (ih t ht)

theorem span_zero {G : Set S} (hDG : ∀ a ∈ G, ∀ x, D a x = 0) :
    ∀ t ∈ Submodule.span ℂ G, ∀ x, D t x = 0 := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem a ha => exact hDG a ha
  | zero => intro x; rw [map_zero]; rfl
  | add a b _ _ iha ihb => intro x; rw [map_add, add_apply, iha, ihb, add_zero]
  | smul z a _ iha => intro x; rw [map_smul, smul_apply, iha, smul_zero]

theorem approx2 (B : Bim l r D) (G : Set S)
    (b c : S) (hb : ∀ n : ℕ, ‖b ^ n‖ ≤ 1) (hc : ∀ n : ℕ, ‖c ^ n‖ ≤ 1)
    (hbG : ∀ x ∈ G, b * x ∈ Submodule.span ℂ G) (hGb : ∀ x ∈ G, x * b ∈ Submodule.span ℂ G)
    (hcG : ∀ x ∈ G, c * x ∈ Submodule.span ℂ G) (hGc : ∀ x ∈ G, x * c ∈ Submodule.span ℂ G)
    (hcb : c * b - 1 ∈ Submodule.span ℂ G) (hbc : b * c - 1 ∈ Submodule.span ℂ G)
    (hDG : ∀ a ∈ G, ∀ x, D a x = 0) :
    ∃ K : ℝ, ∀ F : Finset S, (F : Set S) ⊆ G ∪ {b, c} → ∀ ε : ℝ, 0 < ε →
      ∃ φ : X →L[ℂ] ℂ, ‖φ‖ ≤ K ∧
      ∀ a ∈ F, ∀ x, ‖φ (r a x) - φ (l a x) - D a (r 1 x)‖ ≤ ε * ‖x‖ := by
  have hJG : ∀ a ∈ G, a ∈ Submodule.span ℂ G := fun a ha => Submodule.subset_span ha
  have JD := span_zero hDG
  have bJ := span_left hbG
  have Jb := span_right hGb
  have cJ := span_left hcG
  have Jc := span_right hGc
  obtain ⟨J, hJ⟩ : ∃ J, J = Submodule.span ℂ G := ⟨_, rfl⟩
  rw [← hJ] at hcb hbc hJG JD bJ Jb cJ Jc
  have Z1 : ∀ t ∈ J, ∀ y, t * y ∈ J → ∀ x, D y (r t x) = 0 := by
    intro t ht y hy x
    have := B.hD t y x
    rw [JD _ hy, JD t ht, add_zero] at this
    exact this.symm
  have Z2 : ∀ t ∈ J, ∀ y, y * t ∈ J → ∀ x, D y (l t x) = 0 := by
    intro t ht y hy x
    have := B.hD y t x
    rw [JD _ hy, JD t ht, zero_add] at this
    exact this.symm
  have J2 : ∀ j : ℕ, c ^ (j + 1) * b - c ^ j ∈ J := by
    intro j
    have := pow_left_mem cJ j _ hcb
    rwa [mul_sub, mul_one, ← mul_assoc, ← pow_succ] at this
  have J3 : ∀ j : ℕ, c * b ^ (j + 1) - b ^ j ∈ J := by
    intro j
    have := pow_right_mem Jb j _ hcb
    rwa [sub_mul, one_mul, mul_assoc, ← pow_succ'] at this
  have J4 : ∀ j : ℕ, b ^ j * c ^ j - 1 ∈ J := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, sub_self]; exact J.zero_mem
    | succ j ih =>
      have h1 := J.add_mem (Jc _ (bJ _ ih)) hbc
      have h2 : b * (b ^ j * c ^ j - 1) * c + (b * c - 1) = b ^ (j + 1) * c ^ (j + 1) - 1 := by
        rw [pow_succ' b, pow_succ c]; noncomm_ring
      rwa [h2] at h1
  have E1 : ∀ a, (∀ t ∈ J, t * a ∈ J) → ∀ (j : ℕ) x, D a (r (b ^ j * c ^ j) x) = D a (r 1 x) := by
    intro a ha j x
    have h := Z1 _ (J4 j) a (ha _ (J4 j)) x
    rw [map_sub, sub_apply, map_sub, sub_eq_zero] at h
    exact h
  have E2 : ∀ (j : ℕ) y, D (c ^ (j + 1) * b) y = D (c ^ j) y := by
    intro j y
    have h := JD _ (J2 j) y
    rw [map_sub, sub_apply, sub_eq_zero] at h
    exact h
  have E3 : ∀ (j : ℕ) x, D (c ^ (j + 1)) (r (c * b ^ (j + 1)) x) = D (c ^ (j + 1)) (r (b ^ j) x) := by
    intro j x
    have h := Z1 _ (J3 j) (c ^ (j + 1)) (pow_right_mem Jc _ _ (J3 j)) x
    rw [map_sub, sub_apply, map_sub, sub_eq_zero] at h
    exact h
  obtain ⟨M, hM⟩ : ∃ M, M = ‖D‖ * ‖r‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have N : ∀ s t : S, ‖s‖ ≤ 1 → ‖t‖ ≤ 1 → ∀ x, ‖D s (r t x)‖ ≤ M * ‖x‖ := by
    intro s t hs ht x
    have g1 : ‖D s‖ ≤ ‖D‖ * 1 :=
      (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg D))
    have g2 : ‖r t x‖ ≤ ‖r‖ * 1 * ‖x‖ :=
      (r.le_opNorm₂ _ x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (norm_nonneg r)) (norm_nonneg x))
    calc ‖D s (r t x)‖ ≤ ‖D s‖ * ‖r t x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D‖ * 1) * (‖r‖ * 1 * ‖x‖) := mul_le_mul g1 g2 (norm_nonneg _) (by positivity)
      _ = M * ‖x‖ := by rw [hM]; ring
  have n1 : ‖(1 : S)‖ ≤ 1 := by simpa using hb 0
  have nb : ‖b‖ ≤ 1 := by simpa using hb 1
  have nc : ‖c‖ ≤ 1 := by simpa using hc 1
  have R : ∀ a ∈ G ∪ {b, c}, ∀ x, ∀ n : ℕ, ∃ z : ℂ, ‖z‖ ≤ 2 * M * ‖x‖ ∧
      ∑ j ∈ Finset.range (n + 1), (D (c ^ j) (r (b ^ j) (r a x)) - D (c ^ j) (r (b ^ j) (l a x)))
        = z + ((n : ℂ) + 1) * D a (r 1 x) := by
    intro a ha x n
    rcases ha with ha | ha | ha
    · refine ⟨0, by rw [norm_zero]; positivity, ?_⟩
      have haJ := hJG a ha
      rw [JD a haJ, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← B.hr a (b ^ j), ← B.hlr, Z1 (a * b ^ j) (pow_right_mem Jb j a haJ) (c ^ j)
        (pow_right_mem Jc j _ (pow_right_mem Jb j a haJ)) x,
        Z2 a haJ (c ^ j) (pow_left_mem cJ j a haJ), sub_zero]
    · have ha : a = b := ha
      rw [ha]
      refine ⟨D (c ^ n) (r (b ^ (n + 1)) x) - D b (r 1 x), ?_, ?_⟩
      · have g1 := N (c ^ n) (b ^ (n + 1)) (hc _) (hb _) x
        have g2 := N b 1 nb n1 x
        exact (norm_sub_le _ _).trans (by linarith)
      · have tb : ∀ j : ℕ, D (c ^ j) (r (b ^ j) (r b x)) - D (c ^ j) (r (b ^ j) (l b x))
            = D (c ^ j) (r (b ^ (j + 1)) x) - D (c ^ j * b) (r (b ^ j) x) + D b (r 1 x) := by
          intro j
          rw [term_id B b (b ^ j) (c ^ j) x, E1 b Jb, pow_succ' b j]
        induction n with
        | zero =>
          rw [zero_add, Finset.sum_range_one, tb]
          simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, tb, E2, Nat.cast_succ]
          ring
    · have ha : a = c := ha
      rw [ha]
      refine ⟨D 1 (r c x) - D (c ^ (n + 1)) (r (b ^ n) x), ?_, ?_⟩
      · have g1 := N (c ^ (n + 1)) (b ^ n) (hc _) (hb _) x
        have g2 := N 1 c n1 nc x
        exact (norm_sub_le _ _).trans (by linarith)
      · have tc : ∀ j : ℕ, D (c ^ j) (r (b ^ j) (r c x)) - D (c ^ j) (r (b ^ j) (l c x))
            = D (c ^ j) (r (c * b ^ j) x) - D (c ^ (j + 1)) (r (b ^ j) x) + D c (r 1 x) := by
          intro j
          rw [term_id B c (b ^ j) (c ^ j) x, E1 c Jc, pow_succ c j]
        induction n with
        | zero =>
          rw [zero_add, Finset.sum_range_one, tc]
          simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_add]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, tc, E3, Nat.cast_succ]
          ring
  refine ⟨M, fun F hF ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * M / ε)
  have hn2 : 2 * M ≤ ε * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ hε] at hn
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h0 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have nn : ‖((n : ℂ) + 1)⁻¹‖ = ((n : ℝ) + 1)⁻¹ := by
    have h1 := Complex.norm_natCast (n + 1)
    push_cast at h1
    rw [norm_inv, h1]
  obtain ⟨φ, hφ⟩ : ∃ φ : X →L[ℂ] ℂ, ∀ y, φ y
      = ((n : ℂ) + 1)⁻¹ * ∑ j ∈ Finset.range (n + 1), D (c ^ j) (r (b ^ j) y) :=
    ⟨((n : ℂ) + 1)⁻¹ • ∑ j ∈ Finset.range (n + 1), (D (c ^ j)).comp (r (b ^ j)), fun y => by
      simp only [smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]⟩
  refine ⟨φ, ContinuousLinearMap.opNorm_le_bound _ hM0 fun x => ?_, fun a ha x => ?_⟩
  · rw [hφ, norm_mul, nn, inv_mul_le_iff₀ hn0]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      N (c ^ j) (b ^ j) (hc j) (hb j) x).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨z, hz, hs⟩ := R a (hF ha) x n
    have e : φ (r a x) - φ (l a x) - D a (r 1 x) = ((n : ℂ) + 1)⁻¹ * z := by
      rw [Finset.sum_sub_distrib] at hs
      rw [hφ, hφ, ← mul_sub, hs, mul_add, ← mul_assoc, inv_mul_cancel₀ h0, one_mul,
        add_sub_cancel_right]
    rw [e, norm_mul, nn, inv_mul_le_iff₀ hn0]
    calc ‖z‖ ≤ 2 * M * ‖x‖ := hz
      _ ≤ ε * ((n : ℝ) + 1) * ‖x‖ := mul_le_mul_of_nonneg_right hn2 (norm_nonneg x)
      _ = ((n : ℝ) + 1) * (ε * ‖x‖) := by ring

/-- HELPER 1 -/
theorem amenable_of {S : Type u} [NormedRing S] [NormedAlgebra ℂ S] (G : Set S) (hG : HasAD S G)
    (b c : S) (hb : ∀ n : ℕ, ‖b ^ n‖ ≤ 1) (hc : ∀ n : ℕ, ‖c ^ n‖ ≤ 1)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ Submodule.span ℂ G)
    (hbG : ∀ x ∈ G, b * x ∈ Submodule.span ℂ G) (hGb : ∀ x ∈ G, x * b ∈ Submodule.span ℂ G)
    (hcG : ∀ x ∈ G, c * x ∈ Submodule.span ℂ G) (hGc : ∀ x ∈ G, x * c ∈ Submodule.span ℂ G)
    (hcb : c * b - 1 ∈ Submodule.span ℂ G) (hbc : b * c - 1 ∈ Submodule.span ℂ G)
    (hd : ∀ x : S, x ∈ closure ((Algebra.adjoin ℂ (G ∪ {b, c}) : Subalgebra ℂ S) : Set S)) :
    IsAmenable S := by
  intro X _ _ _ l r hl hr hlr D hD
  have n1 : ‖(1 : S)‖ ≤ 1 := by simpa using hb 0
  have B : Bim l r D := ⟨fun a b x => by rw [hl]; rfl, fun a b x => by rw [hr]; rfl,
    fun a b x => congrArg (fun f : X →L[ℂ] X => f x) (hlr a b), hD⟩
  obtain ⟨K1, hK1⟩ := approx1 n1 B G hG
  obtain ⟨ψ, hψ⟩ := lim_exists l r D G K1 hK1
  obtain ⟨φ1, hφ1⟩ := unit_fix B G ψ hψ
  obtain ⟨D1, B1, hD1⟩ := bim_sub B φ1
  have z1 : ∀ a ∈ G, ∀ x, D1 a x = 0 := fun a ha x => by rw [hD1, hφ1 a ha x, sub_self]
  obtain ⟨K2, hK2⟩ := approx2 B1 G b c hb hc hbG hGb hcG hGc hcb hbc z1
  obtain ⟨ψ2, hψ2⟩ := lim_exists l r D1 _ K2 hK2
  obtain ⟨φ2, hφ2⟩ := unit_fix B1 _ ψ2 hψ2
  obtain ⟨D2, B2, hD2⟩ := bim_sub B1 φ2
  have z2 : ∀ a ∈ G ∪ {b, c}, ∀ x, D2 a x = 0 :=
    fun a ha x => by rw [hD2, hφ2 a ha x, sub_self]
  have z3 : ∀ x, D2 1 x = 0 := by
    intro x
    have h1 := span_zero (fun a ha => z2 a (Or.inl ha)) _ hbc x
    rw [map_sub, sub_apply, B2.hD, z2 b (Or.inr (Or.inl rfl)),
      z2 c (Or.inr (Or.inr rfl)), add_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  have z4 := vanish_all B2 _ z3 z2 hd
  refine ⟨φ1 + φ2, fun a x => ?_⟩
  have h1 := z4 a x
  rw [hD2, hD1] at h1
  rw [add_apply, add_apply]
  linear_combination h1


end amen

theorem ext_ev {f g : E.{u}} (h : ∀ i, ev i f = ev i g) : f = g :=
  lp.ext (funext fun i => h i.down)

/-- weighted composition operator -/
noncomputable def wcomp (π : I0 → I0) (κ : I0 → ℂ) (hκ : ∀ i, ‖κ i‖ ≤ 1) : LL.{u} :=
  LinearMap.mkContinuous
    { toFun := fun f => (⟨fun i => κ i.down * ev (π i.down) f, memℓp_infty ⟨‖f‖, by
        rintro _ ⟨i, rfl⟩
        dsimp only
        rw [norm_mul]
        calc ‖κ i.down‖ * ‖ev (π i.down) f‖ ≤ 1 * ‖f‖ :=
              mul_le_mul (hκ _) (norm_ev_le _ _) (norm_nonneg _) zero_le_one
          _ = ‖f‖ := one_mul _⟩⟩ : E.{u})
      map_add' := fun f g => lp.ext (funext fun i => by
        change κ i.down * ev (π i.down) (f + g)
          = κ i.down * ev (π i.down) f + κ i.down * ev (π i.down) g
        rw [map_add, mul_add])
      map_smul' := fun a f => lp.ext (funext fun i => by
        change κ i.down * ev (π i.down) (a • f) = a * (κ i.down * ev (π i.down) f)
        rw [map_smul, smul_eq_mul, mul_left_comm]) } 1
    (fun f => by
      rw [one_mul]
      refine norm_le_of_ev _ _ (norm_nonneg _) fun i => ?_
      change ‖κ i * ev (π i) f‖ ≤ ‖f‖
      rw [norm_mul]
      calc ‖κ i‖ * ‖ev (π i) f‖ ≤ 1 * ‖f‖ :=
            mul_le_mul (hκ _) (norm_ev_le _ _) (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _)

theorem ev_wcomp (π : I0 → I0) (κ : I0 → ℂ) (hκ : ∀ i, ‖κ i‖ ≤ 1) (i : I0) (f : E.{u}) :
    ev i (wcomp π κ hκ f) = κ i * ev (π i) f := rfl

theorem norm_wcomp (π : I0 → I0) (κ : I0 → ℂ) (hκ : ∀ i, ‖κ i‖ ≤ 1) :
    ‖(wcomp π κ hκ : LL.{u})‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- shifts -/
noncomputable def sh (m : ℤ) : LL.{u} :=
  wcomp (fun i => (i.1 + m, i.2)) (fun _ => 1) (fun _ => by rw [norm_one])

/-- the cut backward shift -/
noncomputable def cs : LL.{u} :=
  wcomp (fun i => (i.1 + 1, i.2)) (fun i => if i.1 + 1 = 0 ∧ i.2.1 = 0 then 0 else 1)
    (fun i => by
      by_cases h : i.1 + 1 = 0 ∧ i.2.1 = 0
      · rw [if_pos h, norm_zero]; exact zero_le_one
      · rw [if_neg h, norm_one])

theorem ev_sh (m j : ℤ) (x : Σ r : ℕ, V r) (f : E.{u}) :
    ev (j, x) (sh m f) = ev (j + m, x) f := by
  unfold sh
  rw [ev_wcomp, one_mul]

theorem ev_cs (j : ℤ) (x : Σ r : ℕ, V r) (f : E.{u}) :
    ev (j, x) (cs f) = if j + 1 = 0 ∧ x.1 = 0 then 0 else ev (j + 1, x) f := by
  unfold cs
  rw [ev_wcomp]
  dsimp only
  split_ifs
  · rw [zero_mul]
  · rw [one_mul]

theorem norm_pow_LL (x : LL.{u}) (h : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  rcases n with _ | n
  · rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact (norm_pow_le' x (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) h)

theorem sh_mul (m n : ℤ) : (sh m : LL.{u}) * sh n = sh (m + n) := by
  refine ContinuousLinearMap.ext fun f => ext_ev fun i => ?_
  obtain ⟨j, x⟩ := i
  rw [mul_apply_eq_comp, ev_sh, ev_sh, ev_sh, add_assoc]

theorem sh_zero : (sh 0 : LL.{u}) = 1 := by
  refine ContinuousLinearMap.ext fun f => ext_ev fun i => ?_
  obtain ⟨j, x⟩ := i
  rw [ev_sh, add_zero, one_apply_eq_self]

theorem rr_sh (m j : ℤ) (x : Σ r : ℕ, V r) (f : E.{u}) :
    rr (j, x) (sh m f) = rr (j + m, x) f := by
  rw [rr_apply, rr_apply]
  dsimp only
  simp only [ev_sh]

theorem sh_hh (m j : ℤ) (x : Σ r : ℕ, V r) : sh.{u} m (hh (j, x)) = hh (j - m, x) := by
  refine ext_ev fun i => ?_
  obtain ⟨k, s, z⟩ := i
  obtain ⟨r, t⟩ := x
  rw [ev_sh]
  by_cases h : j = k + m ∧ r = s
  · obtain ⟨h1, h2⟩ := h
    subst h1 h2
    rw [show k + m - m = k by ring, hh_apply_same, hh_apply_same]
  · rw [hh_apply_ne, hh_apply_ne]
    · intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      dsimp only at e1 e2
      exact h ⟨by omega, e2⟩
    · intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact h ⟨e1, e2⟩

theorem sh_Op (m j : ℤ) (x : Σ r : ℕ, V r) (β : I0) :
    (sh m : LL.{u}) * Op (j, x) β = Op (j - m, x) β := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [mul_apply_eq_comp, Op_apply, Op_apply, map_smul, sh_hh]

theorem Op_sh (m j : ℤ) (x : Σ r : ℕ, V r) (α : I0) :
    (Op α (j, x) : LL.{u}) * sh m = Op α (j + m, x) := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [mul_apply_eq_comp, Op_apply, Op_apply, rr_sh]

/-- the label of the block `(0, 0)` -/
def o0 : I0 := (0, ⟨0, 0⟩)
/-- the label of the block `(-1, 0)` -/
def o1 : I0 := (-1, ⟨0, 0⟩)

theorem ee_V0 (z t : V 0) : ee z t = 1 := by
  unfold ee pr chi
  rw [Finset.univ_eq_empty, Finset.sum_empty, if_pos rfl]

theorem rr_o0 (z : V 0) (f : E.{u}) : rr o0 f = ev (0, ⟨0, z⟩) f := by
  rw [rr_apply]
  unfold o0
  dsimp only
  rw [Fintype.sum_eq_single z (fun y hy => absurd (Subsingleton.elim y z) hy), ee_V0, pow_zero,
    div_one, one_mul, one_mul]

theorem cs_eq : (cs : LL.{u}) = sh 1 - Op o1 o0 := by
  refine ContinuousLinearMap.ext fun f => ext_ev fun i => ?_
  obtain ⟨j, r, z⟩ := i
  rw [sub_apply, map_sub, ev_cs, ev_sh, Op_apply, map_smul, smul_eq_mul]
  dsimp only
  by_cases h : j + 1 = 0 ∧ r = 0
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := h
    subst h2
    obtain rfl : j = -1 := by omega
    unfold o1
    rw [hh_apply_same, ee_V0, mul_one, rr_o0 z]
    exact (sub_self _).symm
  · rw [if_neg h, hh_apply_ne, mul_zero, sub_zero]
    unfold o1
    intro e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    dsimp only at e1 e2
    exact h ⟨by omega, e2.symm⟩

theorem cs_Op (j : ℤ) (x : Σ r : ℕ, V r) (β : I0) :
    (cs : LL.{u}) * Op (j, x) β = if o0 = (j, x) then 0 else Op (j - 1, x) β := by
  rw [cs_eq, sub_mul, sh_Op, Op_mul]
  by_cases h : o0 = (j, x)
  · rw [if_pos h, if_pos h]
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    subst h1 h2
    exact sub_self _
  · rw [if_neg h, if_neg h, sub_zero]

theorem Op_cs (j : ℤ) (x : Σ r : ℕ, V r) (α : I0) :
    (Op α (j, x) : LL.{u}) * cs = if (j, x) = o1 then 0 else Op α (j + 1, x) := by
  rw [cs_eq, mul_sub, Op_sh, Op_mul]
  by_cases h : (j, x) = o1
  · rw [if_pos h, if_pos h]
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    subst h1 h2
    exact sub_self _
  · rw [if_neg h, if_neg h, sub_zero]

theorem cs_sh : (cs : LL.{u}) * sh (-1) = 1 - Op o1 o1 := by
  rw [cs_eq, sub_mul, sh_mul]
  unfold o0
  rw [Op_sh, show (1 : ℤ) + -1 = 0 by norm_num, show (0 : ℤ) + -1 = -1 by norm_num, sh_zero]
  rfl

theorem sh_cs : (sh (-1) : LL.{u}) * cs = 1 - Op o0 o0 := by
  rw [cs_eq, mul_sub, sh_mul]
  unfold o1
  rw [sh_Op, show (-1 : ℤ) + 1 = 0 by norm_num, show (-1 : ℤ) - -1 = 0 by norm_num, sh_zero]
  rfl

theorem typ_or (α : I0) : typ α = 0 ∨ typ α = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h _

theorem ok_self (α : I0) : ok α α := typ_or α

theorem typ_up (j : ℤ) (x : Σ r : ℕ, V r) (h : typ (j, x) = 0) : typ (j + 1, x) = 0 := by
  unfold typ at h ⊢
  dsimp only at h ⊢
  by_cases hr : x.1 = 0
  · rw [if_pos hr] at h ⊢
    by_cases hj : 0 ≤ j
    · rw [if_pos (by omega)]
    · rw [if_neg hj] at h
      exact absurd h (by decide)
  · rw [if_neg hr] at h ⊢
    exact h

theorem typ_dn (j : ℤ) (x : Σ r : ℕ, V r) (h : typ (j, x) = 1) : typ (j - 1, x) = 1 := by
  unfold typ at h ⊢
  dsimp only at h ⊢
  by_cases hr : x.1 = 0
  · rw [if_pos hr] at h ⊢
    by_cases hj : 0 ≤ j
    · rw [if_pos hj] at h
      exact absurd h (by decide)
    · rw [if_neg (by omega)]
  · rw [if_neg hr] at h ⊢
    exact h

theorem typ_cs0 (j : ℤ) (x : Σ r : ℕ, V r) (h : typ (j, x) = 0) (hne : o0 ≠ (j, x)) :
    typ (j - 1, x) = 0 := by
  obtain ⟨r, t⟩ := x
  unfold typ at h ⊢
  dsimp only at h ⊢
  by_cases hr : r = 0
  · rw [if_pos hr] at h ⊢
    subst hr
    by_cases hj : 0 ≤ j
    · have hj0 : j ≠ 0 := by
        rintro rfl
        apply hne
        unfold o0
        rw [Subsingleton.elim t 0]
      rw [if_pos (by omega)]
    · rw [if_neg hj] at h
      exact absurd h (by decide)
  · rw [if_neg hr] at h ⊢
    exact h

theorem typ_cs1 (j : ℤ) (x : Σ r : ℕ, V r) (h : typ (j, x) = 1) (hne : (j, x) ≠ o1) :
    typ (j + 1, x) = 1 := by
  obtain ⟨r, t⟩ := x
  unfold typ at h ⊢
  dsimp only at h ⊢
  by_cases hr : r = 0
  · rw [if_pos hr] at h ⊢
    subst hr
    by_cases hj : 0 ≤ j
    · rw [if_pos hj] at h
      exact absurd h (by decide)
    · have hj0 : j ≠ -1 := by
        rintro rfl
        apply hne
        unfold o1
        rw [Subsingleton.elim t 0]
      rw [if_neg (by omega)]
  · rw [if_neg hr] at h ⊢
    exact h


/-- the allowed matrix units -/
def Gk (okr : I0 → I0 → Prop) : Set LL.{u} := {x | ∃ α β, okr α β ∧ x = Op α β}

theorem Op_mem (okr : I0 → I0 → Prop) (α β : I0) (h : okr α β) :
    (Op α β : LL.{u}) ∈ Submodule.span ℂ (Gk.{u} okr) :=
  Submodule.subset_span ⟨α, β, h, rfl⟩

theorem norm_sh (m : ℤ) : ‖(sh m : LL.{u})‖ ≤ 1 := norm_wcomp _ _ _
theorem norm_cs : ‖(cs : LL.{u})‖ ≤ 1 := norm_wcomp _ _ _

theorem pull_span {S : Type u} [NormedRing S] [NormedAlgebra ℂ S] (ι : S →ₐ[ℂ] LL.{u})
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (G : Set S) (x : S) (h : ι x ∈ Submodule.span ℂ (ι '' G)) :
    x ∈ Submodule.span ℂ G := by
  have hinj : Function.Injective ι := (AddMonoidHomClass.isometry_of_norm ι hι).injective
  have h2 : ι x ∈ (Submodule.span ℂ G).map ι.toLinearMap := by
    rw [Submodule.map_span]
    exact h
  obtain ⟨y, hy, hxy⟩ := h2
  have e : y = x := hinj hxy
  rw [← e]
  exact hy

theorem okr_trans (okr : I0 → I0 → Prop) (hokr : okr = ok ∨ okr = fun _ _ => True)
    (α β δ : I0) (h1 : okr α β) (h2 : okr β δ) : okr α δ := by
  rcases hokr with rfl | rfl
  · rcases h1 with h | h
    · exact Or.inl h
    · rcases h2 with h' | h'
      · exact absurd (h.symm.trans h') (by decide)
      · exact Or.inr h'
  · trivial

theorem okr_up (okr : I0 → I0 → Prop) (hokr : okr = ok ∨ okr = fun _ _ => True)
    (j : ℤ) (x : Σ r : ℕ, V r) (β : I0) (h : okr (j, x) β) : okr (j - -1, x) β := by
  rcases hokr with rfl | rfl
  · rcases h with h | h
    · refine Or.inl ?_
      rw [show j - -1 = j + 1 by ring]
      exact typ_up j x h
    · exact Or.inr h
  · trivial

theorem okr_dn (okr : I0 → I0 → Prop) (hokr : okr = ok ∨ okr = fun _ _ => True)
    (j : ℤ) (x : Σ r : ℕ, V r) (α : I0) (h : okr α (j, x)) : okr α (j + -1, x) := by
  rcases hokr with rfl | rfl
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (typ_dn j x h)
  · trivial

theorem amen_gen {S : Type u} [NormedRing S] [NormedAlgebra ℂ S] (ι : S →ₐ[ℂ] LL.{u})
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (okr : I0 → I0 → Prop)
    (hokr : okr = ok ∨ okr = fun _ _ => True) (c' : LL.{u}) (hc' : ‖c'‖ ≤ 1)
    (h1 : ∀ α β, okr α β → c' * Op α β ∈ Submodule.span ℂ (Gk.{u} okr))
    (h2 : ∀ α β, okr α β → Op α β * c' ∈ Submodule.span ℂ (Gk.{u} okr))
    (h3 : c' * sh (-1) - 1 ∈ Submodule.span ℂ (Gk.{u} okr))
    (h4 : sh (-1) * c' - 1 ∈ Submodule.span ℂ (Gk.{u} okr))
    (hO : ∀ α β, okr α β → ∃ x, ι x = Op α β) (hb : ∃ x, ι x = sh (-1)) (hc : ∃ x, ι x = c')
    (hr : ∀ x, ι x ∈ closure
      ((Algebra.adjoin ℂ (Gk.{u} okr ∪ {sh (-1), c'}) : Subalgebra ℂ LL.{u}) : Set LL.{u})) :
    IsAmenable S := by
  classical
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  have hO' : ∀ α β, ∃ x, okr α β → ι x = Op α β := by
    intro α β
    by_cases h : okr α β
    · obtain ⟨x, hx⟩ := hO α β h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose e he using hO'
  have hG : ι '' {x | ∃ α β, okr α β ∧ x = e α β} = Gk.{u} okr := by
    ext y
    constructor
    · rintro ⟨_, ⟨α, β, h, rfl⟩, rfl⟩
      exact ⟨α, β, h, he α β h⟩
    · rintro ⟨α, β, h, rfl⟩
      exact ⟨e α β, ⟨α, β, h, rfl⟩, he α β h⟩
  have hp : ∀ x, ι x ∈ Submodule.span ℂ (Gk.{u} okr) →
      x ∈ Submodule.span ℂ {x | ∃ α β, okr α β ∧ x = e α β} := by
    intro x hx
    rw [← hG] at hx
    exact pull_span ι hι _ x hx
  refine amenable_of {x | ∃ α β, okr α β ∧ x = e α β} (hasAD ι hι okr hokr e he) b c
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    rw [← hι, map_pow, hb]
    exact norm_pow_LL _ (norm_sh _) n
  · intro n
    rw [← hι, map_pow, hc]
    exact norm_pow_LL _ hc' n
  · rintro _ ⟨α, β, h, rfl⟩ _ ⟨γ, δ, h', rfl⟩
    apply hp
    rw [map_mul, he _ _ h, he _ _ h', Op_mul]
    by_cases hbg : β = γ
    · subst hbg
      rw [if_pos rfl]
      exact Op_mem okr _ _ (okr_trans okr hokr _ _ _ h h')
    · rw [if_neg hbg]
      exact zero_mem _
  · rintro _ ⟨⟨j, x⟩, β, h, rfl⟩
    apply hp
    rw [map_mul, he _ _ h, hb, sh_Op]
    exact Op_mem okr _ _ (okr_up okr hokr _ _ _ h)
  · rintro _ ⟨α, ⟨j, x⟩, h, rfl⟩
    apply hp
    rw [map_mul, he _ _ h, hb, Op_sh]
    exact Op_mem okr _ _ (okr_dn okr hokr _ _ _ h)
  · rintro _ ⟨α, β, h, rfl⟩
    apply hp
    rw [map_mul, he _ _ h, hc]
    exact h1 α β h
  · rintro _ ⟨α, β, h, rfl⟩
    apply hp
    rw [map_mul, he _ _ h, hc]
    exact h2 α β h
  · apply hp
    rw [map_sub, map_mul, map_one, hc, hb]
    exact h3
  · apply hp
    rw [map_sub, map_mul, map_one, hc, hb]
    exact h4
  · intro x
    have hiso : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hι
    have e1 : ι '' ((Algebra.adjoin ℂ ({x | ∃ α β, okr α β ∧ x = e α β} ∪ {b, c}) :
        Subalgebra ℂ S) : Set S)
        = ((Algebra.adjoin ℂ (Gk.{u} okr ∪ {sh (-1), c'}) : Subalgebra ℂ LL.{u}) :
          Set LL.{u}) := by
      rw [← Subalgebra.coe_map, AlgHom.map_adjoin, Set.image_union, hG, Set.image_pair, hb, hc]
    rw [hiso.isUniformInducing.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage, e1]
    exact hr x

/-- the assembly over an abstract Banach algebra -/
theorem assemble {L : Type u} [NormedRing L] [NormedAlgebra ℂ L] [CompleteSpace L]
    (TA TB : Subalgebra ℂ L) (hA : IsClosed (TA : Set L)) (hB : IsClosed (TB : Set L))
    (hamA : ∀ (S : Type u) [NormedRing S] [NormedAlgebra ℂ S] (ι : S →ₐ[ℂ] L),
      (∀ x, ‖ι x‖ = ‖x‖) → (∀ y ∈ TA, ∃ x, ι x = y) → (∀ x, ι x ∈ TA) → IsAmenable S)
    (hamB : ∀ (S : Type u) [NormedRing S] [NormedAlgebra ℂ S] (ι : S →ₐ[ℂ] L),
      (∀ x, ‖ι x‖ = ‖x‖) → (∀ y ∈ TB, ∃ x, ι x = y) → (∀ x, ι x ∈ TB) → IsAmenable S)
    (hle : TB ≤ TA) (b a : L) (hb : b ∈ TB) (ha : a ∈ TA) (haB : a ∉ TB)
    (h1 : a * b = 1) (h2 : b * a = 1) :
    ¬ (∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (B : Subalgebra ℂ A),
      IsClosed (B : Set A) → IsAmenable A → IsAmenable B →
      ∀ b ∈ B, ∀ a : A, a * b = 1 → b * a = 1 → a ∈ B) := by
  intro H
  have hc : CompleteSpace TA := hA.completeSpace_coe
  have h := H TA (TB.comap TA.val) (hB.preimage continuous_subtype_val)
    (hamA TA TA.val (fun _ => rfl) (fun y hy => ⟨⟨y, hy⟩, rfl⟩) (fun x => x.2))
    (hamB (TB.comap TA.val) (TA.val.comp (TB.comap TA.val).val) (fun _ => rfl)
      (fun y hy => ⟨⟨⟨y, hle hy⟩, hy⟩, rfl⟩) (fun x => x.2))
    ⟨b, hle hb⟩ hb ⟨a, ha⟩ (Subtype.ext h1) (Subtype.ext h2)
  exact haB h

/-- the large algebra -/
noncomputable def SA : Subalgebra ℂ LL.{u} :=
  (Algebra.adjoin ℂ (Gk.{u} (fun _ _ => True) ∪ {sh (-1), sh 1})).topologicalClosure
/-- the small algebra -/
noncomputable def SB : Subalgebra ℂ LL.{u} :=
  (Algebra.adjoin ℂ (Gk.{u} ok ∪ {sh (-1), cs})).topologicalClosure

theorem mem_SA (x : LL.{u}) (h : x ∈ Gk.{u} (fun _ _ => True) ∪ {sh (-1), sh 1}) : x ∈ SA.{u} :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin h)
theorem mem_SB (x : LL.{u}) (h : x ∈ Gk.{u} ok ∪ {sh (-1), cs}) : x ∈ SB.{u} :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin h)

theorem Op_SA (α β : I0) : (Op α β : LL.{u}) ∈ SA.{u} :=
  mem_SA _ (Or.inl ⟨α, β, trivial, rfl⟩)
theorem bs_SA : (sh (-1) : LL.{u}) ∈ SA.{u} := mem_SA _ (Or.inr (Or.inl rfl))
theorem bi_SA : (sh 1 : LL.{u}) ∈ SA.{u} := mem_SA _ (Or.inr (Or.inr rfl))
theorem cs_SA : (cs : LL.{u}) ∈ SA.{u} := by
  rw [cs_eq]
  exact sub_mem bi_SA (Op_SA _ _)
theorem Op_SB (α β : I0) (h : ok α β) : (Op α β : LL.{u}) ∈ SB.{u} :=
  mem_SB _ (Or.inl ⟨α, β, h, rfl⟩)
theorem bs_SB : (sh (-1) : LL.{u}) ∈ SB.{u} := mem_SB _ (Or.inr (Or.inl rfl))
theorem cs_SB : (cs : LL.{u}) ∈ SB.{u} := mem_SB _ (Or.inr (Or.inr rfl))

theorem amen_A (S : Type u) [NormedRing S] [NormedAlgebra ℂ S] (ι : S →ₐ[ℂ] LL.{u})
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (hs : ∀ y ∈ SA.{u}, ∃ x, ι x = y) (hr : ∀ x, ι x ∈ SA.{u}) :
    IsAmenable S := by
  refine amen_gen ι hι (fun _ _ => True) (Or.inr rfl) (sh 1) (norm_sh 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, x⟩ β _
    rw [sh_Op]
    exact Op_mem _ _ _ trivial
  · rintro α ⟨j, x⟩ _
    rw [Op_sh]
    exact Op_mem _ _ _ trivial
  · rw [sh_mul, show (1 : ℤ) + -1 = 0 by norm_num, sh_zero, sub_self]
    exact zero_mem _
  · rw [sh_mul, show (-1 : ℤ) + 1 = 0 by norm_num, sh_zero, sub_self]
    exact zero_mem _
  · exact fun α β _ => hs _ (Op_SA α β)
  · exact hs _ bs_SA
  · exact hs _ bi_SA
  · intro x
    rw [← Subalgebra.topologicalClosure_coe]
    exact hr x

theorem amen_B (S : Type u) [NormedRing S] [NormedAlgebra ℂ S] (ι : S →ₐ[ℂ] LL.{u})
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (hs : ∀ y ∈ SB.{u}, ∃ x, ι x = y) (hr : ∀ x, ι x ∈ SB.{u}) :
    IsAmenable S := by
  refine amen_gen ι hι ok (Or.inl rfl) cs norm_cs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, x⟩ β h
    rw [cs_Op]
    by_cases h0 : o0 = (j, x)
    · rw [if_pos h0]
      exact zero_mem _
    · rw [if_neg h0]
      refine Op_mem _ _ _ ?_
      rcases h with h | h
      · exact Or.inl (typ_cs0 j x h h0)
      · exact Or.inr h
  · rintro α ⟨j, x⟩ h
    rw [Op_cs]
    by_cases h0 : (j, x) = o1
    · rw [if_pos h0]
      exact zero_mem _
    · rw [if_neg h0]
      refine Op_mem _ _ _ ?_
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (typ_cs1 j x h h0)
  · rw [cs_sh, sub_sub_cancel_left]
    exact neg_mem (Op_mem _ _ _ (ok_self _))
  · rw [sh_cs, sub_sub_cancel_left]
    exact neg_mem (Op_mem _ _ _ (ok_self _))
  · exact fun α β h => hs _ (Op_SB α β h)
  · exact hs _ bs_SB
  · exact hs _ cs_SB
  · intro x
    rw [← Subalgebra.topologicalClosure_coe]
    exact hr x

theorem SB_le_SA : SB.{u} ≤ SA.{u} := by
  refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_)
    (Subalgebra.isClosed_topologicalClosure _)
  rintro x (⟨α, β, _, rfl⟩ | rfl | rfl)
  · exact Op_SA α β
  · exact bs_SA
  · exact cs_SA

/-- operators preserving the span of the type 0 vectors -/
noncomputable def Kk : Subalgebra ℂ LL.{u} where
  carrier := {x | ∀ f : E.{u}, (∀ α, typ α = 1 → rr α f = 0) → ∀ γ, typ γ = 1 → rr γ (x f) = 0}
  mul_mem' := fun {x y} hx hy f hf => hx (y f) (hy f hf)
  one_mem' := fun f hf => hf
  add_mem' := fun {x y} hx hy f hf γ hγ => by
    rw [add_apply, map_add, hx f hf γ hγ, hy f hf γ hγ, add_zero]
  zero_mem' := fun f _ γ _ => by
    rw [zero_apply, map_zero]
  algebraMap_mem' := fun a f hf γ hγ => by
    rw [Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, map_smul, hf γ hγ, smul_zero]

theorem mem_Kk (x : LL.{u}) : x ∈ Kk.{u} ↔ ∀ f : E.{u}, (∀ α, typ α = 1 → rr α f = 0) →
    ∀ γ, typ γ = 1 → rr γ (x f) = 0 := Iff.rfl

theorem Kk_closed : IsClosed (Kk.{u} : Set LL.{u}) := by
  have h : (Kk.{u} : Set LL.{u}) = ⋂ (f : E.{u}) (_ : ∀ α, typ α = 1 → rr α f = 0) (γ : I0)
      (_ : typ γ = 1), {x : LL.{u} | rr γ (x f) = 0} := by
    ext x
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  refine isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_iInter fun γ =>
    isClosed_iInter fun _ => ?_
  exact isClosed_eq ((rr γ).continuous.comp (ContinuousLinearMap.apply ℂ E.{u} f).continuous)
    continuous_const

theorem typ_o0 : typ o0 = 0 := by
  unfold typ o0
  dsimp only
  rw [if_pos rfl, if_pos le_rfl]

theorem typ_o1 : typ o1 = 1 := by
  unfold typ o1
  dsimp only
  rw [if_pos rfl, if_neg (by norm_num)]

theorem SB_le_Kk : SB.{u} ≤ Kk.{u} := by
  refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_) Kk_closed
  rintro x (⟨α, β, h, rfl⟩ | rfl | rfl)
  · rw [SetLike.mem_coe, mem_Kk]
    intro f hf γ hγ
    rw [Op_apply, map_smul, smul_eq_mul]
    rcases h with h | h
    · rw [rr_hh, if_neg, mul_zero]
      rintro rfl
      exact absurd (h.symm.trans hγ) (by decide)
    · rw [hf β h, zero_mul]
  · rw [SetLike.mem_coe, mem_Kk]
    rintro f hf ⟨j, x⟩ hγ
    rw [rr_sh]
    exact hf _ (typ_dn j x hγ)
  · rw [SetLike.mem_coe, mem_Kk]
    rintro f hf ⟨j, x⟩ hγ
    rw [cs_eq, sub_apply, map_sub, rr_sh, Op_apply, map_smul, smul_eq_mul,
      rr_hh]
    by_cases h : (j, x) = o1
    · rw [if_pos h, mul_one]
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      subst h1 h2
      exact sub_self _
    · rw [if_neg h, mul_zero, sub_zero]
      exact hf _ (typ_cs1 j x hγ h)

theorem bi_not_SB : (sh 1 : LL.{u}) ∉ SB.{u} := by
  intro h
  have h1 := (mem_Kk _).1 (SB_le_Kk h) (hh o0) (fun α hα => by
    rw [rr_hh, if_neg]
    rintro rfl
    exact absurd (typ_o0.symm.trans hα) (by decide)) o1 typ_o1
  have h2 : rr.{u} o1 (sh 1 (hh o0)) = 1 := by
    unfold o1
    rw [rr_sh, rr_hh, if_pos]
    rfl
  exact one_ne_zero (h2.symm.trans h1)

/-- HELPER 3, part two: the final assembly -/
theorem disproof_aux :
    ¬ (∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (B : Subalgebra ℂ A),
      IsClosed (B : Set A) → IsAmenable A → IsAmenable B →
      ∀ b ∈ B, ∀ a : A, a * b = 1 → b * a = 1 → a ∈ B) := by
  exact assemble SA.{u} SB.{u} (Subalgebra.isClosed_topologicalClosure _)
    (Subalgebra.isClosed_topologicalClosure _) amen_A amen_B SB_le_SA (sh (-1)) (sh 1)
    bs_SB bi_SA bi_not_SB
    (by rw [sh_mul, show (1 : ℤ) + -1 = 0 by norm_num, sh_zero])
    (by rw [sh_mul, show (-1 : ℤ) + 1 = 0 by norm_num, sh_zero])


end CE

open OMA.S_mo_513812 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513812.main) := CE.disproof_aux
