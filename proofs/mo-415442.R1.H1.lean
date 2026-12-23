import OMAReductions.R_mo_415442_R1
import Mathlib

open OMA.S_mo_415442

private def gen {n : ℕ} (i : Generator n) : BraidGroup n :=
  PresentedGroup.of i

private lemma mk_of {n : ℕ} (i : Generator n) :
    (QuotientGroup.mk (FreeGroup.of i) : BraidGroup n) = gen i := rfl

private lemma braid_induction {n : ℕ} {P : BraidGroup n → Prop}
    (h1 : P 1)
    (hof : ∀ i : Generator n, P (gen i))
    (hinv : ∀ i : Generator n, P (gen i) → P (gen i)⁻¹)
    (hmul : ∀ x y : BraidGroup n, P x → P y → P (x * y)) :
    ∀ x : BraidGroup n, P x := by
  intro x
  refine QuotientGroup.induction_on x fun w => ?_
  induction w using FreeGroup.induction_on with
  | C1 => exact h1
  | of i => exact hof i
  | inv_of i ih => exact hinv i ih
  | mul w₁ w₂ ih₁ ih₂ => exact hmul _ _ ih₁ ih₂

private lemma braid_comm {n : ℕ} {i j : Generator n} (h : i.val + 2 ≤ j.val) :
    gen i * gen j = gen j * gen i := by
  have hrel : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈
      artinRelators n := ⟨i, j, Or.inl ⟨h, rfl⟩⟩
  have h1 : (QuotientGroup.mk
      (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) : BraidGroup n) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hrel)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_of] at h1
  exact mul_inv_eq_one.mp h1

private lemma braid_rel {n : ℕ} {i j : Generator n} (h : i.val + 1 = j.val) :
    gen i * gen j * gen i = gen j * gen i * gen j := by
  have hrel : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ artinRelators n :=
    ⟨i, j, Or.inr ⟨h, rfl⟩⟩
  have h1 : (QuotientGroup.mk
      (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) : BraidGroup n) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hrel)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_of] at h1
  exact mul_inv_eq_one.mp h1

private lemma lift_braid {n : ℕ} {G : Type*} [Group G] (f : Generator n → G)
    (hcomm : ∀ i j : Generator n, i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Generator n, i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    ∃ φ : BraidGroup n →* G, ∀ i : Generator n, φ (gen i) = f i := by
  refine ⟨PresentedGroup.toGroup (rels := artinRelators n) (f := f) ?_, fun i => ?_⟩
  · intro w hw
    rcases hw with ⟨i, j, ⟨hij, rfl⟩ | ⟨hij, rfl⟩⟩
    · simp [hcomm i j hij]
    · simp [hbraid i j hij]
  · simp [gen, PresentedGroup.toGroup.of]

private lemma gen_mul_inv_mem_commutator {n : ℕ} (i j : Generator n) :
    gen i * (gen j)⁻¹ ∈ commutator (BraidGroup n) := by
  have hadj : ∀ a b : Generator n, a.val + 1 = b.val →
      gen a * (gen b)⁻¹ ∈ commutator (BraidGroup n) := by
    intro a b hab
    have hr := braid_rel hab
    have hconj : (gen b * gen a) * gen b * (gen b * gen a)⁻¹ = gen a := by
      rw [mul_inv_eq_iff_eq_mul]
      calc
        gen b * gen a * gen b = gen a * gen b * gen a := hr.symm
        _ = gen a * (gen b * gen a) := by group
    have hmem := Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (gen b * gen a)) (Subgroup.mem_top (gen b))
    rw [commutatorElement_def, hconj] at hmem
    exact hmem
  have hle : ∀ d : ℕ, ∀ a b : Generator n, a.val + d = b.val →
      gen a * (gen b)⁻¹ ∈ commutator (BraidGroup n) := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have h : a = b := Fin.ext (by omega)
      subst h
      simp
    | succ d ih =>
      intro a b hab
      have hb := b.isLt
      let c : Generator n := ⟨a.val + 1, by omega⟩
      have h1 : gen a * (gen c)⁻¹ ∈ commutator (BraidGroup n) := hadj a c rfl
      have h2 : gen c * (gen b)⁻¹ ∈ commutator (BraidGroup n) := ih c b (by dsimp [c]; omega)
      have hmul : (gen a * (gen c)⁻¹) * (gen c * (gen b)⁻¹) = gen a * (gen b)⁻¹ := by group
      rw [← hmul]
      exact (commutator (BraidGroup n)).mul_mem h1 h2
  rcases le_total i.val j.val with h | h
  · exact hle (j.val - i.val) i j (by omega)
  · have hji : gen j * (gen i)⁻¹ ∈ commutator (BraidGroup n) :=
      hle (i.val - j.val) j i (by omega)
    have hinv : (gen j * (gen i)⁻¹)⁻¹ = gen i * (gen j)⁻¹ := by group
    rw [← hinv]
    exact (commutator (BraidGroup n)).inv_mem hji

private def forgetPerm (m : ℕ) (i : Generator (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

private def forgetCocycle (m : ℕ) (i : Generator (m + 1)) (p : Fin (m + 1)) : BraidGroup m :=
  if h1 : p.val < i.val then
    gen ⟨i.val - 1, by omega⟩
  else if h2 : i.val + 1 < p.val then
    gen ⟨i.val, by omega⟩
  else
    1

private def forgetAction (m : ℕ) (i : Generator (m + 1)) :
    Equiv.Perm (Fin (m + 1) × BraidGroup m) where
  toFun x := (forgetPerm m i x.1, forgetCocycle m i x.1 * x.2)
  invFun x := (forgetPerm m i x.1, (forgetCocycle m i (forgetPerm m i x.1))⁻¹ * x.2)
  left_inv x := by
    ext
    · simp [forgetPerm]
    · simp [forgetPerm, ← mul_assoc]
  right_inv x := by
    ext
    · simp [forgetPerm]
    · simp [forgetPerm, ← mul_assoc]

private lemma forgetPerm_apply_lt {m : ℕ} (i : Generator (m + 1)) (p : Fin (m + 1))
    (hp : p.val < i.val) : forgetPerm m i p = p := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma forgetPerm_apply_gt {m : ℕ} (i : Generator (m + 1)) (p : Fin (m + 1))
    (hp : i.val + 1 < p.val) : forgetPerm m i p = p := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma forgetPerm_apply_left {m : ℕ} (i : Generator (m + 1)) :
    forgetPerm m i ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

private lemma forgetPerm_apply_right {m : ℕ} (i : Generator (m + 1)) :
    forgetPerm m i ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ :=
  Equiv.swap_apply_right _ _

private lemma forgetCocycle_lt {m : ℕ} (i : Generator (m + 1)) (p : Fin (m + 1))
    (hp : p.val < i.val) :
    forgetCocycle m i p = gen ⟨i.val - 1, by omega⟩ := by
  unfold forgetCocycle
  rw [dif_pos hp]

private lemma forgetCocycle_gt {m : ℕ} (i : Generator (m + 1)) (p : Fin (m + 1))
    (hp : i.val + 1 < p.val) :
    forgetCocycle m i p = gen ⟨i.val, by omega⟩ := by
  unfold forgetCocycle
  rw [dif_neg (by omega), dif_pos hp]

private lemma forgetCocycle_eq_left {m : ℕ} (i : Generator (m + 1)) :
    forgetCocycle m i ⟨i.val, by omega⟩ = 1 := by
  have hi : i.val < m := i.isLt
  unfold forgetCocycle
  rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]

private lemma forgetCocycle_eq_right {m : ℕ} (i : Generator (m + 1)) :
    forgetCocycle m i ⟨i.val + 1, by omega⟩ = 1 := by
  have hi : i.val < m := i.isLt
  unfold forgetCocycle
  rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]

private lemma forgetAction_comm {m : ℕ} (i j : Generator (m + 1)) (hij : i.val + 2 ≤ j.val) :
    forgetAction m i * forgetAction m j = forgetAction m j * forgetAction m i := by
  have hi : i.val < m := i.isLt
  have hj : j.val < m := j.isLt
  apply Equiv.ext
  rintro ⟨p, b⟩
  apply Prod.ext
  · change forgetPerm m i (forgetPerm m j p) = forgetPerm m j (forgetPerm m i p)
    by_cases hp1 : p.val < i.val
    · rw [forgetPerm_apply_lt j p (by omega), forgetPerm_apply_lt i p hp1,
        forgetPerm_apply_lt j p (by omega)]
    · by_cases hp2 : p.val = i.val
      · have hp : p = ⟨i.val, by omega⟩ := Fin.ext hp2
        rw [hp, forgetPerm_apply_lt j _ (by dsimp; omega), forgetPerm_apply_left i,
          forgetPerm_apply_lt j _ (by dsimp; omega)]
      · by_cases hp3 : p.val = i.val + 1
        · have hp : p = ⟨i.val + 1, by omega⟩ := Fin.ext hp3
          rw [hp, forgetPerm_apply_lt j _ (by dsimp; omega), forgetPerm_apply_right i,
            forgetPerm_apply_lt j _ (by dsimp; omega)]
        · by_cases hp4 : p.val < j.val
          · rw [forgetPerm_apply_lt j p hp4, forgetPerm_apply_gt i p (by omega),
              forgetPerm_apply_lt j p hp4]
          · by_cases hp5 : p.val = j.val
            · have hp : p = ⟨j.val, by omega⟩ := Fin.ext hp5
              rw [hp, forgetPerm_apply_left j, forgetPerm_apply_gt i _ (by dsimp; omega),
                forgetPerm_apply_gt i _ (by dsimp; omega), forgetPerm_apply_left j]
            · by_cases hp6 : p.val = j.val + 1
              · have hp : p = ⟨j.val + 1, by omega⟩ := Fin.ext hp6
                rw [hp, forgetPerm_apply_right j, forgetPerm_apply_gt i _ (by dsimp; omega),
                  forgetPerm_apply_gt i _ (by dsimp; omega), forgetPerm_apply_right j]
              · rw [forgetPerm_apply_gt j p (by omega), forgetPerm_apply_gt i p (by omega),
                  forgetPerm_apply_gt j p (by omega)]
  · change forgetCocycle m i (forgetPerm m j p) * (forgetCocycle m j p * b) =
      forgetCocycle m j (forgetPerm m i p) * (forgetCocycle m i p * b)
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    by_cases hp1 : p.val < i.val
    · rw [forgetPerm_apply_lt j p (by omega), forgetPerm_apply_lt i p hp1,
        forgetCocycle_lt i p hp1, forgetCocycle_lt j p (by omega)]
      exact braid_comm (by dsimp; omega)
    · by_cases hp2 : p.val = i.val
      · have hp : p = ⟨i.val, by omega⟩ := Fin.ext hp2
        rw [hp, forgetPerm_apply_lt j _ (by dsimp; omega), forgetPerm_apply_left i,
          forgetCocycle_eq_left i, forgetCocycle_lt j _ (by dsimp; omega),
          forgetCocycle_lt j _ (by dsimp; omega), one_mul, mul_one]
      · by_cases hp3 : p.val = i.val + 1
        · have hp : p = ⟨i.val + 1, by omega⟩ := Fin.ext hp3
          rw [hp, forgetPerm_apply_lt j _ (by dsimp; omega), forgetPerm_apply_right i,
            forgetCocycle_eq_right i, forgetCocycle_lt j _ (by dsimp; omega),
            forgetCocycle_lt j _ (by dsimp; omega), one_mul, mul_one]
        · by_cases hp4 : p.val < j.val
          · rw [forgetPerm_apply_lt j p hp4, forgetPerm_apply_gt i p (by omega),
              forgetCocycle_gt i p (by omega), forgetCocycle_lt j p hp4]
            exact braid_comm (by dsimp; omega)
          · by_cases hp5 : p.val = j.val
            · have hp : p = ⟨j.val, by omega⟩ := Fin.ext hp5
              rw [hp, forgetPerm_apply_left j, forgetPerm_apply_gt i _ (by dsimp; omega),
                forgetCocycle_eq_left j, forgetCocycle_gt i _ (by dsimp; omega),
                forgetCocycle_gt i _ (by dsimp; omega), mul_one, one_mul]
            · by_cases hp6 : p.val = j.val + 1
              · have hp : p = ⟨j.val + 1, by omega⟩ := Fin.ext hp6
                rw [hp, forgetPerm_apply_right j, forgetPerm_apply_gt i _ (by dsimp; omega),
                  forgetCocycle_eq_right j, forgetCocycle_gt i _ (by dsimp; omega),
                  forgetCocycle_gt i _ (by dsimp; omega), mul_one, one_mul]
              · rw [forgetPerm_apply_gt j p (by omega), forgetPerm_apply_gt i p (by omega),
                  forgetCocycle_gt i p (by omega), forgetCocycle_gt j p (by omega)]
                exact braid_comm (by dsimp; omega)

private lemma forgetAction_braid {m : ℕ} (i j : Generator (m + 1)) (hij : i.val + 1 = j.val) :
    forgetAction m i * forgetAction m j * forgetAction m i =
      forgetAction m j * forgetAction m i * forgetAction m j := by
  have hi : i.val < m := i.isLt
  have hj : j.val < m := j.isLt
  let p0 : Fin (m + 1) := ⟨i.val, by omega⟩
  let p1 : Fin (m + 1) := ⟨i.val + 1, by omega⟩
  let p2 : Fin (m + 1) := ⟨i.val + 2, by omega⟩
  have hj0 : p1 = ⟨j.val, by omega⟩ := Fin.ext hij
  have hj1 : p2 = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [p2]; omega)
  have hpi0 : forgetPerm m i p0 = p1 := forgetPerm_apply_left i
  have hpi1 : forgetPerm m i p1 = p0 := forgetPerm_apply_right i
  have hpi2 : forgetPerm m i p2 = p2 := forgetPerm_apply_gt i p2 (by dsimp [p2]; omega)
  have hpj0 : forgetPerm m j p0 = p0 := forgetPerm_apply_lt j p0 (by dsimp [p0]; omega)
  have hpj1 : forgetPerm m j p1 = p2 := by rw [hj0, hj1]; exact forgetPerm_apply_left j
  have hpj2 : forgetPerm m j p2 = p1 := by rw [hj1, hj0]; exact forgetPerm_apply_right j
  have hci0 : forgetCocycle m i p0 = 1 := forgetCocycle_eq_left i
  have hci1 : forgetCocycle m i p1 = 1 := forgetCocycle_eq_right i
  have hci2 : forgetCocycle m i p2 = gen ⟨i.val, by omega⟩ :=
    forgetCocycle_gt i p2 (by dsimp [p2]; omega)
  have hcj0 : forgetCocycle m j p0 = gen ⟨i.val, by omega⟩ := by
    rw [forgetCocycle_lt j p0 (by dsimp [p0]; omega)]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hcj1 : forgetCocycle m j p1 = 1 := by rw [hj0]; exact forgetCocycle_eq_left j
  have hcj2 : forgetCocycle m j p2 = 1 := by rw [hj1]; exact forgetCocycle_eq_right j
  apply Equiv.ext
  rintro ⟨p, b⟩
  apply Prod.ext
  · change forgetPerm m i (forgetPerm m j (forgetPerm m i p)) =
      forgetPerm m j (forgetPerm m i (forgetPerm m j p))
    by_cases hp1 : p.val < i.val
    · rw [forgetPerm_apply_lt i p hp1, forgetPerm_apply_lt j p (by omega),
        forgetPerm_apply_lt i p hp1, forgetPerm_apply_lt j p (by omega)]
    · by_cases hp2 : p.val = i.val
      · have hp : p = p0 := Fin.ext hp2
        simp only [hp, hpi0, hpi1, hpi2, hpj0, hpj1, hpj2]
      · by_cases hp3 : p.val = i.val + 1
        · have hp : p = p1 := Fin.ext hp3
          simp only [hp, hpi0, hpi1, hpi2, hpj0, hpj1, hpj2]
        · by_cases hp4 : p.val = i.val + 2
          · have hp : p = p2 := Fin.ext hp4
            simp only [hp, hpi0, hpi1, hpi2, hpj0, hpj1, hpj2]
          · rw [forgetPerm_apply_gt i p (by omega), forgetPerm_apply_gt j p (by omega),
              forgetPerm_apply_gt i p (by omega), forgetPerm_apply_gt j p (by omega)]
  · change forgetCocycle m i (forgetPerm m j (forgetPerm m i p)) *
        (forgetCocycle m j (forgetPerm m i p) * (forgetCocycle m i p * b)) =
      forgetCocycle m j (forgetPerm m i (forgetPerm m j p)) *
        (forgetCocycle m i (forgetPerm m j p) * (forgetCocycle m j p * b))
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    congr 1
    by_cases hp1 : p.val < i.val
    · rw [forgetPerm_apply_lt i p hp1, forgetPerm_apply_lt j p (by omega),
        forgetPerm_apply_lt i p hp1,
        forgetCocycle_lt i p hp1, forgetCocycle_lt j p (by omega)]
      exact braid_rel (show (⟨i.val - 1, by omega⟩ : Generator m).val + 1 =
        (⟨j.val - 1, by omega⟩ : Generator m).val by dsimp; omega)
    · by_cases hp2 : p.val = i.val
      · have hp : p = p0 := Fin.ext hp2
        simp only [hp, hpi0, hpj1, hpj0, hci0, hcj1, hci2, hcj0, one_mul, mul_one]
      · by_cases hp3 : p.val = i.val + 1
        · have hp : p = p1 := Fin.ext hp3
          simp only [hp, hpi1, hpj0, hpj1, hpi2, hci1, hcj0, hci0, hcj1, hci2, hcj2,
            one_mul, mul_one]
        · by_cases hp4 : p.val = i.val + 2
          · have hp : p = p2 := Fin.ext hp4
            simp only [hp, hpi2, hpj2, hpi1, hci2, hcj2, hci1, hcj0, one_mul, mul_one]
          · rw [forgetPerm_apply_gt i p (by omega), forgetPerm_apply_gt j p (by omega),
              forgetPerm_apply_gt i p (by omega),
              forgetCocycle_gt i p (by omega), forgetCocycle_gt j p (by omega)]
            exact braid_rel (show (⟨i.val, by omega⟩ : Generator m).val + 1 =
              (⟨j.val, by omega⟩ : Generator m).val by dsimp; omega)

private lemma exists_forgetHom (m : ℕ) :
    ∃ ρ : BraidGroup (m + 1) →* Equiv.Perm (Fin (m + 1) × BraidGroup m),
      ∀ i : Generator (m + 1), ρ (gen i) = forgetAction m i :=
  lift_braid (forgetAction m) (forgetAction_comm) (forgetAction_braid)

private lemma exists_embed {k m : ℕ} (hkm : k ≤ m) :
    ∃ ι : BraidGroup k →* BraidGroup m,
      ∀ i : Generator k, ι (gen i) = gen ⟨i.val, by omega⟩ :=
  lift_braid (fun i : Generator k => gen (n := m) ⟨i.val, by omega⟩)
    (fun _ _ h => braid_comm h) (fun _ _ h => braid_rel h)

private lemma embed_injective (k : ℕ) :
    ∀ d : ℕ, ∀ ι : BraidGroup k →* BraidGroup (k + d),
      (∀ i : Generator k, ι (gen i) = gen ⟨i.val, by omega⟩) →
      Function.Injective ι := by
  intro d
  induction d with
  | zero =>
    intro ι hι
    have hid : ∀ x : BraidGroup k, ι x = x := by
      refine braid_induction (map_one ι) (fun i => by simpa using hι i)
        (fun i ih => by rw [map_inv, ih]) (fun x y ihx ihy => by rw [map_mul, ihx, ihy])
    intro x y hxy
    rw [hid x, hid y] at hxy
    exact hxy
  | succ d ih =>
    intro ι hι
    obtain ⟨ι₁, hι₁⟩ := exists_embed (k := k) (m := k + d) (by omega)
    obtain ⟨ρ, hρ⟩ := exists_forgetHom (k + d)
    let top : Fin (k + d + 1) := ⟨k + d, by omega⟩
    have hact : ∀ x : BraidGroup k, ∀ b : BraidGroup (k + d),
        ρ (ι x) (top, b) = (top, ι₁ x * b) := by
      refine braid_induction ?_ ?_ ?_ ?_
      · intro b
        rw [map_one, map_one, map_one, Equiv.Perm.one_apply, one_mul]
      · intro i b
        have hi := i.isLt
        rw [hι i, hι₁ i, hρ]
        change (forgetPerm (k + d) ⟨i.val, by omega⟩ top,
          forgetCocycle (k + d) ⟨i.val, by omega⟩ top * b) = _
        have hgt : i.val + 1 < top.val := by dsimp [top]; omega
        rw [forgetPerm_apply_gt _ _ hgt, forgetCocycle_gt _ _ hgt]
      · intro i ihw b
        rw [map_inv, map_inv, map_inv]
        apply (ρ (ι (gen i))).injective
        change (ρ (ι (gen i)) * (ρ (ι (gen i)))⁻¹) (top, b) =
          ρ (ι (gen i)) (top, (ι₁ (gen i))⁻¹ * b)
        rw [mul_inv_cancel, Equiv.Perm.one_apply, ihw ((ι₁ (gen i))⁻¹ * b), mul_inv_cancel_left]
      · intro x y ihx ihy b
        rw [map_mul, map_mul, map_mul, Equiv.Perm.coe_mul, Function.comp_apply, ihy b, ihx,
          mul_assoc]
    have hι₁_inj : Function.Injective ι₁ := ih ι₁ hι₁
    intro x y hxy
    have hx := hact x 1
    have hy := hact y 1
    rw [hxy] at hx
    have heq : (top, ι₁ x * 1) = (top, ι₁ y * 1) := hx.symm.trans hy
    have h2 : ι₁ x = ι₁ y := by simpa using congrArg Prod.snd heq
    exact hι₁_inj h2

theorem OMA.solution : OMA.R_mo_415442_R1.H1 := by
  intro k n hkn
  by_cases hk2 : k ≤ 1
  · refine ⟨1, ?_⟩
    have hsub : ∀ x : BraidGroup k, x = 1 :=
      braid_induction rfl (fun i => absurd i.isLt (by omega))
        (fun i _ => absurd i.isLt (by omega)) (fun x y ihx ihy => by rw [ihx, ihy, mul_one])
    intro x y _
    rw [hsub x, hsub y]
  · have hk : 2 ≤ k := by omega
    have hn : 4 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 3 ≤ m := by omega
    let lastGen : Generator (m + 1) := ⟨m - 1, by omega⟩
    have hlast_val : lastGen.val = m - 1 := rfl
    have hlast_comm : ∀ i : Generator k,
        gen (n := m + 1) ⟨i.val, by omega⟩ * gen lastGen =
          gen lastGen * gen (n := m + 1) ⟨i.val, by omega⟩ := by
      intro i
      have hi := i.isLt
      exact braid_comm (by dsimp [lastGen]; omega)
    have hlast_inv_comm : ∀ i : Generator k,
        gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹ =
          (gen lastGen)⁻¹ * gen (n := m + 1) ⟨i.val, by omega⟩ := by
      intro i
      have h := hlast_comm i
      calc
        gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹
          = (gen lastGen)⁻¹ * (gen lastGen * gen (n := m + 1) ⟨i.val, by omega⟩) *
              (gen lastGen)⁻¹ := by group
        _ = (gen lastGen)⁻¹ * (gen (n := m + 1) ⟨i.val, by omega⟩ * gen lastGen) *
              (gen lastGen)⁻¹ := by rw [h]
        _ = (gen lastGen)⁻¹ * gen (n := m + 1) ⟨i.val, by omega⟩ := by group
    let fgen : Generator k → BraidGroup (m + 1) :=
      fun i => gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹
    obtain ⟨f0, hf0⟩ := lift_braid fgen
      (fun i j hij => by
        dsimp only [fgen]
        have hc : gen (n := m + 1) ⟨i.val, by omega⟩ * gen (n := m + 1) ⟨j.val, by omega⟩ =
            gen (n := m + 1) ⟨j.val, by omega⟩ * gen (n := m + 1) ⟨i.val, by omega⟩ :=
          braid_comm hij
        calc
          gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹ *
              (gen (n := m + 1) ⟨j.val, by omega⟩ * (gen lastGen)⁻¹)
            = gen (n := m + 1) ⟨i.val, by omega⟩ *
                ((gen lastGen)⁻¹ * gen (n := m + 1) ⟨j.val, by omega⟩) * (gen lastGen)⁻¹ := by group
          _ = gen (n := m + 1) ⟨i.val, by omega⟩ *
                (gen (n := m + 1) ⟨j.val, by omega⟩ * (gen lastGen)⁻¹) * (gen lastGen)⁻¹ := by
                  rw [← hlast_inv_comm j]
          _ = (gen (n := m + 1) ⟨i.val, by omega⟩ * gen (n := m + 1) ⟨j.val, by omega⟩) *
                ((gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by group
          _ = (gen (n := m + 1) ⟨j.val, by omega⟩ * gen (n := m + 1) ⟨i.val, by omega⟩) *
                ((gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by rw [hc]
          _ = gen (n := m + 1) ⟨j.val, by omega⟩ *
                (gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹) * (gen lastGen)⁻¹ := by group
          _ = gen (n := m + 1) ⟨j.val, by omega⟩ *
                ((gen lastGen)⁻¹ * gen (n := m + 1) ⟨i.val, by omega⟩) * (gen lastGen)⁻¹ := by
                  rw [hlast_inv_comm i]
          _ = gen (n := m + 1) ⟨j.val, by omega⟩ * (gen lastGen)⁻¹ *
                (gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹) := by group)
      (fun i j hij => by
        dsimp only [fgen]
        have hb : gen (n := m + 1) ⟨i.val, by omega⟩ * gen (n := m + 1) ⟨j.val, by omega⟩ *
            gen (n := m + 1) ⟨i.val, by omega⟩ =
            gen (n := m + 1) ⟨j.val, by omega⟩ * gen (n := m + 1) ⟨i.val, by omega⟩ *
              gen (n := m + 1) ⟨j.val, by omega⟩ :=
          braid_rel hij
        have ci := hlast_inv_comm i
        have cj := hlast_inv_comm j
        calc
          gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹ *
              (gen (n := m + 1) ⟨j.val, by omega⟩ * (gen lastGen)⁻¹) *
              (gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹)
            = gen (n := m + 1) ⟨i.val, by omega⟩ *
                ((gen lastGen)⁻¹ * gen (n := m + 1) ⟨j.val, by omega⟩) *
                ((gen lastGen)⁻¹ * gen (n := m + 1) ⟨i.val, by omega⟩) * (gen lastGen)⁻¹ := by group
          _ = gen (n := m + 1) ⟨i.val, by omega⟩ *
                (gen (n := m + 1) ⟨j.val, by omega⟩ * (gen lastGen)⁻¹) *
                (gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹) * (gen lastGen)⁻¹ := by
                  rw [← cj, ← ci]
          _ = gen (n := m + 1) ⟨i.val, by omega⟩ * gen (n := m + 1) ⟨j.val, by omega⟩ *
                ((gen lastGen)⁻¹ * gen (n := m + 1) ⟨i.val, by omega⟩) *
                ((gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by group
          _ = gen (n := m + 1) ⟨i.val, by omega⟩ * gen (n := m + 1) ⟨j.val, by omega⟩ *
                (gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹) *
                ((gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by rw [← ci]
          _ = (gen (n := m + 1) ⟨i.val, by omega⟩ * gen (n := m + 1) ⟨j.val, by omega⟩ *
                gen (n := m + 1) ⟨i.val, by omega⟩) *
                ((gen lastGen)⁻¹ * (gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by group
          _ = (gen (n := m + 1) ⟨j.val, by omega⟩ * gen (n := m + 1) ⟨i.val, by omega⟩ *
                gen (n := m + 1) ⟨j.val, by omega⟩) *
                ((gen lastGen)⁻¹ * (gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by rw [hb]
          _ = gen (n := m + 1) ⟨j.val, by omega⟩ * gen (n := m + 1) ⟨i.val, by omega⟩ *
                (gen (n := m + 1) ⟨j.val, by omega⟩ * (gen lastGen)⁻¹) *
                ((gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by group
          _ = gen (n := m + 1) ⟨j.val, by omega⟩ * gen (n := m + 1) ⟨i.val, by omega⟩ *
                ((gen lastGen)⁻¹ * gen (n := m + 1) ⟨j.val, by omega⟩) *
                ((gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by rw [cj]
          _ = gen (n := m + 1) ⟨j.val, by omega⟩ *
                (gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹) *
                (gen (n := m + 1) ⟨j.val, by omega⟩ * (gen lastGen)⁻¹) * (gen lastGen)⁻¹ := by group
          _ = gen (n := m + 1) ⟨j.val, by omega⟩ *
                ((gen lastGen)⁻¹ * gen (n := m + 1) ⟨i.val, by omega⟩) *
                ((gen lastGen)⁻¹ * gen (n := m + 1) ⟨j.val, by omega⟩) * (gen lastGen)⁻¹ := by
                  rw [ci, cj]
          _ = gen (n := m + 1) ⟨j.val, by omega⟩ * (gen lastGen)⁻¹ *
                (gen (n := m + 1) ⟨i.val, by omega⟩ * (gen lastGen)⁻¹) *
                (gen (n := m + 1) ⟨j.val, by omega⟩ * (gen lastGen)⁻¹) := by group)
    have hmem : ∀ x : BraidGroup k, f0 x ∈ commutator (BraidGroup (m + 1)) := by
      refine braid_induction ?_ ?_ ?_ ?_
      · rw [map_one]; exact (commutator (BraidGroup (m + 1))).one_mem
      · intro i
        rw [hf0 i]
        exact gen_mul_inv_mem_commutator ⟨i.val, by omega⟩ lastGen
      · intro i ih
        rw [map_inv]
        exact (commutator (BraidGroup (m + 1))).inv_mem ih
      · intro x y ihx ihy
        rw [map_mul]
        exact (commutator (BraidGroup (m + 1))).mul_mem ihx ihy
    let f : BraidGroup k →* commutator (BraidGroup (m + 1)) := f0.codRestrict _ hmem
    refine ⟨f, ?_⟩
    obtain ⟨ρ, hρ⟩ := exists_forgetHom m
    obtain ⟨ι, hι⟩ := exists_embed (k := k) (m := m) (by omega)
    have hι_inj : Function.Injective ι := by
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = k + d := ⟨m - k, by omega⟩
      exact embed_injective k d ι hι
    let top0 : Fin (m + 1) := ⟨m, by omega⟩
    let top1 : Fin (m + 1) := ⟨m - 1, by omega⟩
    have htop0_eq : (⟨lastGen.val + 1, by omega⟩ : Fin (m + 1)) = top0 :=
      Fin.ext (by dsimp [top0]; omega)
    have hperm_top0 : forgetPerm m lastGen top0 = top1 := by
      have h := forgetPerm_apply_right (m := m) lastGen
      rw [htop0_eq] at h
      exact h
    have hperm_top1 : forgetPerm m lastGen top1 = top0 := by
      have h := forgetPerm_apply_left (m := m) lastGen
      rw [htop0_eq] at h
      exact h
    have hcoc_top0 : forgetCocycle m lastGen top0 = 1 := by
      rw [← htop0_eq]
      exact forgetCocycle_eq_right lastGen
    have hcoc_top1 : forgetCocycle m lastGen top1 = 1 :=
      forgetCocycle_eq_left lastGen
    have hinv_last : ∀ p : Fin (m + 1), (p = top0 ∨ p = top1) → ∀ b : BraidGroup m,
        (forgetAction m lastGen)⁻¹ (p, b) = (forgetPerm m lastGen p, b) := by
      intro p hp b
      apply Prod.ext
      · rfl
      · change (forgetCocycle m lastGen (forgetPerm m lastGen p))⁻¹ * b = b
        rcases hp with rfl | rfl
        · rw [hperm_top0, hcoc_top1, inv_one, one_mul]
        · rw [hperm_top1, hcoc_top0, inv_one, one_mul]
    have hact_both : ∀ x : BraidGroup k, ∀ (p : Fin (m + 1)), (p = top0 ∨ p = top1) →
        ∀ b : BraidGroup m,
          ((ρ (f0 x) (p, b)).1 = top0 ∨ (ρ (f0 x) (p, b)).1 = top1) ∧
          (ρ (f0 x) (p, b)).2 = ι x * b := by
      refine braid_induction ?_ ?_ ?_ ?_
      · intro p hp b
        rw [map_one, map_one, map_one, Equiv.Perm.one_apply, one_mul]
        exact ⟨hp, rfl⟩
      · intro i p hp b
        have hi := i.isLt
        rw [hf0 i, hι i]
        dsimp only [fgen]
        rw [map_mul, map_inv, hρ, hρ, Equiv.Perm.coe_mul, Function.comp_apply]
        rcases hp with rfl | rfl
        · rw [hinv_last top0 (Or.inl rfl) b, hperm_top0]
          change (forgetPerm m ⟨i.val, by omega⟩ top1 = top0 ∨
              forgetPerm m ⟨i.val, by omega⟩ top1 = top1) ∧
            forgetCocycle m ⟨i.val, by omega⟩ top1 * b = gen ⟨i.val, by omega⟩ * b
          rw [forgetPerm_apply_gt _ _ (by dsimp [top1]; omega),
            forgetCocycle_gt _ _ (by dsimp [top1]; omega)]
          exact ⟨Or.inr rfl, rfl⟩
        · rw [hinv_last top1 (Or.inr rfl) b, hperm_top1]
          change (forgetPerm m ⟨i.val, by omega⟩ top0 = top0 ∨
              forgetPerm m ⟨i.val, by omega⟩ top0 = top1) ∧
            forgetCocycle m ⟨i.val, by omega⟩ top0 * b = gen ⟨i.val, by omega⟩ * b
          rw [forgetPerm_apply_gt _ _ (by dsimp [top0]; omega),
            forgetCocycle_gt _ _ (by dsimp [top0]; omega)]
          exact ⟨Or.inl rfl, rfl⟩
      · intro i _ p hp b
        have hi := i.isLt
        rw [map_inv, map_inv, map_inv, hf0 i, hι i]
        dsimp only [fgen]
        rw [map_mul, map_inv, mul_inv_rev, inv_inv, hρ, hρ, Equiv.Perm.coe_mul,
          Function.comp_apply]
        have hstep1 :
            (forgetAction m ⟨i.val, by omega⟩)⁻¹ (p, b) = (p, (gen ⟨i.val, by omega⟩)⁻¹ * b) := by
          apply Prod.ext
          · change forgetPerm m ⟨i.val, by omega⟩ p = p
            rcases hp with rfl | rfl
            · exact forgetPerm_apply_gt _ _ (by dsimp [top0]; omega)
            · exact forgetPerm_apply_gt _ _ (by dsimp [top1]; omega)
          · change (forgetCocycle m ⟨i.val, by omega⟩ (forgetPerm m ⟨i.val, by omega⟩ p))⁻¹ * b = _
            rcases hp with rfl | rfl
            · rw [forgetPerm_apply_gt _ _ (by dsimp [top0]; omega),
                forgetCocycle_gt _ _ (by dsimp [top0]; omega)]
            · rw [forgetPerm_apply_gt _ _ (by dsimp [top1]; omega),
                forgetCocycle_gt _ _ (by dsimp [top1]; omega)]
        rw [hstep1]
        change (forgetPerm m lastGen p = top0 ∨ forgetPerm m lastGen p = top1) ∧
          forgetCocycle m lastGen p * ((gen ⟨i.val, by omega⟩)⁻¹ * b) =
            (gen ⟨i.val, by omega⟩)⁻¹ * b
        rcases hp with rfl | rfl
        · rw [hperm_top0, hcoc_top0, one_mul]
          exact ⟨Or.inr rfl, rfl⟩
        · rw [hperm_top1, hcoc_top1, one_mul]
          exact ⟨Or.inl rfl, rfl⟩
      · intro x y ihx ihy p hp b
        rw [map_mul, map_mul, map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
        obtain ⟨hp2, hs2⟩ := ihy p hp b
        have hpair : ρ (f0 y) (p, b) = ((ρ (f0 y) (p, b)).1, ι y * b) :=
          Prod.ext rfl hs2
        rw [hpair]
        obtain ⟨hp1, hs1⟩ := ihx _ hp2 (ι y * b)
        exact ⟨hp1, by rw [hs1, mul_assoc]⟩
    intro x y hxy
    have h0 : f0 x = f0 y := congrArg Subtype.val hxy
    have hx := (hact_both x top0 (Or.inl rfl) 1).2
    have hy := (hact_both y top0 (Or.inl rfl) 1).2
    rw [h0] at hx
    have heq : ι x * 1 = ι y * 1 := hx.symm.trans hy
    exact hι_inj (by simpa using heq)
