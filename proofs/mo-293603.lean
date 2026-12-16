import OMAStatements.S_mo_293603

open OMA.S_mo_293603

namespace OMA.P_mo_293603

/-! ### Part 1: Hochschild cochain complex identity `δ^{n+1} ∘ δ^n = 0` -/

private def hFace {A : Type*} [Ring A] (n : Nat) (i : Fin (n + 2))
    (f : (Fin n → A) → A) (a : Fin (n + 1) → A) : A :=
  if h0 : i.1 = 0 then
    a 0 * f (fun j => a j.succ)
  else if hlt : i.1 < n + 1 then
    f (faceMul ⟨i.1 - 1, by omega⟩ a)
  else
    f (fun j => a j.castSucc) * a (Fin.last n)

private theorem faceMul_lt {A : Type*} [Mul A] {n : Nat} (i : Fin n)
    (a : Fin (n + 1) → A) (j : Fin n) (h : j.1 < i.1) :
    faceMul i a j = a ⟨j.1, by omega⟩ := by
  simp only [faceMul, dif_pos h]

private theorem faceMul_eq {A : Type*} [Mul A] {n : Nat} (i : Fin n)
    (a : Fin (n + 1) → A) (j : Fin n) (h : j.1 = i.1) :
    faceMul i a j = a ⟨i.1, by omega⟩ * a ⟨i.1 + 1, by omega⟩ := by
  have h1 : ¬ (j.1 < i.1) := by omega
  simp only [faceMul, dif_neg h1, dif_pos h]

private theorem faceMul_gt {A : Type*} [Mul A] {n : Nat} (i : Fin n)
    (a : Fin (n + 1) → A) (j : Fin n) (h : i.1 < j.1) :
    faceMul i a j = a ⟨j.1 + 1, by omega⟩ := by
  have h1 : ¬ (j.1 < i.1) := by omega
  have h2 : j.1 ≠ i.1 := by omega
  simp only [faceMul, dif_neg h1, dif_neg h2]

private theorem hochschildDiff_eq_sum_hFace {A : Type*} [Ring A] (n : Nat)
    (f : (Fin n → A) → A) (a : Fin (n + 1) → A) :
    hochschildDiff n f a = ∑ i : Fin (n + 2), ((-1 : Int) ^ i.1) • hFace n i f a := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : ((-1 : Int) ^ (0 : Fin (n + 2)).1) • hFace n 0 f a =
      a 0 * f (fun j => a j.succ) := by
    simp [hFace]
  have hmid :
      (∑ i : Fin n, ((-1 : Int) ^ (i.castSucc.succ : Fin (n + 2)).1) •
        hFace n i.castSucc.succ f a) =
      ∑ i : Fin n, ((-1 : Int) ^ (i.1 + 1)) • f (faceMul i a) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (i.castSucc.succ : Fin (n + 2)).1 ≠ 0 := by simp
    have hlt : (i.castSucc.succ : Fin (n + 2)).1 < n + 1 := by simp
    have hidx : (⟨(i.castSucc.succ : Fin (n + 2)).1 - 1, by omega⟩ : Fin n) = i := by
      apply Fin.ext; simp
    simp only [hFace]
    rw [dif_neg hne, dif_pos hlt, hidx]
    rfl
  have hlast :
      ((-1 : Int) ^ ((Fin.last n).succ : Fin (n + 2)).1) • hFace n (Fin.last n).succ f a =
      ((-1 : Int) ^ (n + 1)) • (f (fun j => a j.castSucc) * a (Fin.last n)) := by
    have hne : ((Fin.last n).succ : Fin (n + 2)).1 ≠ 0 := by simp
    have hnlt : ¬ ((Fin.last n).succ : Fin (n + 2)).1 < n + 1 := by simp
    simp only [hFace]
    rw [dif_neg hne, dif_neg hnlt]
    rfl
  rw [h0, hmid, hlast, hochschildDiff, add_assoc]

private theorem hFace_comm {A : Type*} [Ring A] (n : Nat)
    (q : Fin (n + 3)) (r : Fin (n + 2)) (hqr : q.1 ≤ r.1)
    (f : (Fin n → A) → A) (a : Fin (n + 2) → A) :
    hFace (n + 1) q (hFace n r f) a =
      hFace (n + 1) r.succ (hFace n ⟨q.1, by omega⟩ f) a := by
  by_cases hq0 : q.1 = 0
  · by_cases hr0 : r.1 = 0
    · have hne : r.succ.1 ≠ 0 := by simp
      have hlt : r.succ.1 < n + 2 := by simp; omega
      simp only [hFace, dif_pos hq0, dif_pos hr0, dif_neg hne, dif_pos hlt]
      have harg1 : (fun j : Fin n => a j.succ.succ) =
          (fun j : Fin n => faceMul ⟨r.succ.1 - 1, by omega⟩ a j.succ) := by
        funext j
        rw [faceMul_gt _ _ _ (by simp [hr0])]
        rfl
      have hhead : faceMul ⟨r.succ.1 - 1, by omega⟩ a 0 = a 0 * a (Fin.succ 0) := by
        rw [faceMul_eq _ _ _ (by simp [hr0])]
        congr 1
        · congr 1; apply Fin.ext; simp [hr0]
        · congr 1; apply Fin.ext; simp [hr0]
      rw [hhead, ← harg1, mul_assoc]
    · by_cases hrlt : r.1 < n + 1
      · have hne : r.succ.1 ≠ 0 := by simp
        have hlt' : r.succ.1 < n + 2 := by simp; omega
        simp only [hFace, dif_pos hq0, dif_neg hr0, dif_pos hrlt, dif_neg hne, dif_pos hlt']
        have hhead : faceMul ⟨r.succ.1 - 1, by omega⟩ a 0 = a 0 := by
          rw [faceMul_lt _ _ _ (by dsimp; omega)]
          rfl
        have harg : faceMul ⟨r.1 - 1, by omega⟩ (fun j => a j.succ) =
            fun j => faceMul ⟨r.succ.1 - 1, by omega⟩ a j.succ := by
          funext j
          by_cases hj1 : j.1 < r.1 - 1
          · rw [faceMul_lt _ _ _ hj1, faceMul_lt _ _ _ (by simp; omega)]
            rfl
          · by_cases hj2 : j.1 = r.1 - 1
            · rw [faceMul_eq _ _ _ hj2, faceMul_eq _ _ _ (by simp; omega)]
              congr 1
              · congr 1; apply Fin.ext; simp; omega
              · congr 1; apply Fin.ext; simp; omega
            · rw [faceMul_gt _ _ _ (by dsimp; omega), faceMul_gt _ _ _ (by simp; omega)]
              rfl
        rw [hhead, harg]
      · have hne : r.succ.1 ≠ 0 := by simp
        have hnlt' : ¬ r.succ.1 < n + 2 := by simp; omega
        simp only [hFace, dif_pos hq0, dif_neg hr0, dif_neg hrlt, dif_neg hne, dif_neg hnlt']
        have hhead : a (0 : Fin (n + 1)).castSucc = a 0 := rfl
        have hlast : a (Fin.last n).succ = a (Fin.last (n + 1)) := rfl
        have harg : (fun j : Fin n => a j.castSucc.succ) = (fun j : Fin n => a j.succ.castSucc) := rfl
        rw [hhead, hlast, harg, mul_assoc]
  · by_cases hqlt : q.1 < n + 1
    · by_cases hrlt : r.1 < n + 1
      · have hqlt' : q.1 < n + 2 := by omega
        have hr0 : r.1 ≠ 0 := by omega
        have hrsne : r.succ.1 ≠ 0 := by simp
        have hrslt : r.succ.1 < n + 2 := by simp; omega
        simp only [hFace, dif_neg hq0, dif_pos hqlt', dif_neg hr0, dif_pos hrlt,
          dif_neg hrsne, dif_pos hrslt, dif_pos hqlt]
        congr 1
        funext j
        by_cases hj1 : j.1 < q.1 - 1
        · rw [faceMul_lt _ _ _ (by simp; omega), faceMul_lt _ _ _ (by simp; omega),
              faceMul_lt _ _ _ (by simp; omega), faceMul_lt _ _ _ (by simp; omega)]
        · by_cases hj2 : j.1 = q.1 - 1
          · by_cases hqr_eq : q.1 = r.1
            · rw [faceMul_eq _ _ _ (by simp; omega),
                  faceMul_eq _ _ _ (by simp; omega),
                  faceMul_gt _ _ _ (by simp; omega),
                  faceMul_eq _ _ _ (by simp; omega),
                  faceMul_lt _ _ _ (by simp; omega),
                  faceMul_eq _ _ _ (by simp; omega),
                  mul_assoc]
              congr 1
              congr 1
              · congr 1; apply Fin.ext; simp; omega
              · congr 1; apply Fin.ext; simp; omega
            · rw [faceMul_lt _ _ _ (by simp; omega),
                  faceMul_eq _ _ _ (by simp; omega),
                  faceMul_eq _ _ _ (by simp; omega),
                  faceMul_lt _ _ _ (by simp; omega),
                  faceMul_lt _ _ _ (by simp; omega)]
          · by_cases hj3 : j.1 < r.1 - 1
            · rw [faceMul_lt _ _ _ (by simp; omega),
                  faceMul_gt _ _ _ (by simp; omega),
                  faceMul_gt _ _ _ (by simp; omega),
                  faceMul_lt _ _ _ (by simp; omega)]
            · by_cases hj4 : j.1 = r.1 - 1
              · rw [faceMul_eq _ _ _ (by simp; omega),
                    faceMul_gt _ _ _ (by simp; omega),
                    faceMul_gt _ _ _ (by simp; omega),
                    faceMul_gt _ _ _ (by simp; omega),
                    faceMul_eq _ _ _ (by simp; omega)]
                congr 1
                · congr 1; apply Fin.ext; simp; omega
                · congr 1; apply Fin.ext; simp; omega
              · rw [faceMul_gt _ _ _ (by simp; omega),
                    faceMul_gt _ _ _ (by simp; omega),
                    faceMul_gt _ _ _ (by simp; omega),
                    faceMul_gt _ _ _ (by simp; omega)]
      · have hqlt' : q.1 < n + 2 := by omega
        have hr0 : r.1 ≠ 0 := by omega
        have hrsne : r.succ.1 ≠ 0 := by simp
        have hrsnlt : ¬ r.succ.1 < n + 2 := by simp; omega
        simp only [hFace, dif_neg hq0, dif_pos hqlt', dif_neg hr0, dif_neg hrlt,
          dif_neg hrsne, dif_neg hrsnlt, dif_pos hqlt]
        have hlast : faceMul ⟨q.1 - 1, by omega⟩ a (Fin.last n) = a (Fin.last (n + 1)) := by
          rw [faceMul_gt _ _ _ (by simp; omega)]
          rfl
        have harg : (fun j : Fin n => faceMul ⟨q.1 - 1, by omega⟩ a j.castSucc) =
            faceMul ⟨q.1 - 1, by omega⟩ (fun j : Fin (n + 1) => a j.castSucc) := by
          funext j
          by_cases hj1 : j.1 < q.1 - 1
          · rw [faceMul_lt _ _ _ (by simp; omega), faceMul_lt _ _ _ hj1]
            rfl
          · by_cases hj2 : j.1 = q.1 - 1
            · rw [faceMul_eq _ _ _ (by simp; omega), faceMul_eq _ _ _ hj2]
              rfl
            · rw [faceMul_gt _ _ _ (by simp; omega), faceMul_gt _ _ _ (by dsimp; omega)]
              rfl
        rw [hlast, harg]
    · have hqeq : q.1 = n + 1 := by omega
      have hreq : r.1 = n + 1 := by omega
      have hqlt' : q.1 < n + 2 := by omega
      have hr0 : r.1 ≠ 0 := by omega
      have hrnlt : ¬ r.1 < n + 1 := by omega
      have hrsne : r.succ.1 ≠ 0 := by simp
      have hrsnlt : ¬ r.succ.1 < n + 2 := by simp; omega
      simp only [hFace, dif_neg hq0, dif_pos hqlt', dif_neg hr0, dif_neg hrnlt,
        dif_neg hrsne, dif_neg hrsnlt, dif_neg hqlt]
      have hlast : faceMul ⟨q.1 - 1, by omega⟩ a (Fin.last n) =
          a (Fin.last n).castSucc * a (Fin.last (n + 1)) := by
        rw [faceMul_eq _ _ _ (by simp; omega)]
        congr 1
        · congr 1; apply Fin.ext; simp; omega
        · congr 1; apply Fin.ext; simp; omega
      have harg : (fun j : Fin n => faceMul ⟨q.1 - 1, by omega⟩ a j.castSucc) =
          (fun j : Fin n => a j.castSucc.castSucc) := by
        funext j
        rw [faceMul_lt _ _ _ (by simp; omega)]
        rfl
      rw [hlast, harg, mul_assoc]

private theorem hochschildDiff_sq (A : Type) [Ring A] (n : Nat) (f : (Fin n → A) → A) :
    hochschildDiff (n + 1) (hochschildDiff n f) = 0 := by
  funext a
  change hochschildDiff (n + 1) (hochschildDiff n f) a = 0
  rw [hochschildDiff_eq_sum_hFace]
  have hlin : ∀ q : Fin (n + 3),
      hFace (n + 1) q (hochschildDiff n f) a =
      ∑ r : Fin (n + 2), ((-1 : Int) ^ r.1) • hFace (n + 1) q (hFace n r f) a := by
    intro q
    by_cases h0 : q.1 = 0
    · simp only [hFace, dif_pos h0, hochschildDiff_eq_sum_hFace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_smul_comm]
    · by_cases hlt : q.1 < n + 2
      · simp only [hFace, dif_neg h0, dif_pos hlt, hochschildDiff_eq_sum_hFace]
      · simp only [hFace, dif_neg h0, dif_neg hlt, hochschildDiff_eq_sum_hFace, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_mul_assoc]
  have hexp :
      (∑ q : Fin (n + 3), ((-1 : Int) ^ q.1) • hFace (n + 1) q (hochschildDiff n f) a) =
      ∑ x : Fin (n + 3) × Fin (n + 2),
        ((-1 : Int) ^ (x.1.1 + x.2.1)) • hFace (n + 1) x.1 (hFace n x.2 f) a := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hlin q, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hexp]
  let term : Fin (n + 3) × Fin (n + 2) → A := fun x =>
    ((-1 : Int) ^ (x.1.1 + x.2.1)) • hFace (n + 1) x.1 (hFace n x.2 f) a
  change ∑ x : Fin (n + 3) × Fin (n + 2), term x = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin (n + 3) × Fin (n + 2) => x.1.1 ≤ x.2.1)]
  have hbij :
      (∑ x ∈ Finset.univ.filter (fun x : Fin (n + 3) × Fin (n + 2) => ¬ x.1.1 ≤ x.2.1), term x) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 3) × Fin (n + 2) => x.1.1 ≤ x.2.1), -term x := by
    refine Finset.sum_bij
      (fun x hx => (x.2.castSucc, ⟨x.1.1 - 1, by
        have hlt : x.2.1 < x.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
        omega⟩))
      ?_ ?_ ?_ ?_
    · intro x hx
      have hlt : x.2.1 < x.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hlt₁ : x₁.2.1 < x₁.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx₁).2
      have hlt₂ : x₂.2.1 < x₂.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx₂).2
      have h1 : x₁.2.1 = x₂.2.1 := congrArg (fun y => y.1.1) heq
      have h2 : x₁.1.1 - 1 = x₂.1.1 - 1 := congrArg (fun y => y.2.1) heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h1)
    · intro y hy
      have hle : y.1.1 ≤ y.2.1 := (Finset.mem_filter.mp hy).2
      refine ⟨(y.2.succ, ⟨y.1.1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        omega
      · exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp))
    · intro x hx
      have hlt : x.2.1 < x.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
      let q : Fin (n + 3) := x.2.castSucc
      let r : Fin (n + 2) := ⟨x.1.1 - 1, by omega⟩
      have hqr : q.1 ≤ r.1 := by simp [q, r]; omega
      have hxr : r.succ = x.1 := Fin.ext (by simp [r]; omega)
      have hxq : (⟨q.1, by omega⟩ : Fin (n + 2)) = x.2 := Fin.ext rfl
      have hfc : hFace (n + 1) x.1 (hFace n x.2 f) a = hFace (n + 1) q (hFace n r f) a := by
        rw [hFace_comm n q r hqr f a, hxr, hxq]
      change term x = -term (q, r)
      simp only [term]
      rw [hfc]
      have hpow : x.1.1 + x.2.1 = (q.1 + r.1) + 1 := by simp [q, r]; omega
      rw [hpow, pow_succ, mul_neg_one, neg_smul]
  rw [hbij, ← Finset.sum_add_distrib]
  simp

/-! ### Part 2: Low-degree cohomology identifications `HH^0` and `HH^1` -/

private theorem hh0_eq_center (A : Type) [Ring A] (f : (Fin 0 → A) → A) :
    hochschildDiff 0 f = 0 ↔ ∀ a : A, a * f Fin.elim0 = f Fin.elim0 * a := by
  constructor
  · intro h a
    have ha : hochschildDiff 0 f (fun _ => a) = 0 := by rw [h]; rfl
    simp only [hochschildDiff, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add,
      pow_one, neg_one_zsmul] at ha
    have he0 : (fun j : Fin 0 => a) = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [he0] at ha
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using ha)
  · intro h
    funext x
    change hochschildDiff 0 f x = 0
    simp only [hochschildDiff, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add,
      pow_one, neg_one_zsmul]
    have he1 : (fun j : Fin 0 => x j.succ) = Fin.elim0 := funext fun j => Fin.elim0 j
    have he2 : (fun j : Fin 0 => x j.castSucc) = Fin.elim0 := funext fun j => Fin.elim0 j
    have hl : x (Fin.last 0) = x 0 := rfl
    rw [he1, he2, hl, h (x 0), add_neg_cancel]

private theorem hh1_eq_der_mod_innder (A : Type) [Ring A] (f : (Fin 1 → A) → A) :
    (hochschildDiff 1 f = 0 ↔
      ∀ a b : A, f (fun _ => a * b) = a * f (fun _ => b) + f (fun _ => a) * b) ∧
    ((∃ g : (Fin 0 → A) → A, hochschildDiff 0 g = f) ↔
      ∃ z : A, ∀ a : A, f (fun _ => a) = a * z - z * a) := by
  constructor
  · constructor
    · intro h a b
      let x : Fin 2 → A := fun i => if i.1 = 0 then a else b
      have hx : hochschildDiff 1 f x = 0 := by rw [h]; rfl
      simp only [hochschildDiff, Fin.sum_univ_one] at hx
      have h1 : (fun j : Fin 1 => x j.succ) = fun _ => b := by
        funext j; simp [x, Fin.eq_zero j]
      have h2 : (fun j : Fin 1 => x j.castSucc) = fun _ => a := by
        funext j; simp [x, Fin.eq_zero j]
      have h3 : faceMul (0 : Fin 1) x = fun _ => a * b := by
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        simp [faceMul, x]
      have hx0 : x 0 = a := rfl
      have hx1 : x (Fin.last 1) = b := rfl
      rw [h1, h2, h3, hx0, hx1] at hx
      have hsimp : a * f (fun _ => b) + -(f (fun _ => a * b)) + f (fun _ => a) * b = 0 := by
        simpa using hx
      have hsub : a * f (fun _ => b) + f (fun _ => a) * b - f (fun _ => a * b) = 0 := by
        rw [sub_eq_add_neg, add_right_comm]
        exact hsimp
      exact (sub_eq_zero.mp hsub).symm
    · intro hder
      funext x
      change hochschildDiff 1 f x = 0
      simp only [hochschildDiff, Fin.sum_univ_one]
      have h1 : (fun j : Fin 1 => x j.succ) = fun _ => x 1 := by
        funext j; rw [Fin.eq_zero j]; rfl
      have h2 : (fun j : Fin 1 => x j.castSucc) = fun _ => x 0 := by
        funext j; rw [Fin.eq_zero j]; rfl
      have h3 : faceMul (0 : Fin 1) x = fun _ => x 0 * x 1 := by
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        simp [faceMul]
      have hl : x (Fin.last 1) = x 1 := rfl
      rw [h1, h2, h3, hl, hder (x 0) (x 1)]
      simp
  · constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g Fin.elim0, fun a => ?_⟩
      simp only [hochschildDiff, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add,
        pow_one, neg_one_zsmul]
      have he : (fun j : Fin 0 => a) = Fin.elim0 := funext fun j => Fin.elim0 j
      rw [he, sub_eq_add_neg]
    · rintro ⟨z, hz⟩
      refine ⟨fun _ => z, ?_⟩
      funext x
      have hx : x = fun _ => x 0 := funext fun j => by rw [Fin.eq_zero j]
      rw [hx, hz (x 0)]
      simp [hochschildDiff, sub_eq_add_neg]

/-! ### Part 3: Exact identification `Z(A) ≃ NatEndIdMod A` -/

private theorem natEndIdMod_eq_center (A : Type) [Ring A] (η : NatEndIdMod A) :
    ∃! z : A, (∀ a : A, a * z = z * a) ∧
      ∀ (M : Type) [AddCommGroup M] [Module A M] (m : M), η.app M m = z • m := by
  let z : A := η.app A 1
  have hact : ∀ (M : Type) [AddCommGroup M] [Module A M] (m : M), η.app M m = z • m := by
    intro M _ _ m
    let ev : A →ₗ[A] M :=
      { toFun := fun a => a • m
        map_add' := fun a b => add_smul a b m
        map_smul' := fun r a => mul_smul r a m }
    have hnat := η.natural A M ev 1
    simpa [ev, z] using hnat
  have hcent : ∀ a : A, a * z = z * a := by
    intro a
    let r_a : A →ₗ[A] A :=
      { toFun := fun x => x * a
        map_add' := fun x y => add_mul x y a
        map_smul' := fun r x => mul_assoc r x a }
    have hnat := η.natural A A r_a 1
    have hlin := (η.app A).map_smul a (1 : A)
    simp only [r_a, LinearMap.coe_mk, AddHom.coe_mk, one_mul, smul_eq_mul, mul_one] at hnat hlin
    exact hlin.symm.trans hnat
  refine ⟨z, ⟨hcent, hact⟩, ?_⟩
  rintro z' ⟨_, hact'⟩
  have h1 := hact' A 1
  simp only [smul_eq_mul, mul_one] at h1
  exact h1.symm

/-! ### Part 4: Exact identification `Z(A) ≃ NatEndIdCh A` via sphere-disk complexes -/

private abbrev sphereComplex (A : Type) [Ring A] (n : Nat) : NonnegChainComplex A where
  obj m := PLift (m = n) → A
  addCommGroup _ := Pi.addCommGroup
  module _ := Pi.module _ _ _
  d _ := 0
  d_comp_d _ _ := rfl

private abbrev diskComplex (A : Type) [Ring A] (n : Nat) : NonnegChainComplex A where
  obj m := PLift (m = n + 1 ∨ m = n) → A
  addCommGroup _ := Pi.addCommGroup
  module _ := Pi.module _ _ _
  d k :=
    { toFun := fun f _ => if hk : k = n then f ⟨Or.inl (by omega)⟩ else 0
      map_add' := fun f g => by
        funext _
        split_ifs
        · rfl
        · simp
      map_smul' := fun r f => by
        funext _
        split_ifs
        · rfl
        · simp }
  d_comp_d k x := by
    funext _
    change (if hk : k = n then (if hk' : k + 1 = n then x ⟨Or.inl (by omega)⟩ else 0) else 0) = 0
    split_ifs <;> try rfl
    omega

private def sphereToDisk (A : Type) [Ring A] (n : Nat) :
    ChainMap (sphereComplex A n) (diskComplex A n) where
  f m :=
    { toFun := fun g _ => if hm : m = n then g ⟨hm⟩ else 0
      map_add' := fun g₁ g₂ => by
        funext _; split_ifs <;> simp
      map_smul' := fun r g => by
        funext _; split_ifs <;> simp }
  comm k x := by
    funext _
    simp only [sphereComplex, diskComplex, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Pi.zero_apply]
    split_ifs <;> try rfl
    omega

private def diskToSphere (A : Type) [Ring A] (n : Nat) :
    ChainMap (diskComplex A n) (sphereComplex A (n + 1)) where
  f m :=
    { toFun := fun g hm => g ⟨Or.inl hm.down⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm k x := by
    funext hm
    simp only [diskComplex, sphereComplex, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Pi.zero_apply]
    split_ifs with hk
    · exfalso; exact Nat.succ_ne_self n (hm.down.symm.trans hk)
    · rfl

private def sphereRightMul (A : Type) [Ring A] (n : Nat) (a : A) :
    ChainMap (sphereComplex A n) (sphereComplex A n) where
  f _ :=
    { toFun := fun g hm => g hm * a
      map_add' := fun _ _ => funext fun _ => add_mul _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_assoc _ _ _ }
  comm _ _ := by
    funext _
    simp [sphereComplex]

private def sphereZeroMap {A : Type} [Ring A] (X : NonnegChainComplex A) (x : X.obj 0) :
    ChainMap (sphereComplex A 0) X where
  f m :=
    { toFun := fun g =>
        match m, g with
        | 0, g => g ⟨rfl⟩ • x
        | _ + 1, _ => 0
      map_add' := fun g₁ g₂ => by
        cases m with
        | zero => exact add_smul (g₁ ⟨rfl⟩) (g₂ ⟨rfl⟩) x
        | succ _ => simp
      map_smul' := fun r g => by
        cases m with
        | zero => exact mul_smul r (g ⟨rfl⟩) x
        | succ _ => simp }
  comm k _ := by
    cases k <;> simp [sphereComplex]

private def diskMap {A : Type} [Ring A] (X : NonnegChainComplex A) (n : Nat)
    (x : X.obj (n + 1)) : ChainMap (diskComplex A n) X where
  f m :=
    { toFun := fun g =>
        if h1 : m = n + 1 then
          h1 ▸ (g ⟨Or.inl h1⟩ • x)
        else if h0 : m = n then
          h0 ▸ (g ⟨Or.inr h0⟩ • X.d n x)
        else 0
      map_add' := fun g₁ g₂ => by
        split_ifs with h1 h0
        · subst h1; exact add_smul (g₁ ⟨Or.inl rfl⟩) (g₂ ⟨Or.inl rfl⟩) x
        · cases h0; exact add_smul (g₁ ⟨Or.inr rfl⟩) (g₂ ⟨Or.inr rfl⟩) (X.d n x)
        · simp
      map_smul' := fun r g => by
        split_ifs with h1 h0
        · subst h1; exact mul_smul r (g ⟨Or.inl rfl⟩) x
        · cases h0; exact mul_smul r (g ⟨Or.inr rfl⟩) (X.d n x)
        · simp }
  comm k g := by
    by_cases hkn : k = n
    · subst hkn
      have hne1 : ¬ (k = k + 1) := by omega
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, dif_neg hne1]
      exact (LinearMap.map_smul (X.d k) (g ⟨Or.inl rfl⟩) x).symm
    · by_cases hkn1 : k + 1 = n
      · subst hkn1
        have hne1 : ¬ (k = k + 1 + 1) := by omega
        have hne2 : ¬ (k + 1 = k + 1 + 1) := by omega
        simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_neg hkn, dif_neg hne1,
          dif_neg hne2, ↓reduceDIte]
        rw [LinearMap.map_smul, X.d_comp_d k x]
        change (0 : X.obj k) = g ⟨Or.inr rfl⟩ • (0 : X.obj k)
        simp
      · by_cases hkn2 : k = n + 1
        · subst hkn2
          have hne3 : ¬ (n + 1 + 1 = n + 1) := by omega
          have hne4 : ¬ (n + 1 + 1 = n) := by omega
          have hne5 : ¬ (n + 1 = n) := by omega
          simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte,
            dif_neg hne3, dif_neg hne4, dif_neg hne5, zero_smul]
          exact (map_zero (X.d (n + 1))).symm
        · have hne3 : ¬ (k + 1 = n + 1) := by omega
          simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_neg hkn, dif_neg hkn1,
            dif_neg hkn2, dif_neg hne3]
          exact (map_zero (X.d k)).symm

private def sphereUnit (A : Type) [Ring A] (n : Nat) : (sphereComplex A n).obj n :=
  fun _ => 1

private def diskUnit (A : Type) [Ring A] (n : Nat) : (diskComplex A n).obj (n + 1) :=
  fun _ => 1

private def diskLowUnit (A : Type) [Ring A] (n : Nat) : (diskComplex A n).obj n :=
  fun _ => 1

private theorem natEndIdCh_eq_center (A : Type) [Ring A] (Θ : NatEndIdCh A) :
    ∃! z : A, (∀ a : A, a * z = z * a) ∧
      ∀ (X : NonnegChainComplex A) (n : Nat) (x : X.obj n), (Θ.app X).f n x = z • x := by
  let z : A := (Θ.app (sphereComplex A 0)).f 0 (sphereUnit A 0) ⟨rfl⟩
  have hcent : ∀ a : A, a * z = z * a := by
    intro a
    have hnat := congrFun (Θ.natural (sphereComplex A 0) (sphereComplex A 0)
      (sphereRightMul A 0 a) 0 (sphereUnit A 0)) ⟨rfl⟩
    have hlin := congrFun (((Θ.app (sphereComplex A 0)).f 0).map_smul a (sphereUnit A 0)) ⟨rfl⟩
    have hsmul : (a • sphereUnit A 0) = (sphereRightMul A 0 a).f 0 (sphereUnit A 0) := by
      funext _; simp [sphereUnit, sphereRightMul]
    rw [hsmul] at hlin
    exact hlin.symm.trans hnat
  have hsphere : ∀ n : Nat,
      (Θ.app (sphereComplex A n)).f n (sphereUnit A n) ⟨rfl⟩ = z ∧
      (Θ.app (diskComplex A n)).f (n + 1) (diskUnit A n) ⟨Or.inl rfl⟩ = z := by
    intro n
    induction n with
    | zero =>
      have hι := congrFun (Θ.natural (sphereComplex A 0) (diskComplex A 0)
        (sphereToDisk A 0) 0 (sphereUnit A 0)) ⟨Or.inr rfl⟩
      have hι1 : (sphereToDisk A 0).f 0 (sphereUnit A 0) = diskLowUnit A 0 := by
        funext _; simp [sphereToDisk, sphereUnit, diskLowUnit]
      rw [hι1] at hι
      have hcomm := congrFun ((Θ.app (diskComplex A 0)).comm 0 (diskUnit A 0)) ⟨Or.inr rfl⟩
      have hd1 : (diskComplex A 0).d 0 (diskUnit A 0) = diskLowUnit A 0 := by
        funext _; simp [diskComplex, diskUnit, diskLowUnit]
      rw [hd1] at hcomm
      have hι' : (Θ.app (diskComplex A 0)).f 0 (diskLowUnit A 0) ⟨Or.inr rfl⟩ = z := by
        simpa [sphereToDisk, z] using hι
      have hcomm' : (Θ.app (diskComplex A 0)).f 0 (diskLowUnit A 0) ⟨Or.inr rfl⟩ =
          (Θ.app (diskComplex A 0)).f 1 (diskUnit A 0) ⟨Or.inl rfl⟩ := by
        simpa [diskComplex] using hcomm
      exact ⟨rfl, hcomm'.symm.trans hι'⟩
    | succ k ih =>
      have hπ := congrFun (Θ.natural (diskComplex A k) (sphereComplex A (k + 1))
        (diskToSphere A k) (k + 1) (diskUnit A k)) ⟨rfl⟩
      have hπ1 : (diskToSphere A k).f (k + 1) (diskUnit A k) = sphereUnit A (k + 1) := rfl
      rw [hπ1] at hπ
      have hs : (Θ.app (sphereComplex A (k + 1))).f (k + 1) (sphereUnit A (k + 1)) ⟨rfl⟩ = z :=
        hπ.trans ih.2
      have hι := congrFun (Θ.natural (sphereComplex A (k + 1)) (diskComplex A (k + 1))
        (sphereToDisk A (k + 1)) (k + 1) (sphereUnit A (k + 1))) ⟨Or.inr rfl⟩
      have hι1 : (sphereToDisk A (k + 1)).f (k + 1) (sphereUnit A (k + 1)) =
          diskLowUnit A (k + 1) := by
        funext _; simp [sphereToDisk, sphereUnit, diskLowUnit]
      rw [hι1] at hι
      have hcomm := congrFun ((Θ.app (diskComplex A (k + 1))).comm (k + 1) (diskUnit A (k + 1)))
        ⟨Or.inr rfl⟩
      have hd1 : (diskComplex A (k + 1)).d (k + 1) (diskUnit A (k + 1)) =
          diskLowUnit A (k + 1) := by
        funext _; simp [diskComplex, diskUnit, diskLowUnit]
      rw [hd1] at hcomm
      have hι' : (Θ.app (diskComplex A (k + 1))).f (k + 1) (diskLowUnit A (k + 1)) ⟨Or.inr rfl⟩ =
          z := by
        have htmp :
            (Θ.app (diskComplex A (k + 1))).f (k + 1) (diskLowUnit A (k + 1)) ⟨Or.inr rfl⟩ =
            (Θ.app (sphereComplex A (k + 1))).f (k + 1) (sphereUnit A (k + 1)) ⟨rfl⟩ := by
          simpa [sphereToDisk] using hι
        exact htmp.trans hs
      have hcomm' :
          (Θ.app (diskComplex A (k + 1))).f (k + 1) (diskLowUnit A (k + 1)) ⟨Or.inr rfl⟩ =
          (Θ.app (diskComplex A (k + 1))).f (k + 2) (diskUnit A (k + 1)) ⟨Or.inl rfl⟩ := by
        simpa [diskComplex] using hcomm
      exact ⟨hs, hcomm'.symm.trans hι'⟩
  have hact : ∀ (X : NonnegChainComplex A) (n : Nat) (x : X.obj n),
      (Θ.app X).f n x = z • x := by
    intro X n x
    cases n with
    | zero =>
      have hnat := Θ.natural (sphereComplex A 0) X (sphereZeroMap X x) 0 (sphereUnit A 0)
      have h1 : (sphereZeroMap X x).f 0 (sphereUnit A 0) = x := by
        simp [sphereZeroMap, sphereUnit]
      rw [h1] at hnat
      simpa [sphereZeroMap, z] using hnat
    | succ k =>
      have hnat := Θ.natural (diskComplex A k) X (diskMap X k x) (k + 1) (diskUnit A k)
      have h1 : (diskMap X k x).f (k + 1) (diskUnit A k) = x := by
        simp [diskMap, diskUnit]
      rw [h1] at hnat
      have h2 : (diskMap X k x).f (k + 1) ((Θ.app (diskComplex A k)).f (k + 1) (diskUnit A k)) =
          ((Θ.app (diskComplex A k)).f (k + 1) (diskUnit A k) ⟨Or.inl rfl⟩) • x := by
        simp [diskMap]
      rw [h2, (hsphere k).2] at hnat
      exact hnat
  refine ⟨z, ⟨hcent, hact⟩, ?_⟩
  rintro z' ⟨_, hact'⟩
  have h1 := congrFun (hact' (sphereComplex A 0) 0 (sphereUnit A 0)) ⟨rfl⟩
  simp only [Pi.smul_apply, sphereUnit, smul_eq_mul, mul_one] at h1
  exact h1.symm

/-! ### Part 5: Non-commutative Morita witness `HH^0(M_2(k)) ≃ k` -/

private theorem matrix2_center_scalar (k : Type) [CommRing k]
    (Z : Matrix (Fin 2) (Fin 2) k) (hZ : ∀ M : Matrix (Fin 2) (Fin 2) k, M * Z = Z * M) :
    Z = Z 0 0 • (1 : Matrix (Fin 2) (Fin 2) k) := by
  let E00 : Matrix (Fin 2) (Fin 2) k := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let E01 : Matrix (Fin 2) (Fin 2) k := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  have h00_01 : (E00 * Z) 0 1 = (Z * E00) 0 1 := congrFun (congrFun (hZ E00) 0) 1
  have h00_10 : (E00 * Z) 1 0 = (Z * E00) 1 0 := congrFun (congrFun (hZ E00) 1) 0
  have h01_01 : (E01 * Z) 0 1 = (Z * E01) 0 1 := congrFun (congrFun (hZ E01) 0) 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00_01 h00_10 h01_01
  have hZ01 : Z 0 1 = 0 := by simpa [E00] using h00_01
  have hZ10 : Z 1 0 = 0 := by simpa [E00] using h00_10.symm
  have hZ11 : Z 1 1 = Z 0 0 := by simpa [E01] using h01_01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hZ01, hZ10, hZ11]

private theorem morita_matrix2_natEndIdCh (k : Type) [CommRing k]
    (Θ : NatEndIdCh (Matrix (Fin 2) (Fin 2) k)) :
    ∃! c : k,
      ∀ (X : NonnegChainComplex (Matrix (Fin 2) (Fin 2) k)) (n : Nat) (x : X.obj n),
        (Θ.app X).f n x = (c • (1 : Matrix (Fin 2) (Fin 2) k)) • x := by
  rcases natEndIdCh_eq_center (Matrix (Fin 2) (Fin 2) k) Θ with ⟨Z, ⟨hZcent, hZact⟩, hZuniq⟩
  have hZsc : Z = Z 0 0 • (1 : Matrix (Fin 2) (Fin 2) k) :=
    matrix2_center_scalar k Z hZcent
  refine ⟨Z 0 0, ?_, ?_⟩
  · intro X n x
    rw [← hZsc]
    exact hZact X n x
  · intro c hc
    have hcent : ∀ M : Matrix (Fin 2) (Fin 2) k,
        M * (c • (1 : Matrix (Fin 2) (Fin 2) k)) =
        (c • (1 : Matrix (Fin 2) (Fin 2) k)) * M := by
      intro M
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    have hEq : c • (1 : Matrix (Fin 2) (Fin 2) k) = Z := hZuniq _ ⟨hcent, hc⟩
    have h00 := congrFun (congrFun hEq 0) 0
    simpa [Matrix.one_apply] using h00

end OMA.P_mo_293603

theorem OMA.solution : type_of% @OMA.S_mo_293603.main :=
  ⟨OMA.P_mo_293603.hochschildDiff_sq,
   OMA.P_mo_293603.hh0_eq_center,
   OMA.P_mo_293603.hh1_eq_der_mod_innder,
   OMA.P_mo_293603.natEndIdMod_eq_center,
   OMA.P_mo_293603.natEndIdCh_eq_center,
   OMA.P_mo_293603.morita_matrix2_natEndIdCh⟩
