import OMAStatements.S_mo_229100
import Mathlib

lemma W15k_foldl {K α : Type} [AddCommMonoid K] (f : α → K) (l : List α) (a : K) :
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih => rw [List.foldl_cons, ih]; simp [add_assoc]

lemma W15k_fin {K : Type} [AddCommMonoid K] (n : ℕ) (f : Fin n → K) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i, f i := by
  rw [W15k_foldl, zero_add, Fin.sum_univ_def]

lemma W15k_e {K : Type} [CommRing K] {n : ℕ} (i j : Fin n) (G : Fin n → Fin n → K) :
    ∑ k, ∑ l, G k l * (if k = i ∧ l = j then 1 else 0) = G i j := by
  simp [ite_and]

lemma W15k_p1 {K : Type} [CommRing K] (d : ℕ) (b : Fin (d + 1) → Fin (d + 1) → K) :
    (∀ a : Fin (d + 1) → Fin (d + 1) → K,
        (∀ s : ℕ, ∑ i, ∑ j, (if i.1 + j.1 = s then a i j else 0) = 0) →
        ∑ i, ∑ j, b i j * a i j = 0) ↔
      ∃ c : ℕ → K, ∀ i j : Fin (d + 1), b i j = c (i.1 + j.1) := by
  constructor
  · intro h
    refine ⟨fun s => if hs : s ≤ 2 * d then b ⟨min s d, by omega⟩ ⟨s - min s d, by omega⟩
      else 0, ?_⟩
    intro i j
    have hs : i.1 + j.1 ≤ 2 * d := by omega
    simp only [hs, dif_pos]
    set i' : Fin (d + 1) := ⟨min (i.1 + j.1) d, by omega⟩ with hi'
    set j' : Fin (d + 1) := ⟨i.1 + j.1 - min (i.1 + j.1) d, by omega⟩ with hj'
    have hij : i'.1 + j'.1 = i.1 + j.1 := by simp only [i', j']; omega
    let a : Fin (d + 1) → Fin (d + 1) → K := fun k l =>
      (if k = i ∧ l = j then 1 else 0) - (if k = i' ∧ l = j' then 1 else 0)
    have ha : ∀ s : ℕ, ∑ k, ∑ l, (if k.1 + l.1 = s then a k l else 0) = 0 := by
      intro s
      have e : ∀ k l : Fin (d + 1), (if k.1 + l.1 = s then a k l else 0) =
          (if k.1 + l.1 = s then (1 : K) else 0) * (if k = i ∧ l = j then 1 else 0) -
          (if k.1 + l.1 = s then (1 : K) else 0) * (if k = i' ∧ l = j' then 1 else 0) := by
        intro k l
        simp only [a]
        split_ifs <;> ring
      simp only [e, Finset.sum_sub_distrib]
      rw [W15k_e i j (fun k l => if k.1 + l.1 = s then (1 : K) else 0),
        W15k_e i' j' (fun k l => if k.1 + l.1 = s then (1 : K) else 0)]
      simp only [hij, sub_self]
    have h2 := h a ha
    have e2 : ∑ k, ∑ l, b k l * a k l =
        ∑ k, ∑ l, b k l * (if k = i ∧ l = j then 1 else 0) -
          ∑ k, ∑ l, b k l * (if k = i' ∧ l = j' then 1 else 0) := by
      simp only [a, mul_sub, Finset.sum_sub_distrib]
    rw [e2, W15k_e, W15k_e] at h2
    exact sub_eq_zero.mp h2
  · rintro ⟨c, hc⟩ a ha
    have h1 : ∀ i j : Fin (d + 1), b i j * a i j =
        ∑ s ∈ Finset.range (2 * d + 1), c s * (if i.1 + j.1 = s then a i j else 0) := by
      intro i j
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega)), hc]
    calc ∑ i, ∑ j, b i j * a i j
        = ∑ i, ∑ j, ∑ s ∈ Finset.range (2 * d + 1),
            c s * (if i.1 + j.1 = s then a i j else 0) := by
          simp only [h1]
      _ = ∑ i, ∑ s ∈ Finset.range (2 * d + 1), ∑ j,
            c s * (if i.1 + j.1 = s then a i j else 0) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ s ∈ Finset.range (2 * d + 1), ∑ i, ∑ j,
            c s * (if i.1 + j.1 = s then a i j else 0) := Finset.sum_comm
      _ = ∑ s ∈ Finset.range (2 * d + 1),
            c s * ∑ i, ∑ j, (if i.1 + j.1 = s then a i j else 0) := by
          simp only [Finset.mul_sum]
      _ = 0 := by simp [ha]

theorem OMA.solution : type_of% @OMA.S_mo_229100.main := by
  refine ⟨?_, ?_⟩
  · intro K _ d b
    simp only [W15k_fin]
    exact W15k_p1 d b
  · intro K _ Mat2 zeroM idM addM negM smulM mulM powM Y0 Y1 Y2 InB
    have hpow : ∀ m : ℕ, powM Y1 m = ((1, 0), (0, (-1) ^ m)) := by
      intro m
      induction m with
      | zero => simp [powM, idM]
      | succ k ih =>
        show mulM (powM Y1 k) Y1 = _
        rw [ih]
        simp +zetaDelta only [Prod.mk.injEq]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring
    have hcomm : ∀ M : Mat2, (mulM M Y0 = mulM Y0 M ∧ mulM M Y1 = mulM Y1 M ∧
        mulM M Y2 = mulM Y2 M) ↔ ∃ c : K, M = smulM c idM := by
      rintro ⟨⟨m11, m12⟩, ⟨m21, m22⟩⟩
      simp +zetaDelta only [Prod.mk.injEq, mul_zero, mul_one, zero_mul,
        one_mul, add_zero, zero_add, mul_neg, neg_mul]
      constructor
      · rintro ⟨⟨⟨h1, -⟩, h2, -⟩, -, ⟨-, h3⟩, -, h4⟩
        exact ⟨m11, ⟨rfl, h1⟩, neg_eq_zero.mp h4, h2⟩
      · rintro ⟨c, ⟨rfl, rfl⟩, rfl, rfl⟩
        simp
    refine ⟨?_, ?_, ?_⟩
    · simp [mulM, addM, Y0, Y1, Y2, zeroM]
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨m11, m12⟩, ⟨m21, m22⟩⟩ hM
        simp only [InB] at hM
        refine ⟨m11, -m12, m21, ?_⟩
        simp +zetaDelta only [Prod.mk.injEq]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> first | ring1 | linear_combination hM
      · rintro m ⟨⟨m11, m12⟩, ⟨m21, m22⟩⟩
        have hε : ((-1 : K) ^ m) * ((-1 : K) ^ m) = 1 := by rw [← mul_pow]; simp
        refine ⟨-m11, -((-1) ^ m * m12), m21, -((-1) ^ m * m22), ?_⟩
        rw [hpow]
        simp +zetaDelta only [Prod.mk.injEq]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · ring
        · linear_combination (-m12) * hε
        · ring
        · linear_combination (-m22) * hε
    · intro z w
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp [z, mulM, Y1, idM]
      · simp [w, mulM, addM, negM, Y0, Y1, Y2, idM]
      · simp [z, w, mulM, addM, negM, Y0, Y1, Y2, idM]
      · intro h2 n M hM
        rw [hcomm M]
        rcases n with _ | _ | k
        · exact Iff.rfl
        · show (∃ c, M = smulM c idM) ↔ M = zeroM
          have hM' : M.1.1 + M.2.2 = 0 := hM
          constructor
          · rintro ⟨c, rfl⟩
            have hc : c + c = 0 := by
              have h3 := hM'
              simp only [smulM, idM, mul_one] at h3
              exact h3
            have h4 := h2 c hc
            subst h4
            simp +zetaDelta
          · rintro rfl
            exact ⟨0, by simp +zetaDelta⟩
        · exact Iff.rfl
