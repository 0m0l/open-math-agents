import OMAStatements.S_mo_229100
import Mathlib

namespace HankelProof

variable {K : Type} [CommRing K] {n : ℕ}

lemma foldSum (f : Fin n → K) :
    (List.finRange n).foldl (fun x i => x + f i) 0 = ∑ i, f i := by
  have h : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [← h, List.sum_toFinset f (List.nodup_finRange n), List.sum_eq_foldl,
    List.foldl_map]

def unitAt (p q i j : Fin n) : K :=
  if i = p then (if j = q then 1 else 0) else 0

lemma evaluate (f : Fin n → Fin n → K) (p q r t : Fin n) :
    (∑ i, ∑ j, f i j * (unitAt p q i j - unitAt r t i j)) = f p q - f r t := by
  simp [mul_sub, Finset.sum_sub_distrib, unitAt, mul_ite]

lemma hankel (b : Fin n → Fin n → K) :
    (∀ a : Fin n → Fin n → K,
      (∀ s : ℕ, (∑ i, ∑ j, if i.val + j.val = s then a i j else 0) = 0) →
      (∑ i, ∑ j, b i j * a i j) = 0) ↔
    ∃ c : ℕ → K, ∀ i j, b i j = c (i.val + j.val) := by
  classical
  constructor
  · intro h
    have same (p q r t : Fin n) (e : p.val + q.val = r.val + t.val) :
        b p q = b r t := by
      apply sub_eq_zero.mp
      rw [← evaluate b p q r t]
      apply h (fun i j => unitAt p q i j - unitAt r t i j)
      intro s
      simpa only [ite_mul, one_mul, zero_mul, e, sub_self] using
        evaluate (fun i j => if i.val + j.val = s then (1 : K) else 0) p q r t
    have ex (s : ℕ) : ∃ v : K, ∀ i j, i.val + j.val = s → b i j = v := by
      by_cases hs : ∃ p q : Fin n, p.val + q.val = s
      · obtain ⟨p, q, hp⟩ := hs
        exact ⟨b p q, fun i j hij => same i j p q (hij.trans hp.symm)⟩
      · exact ⟨0, fun i j hij => (hs ⟨i, j, hij⟩).elim⟩
    choose c hc using ex
    exact ⟨c, fun i j => hc _ i j rfl⟩
  · rintro ⟨c, hc⟩ a ha
    calc
      _ = ∑ i, ∑ j, ∑ s ∈ Finset.range (n+n),
          c s * (if i.val + j.val = s then a i j else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        have lt : i.val + j.val < n+n := by omega
        simp [mul_ite, lt, hc]
      _ = ∑ s ∈ Finset.range (n+n), c s *
          (∑ i, ∑ j, if i.val + j.val = s then a i j else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.range (n+n))]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = 0 := by simp [ha]

end HankelProof

open HankelProof

theorem OMA.solution : type_of% @OMA.S_mo_229100.main := by
  constructor
  · intro K inst d b
    dsimp only
    simp only [foldSum]
    exact hankel b
  intro K inst Mat2 zeroM idM addM negM smulM mulM powM Y0 Y1 Y2 InB
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp [mulM, addM, Y0, Y1, Y2, zeroM]
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    change a + d = 0 at h
    refine ⟨a, -b, c, ?_⟩
    simp [addM, smulM, Y0, Y1, Y2, eq_neg_of_add_eq_zero_right h]
  · intro m
    have hp : powM Y1 m = idM ∨ powM Y1 m = Y1 := by
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        change mulM (powM Y1 m) Y1 = idM ∨ mulM (powM Y1 m) Y1 = Y1
        rcases ih with h | h <;> rw [h] <;> simp [mulM, idM, Y1]
    rintro ⟨⟨a, b⟩, c, d⟩
    rcases hp with h | h
    · refine ⟨-a, -b, c, -d, ?_⟩
      rw [h]
      simp [addM, smulM, mulM, Y0, Y1, Y2, idM]
    · refine ⟨-a, b, c, d, ?_⟩
      rw [h]
      simp [addM, smulM, mulM, Y0, Y1, Y2]
  · intro z w
    constructor
    · simp [z, w, mulM, addM, negM, idM, Y0, Y1, Y2]
    intro ht n
    rintro ⟨⟨a, b⟩, c, d⟩ h
    have comm :
        (mulM ((a,b),(c,d)) Y0 = mulM Y0 ((a,b),(c,d)) ∧
         mulM ((a,b),(c,d)) Y1 = mulM Y1 ((a,b),(c,d)) ∧
         mulM ((a,b),(c,d)) Y2 = mulM Y2 ((a,b),(c,d))) ↔
        b = 0 ∧ c = 0 ∧ d = a := by
      simp [mulM, Y0, Y1, Y2]
      grind
    rw [comm]
    have scalar : (b = 0 ∧ c = 0 ∧ d = a) ↔
        ∃ x : K, ((a,b),(c,d)) = smulM x idM := by
      simp [smulM, idM]
      grind
    match n with
    | 0 => exact scalar
    | 1 =>
      change a + d = 0 at h
      change (b = 0 ∧ c = 0 ∧ d = a) ↔ ((a,b),(c,d)) = zeroM
      simp [zeroM]
      grind
    | _ + 2 => exact scalar
