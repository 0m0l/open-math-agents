import OMAStatements.S_arxiv_2306_03200
import Mathlib

namespace OMA.P_arxiv_2306_03200

open OMA.S_arxiv_2306_03200

lemma decomp (u : Fin 8 → ℤ) (hu : InE8 u) :
    ∃ (a : Fin 8 → ℤ) (p A : ℤ), (∀ i, u i = 2 * a i + p) ∧ ∑ i, a i = 2 * A := by
  obtain ⟨hpar, hs⟩ := hu
  rcases hpar with he | ho
  · choose a ha using he
    refine ⟨a, 0, (∑ i, a i) / 2, fun i => by rw [ha i]; ring, ?_⟩
    simp only [Fin.sum_univ_eight] at hs ⊢
    rw [ha 0, ha 1, ha 2, ha 3, ha 4, ha 5, ha 6, ha 7] at hs
    omega
  · choose a ha using ho
    refine ⟨a, 1, (∑ i, a i) / 2, fun i => by rw [ha i], ?_⟩
    simp only [Fin.sum_univ_eight] at hs ⊢
    rw [ha 0, ha 1, ha 2, ha 3, ha 4, ha 5, ha 6, ha 7] at hs
    omega

lemma inner_dvd (v w : Fin 8 → ℤ) (hv : InE8 v) (hw : InE8 w) :
    4 ∣ ∑ i, v i * w i := by
  obtain ⟨a, p, A, ha, hA⟩ := decomp v hv
  obtain ⟨b, q, B, hb, hB⟩ := decomp w hw
  refine ⟨∑ i, a i * b i + q * A + p * B + 2 * p * q, ?_⟩
  simp only [ha, hb]
  simp only [Fin.sum_univ_eight] at hA hB ⊢
  linear_combination (2 * q) * hA + (2 * p) * hB

lemma sq_dvd (w : Fin 8 → ℤ) (hw : InE8 w) : 8 ∣ ∑ i, w i ^ 2 := by
  obtain ⟨a, p, A, ha, hA⟩ := decomp w hw
  have hc := fun i => Int.even_mul_pred_self (a i)
  choose c hc using hc
  refine ⟨A + ∑ i, c i + p * A + p ^ 2, ?_⟩
  simp only [ha]
  simp only [Fin.sum_univ_eight] at hA ⊢
  linear_combination 4 * hc 0 + 4 * hc 1 + 4 * hc 2 + 4 * hc 3 + 4 * hc 4 + 4 * hc 5
    + 4 * hc 6 + 4 * hc 7 + (4 + 4 * p) * hA

lemma in2E8_sub (z1 z2 : Fin 8 → ℤ) (h1 : In2E8 z1) (h2 : In2E8 z2) : In2E8 (z1 - z2) := by
  obtain ⟨w1, ⟨p1, s1⟩, e1⟩ := h1
  obtain ⟨w2, ⟨p2, s2⟩, e2⟩ := h2
  refine ⟨w1 - w2, ⟨?_, ?_⟩, fun i => by simp [e1 i, e2 i]; ring⟩
  · simp only [Int.even_iff, Int.odd_iff, Pi.sub_apply] at p1 p2 ⊢
    rcases p1 with h | h <;> rcases p2 with g | g
    · left; intro i; have := h i; have := g i; omega
    · right; intro i; have := h i; have := g i; omega
    · right; intro i; have := h i; have := g i; omega
    · left; intro i; have := h i; have := g i; omega
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact dvd_sub s1 s2

lemma in2E8_neg (z : Fin 8 → ℤ) (h : In2E8 z) : In2E8 (-z) := by
  obtain ⟨w, ⟨p, s⟩, e⟩ := h
  refine ⟨-w, ⟨?_, ?_⟩, fun i => by simp [e i]⟩
  · simp only [Int.even_iff, Int.odd_iff, Pi.neg_apply] at p ⊢
    rcases p with h | h
    · left; intro i; have := h i; omega
    · right; intro i; have := h i; omega
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    exact (dvd_neg).mpr s

lemma inE8_of (u v : Fin 8 → ℤ) (hv : InE8 v) (h : In2E8 (u - v)) : InE8 u := by
  obtain ⟨w, ⟨_, s⟩, e⟩ := h
  simp only [Pi.sub_apply] at e
  obtain ⟨p, sv⟩ := hv
  refine ⟨?_, ?_⟩
  · simp only [Int.even_iff, Int.odd_iff] at p ⊢
    rcases p with h | h
    · left; intro i; have := h i; have := e i; omega
    · right; intro i; have := h i; have := e i; omega
  · simp only [Fin.sum_univ_eight] at s sv ⊢
    have := e 0; have := e 1; have := e 2; have := e 3
    have := e 4; have := e 5; have := e 6; have := e 7
    omega

lemma norm_mod (u x : Fin 8 → ℤ) (hu : InE8 u) (h : In2E8 (x - u)) :
    e8norm x % 4 = e8norm u % 4 := by
  obtain ⟨w, hw, e⟩ := h
  simp only [Pi.sub_apply] at e
  have hx : ∀ i, x i = u i + 2 * w i := fun i => by have := e i; omega
  have h1 := inner_dvd u w hu hw
  have h2 := sq_dvd w hw
  have h3 := sq_dvd u hu
  have key : ∑ i, x i ^ 2 = ∑ i, u i ^ 2 + 4 * ∑ i, u i * w i + 4 * ∑ i, w i ^ 2 := by
    simp only [hx, Fin.sum_univ_eight]
    ring
  unfold e8norm
  rw [key]
  generalize ∑ i, u i ^ 2 = X at h3 ⊢
  generalize ∑ i, u i * w i = Y at h1 ⊢
  generalize ∑ i, w i ^ 2 = Z at h2 ⊢
  omega

lemma crit (u v : Fin 8 → ℤ) (q : ℤ) (h : ∀ i, 4 ∣ u i - v i - 2 * q)
    (hs : 8 ∣ ∑ i, u i - ∑ i, v i) : In2E8 (u - v) := by
  choose k hk using h
  refine ⟨fun i => 2 * k i + q, ⟨?_, ?_⟩, ?_⟩
  · rcases Int.even_or_odd q with hq | hq
    · left; intro i
      show Even (2 * k i + q)
      rw [Int.even_iff] at hq ⊢
      omega
    · right; intro i
      show Odd (2 * k i + q)
      rw [Int.odd_iff] at hq ⊢
      omega
  · have e : ∑ i, u i - ∑ i, v i = ∑ i, (4 * k i + 2 * q) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by have := hk i; linarith)
    rw [e] at hs
    simp only [Fin.sum_univ_eight] at hs ⊢
    omega
  · intro i
    simp only [Pi.sub_apply]
    have := hk i; linarith

lemma bump (f : Fin 8 → ℤ) (j : Fin 8) (d : ℤ) :
    (∑ i, (f i + if i = j then d else 0)) = (∑ i, f i) + d ∧
    (∑ i, (f i + if i = j then d else 0) ^ 2) = (∑ i, f i ^ 2) + 2 * f j * d + d ^ 2 := by
  fin_cases j <;> simp [Fin.sum_univ_eight] <;> constructor <;> ring

lemma even_case (v : Fin 8 → ℤ) (_hv : InE8 v) (he : ∀ i, Even (v i)) (q : ℤ)
    (hT : ∑ i, (v i + 2 * q) % 4 ≤ 8) :
    ∃ u, In2E8 (u - v) ∧ ∑ i, u i ^ 2 ≤ 16 := by
  set r : Fin 8 → ℤ := fun i => (v i + 2 * q) % 4 with hr
  have hr2 : ∀ i, r i = 0 ∨ r i = 2 := by
    intro i; have := Int.even_iff.mp (he i); simp only [hr]; omega
  have hsq : ∀ i, r i ^ 2 = 2 * r i := by
    intro i; rcases hr2 i with h | h <;> rw [h] <;> norm_num
  have hd : ∀ i, 4 ∣ r i - v i - 2 * q := by
    intro i; simp only [hr]; omega
  have hS : ∑ i, r i ^ 2 = 2 * ∑ i, r i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hsq i)
  have hT' : ∑ i, r i ≤ 8 := hT
  have h4 : 4 ∣ ∑ i, r i - ∑ i, v i := by
    simp only [Fin.sum_univ_eight]
    have := hd 0; have := hd 1; have := hd 2; have := hd 3
    have := hd 4; have := hd 5; have := hd 6; have := hd 7
    omega
  by_cases h8 : 8 ∣ ∑ i, r i - ∑ i, v i
  · exact ⟨r, crit r v q hd h8, by rw [hS]; omega⟩
  · by_cases hj : ∃ j, r j = 2
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨b1, b2⟩ := bump r j (-4)
      refine ⟨fun i => r i + if i = j then -4 else 0, crit _ v q ?_ ?_, ?_⟩
      · intro i
        have := hd i
        split_ifs <;> omega
      · rw [b1]; omega
      · rw [b2, hj, hS]; omega
    · push Not at hj
      have hz : ∀ i, r i = 0 := fun i => (hr2 i).resolve_right (hj i)
      obtain ⟨b1, b2⟩ := bump r 0 4
      refine ⟨fun i => r i + if i = 0 then 4 else 0, crit _ v q ?_ ?_, ?_⟩
      · intro i
        have := hd i
        split_ifs <;> omega
      · rw [b1]; omega
      · rw [b2, hz 0]
        simp [hz]

lemma odd_case (v : Fin 8 → ℤ) (_hv : InE8 v) (ho : ∀ i, Odd (v i)) :
    ∃ u, In2E8 (u - v) ∧ ∑ i, u i ^ 2 ≤ 16 := by
  set r : Fin 8 → ℤ := fun i => (v i + 1) % 4 - 1 with hr
  have hr2 : ∀ i, r i = 1 ∨ r i = -1 := by
    intro i; have := Int.odd_iff.mp (ho i); simp only [hr]; omega
  have hsq : ∀ i, r i ^ 2 = 1 := by
    intro i; rcases hr2 i with h | h <;> rw [h] <;> norm_num
  have hd : ∀ i, 4 ∣ r i - v i - 2 * 0 := by
    intro i; have := Int.odd_iff.mp (ho i); simp only [hr]; omega
  have hS : ∑ i, r i ^ 2 = 8 := by
    simp [hsq]
  have h4 : 4 ∣ ∑ i, r i - ∑ i, v i := by
    simp only [Fin.sum_univ_eight]
    have := hd 0; have := hd 1; have := hd 2; have := hd 3
    have := hd 4; have := hd 5; have := hd 6; have := hd 7
    omega
  by_cases h8 : 8 ∣ ∑ i, r i - ∑ i, v i
  · exact ⟨r, crit r v 0 hd h8, by rw [hS]; omega⟩
  · obtain ⟨b1, b2⟩ := bump r 0 (-4 * r 0)
    refine ⟨fun i => r i + if i = 0 then -4 * r 0 else 0, crit _ v 0 ?_ ?_, ?_⟩
    · intro i
      have := hd i
      split_ifs
      · rcases hr2 0 with h | h <;> rw [h] <;> omega
      · omega
    · rw [b1]; rcases hr2 0 with h | h <;> rw [h] <;> omega
    · rw [b2, hS]
      have := hsq 0
      nlinarith

lemma exists_short (v : Fin 8 → ℤ) (hv : InE8 v) :
    ∃ u, In2E8 (u - v) ∧ ∑ i, u i ^ 2 ≤ 16 := by
  obtain ⟨hp, _⟩ := id hv
  rcases hp with he | ho
  · have hpt : ∀ i, (v i + 2 * (0 : ℤ)) % 4 + (v i + 2 * (1 : ℤ)) % 4 = 2 := by
      intro i; have := Int.even_iff.mp (he i); omega
    have hsum : (∑ i, (v i + 2 * (0 : ℤ)) % 4) + (∑ i, (v i + 2 * (1 : ℤ)) % 4) = 16 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hpt i)]
      simp
    by_cases h0 : (∑ i, (v i + 2 * (0 : ℤ)) % 4) ≤ 8
    · exact even_case v hv he 0 h0
    · have h1 : (∑ i, (v i + 2 * (1 : ℤ)) % 4) ≤ 8 := by linarith
      exact even_case v hv he 1 h1
  · exact odd_case v hv ho

theorem solution_main : type_of% @OMA.S_arxiv_2306_03200.main := by
  intro v hv hn
  obtain ⟨u, hu2, hS⟩ := exists_short v hv
  have hu := inE8_of u v hv hu2
  have h8 := sq_dvd u hu
  have hne : ∑ i, u i ^ 2 ≠ 0 := by
    intro h0
    have hz : ∀ i, u i = 0 := by
      intro i
      have hle := Finset.single_le_sum (f := fun i => u i ^ 2)
        (fun i _ => sq_nonneg (u i)) (Finset.mem_univ i)
      have : u i ^ 2 = 0 := le_antisymm (by omega) (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have hu0 : u = 0 := funext hz
    apply hn
    have := in2E8_neg _ hu2
    rw [hu0] at this
    simpa using this
  have hall : ∀ x, InE8 x → In2E8 (x - v) → e8norm x % 4 = e8norm u % 4 := by
    intro x _ hx
    apply norm_mod u x hu
    have := in2E8_sub _ _ hx hu2
    have e : x - v - (u - v) = x - u := by abel
    rwa [e] at this
  have hval : e8norm u = 2 ∨ e8norm u = 4 := by
    unfold e8norm
    have : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
    omega
  rcases hval with h | h
  · left
    exact ⟨⟨u, hu, hu2, h⟩, fun x hx hxv => by rw [hall x hx hxv, h]; norm_num⟩
  · right
    exact ⟨⟨u, hu, hu2, h⟩, fun x hx hxv => by rw [hall x hx hxv, h]; norm_num⟩

end OMA.P_arxiv_2306_03200

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03200.main :=
  OMA.P_arxiv_2306_03200.solution_main
