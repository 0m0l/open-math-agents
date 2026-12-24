import OMAStatements.S_arxiv_1905_03386
import Mathlib

open OMA.S_arxiv_1905_03386

namespace OMA_Helpers

theorem form_eq {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hs : M.IsSymm) (hm : ∀ i, 0 < m i) (h0 : M.mulVec m = 0) (x : ι → ℝ) :
    dotProduct x (M.mulVec x) =
      -(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 := by
  have hr : ∀ i, ∑ j, M i j * m j = 0 := fun i => congrFun h0 i
  have e : ∀ i j, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 =
      (x i ^ 2 / m i) * (M i j * m j) - 2 * (x i * (M i j * x j))
        + (x j ^ 2 / m j) * (M j i * m i) := by
    intro i j
    have h1 := (hm i).ne'
    have h2 := (hm j).ne'
    rw [hs.apply i j]
    field_simp
    ring
  have a1 : ∑ i, ∑ j, (x i ^ 2 / m i) * (M i j * m j) = 0 := by
    simp [← Finset.mul_sum, hr]
  have a2 : ∑ i, ∑ j, (x j ^ 2 / m j) * (M j i * m i) = 0 := by
    rw [Finset.sum_comm]; exact a1
  have a3 : ∑ i, ∑ j, 2 * (x i * (M i j * x j)) = 2 * dotProduct x (M.mulVec x) := by
    simp only [← Finset.mul_sum]; rfl
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, a1, a2, a3]
  ring

theorem zariski {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hs : M.IsSymm) (hn : ∀ i j, i ≠ j → 0 ≤ M i j) (hm : ∀ i, 0 < m i)
    (h0 : M.mulVec m = 0) (r : ι)
    (hc : ∀ i, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < M a b) i r) :
    IsZariski ι M m := by
  have hf := form_eq M m hs hm h0
  have ht : ∀ x : ι → ℝ, ∀ i j, 0 ≤ M i j * m i * m j * (x i / m i - x j / m j) ^ 2 := by
    intro x i j
    by_cases hij : i = j
    · subst hij; simp
    · have := hn i j hij
      have := hm i
      have := hm j
      positivity
  have hle : ∀ x : ι → ℝ, dotProduct x (M.mulVec x) ≤ 0 := by
    intro x
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht x i j
    rw [hf]; linarith
  have hk : ∀ x : ι → ℝ, dotProduct x (M.mulVec x) = 0 → ∃ c : ℝ, x = c • m := by
    intro x hx
    rw [hf] at hx
    have hz : ∑ i, ∑ j, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 = 0 := by linarith
    have hz2 : ∀ i j, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 = 0 := by
      intro i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => ht x i j)).1 hz i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ht x i j)).1 h1 j (Finset.mem_univ j)
    have hq : ∀ i, x i / m i = x r / m r := by
      intro i
      induction hc i using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a b h _ ih =>
        rw [← ih]
        have h3 := mul_eq_zero.1 (hz2 a b)
        have := mul_pos (mul_pos h.2 (hm a)) (hm b)
        exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (h3.resolve_left this.ne'))
    refine ⟨x r / m r, funext fun i => ?_⟩
    have := (hm i).ne'
    rw [Pi.smul_apply, smul_eq_mul, ← hq i]
    field_simp
  have hb : ∀ x : ι → ℝ, (∃ c : ℝ, x = c • m) → M.mulVec x = 0 := by
    rintro x ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, h0, smul_zero]
  have hker : ∀ x : ι → ℝ, M.mulVec x = 0 ↔ ∃ c : ℝ, x = c • m :=
    fun x => ⟨fun h => hk x (by rw [h, dotProduct_zero]), hb x⟩
  refine ⟨hm, h0, hle, fun x => ⟨hk x, fun h => by rw [hb x h, dotProduct_zero]⟩, hker, ?_⟩
  have hs' : LinearMap.ker M.mulVecLin = Submodule.span ℝ {m} := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker, Submodule.mem_span_singleton]
    exact exists_congr fun c => eq_comm
  have hd := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hs', finrank_span_singleton (fun h => (hm r).ne' (congrFun h r)),
    Module.finrank_fintype_fun_eq_card] at hd
  omega

theorem conn {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i : Fin n, i.1 ≠ 0 → ∃ j : Fin n, j.1 < i.1 ∧ 0 < M i j) (i : Fin n) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < M a b) i ⟨0, hn⟩ := by
  obtain ⟨i, hi⟩ := i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h0 : i = 0
    · subst h0; exact .refl
    · obtain ⟨j, hj, hp⟩ := h ⟨i, hi⟩ h0
      refine .head ⟨?_, hp⟩ (ih j.1 hj j.2)
      rintro rfl
      exact lt_irrefl _ hj

theorem adjZ {n : ℕ} (hn : 0 < n) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (m : Fin n → ℝ) (hs : ∀ i j, adj i j → adj j i) (hm : ∀ i, 0 < m i)
    (h0 : ∀ i, ∑ j, (if i = j then (-2 : ℝ) else if adj i j then 1 else 0) * m j = 0)
    (hc : ∀ i : Fin n, i.1 ≠ 0 → ∃ j : Fin n, j.1 < i.1 ∧ adj i j) :
    IsZariski (Fin n) (adjMatrix adj) m := by
  refine zariski _ m ?_ ?_ hm (funext h0) ⟨0, hn⟩ (conn hn _ ?_)
  · refine Matrix.IsSymm.ext fun i j => ?_
    have : adj i j ↔ adj j i := ⟨hs i j, hs j i⟩
    simp only [adjMatrix, this, eq_comm]
  · intro i j hij
    simp only [adjMatrix, hij, if_false]
    split_ifs <;> norm_num
  · intro i hi
    obtain ⟨j, hj, ha⟩ := hc i hi
    refine ⟨j, hj, ?_⟩
    have : i ≠ j := by rintro rfl; exact lt_irrefl _ hj
    simp [adjMatrix, this, ha]

theorem adjInt {n : ℕ} (hn : 0 < n) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (z : Fin n → ℤ) (m : Fin n → ℝ) (e : ∀ i, m i = z i)
    (hs : ∀ i j, adj i j → adj j i) (hm : ∀ i, 0 < z i)
    (h0 : ∀ i, ∑ j, (if i = j then (-2 : ℤ) else if adj i j then 1 else 0) * z j = 0)
    (hc : ∀ i : Fin n, i.1 ≠ 0 → ∃ j : Fin n, j.1 < i.1 ∧ adj i j) :
    IsZariski (Fin n) (adjMatrix adj) m := by
  refine adjZ hn adj m hs (fun i => by rw [e]; exact_mod_cast hm i) (fun i => ?_) hc
  simp only [e]
  exact_mod_cast h0 i

theorem sum_ind {n : ℕ} (p : ℕ) (hp : p < n) (c : ℝ) :
    ∑ j : Fin n, (if j.1 = p then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · simp
  · intro b _ hb
    rw [if_neg]; intro h; exact hb (Fin.ext h)
  · simp

theorem three {n : ℕ} (f : Fin n → ℝ) (a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n)
    (hd : d < n) (u v w t : ℝ) (hz : u + v + w + t = 0)
    (h : ∀ j : Fin n, f j = (if j.1 = a then u else 0) + (if j.1 = b then v else 0)
      + (if j.1 = c then w else 0) + (if j.1 = d then t else 0)) : ∑ j, f j = 0 := by
  simp only [h, Finset.sum_add_distrib, sum_ind _ ha, sum_ind _ hb, sum_ind _ hc, sum_ind _ hd, hz]

theorem zA (k : ℕ) (hk : 2 ≤ k) : IsZariski (Fin k) (kodairaA k) (multA k) := by
  by_cases h2 : k = 2
  · subst h2
    have e : ∀ i j, kodairaA 2 i j = if i = j then -2 else 2 := fun i j => rfl
    refine zariski _ _ ?_ ?_ (fun _ => one_pos) ?_ ⟨0, by omega⟩ (conn (by omega) _ ?_)
    · refine Matrix.IsSymm.ext fun i j => ?_
      simp only [e, eq_comm]
    · intro i j h; simp [e, h]
    · ext i; fin_cases i <;> simp [e, multA, Matrix.mulVec, dotProduct]
    · intro i hi
      refine ⟨⟨0, by omega⟩, Nat.pos_of_ne_zero hi, ?_⟩
      rw [e, if_neg (fun h => hi (by rw [h]))]
      norm_num
  · have hmod : ∀ a < k, (a + 1) % k = if a + 1 = k then 0 else a + 1 := by
      intro a ha
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have e : kodairaA k = adjMatrix (fun i j : Fin k =>
      i ≠ j ∧ ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1)) := if_neg h2
    rw [e]
    refine adjZ (by omega) _ _ ?_ (fun _ => one_pos) ?_ ?_
    · rintro i j ⟨h, h'⟩; exact ⟨h.symm, h'.symm⟩
    · intro i
      have hi := i.2
      refine three _ i.1 (if i.1 + 1 = k then 0 else i.1 + 1) (if i.1 = 0 then k - 1 else i.1 - 1) 0
        hi (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) (-2) 1 1 0 (by norm_num) ?_
      intro j
      have hj := j.2
      simp only [multA, hmod _ hi, hmod _ hj, Fin.ext_iff, ne_eq]
      split_ifs <;> first | omega | norm_num
    · intro i hi
      have := i.2
      refine ⟨⟨i.1 - 1, by omega⟩, Nat.sub_lt (by omega) one_pos, ?_, Or.inr ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · simp only [hmod _ (show i.1 - 1 < k by omega)]; split_ifs <;> omega

theorem zD (k : ℕ) (hk : 1 ≤ k) : IsZariski (Fin (k + 5)) (adjMatrix (adjD k)) (multD k) := by
  refine adjZ (by omega) _ _ ?_ ?_ ?_ ?_
  · intro i j h; unfold adjD at *; omega
  · intro i; unfold multD; split_ifs <;> norm_num
  · intro i
    have hi := i.2
    have key : ∀ a b c : ℕ, ∀ v w t : ℝ, a < k + 5 → b < k + 5 → c < k + 5 →
        -2 * multD k i + v + w + t = 0 →
        (∀ j : Fin (k + 5), j.1 ≠ i.1 → (if adjD k i j then multD k j else 0)
          = (if j.1 = a then v else 0) + (if j.1 = b then w else 0) + (if j.1 = c then t else 0)) →
        (i.1 = a → v = 0) → (i.1 = b → w = 0) → (i.1 = c → t = 0) →
        ∑ j, (if i = j then (-2 : ℝ) else if adjD k i j then 1 else 0) * multD k j = 0 := by
      intro a b c v w t ha hb hc hz h h1 h2 h3
      refine three _ i.1 a b c hi ha hb hc _ v w t hz fun j => ?_
      by_cases hE : i = j
      · subst hE
        simp +contextual [h1, h2, h3]
      · have hE' : j.1 ≠ i.1 := fun h => hE (Fin.ext h.symm)
        rw [if_neg hE, if_neg hE', zero_add, ← h j hE', ite_mul, one_mul, zero_mul]
    by_cases h1 : i.1 = 0
    · refine key 1 (k+1) (k+2) 2 1 1 (by omega) (by omega) (by omega)
        (by rw [multD, if_pos (by omega)]; norm_num) ?_ (by omega) (by omega) (by omega)
      intro j hj
      by_cases hA : adjD k i j <;> simp only [multD, hA, if_true, if_false] <;>
        unfold adjD at hA <;> split_ifs <;> first | omega | norm_num
    by_cases h2 : i.1 < k
    · refine key (i.1-1) (i.1+1) 0 2 2 0 (by omega) (by omega) (by omega)
        (by rw [multD, if_pos (by omega)]; norm_num) ?_ (by omega) (by omega) (by omega)
      intro j hj
      by_cases hA : adjD k i j <;> simp only [multD, hA, if_true, if_false] <;>
        unfold adjD at hA <;> split_ifs <;> first | omega | norm_num
    by_cases h3 : i.1 = k
    · refine key (k-1) (k+3) (k+4) 2 1 1 (by omega) (by omega) (by omega)
        (by rw [multD, if_pos (by omega)]; norm_num) ?_ (by omega) (by omega) (by omega)
      intro j hj
      by_cases hA : adjD k i j <;> simp only [multD, hA, if_true, if_false] <;>
        unfold adjD at hA <;> split_ifs <;> first | omega | norm_num
    by_cases h4 : i.1 ≤ k + 2
    · refine key 0 0 0 2 0 0 (by omega) (by omega) (by omega)
        (by rw [multD, if_neg (by omega)]; norm_num) ?_ (by omega) (by omega) (by omega)
      intro j hj
      by_cases hA : adjD k i j <;> simp only [multD, hA, if_true, if_false] <;>
        unfold adjD at hA <;> split_ifs <;> first | omega | norm_num
    · refine key k 0 0 2 0 0 (by omega) (by omega) (by omega)
        (by rw [multD, if_neg (by omega)]; norm_num) ?_ (by omega) (by omega) (by omega)
      intro j hj
      by_cases hA : adjD k i j <;> simp only [multD, hA, if_true, if_false] <;>
        unfold adjD at hA <;> split_ifs <;> first | omega | norm_num
  · intro i hi
    have := i.2
    refine ⟨⟨if i.1 ≤ k then i.1 - 1 else if i.1 ≤ k + 2 then 0 else k, by split_ifs <;> omega⟩,
      ?_, ?_⟩
    · show (if i.1 ≤ k then i.1 - 1 else if i.1 ≤ k + 2 then 0 else k) < i.1
      split_ifs <;> omega
    · simp only [adjD]; split_ifs <;> omega

theorem zD0 : IsZariski (Fin 5) (adjMatrix adjD0) multD0 :=
  adjInt (by omega) _ ![2, 1, 1, 1, 1] _ (by intro i; fin_cases i <;> simp [multD0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem zE6 : IsZariski (Fin 7) (adjMatrix adjE6) multE6 :=
  adjInt (by omega) _ ![3, 2, 2, 2, 1, 1, 1] _ (by intro i; fin_cases i <;> simp [multE6])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem zE7 : IsZariski (Fin 8) (adjMatrix adjE7) multE7 :=
  adjInt (by omega) _ ![4, 3, 2, 1, 3, 2, 1, 2] _ (by intro i; fin_cases i <;> simp [multE7])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem zE8 : IsZariski (Fin 9) (adjMatrix adjE8) multE8 :=
  adjInt (by omega) _ ![6, 5, 4, 3, 2, 1, 4, 2, 3] _ (by intro i; fin_cases i <;> simp [multE8])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03386.main := by
  refine ⟨?_, zA, zD0, zD, zE6, zE7, zE8, ?_⟩
  · intro ι _ hne M m hs hn hm h0
    exact ⟨form_eq M m hs hm h0, fun hc =>
      zariski M m hs hn hm h0 hne.some fun i => hc i _⟩
  · intro R E₂ E₃ E₄ _ _ _ _ p₂ hp hpp g
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨x, y⟩, t, z, s⟩
      simp [g, add_assoc, hpp]
    · rintro ⟨⟨x, y⟩, t, z, s⟩ h
      simp [g, hp] at h
    · intro y dx dt dz ds _
      rw [mul_neg, neg_div_neg_eq]
