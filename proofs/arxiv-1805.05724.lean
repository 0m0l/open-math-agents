import OMAStatements.S_arxiv_1805_05724
import Mathlib

namespace OMA_Helpers

lemma rank_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (h : M * M = M) :
    (M.rank : ℝ) = M.trace := by
  have h1 : IsIdempotentElem (Matrix.toLin' M) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h1).trace
  rw [Matrix.trace_toLin'_eq] at h2
  rw [h2]; rfl

lemma trace_one {ι : Type*} [Fintype ι] [Nonempty ι] (M : Matrix ι ι ℝ) (h : M * M = M)
    (hp : ∀ i j, 0 < M i j) : M.trace = 1 := by
  have hm : ∀ i j, ∑ k, M i k * M k j = M i j := fun i j => by
    rw [← Matrix.mul_apply, h]
  obtain ⟨o⟩ := ‹Nonempty ι›
  have key : ∀ b, ∃ t, ∀ a, M a b = t * M a o := by
    intro b
    obtain ⟨m, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun a => M a b / M a o)
      ⟨o, Finset.mem_univ _⟩
    refine ⟨M m b / M m o, fun a => ?_⟩
    set t := M m b / M m o with ht
    have hz : ∀ c, 0 ≤ M c b - t * M c o := fun c => by
      have := hmin c (Finset.mem_univ _)
      rw [le_div_iff₀ (hp c o)] at this
      linarith
    have hs : ∑ c, M m c * (M c b - t * M c o) = 0 := by
      have : ∑ c, M m c * (M c b - t * M c o)
          = ∑ c, M m c * M c b - t * ∑ c, M m c * M c o := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [this, hm, hm, ht, div_mul_cancel₀ _ (hp m o).ne', sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => mul_nonneg (hp m c).le (hz c))).1 hs a (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (hp m a).ne'
    · linarith
  choose t ht using key
  have h1 := hm o o
  have h2 : ∑ k, M o k * M k o = M o o * M.trace := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, ht k o, ht k k]; ring
  rw [h2] at h1
  exact mul_left_cancel₀ (hp o o).ne' (by rw [h1, mul_one])

lemma sum_sub {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ) (F : Fin n → ℝ)
    (h : ∀ k, F k ≠ 0 → 0 < I k k) : ∑ k : {k // 0 < I k k}, F k = ∑ k, F k := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => 0 < I k k) (by simp) F]
  exact Finset.sum_filter_of_ne fun k _ => h k

section
variable {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ} (h0 : ∀ i j, 0 ≤ I i j) (hI : I * I = I)
include h0 hI

lemma sum_eq (i j : Fin n) : ∑ k, I i k * I k j = I i j := by rw [← Matrix.mul_apply, hI]

lemma tr {i j k : Fin n} (h1 : 0 < I i j) (h2 : 0 < I j k) : 0 < I i k := by
  rw [← sum_eq h0 hI i k]
  exact lt_of_lt_of_le (mul_pos h1 h2)
    (Finset.single_le_sum (f := fun j => I i j * I j k)
      (fun c _ => mul_nonneg (h0 i c) (h0 c k)) (Finset.mem_univ j))

lemma dense {i j : Fin n} (h : 0 < I i j) : ∃ k, 0 < I i k ∧ 0 < I k j := by
  by_contra hc
  push Not at hc
  rw [← sum_eq h0 hI i j] at h
  refine h.ne' (Finset.sum_eq_zero fun k _ => ?_)
  rcases (h0 i k).lt_or_eq with h1 | h1
  · rw [le_antisymm (hc k h1) (h0 k j), mul_zero]
  · rw [← h1, zero_mul]

lemma interp {i j : Fin n} (h : 0 < I i j) : ∃ k, 0 < I i k ∧ 0 < I k k ∧ 0 < I k j := by
  by_contra hc
  push Not at hc
  let r : Fin n → Fin n → Prop := fun a b => 0 < I i a ∧ 0 < I b j ∧ 0 < I a b
  haveI : IsTrans (Fin n) r := ⟨fun a b c x y => ⟨x.1, y.2.1, tr h0 hI x.2.2 y.2.2⟩⟩
  haveI : Std.Irrefl r := ⟨fun a x => absurd x.2.1 (not_lt.2 (hc a x.1 x.2.2))⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨m, ⟨m1, m2⟩, hm⟩ := wf.has_min {k | 0 < I i k ∧ 0 < I k j} (dense h0 hI h)
  obtain ⟨l, l1, l2⟩ := dense h0 hI m1
  exact hm l ⟨l1, tr h0 hI l2 m2⟩ ⟨l1, m2, l2⟩

lemma symm {i j : Fin n} (hi : 0 < I i i) (hj : 0 < I j j) (h : 0 < I i j) : 0 < I j i := by
  by_contra hn
  classical
  let C : Finset (Fin n) := Finset.univ.filter fun c => 0 < I c i
  have hjC : j ∉ C := by simpa [C] using hn
  have hC : ∀ k ∈ C, ∑ c ∈ C, I i c * I c k = I i k := by
    intro k hk
    rw [← sum_eq h0 hI i k]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    by_contra h'
    have h2 : 0 < I c k := (h0 c k).lt_of_ne fun h => h' (by rw [← h, mul_zero])
    exact hc (by simpa [C] using tr h0 hI h2 (by simpa [C] using hk))
  have h1 : ∑ c ∈ C, I i c * I c j = ∑ k, (∑ c ∈ C, I i c * I c k) * I k j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_eq h0 hI c j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k ∈ insert j C, (∑ c ∈ C, I i c * I c k) * I k j
      ≤ ∑ k, (∑ c ∈ C, I i c * I c k) * I k j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      mul_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (h0 _ _) (h0 _ _)) (h0 _ _)
  rw [Finset.sum_insert hjC, ← h1,
    Finset.sum_congr rfl (fun k hk => by rw [hC k hk] :
      ∀ k ∈ C, (∑ c ∈ C, I i c * I c k) * I k j = I i k * I k j)] at h2
  have h3 : 0 < ∑ c ∈ C, I i c * I c j :=
    lt_of_lt_of_le (mul_pos hi h) (Finset.single_le_sum (f := fun c => I i c * I c j)
      (fun c _ => mul_nonneg (h0 _ _) (h0 _ _)) (by simpa [C] using hi))
  have := mul_pos h3 hj
  linarith

lemma diag_pos {i a b : Fin n} (h1 : 0 < I a i) (h2 : 0 < I i b) : 0 < I i i := by
  obtain ⟨k, _, k2, k3⟩ := interp h0 hI h1
  obtain ⟨l, l1, l2, _⟩ := interp h0 hI h2
  exact tr h0 hI l1 (tr h0 hI (symm h0 hI k2 l2 (tr h0 hI k3 l1)) k3)

lemma sum_diag (i j : Fin n) :
    ∑ k : {k // 0 < I k k}, I i k * I k j = I i j := by
  rw [← sum_eq h0 hI i j]
  refine sum_sub I (fun k => I i k * I k j) fun k hk => ?_
  exact diag_pos h0 hI ((h0 i k).lt_of_ne' (left_ne_zero_of_mul hk))
    ((h0 k j).lt_of_ne' (right_ne_zero_of_mul hk))

lemma classes : ∃ (k : ℕ) (π : {k // 0 < I k k} → Fin k), Function.Surjective π ∧
      ∀ a b, π a = π b ↔ 0 < I a b := by
  classical
  let S : Setoid {k // 0 < I k k} := ⟨fun a b => 0 < I a b, fun a => a.2,
    fun {a b} h => symm h0 hI a.2 b.2 h, fun h h' => tr h0 hI h h'⟩
  refine ⟨Fintype.card (Quotient S), fun a => Fintype.equivFin _ (Quotient.mk S a), ?_, ?_⟩
  · exact (Fintype.equivFin _).surjective.comp Quotient.mk_surjective
  · intro a b
    rw [(Fintype.equivFin _).injective.eq_iff, Quotient.eq]
    rfl
end

lemma conj_apply {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix ℝ)⁻¹ * I * σ.permMatrix ℝ = I.submatrix σ.symm σ.symm := by
  have : (σ.permMatrix ℝ)⁻¹ = (σ⁻¹).permMatrix ℝ :=
    Matrix.inv_eq_right_inv (by rw [← Matrix.permMatrix_mul]; simp)
  rw [this, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_05724.main := by
  intro n k I h0 hI hk
  classical
  obtain ⟨κ, π, hπs, hπ⟩ := classes h0 hI
  let s : Fin κ → ℕ := fun c => Fintype.card {d // π d = c}
  let w : (Σ c, Fin (s c)) ≃ {k // 0 < I k k} :=
    (Equiv.sigmaCongrRight fun c => (Fintype.equivFin {d // π d = c}).symm).trans
      (Equiv.sigmaFiberEquiv π)
  have hw : ∀ x, π (w x) = x.1 := fun x => ((Fintype.equivFin {d // π d = x.1}).symm x.2).2
  have hs : ∀ c, 0 < s c := fun c => by
    obtain ⟨d, hd⟩ := hπs c
    exact Fintype.card_pos_iff.2 ⟨⟨d, hd⟩⟩
  have hzero : ∀ x y, x.1 ≠ y.1 → I (w x) (w y) = 0 := fun x y hxy => by
    by_contra h
    exact hxy (by rw [← hw x, ← hw y]; exact (hπ _ _).2 ((h0 _ _).lt_of_ne' h))
  have hpos : ∀ x y, x.1 = y.1 → 0 < I (w x) (w y) := fun x y hxy =>
    (hπ _ _).1 (by rw [hw, hw, hxy])
  let Jb : ∀ c, Matrix (Fin (s c)) (Fin (s c)) ℝ := fun c a b => I (w ⟨c, a⟩) (w ⟨c, b⟩)
  have hJJ : ∀ c, Jb c * Jb c = Jb c := fun c => by
    ext a b
    rw [Matrix.mul_apply]
    change _ = I (w ⟨c, a⟩) (w ⟨c, b⟩)
    rw [← sum_diag h0 hI, ← w.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single c]
    · intro c' _ hc
      exact Finset.sum_eq_zero fun x _ => by rw [hzero ⟨c, a⟩ ⟨c', x⟩ (Ne.symm hc), zero_mul]
    · simp
  have htr : ∀ c, (Jb c).trace = 1 := fun c =>
    haveI : Nonempty (Fin (s c)) := ⟨⟨0, hs c⟩⟩
    trace_one _ (hJJ c) fun a b => hpos _ _ rfl
  have hκ : κ = k := by
    have h1 := rank_trace I hI
    rw [hk, Matrix.trace, ← sum_sub I (fun i => I.diag i) fun k hk => (h0 k k).lt_of_ne' hk,
      ← w.sum_comp, Fintype.sum_sigma] at h1
    have h2 : (k : ℝ) = ∑ c, (Jb c).trace := h1
    simp only [htr] at h2
    exact_mod_cast (by simpa using h2.symm : (κ : ℝ) = k)
  subst hκ
  let eP := (Fintype.equivFin {i // ∀ j, I j i = 0}).symm
  let eR := (Fintype.equivFin {i // (¬ ∀ j, I j i = 0) ∧ ¬ 0 < I i i}).symm
  let g := Sum.elim (fun a => (eP a).1)
    (Sum.elim (fun a => (w (finSigmaFinEquiv.symm a)).1) (fun a => (eR a).1))
  have hg : Function.Bijective g := by
    constructor
    · refine Function.Injective.sumElim (Subtype.val_injective.comp eP.injective)
        (Function.Injective.sumElim (Subtype.val_injective.comp
          (w.injective.comp finSigmaFinEquiv.symm.injective))
          (Subtype.val_injective.comp eR.injective) ?_) ?_
      · intro a b h
        exact (eR b).2.2 (h ▸ (w (finSigmaFinEquiv.symm a)).2)
      · rintro a (b | b) h
        · have h1 := (w (finSigmaFinEquiv.symm b)).2
          have h2 := (eP a).2
          simp only [Sum.elim_inl] at h
          rw [h] at h2
          exact h1.ne' (h2 _)
        · have h2 := (eP a).2
          simp only [Sum.elim_inr] at h
          rw [h] at h2
          exact (eR b).2.1 h2
    · intro i
      by_cases h1 : ∀ j, I j i = 0
      · exact ⟨Sum.inl (eP.symm ⟨i, h1⟩), by simp [g]⟩
      by_cases h2 : 0 < I i i
      · exact ⟨Sum.inr (Sum.inl (finSigmaFinEquiv (w.symm ⟨i, h2⟩))), by simp [g]⟩
      · exact ⟨Sum.inr (Sum.inr (eR.symm ⟨i, h1, h2⟩)), by simp [g]⟩
  have hP : ∀ x a, I x (g (Sum.inl a)) = 0 := fun x a => (eP a).2 x
  have hR : ∀ a y, I (g (Sum.inr (Sum.inr a))) y = 0 := fun a y => by
    obtain ⟨h1, h2⟩ := (eR a).2
    push Not at h1
    obtain ⟨j, hj⟩ := h1
    by_contra h
    exact h2 (diag_pos h0 hI ((h0 _ _).lt_of_ne' hj) ((h0 _ _).lt_of_ne' h))
  have hsum : ∀ x y, ∑ k, I x (g (Sum.inr (Sum.inl k))) * I (g (Sum.inr (Sum.inl k))) y
      = I x y := fun x y => by
    rw [← sum_diag h0 hI x y, ← (finSigmaFinEquiv.symm.trans w).sum_comp]
    rfl
  refine ⟨_, ∑ c, s c, _, by simpa [add_assoc] using Fintype.card_congr (Equiv.ofBijective g hg),
    s, hs, rfl, finSigmaFinEquiv, Jb,
    I.submatrix (fun i => g (Sum.inl i)) (fun j => g (Sum.inr (Sum.inl j))),
    I.submatrix (fun i => g (Sum.inr (Sum.inl i))) (fun j => g (Sum.inr (Sum.inr j))),
    ((((Equiv.sumAssoc _ _ _).symm.trans (finSumFinEquiv.sumCongr (Equiv.refl _))).trans
      (finSumFinEquiv.trans (finCongr (by
        simpa [add_assoc] using Fintype.card_congr (Equiv.ofBijective g hg))))).symm.trans
      (Equiv.ofBijective g hg)).symm,
    fun c a b => h0 _ _, hJJ, fun c => ?_, fun _ _ => h0 _ _, fun _ _ => h0 _ _, ?_⟩
  · have := rank_trace _ (hJJ c)
    rw [htr] at this
    exact_mod_cast this
  intro P J e M
  have hJ : J = I.submatrix (fun i => g (Sum.inr (Sum.inl i)))
      (fun j => g (Sum.inr (Sum.inl j))) := by
    ext i j
    change _ = I (w (finSigmaFinEquiv.symm i)) (w (finSigmaFinEquiv.symm j))
    simp only [J]
    generalize finSigmaFinEquiv.symm i = x
    generalize finSigmaFinEquiv.symm j = y
    obtain ⟨c, a⟩ := x
    obtain ⟨c', b⟩ := y
    by_cases h : c = c'
    · subst h
      simp [Jb]
    · simp only [h, dite_false]
      exact (hzero ⟨c, a⟩ ⟨c', b⟩ h).symm
  have hL : Matrix.reindex e.symm e.symm (P⁻¹ * I * P) = I.submatrix g g := by
    simp only [P]
    rw [conj_apply]
    ext x y
    simp [e]
  have hmul : ∀ {l m : ℕ} (u : Fin l → Fin n) (v : Fin m → Fin n),
      I.submatrix u (fun j => g (Sum.inr (Sum.inl j))) *
        I.submatrix (fun j => g (Sum.inr (Sum.inl j))) v = I.submatrix u v := fun u v => by
    ext x y
    exact (Matrix.mul_apply ..).trans (hsum _ _)
  rw [hL]
  simp only [M, hJ, hmul]
  ext x y
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [hP, hR]
