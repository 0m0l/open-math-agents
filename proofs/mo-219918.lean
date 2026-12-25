import OMAStatements.S_mo_219918
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_219918
open scoped Classical

theorem ord_mul {F Δ : Type} [Field F] (v : DivMap F Δ) (P : Δ) (x y : Fˣ) :
    ord v P (x * y) = ord v P x + ord v P y := by
  simp [ord, ofMul_mul]

theorem ord_inv {F Δ : Type} [Field F] (v : DivMap F Δ) (P : Δ) (x : Fˣ) :
    ord v P x⁻¹ = - ord v P x := by
  simp [ord, ofMul_inv]

theorem ord_zpow {F Δ : Type} [Field F] (v : DivMap F Δ) (P : Δ) (x : Fˣ) (n : ℤ) :
    ord v P (x ^ n) = n * ord v P x := by
  simp [ord, ofMul_zpow]

theorem ord_prod {F Δ I : Type} [Field F] (v : DivMap F Δ) (P : Δ) (s : Finset I) (f : I → Fˣ) :
    ord v P (∏ i ∈ s, f i) = ∑ i ∈ s, ord v P (f i) := by
  simp [ord, ofMul_prod, map_sum, Finset.sum_apply]

theorem hyp_eq {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (x : Δ → I → Fˣ) (P : Δ) (m : ℤ) :
    hyperplane v x P = -m ↔ (∀ i, m ≤ ord v P (x P i)) ∧ ∃ i, ord v P (x P i) = m := by
  unfold hyperplane
  rw [neg_inj]
  constructor
  · rintro rfl
    refine ⟨fun i => Finset.inf'_le _ (Finset.mem_univ i), ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := I))
      (fun i => ord v P (x P i))
    exact ⟨i, hi.symm⟩
  · rintro ⟨h, i, hi⟩
    apply le_antisymm
    · rw [← hi]; exact Finset.inf'_le (fun i => ord v P (x P i)) (Finset.mem_univ i)
    · exact Finset.le_inf' _ _ (fun i _ => h i)

theorem hyp_spec {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (x : Δ → I → Fˣ) (P : Δ) :
    (∀ i, -hyperplane v x P ≤ ord v P (x P i)) ∧ ∃ i, ord v P (x P i) = -hyperplane v x P :=
  (hyp_eq v x P _).1 (neg_neg _).symm

theorem hyp_lo {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (a x : Δ → I → Fˣ) (hx : Adapted v a x) (lo : Δ → ℤ)
    (hl : ∀ P, IsLeast (Set.range fun i => ord v P (a P i)) (lo P)) :
    hyperplane v (a * x) = hyperplane v x - lo := by
  funext P
  obtain ⟨h1, i, hi⟩ := hyp_spec v x P
  obtain ⟨⟨j, hj⟩, h2⟩ := hl P
  have h2' : ∀ i, lo P ≤ ord v P (a P i) := fun i => h2 ⟨i, rfl⟩
  dsimp only at hj
  have : hyperplane v (a * x) P = -(-hyperplane v x P + lo P) := by
    rw [hyp_eq]
    refine ⟨fun k => ?_, ?_⟩
    · have := h1 k; have := h2' k
      simp only [Pi.mul_apply, ord_mul]; linarith
    · rcases hx P with h | h
      · refine ⟨i, ?_⟩
        have := h i j
        simp only [Pi.mul_apply, ord_mul]; linarith
      · refine ⟨j, ?_⟩
        have := h i j
        simp only [Pi.mul_apply, ord_mul]; linarith
  rw [this, Pi.sub_apply]; ring

theorem hyp_hi {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (a x : Δ → I → Fˣ) (hx : Adapted v a x) (hi : Δ → ℤ)
    (hh : ∀ P, IsGreatest (Set.range fun i => ord v P (a P i)) (hi P)) :
    hyperplane v (a⁻¹ * x) = hyperplane v x + hi := by
  have := hyp_lo v a⁻¹ x (fun P => (hx P).imp_left fun h i j => by
    simp only [Pi.inv_apply, ord_inv, h i j]) (-hi) (fun P => by
      obtain ⟨⟨j, hj⟩, h2⟩ := hh P
      refine ⟨⟨j, ?_⟩, ?_⟩
      · simp only [Pi.inv_apply, ord_inv, Pi.neg_apply]; dsimp only at hj; rw [hj]
      · rintro _ ⟨i, rfl⟩
        have : ord v P (a P i) ≤ hi P := h2 ⟨i, rfl⟩
        simp only [Pi.inv_apply, ord_inv, Pi.neg_apply]; linarith)
  rw [this, sub_neg_eq_add]

theorem ord_diag {F Δ : Type} [Field F] {d : ℕ} (v : DivMap F Δ) (t : Δ → Fˣ) (b : Δ → ℕ)
    (h : ∀ P, ord v P (t P) = exceptional b P) (P : Δ) (i : Fin d) :
    ord v P (diag d t b P i) = elementary (b P) i := by
  have := i.isLt
  simp only [diag, ord_zpow, h, exceptional, elementary]
  split_ifs <;> first | rfl | omega

theorem frame_le {F I Δ : Type} [Field F] [Fintype I] [Nonempty I]
    (v : DivMap F Δ) (P : Δ) (O : Subring F)
    (hO : ∀ c : Fˣ, (c : F) ∈ O ↔ 0 ≤ ord v P c)
    (x y : Δ → I → Fˣ) (A : I → I → O)
    (ha : ∀ i, (y P i : F) = ∑ j, (A i j : F) * ↑(x P j)) :
    hyperplane v y P ≤ hyperplane v x P := by
  obtain ⟨h1, i, hi⟩ := hyp_spec v x P
  obtain ⟨h2, k, hk⟩ := hyp_spec v y P
  have hx : ∀ j, (((x P i)⁻¹ * x P j : Fˣ) : F) ∈ O := fun j => by
    rw [hO, ord_mul, ord_inv]; linarith [h1 j]
  have hy : (((x P i)⁻¹ * y P k : Fˣ) : F) ∈ O := by
    rw [Units.val_mul, ha, Finset.mul_sum]
    refine O.sum_mem fun j _ => ?_
    have := O.mul_mem (A k j).2 (hx j)
    rw [Units.val_mul] at this
    convert this using 1
    ring
  rw [hO, ord_mul, ord_inv] at hy
  linarith

theorem thresh {F I Δ : Type} [Field F] [Fintype I] [Nonempty I]
    (v : DivMap F Δ) (P : Δ) (O : Subring F)
    (hO : ∀ c : Fˣ, (c : F) ∈ O ↔ 0 ≤ ord v P c) (x : Δ → I → Fˣ) (c : Fˣ) :
    (∀ i, (c : F) * ↑(x P i) ∈ O) ↔ hyperplane v x P ≤ ord v P c := by
  obtain ⟨h1, i, hi⟩ := hyp_spec v x P
  simp only [← Units.val_mul, hO, ord_mul]
  constructor
  · intro h; linarith [h i]
  · intro h j; linarith [h1 j]

theorem mono_low {n d : ℕ} (f : Fin n → Fin d) (hf : StrictMono f) :
    ∀ (m : ℕ) (hm : m < n), m ≤ (f ⟨m, hm⟩).val := by
  intro m
  induction m with
  | zero => intro _; exact Nat.zero_le _
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 : f ⟨m, by omega⟩ < f ⟨m+1, hm⟩ := hf (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))
    have := Fin.lt_def.1 h2
    omega

theorem mono_high {n d : ℕ} (f : Fin n → Fin d) (hf : StrictMono f) :
    ∀ (m : ℕ) (hm : m < n), (f ⟨n - 1 - m, by omega⟩).val + m + 1 ≤ d := by
  intro m
  induction m with
  | zero => intro _; have := (f ⟨n - 1 - 0, by omega⟩).isLt; omega
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 : f ⟨n - 1 - (m+1), by omega⟩ < f ⟨n - 1 - m, by omega⟩ :=
      hf (Fin.mk_lt_mk.2 (by omega))
    have := Fin.lt_def.1 h2
    omega

theorem extremal {k d : ℕ} {h : Fin k → ℕ} (hd : ∀ j, h j ≤ d)
    (hh : Antitone h) (a : Fin d → ℤ) (ha : Monotone a) :
    IsLeast (Set.range (weight (h := h) a)) (weight a (lowTable hd)) ∧
    IsGreatest (Set.range (weight (h := h) a)) (weight a (highTable hd hh)) := by
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, ⟨⟨_, rfl⟩, ?_⟩⟩
  · rintro _ ⟨T, rfl⟩
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ha ?_
    exact Fin.le_def.2 (mono_low (T.val j) (T.2.1 j) i.val i.isLt)
  · rintro _ ⟨T, rfl⟩
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ha ?_
    have hi := i.isLt
    have h1 := mono_high (T.val j) (T.2.1 j) (h j - 1 - i.val) (by omega)
    have h2 : (⟨h j - 1 - (h j - 1 - i.val), by omega⟩ : Fin (h j)) = i := Fin.ext (by
      show h j - 1 - (h j - 1 - i.val) = i.val
      omega)
    rw [h2] at h1
    apply Fin.le_def.2
    show (T.val j i).val ≤ d - h j + i.val
    have := hd j
    omega

theorem count (n m : ℕ) : (∑ i : Fin n, if i.val < m then (0:ℤ) else 1) = ((n - m : ℕ) : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then (0:ℤ) else 1) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

theorem elem_mono {d : ℕ} (b : ℕ) : Monotone (elementary b : Fin d → ℤ) := by
  intro i j hij
  have := Fin.le_def.1 hij
  unfold elementary
  split_ifs <;> omega

theorem weight_low {k d : ℕ} {h : Fin k → ℕ} (hd : ∀ j, h j ≤ d) (b : ℕ) :
    weight (elementary b) (lowTable hd) = minBoxes d h b := by
  refine Finset.sum_congr rfl fun j _ => ?_
  exact count (h j) (d - b)

theorem weight_high {k d : ℕ} {h : Fin k → ℕ} (hd : ∀ j, h j ≤ d) (hh : Antitone h) (b : ℕ) :
    weight (elementary b) (highTable hd hh) = maxBoxes h b := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := count (h j) (h j - b)
  have h2 : h j - (h j - b) = min (h j) b := by omega
  rw [h2] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if d - h j + i.val < d - b then (0:ℤ) else 1) = _
  have := hd j
  have := i.isLt
  split_ifs <;> omega

theorem ord_schur {F Δ : Type} [Field F] {d k : ℕ} (h : Fin k → ℕ)
    (v : DivMap F Δ) (a : Δ → Fin d → Fˣ) (P : Δ) (T : Tableaux d h) :
    ord v P (schur h a P T) = weight (fun i => ord v P (a P i)) T := by
  simp only [schur, weight, ord_prod]

end OMA_Helpers

open OMA.S_mo_219918 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_219918.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F Δ _ d _ v t b h hd x y hx hy
    have hd0 : ∀ P, 0 < d := fun P => by have := hd P; omega
    constructor
    · rw [hyp_lo v _ x hx 0, sub_zero]
      intro P
      simp only [ord_diag v t b h]
      refine ⟨⟨⟨0, hd0 P⟩, ?_⟩, ?_⟩
      · have := hd P
        simp [elementary, this]
      · rintro _ ⟨i, rfl⟩
        simp only [elementary, Pi.zero_apply]
        split_ifs <;> simp
    · rw [hyp_hi v _ y hy (exceptional b), map_add]
      intro P
      simp only [ord_diag v t b h]
      have := hd P
      refine ⟨⟨⟨d - 1, by omega⟩, ?_⟩, ?_⟩
      · simp only [elementary, exceptional]
        split_ifs <;> omega
      · rintro _ ⟨i, rfl⟩
        have := i.isLt
        simp only [elementary, exceptional]
        split_ifs <;> omega
  · intro R _ b z x v
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    refine TrivSqZeroExt.ext ?_ ?_
    · rfl
    · show x.1 • v.2.1 i + MulOpposite.op (x.2.1 i) • v.1 = x.2.1 i * v.1 + x.1 * v.2.1 i
      simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
  · intro R _ b z x α v
    simp only [pairing, scaledCovector, tangent, mul_add, sub_mul, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_add_distrib]
    have e1 : ∀ i, α.2.1 i * (x.2.1 i * v.1) = x.2.1 i * α.2.1 i * v.1 := fun i => by ring
    have e2 : ∀ i, α.2.1 i * (x.1 * v.2.1 i) = x.1 * (α.2.1 i * v.2.1 i) := fun i => by ring
    simp only [e1, e2, mul_assoc]
    ring
  · intro R _ b z x v α
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Prod.ext rfl (Prod.ext ?_ rfl)
      funext i
      simp [shear]
    · refine Prod.ext ?_ rfl
      simp [dualShear]
    · refine Prod.ext rfl (Prod.ext ?_ rfl)
      funext i
      simp [shear, tangent]
    · refine Prod.ext ?_ rfl
      simp [dualShear, scaledCovector]
  · intro R _ b z u v α
    simp only [pairing, dualShear, shear, mul_sub, add_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    have e1 : ∀ i, α.2.1 i * (u i * v.1) = u i * α.2.1 i * v.1 := fun i => by ring
    simp only [e1]
    ring
  · intro R _ b z x h v α
    constructor
    · simp only [tangent, h, Prod.ext_iff, funext_iff]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨h1, fun i => ?_, h3⟩
        simp [h1]
    · simp only [scaledCovector, h, Prod.ext_iff, funext_iff]
      constructor
      · rintro ⟨_, h2, _⟩; exact h2
      · intro h2
        have h2' : ∀ i, α.2.1 i = 0 := h2
        refine ⟨?_, h2, fun i => ?_⟩ <;> simp [h2']
  · intro F I Δ _ _ _ v P O hO x c
    exact thresh v P O hO x c
  · intro F I Δ _ _ _ v P O hO x y A B ha hb
    exact le_antisymm (frame_le v P O hO y x B hb) (frame_le v P O hO x y A ha)
  · intro F Δ I _ _ _ v x c
    have h1 := hyp_lo v (fun _ _ => c) x (fun P => Or.inl fun _ _ => rfl)
      (v (Additive.ofMul c)) (fun P => by
        refine ⟨⟨Classical.arbitrary I, rfl⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact le_refl _)
    have h2 : (fun P i => c * x P i) = (fun _ _ => c) * x := rfl
    rw [h2, h1, map_sub, sub_eq_self]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩
  · intro F Δ I _ _ _ v a x y hx hy lo hi hl hh
    rw [hyp_lo v a x hx lo hl, hyp_hi v a y hy hi hh, map_sub, map_add]
    constructor <;> abel
  · intro F Δ _ d k h v a P T
    exact ord_schur h v a P T
  · intro k d h hd hh a ha
    exact extremal hd hh a ha
  · intro F Δ _ d k h hd hh v t b ht x y hx hy
    letI : Nonempty (Tableaux d h) := ⟨lowTable hd⟩
    have key : ∀ P, (fun T : Tableaux d h => ord v P (schur h (diag d t b) P T)) =
        weight (elementary (b P)) := fun P => by
      funext T
      rw [ord_schur]
      simp only [ord_diag v t b ht]
    have e1 := hyp_lo v _ x hx (fun P => minBoxes d h (b P)) (fun P => by
      rw [key, ← weight_low hd]
      exact (extremal hd hh _ (elem_mono _)).1)
    have e2 := hyp_hi v _ y hy (fun P => maxBoxes h (b P)) (fun P => by
      rw [key, ← weight_high hd hh]
      exact (extremal hd hh _ (elem_mono _)).2)
    simp only [schurDiv]
    rw [e1, e2, map_sub, map_add]
    constructor <;> abel
  · intro d b r
    simp [minBoxes, maxBoxes]
