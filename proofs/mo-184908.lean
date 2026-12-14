import OMAStatements.S_mo_184908

-- Problem: Bounds for coloring minimum-distance graphs (mo-184908)
-- Upstream: statements/mo-184908.lean (declaration OMA.S_mo_184908.main)
-- Credit: @indexasuna

namespace OMA.P_mo_184908

open OMA.S_mo_184908
open scoped BigOperators Matrix RealInnerProductSpace Classical

noncomputable section

/-! ## Part 1: Upper bound `(contactGraph x).Colorable (m + 1)` via hemisphere degeneracy -/

section Part1

private lemma contactGraph_colorable_of_boundsHemisphere
    (d m : ℕ) (hd : 0 < d) (hB : BoundsHemisphere d m) :
    ∀ (n : ℕ) (x : Fin n → Point d), Separated x → (contactGraph x).Colorable (m + 1) := by
  intro n
  induction n with
  | zero =>
    intro x _
    exact ⟨SimpleGraph.Coloring.mk Fin.elim0 (fun {v} => Fin.elim0 v)⟩
  | succ n ih =>
    intro x hsep
    let i0_coord : Fin d := ⟨0, hd⟩
    obtain ⟨i0, _, hi0_min⟩ :=
      Finset.exists_min_image Finset.univ (fun i : Fin (n + 1) => x i i0_coord) Finset.univ_nonempty
    let rest : Finset (Fin (n + 1)) := Finset.univ.erase i0
    have hrest_card : rest.card = n := by
      simp [rest]
    let eRest : Fin n ≃ rest := (rest.equivFin.trans (finCongr hrest_card)).symm
    let x' : Fin n → Point d := fun k => x (eRest k).1
    have hsep' : Separated x' := by
      intro a b hab
      apply hsep
      intro heq
      apply hab
      apply eRest.injective
      exact Subtype.ext heq
    obtain ⟨c'⟩ := ih x' hsep'
    -- Bound the degree of i0 in contactGraph x by m using BoundsHemisphere
    let N : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => (contactGraph x).Adj i0 j)
    have hN_le : N.card ≤ m := by
      let eN : Fin N.card ≃ N := N.equivFin.symm
      let y : Fin N.card → Point d := fun k => x (eN k).1 - x i0
      let u : Point d := EuclideanSpace.single i0_coord 1
      have hu_ne : u ≠ 0 := by
        intro h0
        have h1 : u i0_coord = 0 := by rw [h0]; rfl
        simp [u] at h1
      have hsep_y : Separated y := by
        intro a b hab
        have hne : (eN a).1 ≠ (eN b).1 := by
          intro heq
          apply hab
          apply eN.injective
          exact Subtype.ext heq
        have hdist : dist (y a) (y b) = dist (x (eN a).1) (x (eN b).1) := by
          simp [y, dist_eq_norm, sub_sub_sub_cancel_right]
        rw [hdist]
        exact hsep _ _ hne
      have hy_hemi : ∀ k : Fin N.card, ‖y k‖ = 1 ∧ 0 ≤ ∑ j : Fin d, u j * y k j := by
        intro k
        have hk_adj : (contactGraph x).Adj i0 (eN k).1 := (Finset.mem_filter.mp (eN k).2).2
        constructor
        · rw [← dist_eq_norm, dist_comm]
          exact hk_adj.2
        · have hsum : (∑ j : Fin d, u j * y k j) = y k i0_coord := by
            rw [Finset.sum_eq_single i0_coord]
            · simp [u]
            · intro j _ hne
              simp [u, EuclideanSpace.single_apply, hne]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          rw [hsum]
          have hsub : y k i0_coord = x (eN k).1 i0_coord - x i0 i0_coord := rfl
          rw [hsub]
          have hle := hi0_min (eN k).1 (Finset.mem_univ _)
          linarith
      exact hB N.card y u hu_ne hsep_y hy_hemi
    -- Pick a color unused by any neighbor of i0
    have hN_sub_rest : ∀ j ∈ N, j ∈ rest := by
      intro j hj
      have hadj := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_univ _⟩
    let used : Finset (Fin (m + 1)) :=
      N.attach.image (fun j => c' (eRest.symm ⟨j.1, hN_sub_rest j.1 j.2⟩))
    have hused_lt : used.card < Fintype.card (Fin (m + 1)) := by
      have h1 : used.card ≤ N.attach.card := Finset.card_image_le
      rw [Finset.card_attach, Fintype.card_fin] at *
      omega
    have hne_univ : used ≠ Finset.univ := by
      intro heq
      rw [heq, Finset.card_univ] at hused_lt
      exact lt_irrefl _ hused_lt
    obtain ⟨col, hcol_not⟩ : ∃ col : Fin (m + 1), col ∉ used := by
      by_contra hall
      push_neg at hall
      apply hne_univ
      ext a
      simp [hall a]
    let f : Fin (n + 1) → Fin (m + 1) := fun j =>
      if hj : j = i0 then col else c' (eRest.symm ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩)
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro a b hab
    by_cases ha : a = i0
    · subst ha
      have hb : b ≠ a := hab.1.symm
      simp only [f, dif_pos rfl, dif_neg hb]
      intro heq
      apply hcol_not
      refine Finset.mem_image.mpr ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩, Finset.mem_attach _ _, ?_⟩
      exact heq.symm
    · by_cases hb : b = i0
      · subst hb
        simp only [f, dif_neg ha, dif_pos rfl]
        intro heq
        apply hcol_not
        have hba : (contactGraph x).Adj b a := hab.symm
        refine Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩⟩, Finset.mem_attach _ _, ?_⟩
        exact heq
      · simp only [f, dif_neg ha, dif_neg hb]
        apply c'.valid
        refine ⟨?_, ?_⟩
        · intro heq
          apply hab.1
          have hsub : (⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩ : rest) =
              ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩ := eRest.symm.injective heq
          exact congrArg Subtype.val hsub
        · change dist (x (eRest (eRest.symm _)).1) (x (eRest (eRest.symm _)).1) = 1
          simp only [Equiv.apply_symm_apply]
          exact hab.2

end Part1

/-! ## Part 2: Finite-field GQ(q, q²) spectral embedding in `ℝ^(q³ - q² + q)` -/

section Part2

variable {p r : ℕ} [Fact p.Prime]

private abbrev F2 (p r : ℕ) [Fact p.Prime] := GaloisField p (2 * r)

private instance instFintypeF2 (p r : ℕ) [Fact p.Prime] : Fintype (F2 p r) :=
  Fintype.ofFinite _

private lemma card_F2 (hr : 0 < r) : Fintype.card (F2 p r) = (p ^ r) ^ 2 := by
  have h2r : 2 * r ≠ 0 := by omega
  rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * r) h2r]
  rw [← pow_mul, mul_comm]

private def frob (_hr : 0 < r) (x : F2 p r) : F2 p r := x ^ (p ^ r)

private lemma add_pow_prime_pow (k : ℕ) (x y : F2 p r) :
    (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    simpa [frobenius_def] using (frobenius (F2 p r) p).map_add (x ^ (p ^ k)) (y ^ (p ^ k))

private lemma frob_add (hr : 0 < r) (x y : F2 p r) :
    frob hr (x + y) = frob hr x + frob hr y := by
  unfold frob
  exact add_pow_prime_pow r x y

private lemma frob_mul (hr : 0 < r) (x y : F2 p r) :
    frob hr (x * y) = frob hr x * frob hr y := by
  unfold frob
  exact mul_pow x y (p ^ r)

private lemma frob_zero (hr : 0 < r) : frob hr (0 : F2 p r) = 0 := by
  unfold frob
  exact zero_pow (Nat.pos_iff_ne_zero.mp (pow_pos (Fact.out : p.Prime).pos r))

private lemma frob_one (hr : 0 < r) : frob hr (1 : F2 p r) = 1 := by
  unfold frob
  exact one_pow _

private lemma frob_neg (hr : 0 < r) (x : F2 p r) : frob hr (-x) = -frob hr x := by
  have h := frob_add hr x (-x)
  rw [add_neg_cancel, frob_zero hr] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma frob_sub (hr : 0 < r) (x y : F2 p r) :
    frob hr (x - y) = frob hr x - frob hr y := by
  rw [sub_eq_add_neg, frob_add hr, frob_neg hr, ← sub_eq_add_neg]

private lemma frob_inv (hr : 0 < r) (x : F2 p r) : frob hr x⁻¹ = (frob hr x)⁻¹ := by
  unfold frob
  exact inv_pow x _

private lemma frob_frob (hr : 0 < r) (x : F2 p r) : frob hr (frob hr x) = x := by
  unfold frob
  rw [← pow_mul, ← sq, ← card_F2 (p := p) hr]
  exact FiniteField.pow_card x

private lemma frob_injective (hr : 0 < r) : Function.Injective (frob (p := p) hr) :=
  Function.LeftInverse.injective (frob_frob hr)

private lemma frob_eq_zero_iff (hr : 0 < r) (x : F2 p r) : frob hr x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact frob_injective hr (h.trans (frob_zero hr).symm)
  · rintro rfl; exact frob_zero hr

private def InK (hr : 0 < r) (a : F2 p r) : Prop := frob hr a = a

private instance (hr : 0 < r) : DecidablePred (InK (p := p) hr) :=
  fun a => inferInstanceAs (Decidable (frob hr a = a))

private lemma InK_zero (hr : 0 < r) : InK (p := p) hr 0 := frob_zero hr
private lemma InK_one (hr : 0 < r) : InK (p := p) hr 1 := frob_one hr
private lemma InK_add (hr : 0 < r) {a b : F2 p r} (ha : InK hr a) (hb : InK hr b) :
    InK hr (a + b) := by
  unfold InK at *; rw [frob_add hr, ha, hb]
private lemma InK_neg (hr : 0 < r) {a : F2 p r} (ha : InK hr a) : InK hr (-a) := by
  unfold InK at *; rw [frob_neg hr, ha]
private lemma InK_sub (hr : 0 < r) {a b : F2 p r} (ha : InK hr a) (hb : InK hr b) :
    InK hr (a - b) := by
  unfold InK at *; rw [frob_sub hr, ha, hb]
private lemma InK_mul (hr : 0 < r) {a b : F2 p r} (ha : InK hr a) (hb : InK hr b) :
    InK hr (a * b) := by
  unfold InK at *; rw [frob_mul hr, ha, hb]
private lemma InK_inv (hr : 0 < r) {a : F2 p r} (ha : InK hr a) : InK hr a⁻¹ := by
  unfold InK at *; rw [frob_inv hr, ha]

private def Nm (hr : 0 < r) (a : F2 p r) : F2 p r := a * frob hr a
private def Tr (hr : 0 < r) (a : F2 p r) : F2 p r := a + frob hr a

private lemma Nm_eq_pow (hr : 0 < r) (a : F2 p r) : Nm hr a = a ^ (p ^ r + 1) := by
  unfold Nm frob
  rw [pow_succ, mul_comm]

private lemma Nm_inK (hr : 0 < r) (a : F2 p r) : InK hr (Nm hr a) := by
  unfold InK Nm
  rw [frob_mul hr, frob_frob hr, mul_comm]

private lemma Nm_mul (hr : 0 < r) (a b : F2 p r) : Nm hr (a * b) = Nm hr a * Nm hr b := by
  unfold Nm
  rw [frob_mul hr]
  ring

private lemma Nm_eq_zero_iff (hr : 0 < r) (a : F2 p r) : Nm hr a = 0 ↔ a = 0 := by
  unfold Nm
  rw [mul_eq_zero, frob_eq_zero_iff hr, or_self]

private lemma Nm_inv (hr : 0 < r) (a : F2 p r) : Nm hr a⁻¹ = (Nm hr a)⁻¹ := by
  unfold Nm
  rw [frob_inv hr, mul_inv]

private lemma Tr_inK (hr : 0 < r) (a : F2 p r) : InK hr (Tr hr a) := by
  unfold InK Tr
  rw [frob_add hr, frob_frob hr, add_comm]

private lemma Tr_add (hr : 0 < r) (a b : F2 p r) : Tr hr (a + b) = Tr hr a + Tr hr b := by
  unfold Tr
  rw [frob_add hr]
  ring

private lemma Tr_neg (hr : 0 < r) (a : F2 p r) : Tr hr (-a) = -Tr hr a := by
  unfold Tr
  rw [frob_neg hr]
  ring

private lemma Tr_mul_inK (hr : 0 < r) {c : F2 p r} (hc : InK hr c) (a : F2 p r) :
    Tr hr (c * a) = c * Tr hr a := by
  unfold Tr
  rw [frob_mul hr, hc]
  ring

private lemma Tr_frob (hr : 0 < r) (a : F2 p r) : Tr hr (frob hr a) = Tr hr a := by
  unfold Tr
  rw [frob_frob hr, add_comm]

private lemma card_roots_pow_sub_eq_le (n : ℕ) (hn : 1 ≤ n) (c : F2 p r) :
    (Finset.univ.filter (fun a : F2 p r => a ^ n = c)).card ≤ n := by
  open Polynomial in
  let P : (F2 p r)[X] := X ^ n - C c
  have hdeg : P.natDegree = n := by
    have hlt : (C c : (F2 p r)[X]).natDegree < (X ^ n : (F2 p r)[X]).natDegree := by
      simp [Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hne : P ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hdeg, Polynomial.natDegree_zero] at this
    omega
  have hsub : Finset.univ.filter (fun a : F2 p r => a ^ n = c) ⊆ P.roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simp [P, ha.2]
  calc
    (Finset.univ.filter (fun a : F2 p r => a ^ n = c)).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = n := hdeg

private lemma card_InK_le (hr : 0 < r) :
    (Finset.univ.filter (fun a : F2 p r => InK hr a)).card ≤ p ^ r := by
  open Polynomial in
  let q := p ^ r
  have hq : 2 ≤ q := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  let P : (F2 p r)[X] := X ^ q - X
  have hdeg : P.natDegree = q := by
    have hlt : (X : (F2 p r)[X]).natDegree < (X ^ q : (F2 p r)[X]).natDegree := by
      simp [Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hne : P ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hdeg, Polynomial.natDegree_zero] at this
    omega
  have hsub : Finset.univ.filter (fun a : F2 p r => InK hr a) ⊆ P.roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    have hfa : a ^ q = a := ha.2
    simp [P, hfa]
  calc
    (Finset.univ.filter (fun a : F2 p r => InK hr a)).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = q := hdeg

private lemma card_kerTr_le (hr : 0 < r) :
    (Finset.univ.filter (fun a : F2 p r => Tr hr a = 0)).card ≤ p ^ r := by
  open Polynomial in
  let q := p ^ r
  have hq : 2 ≤ q := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  let P : (F2 p r)[X] := X ^ q + X
  have hdeg : P.natDegree = q := by
    have hlt : (X : (F2 p r)[X]).natDegree < (X ^ q : (F2 p r)[X]).natDegree := by
      simp [Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hne : P ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hdeg, Polynomial.natDegree_zero] at this
    omega
  have hsub : Finset.univ.filter (fun a : F2 p r => Tr hr a = 0) ⊆ P.roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    have hta : a + a ^ q = 0 := ha.2
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    rw [add_comm]
    exact hta
  calc
    (Finset.univ.filter (fun a : F2 p r => Tr hr a = 0)).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = q := hdeg

private lemma card_InK_and_Nm_fibers (hr : 0 < r) :
    (Finset.univ.filter (fun a : F2 p r => InK hr a)).card = p ^ r ∧
    ∀ t : F2 p r, InK hr t → t ≠ 0 →
      (Finset.univ.filter (fun a : F2 p r => Nm hr a = t)).card = p ^ r + 1 := by
  let q := p ^ r
  have hq : 2 ≤ q := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  let Kset : Finset (F2 p r) := Finset.univ.filter (fun a => InK hr a)
  let Kz : Finset (F2 p r) := Kset.erase 0
  have h0K : (0 : F2 p r) ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, InK_zero hr⟩
  have hKz_card : Kz.card + 1 = Kset.card := Finset.card_erase_add_one h0K
  have hK_le : Kset.card ≤ q := card_InK_le hr
  let Fz : Finset (F2 p r) := Finset.univ.erase 0
  have hFz_card : Fz.card = q ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_F2 hr]
  have hfib_le : ∀ t ∈ Kz, (Fz.filter (fun a => Nm hr a = t)).card ≤ q + 1 := by
    intro t _
    calc
      (Fz.filter (fun a => Nm hr a = t)).card
          ≤ (Finset.univ.filter (fun a : F2 p r => a ^ (q + 1) = t)).card := by
            apply Finset.card_le_card
            intro a ha
            rw [Finset.mem_filter] at ha ⊢
            exact ⟨Finset.mem_univ _, by rw [← Nm_eq_pow hr]; exact ha.2⟩
      _ ≤ q + 1 := card_roots_pow_sub_eq_le (q + 1) (by omega) t
  have hmaps : ∀ a ∈ Fz, Nm hr a ∈ Kz := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    exact Finset.mem_erase.mpr ⟨(Nm_eq_zero_iff hr a).not.mpr ha0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nm_inK hr a⟩⟩
  have hsum_eq : ∑ t ∈ Kz, (Fz.filter (fun a => Nm hr a = t)).card = Fz.card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hsum_le : ∑ t ∈ Kz, (Fz.filter (fun a => Nm hr a = t)).card ≤ Kz.card * (q + 1) := by
    calc
      ∑ t ∈ Kz, (Fz.filter (fun a => Nm hr a = t)).card
          ≤ ∑ _t ∈ Kz, (q + 1) := Finset.sum_le_sum hfib_le
      _ = Kz.card * (q + 1) := by simp
  have hq2 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  have hKz_eq : Kz.card = q - 1 := by
    have h1 : (q - 1) * (q + 1) ≤ Kz.card * (q + 1) := by
      rw [← hq2, ← hFz_card, ← hsum_eq]; exact hsum_le
    have h2 : q - 1 ≤ Kz.card := Nat.le_of_mul_le_mul_right h1 (by omega)
    omega
  have hK_eq : Kset.card = q := by omega
  refine ⟨hK_eq, ?_⟩
  intro t ht ht0
  have htKz : t ∈ Kz := Finset.mem_erase.mpr ⟨ht0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hsum_exact : ∑ s ∈ Kz, (Fz.filter (fun a => Nm hr a = s)).card = ∑ _s ∈ Kz, (q + 1) := by
    rw [hsum_eq, hFz_card, hq2, Finset.sum_const, smul_eq_mul, hKz_eq]
  have hall_eq : ∀ s ∈ Kz, (Fz.filter (fun a => Nm hr a = s)).card = q + 1 := by
    intro s hs
    by_contra hne
    have hlt : (Fz.filter (fun a => Nm hr a = s)).card < q + 1 :=
      lt_of_le_of_ne (hfib_le s hs) hne
    have hstrict := Finset.sum_lt_sum hfib_le ⟨s, hs, hlt⟩
    omega
  have hfilt : Finset.univ.filter (fun a : F2 p r => Nm hr a = t) = Fz.filter (fun a => Nm hr a = t) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fz, Finset.mem_erase, and_true]
    constructor
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      rw [Nm, zero_mul] at h
      exact ht0 h.symm
    · exact fun h => h.2
  rw [hfilt]
  exact hall_eq t htKz

private lemma card_Tr_fibers (hr : 0 < r) :
    ∀ t : F2 p r, InK hr t →
      (Finset.univ.filter (fun a : F2 p r => Tr hr a = t)).card = p ^ r := by
  let q := p ^ r
  let Kset : Finset (F2 p r) := Finset.univ.filter (fun a => InK hr a)
  have hK_card : Kset.card = q := (card_InK_and_Nm_fibers hr).1
  have hker_le : (Finset.univ.filter (fun a : F2 p r => Tr hr a = 0)).card ≤ q := card_kerTr_le hr
  have hfib_le : ∀ t ∈ Kset, (Finset.univ.filter (fun a : F2 p r => Tr hr a = t)).card ≤ q := by
    intro t _
    by_cases hne : (Finset.univ.filter (fun a : F2 p r => Tr hr a = t)).Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      have ha0' : Tr hr a0 = t := (Finset.mem_filter.mp ha0).2
      have hcard : (Finset.univ.filter (fun a : F2 p r => Tr hr a = t)).card =
          (Finset.univ.filter (fun a : F2 p r => Tr hr a = 0)).card := by
        refine Finset.card_bij (fun a _ => a - a0) ?_ ?_ ?_
        · intro a ha
          have hta : Tr hr a = t := (Finset.mem_filter.mp ha).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [sub_eq_add_neg, Tr_add hr, Tr_neg hr, hta, ha0', add_neg_cancel]
        · intro a _ b _ hab
          exact sub_left_inj.mp hab
        · intro b hb
          have htb : Tr hr b = 0 := (Finset.mem_filter.mp hb).2
          refine ⟨b + a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right b a0⟩
          rw [Tr_add hr, htb, ha0', zero_add]
      rw [hcard]; exact hker_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hmaps : ∀ a ∈ (Finset.univ : Finset (F2 p r)), Tr hr a ∈ Kset := by
    intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Tr_inK hr a⟩
  have hsum_eq : ∑ t ∈ Kset, (Finset.univ.filter (fun a : F2 p r => Tr hr a = t)).card = q ^ 2 := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_univ, card_F2 hr]
  have hsum_const : ∑ _t ∈ Kset, q = q ^ 2 := by
    rw [Finset.sum_const, smul_eq_mul, hK_card, sq]
  intro t ht
  have htK : t ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  by_contra hne
  have hlt : (Finset.univ.filter (fun a : F2 p r => Tr hr a = t)).card < q :=
    lt_of_le_of_ne (hfib_le t htK) hne
  have hstrict := Finset.sum_lt_sum hfib_le ⟨t, htK, hlt⟩
  omega

private lemma exists_nonzero_kerTr (hr : 0 < r) :
    ∃ e : F2 p r, e ≠ 0 ∧ Tr hr e = 0 := by
  have hcard := card_Tr_fibers (p := p) hr 0 (InK_zero hr)
  have hq : 2 ≤ p ^ r := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hne : ((Finset.univ.filter (fun a : F2 p r => Tr hr a = 0)).erase 0).Nonempty := by
    rw [← Finset.card_pos]
    have h0 : (0 : F2 p r) ∈ Finset.univ.filter (fun a : F2 p r => Tr hr a = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Tr, frob_zero hr]⟩
    rw [Finset.card_erase_of_mem h0, hcard]
    omega
  obtain ⟨e, he⟩ := hne
  exact ⟨e, (Finset.mem_erase.mp he).1, (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2⟩

private lemma kerTr_eq_K_mul (hr : 0 < r) {e : F2 p r} (he0 : e ≠ 0) (heT : Tr hr e = 0)
    (b : F2 p r) : Tr hr b = 0 ↔ ∃ t : F2 p r, InK hr t ∧ b = t * e := by
  constructor
  · intro hb
    refine ⟨b * e⁻¹, ?_, by field_simp [he0]⟩
    have hfe : frob hr e = -e := eq_neg_of_add_eq_zero_right heT
    have hfb : frob hr b = -b := eq_neg_of_add_eq_zero_right hb
    unfold InK
    rw [frob_mul hr, frob_inv hr, hfb, hfe, inv_neg, neg_mul_neg]
  · rintro ⟨t, ht, rfl⟩
    rw [Tr_mul_inK hr ht, heT, mul_zero]

/-! ### Hermitian form `H` and elliptic quadric `Q(u) = H(u, u) = 0` on `F2³` -/

private abbrev W3 (p r : ℕ) [Fact p.Prime] := Fin 3 → F2 p r

private def Hform (hr : 0 < r) (u v : W3 p r) : F2 p r :=
  ∑ i : Fin 3, u i * frob hr (v i)

private abbrev Qform (hr : 0 < r) (u : W3 p r) : F2 p r := Hform hr u u
private def Bform (hr : 0 < r) (u v : W3 p r) : F2 p r := Tr hr (Hform hr u v)

private lemma Hform_add_left (hr : 0 < r) (u v w : W3 p r) :
    Hform hr (u + v) w = Hform hr u w + Hform hr v w := by
  simp only [Hform, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma Hform_sub_left (hr : 0 < r) (u v w : W3 p r) :
    Hform hr (u - v) w = Hform hr u w - Hform hr v w := by
  simp only [Hform, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma Hform_add_right (hr : 0 < r) (u v w : W3 p r) :
    Hform hr u (v + w) = Hform hr u v + Hform hr u w := by
  simp only [Hform, Pi.add_apply, frob_add hr, mul_add, Finset.sum_add_distrib]

private lemma Hform_smul_left (hr : 0 < r) (c : F2 p r) (u v : W3 p r) :
    Hform hr (c • u) v = c * Hform hr u v := by
  simp only [Hform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma Hform_smul_right (hr : 0 < r) (c : F2 p r) (u v : W3 p r) :
    Hform hr u (c • v) = frob hr c * Hform hr u v := by
  simp only [Hform, Pi.smul_apply, smul_eq_mul, frob_mul hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma Hform_symm (hr : 0 < r) (u v : W3 p r) :
    Hform hr v u = frob hr (Hform hr u v) := by
  unfold Hform
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [frob_add hr, frob_mul hr, frob_frob hr]
  ring

private lemma Qform_inK (hr : 0 < r) (u : W3 p r) : InK hr (Qform hr u) := by
  unfold InK Qform
  rw [← Hform_symm hr]

private lemma Qform_smul (hr : 0 < r) (c : F2 p r) (u : W3 p r) :
    Qform hr (c • u) = Nm hr c * Qform hr u := by
  unfold Qform Nm
  rw [Hform_smul_left hr, Hform_smul_right hr]
  ring

private lemma Qform_add (hr : 0 < r) (u v : W3 p r) :
    Qform hr (u + v) = Qform hr u + Qform hr v + Bform hr u v := by
  unfold Qform Bform Tr
  rw [Hform_add_left hr, Hform_add_right hr, Hform_add_right hr, ← Hform_symm hr u v]
  ring

private lemma Bform_symm (hr : 0 < r) (u v : W3 p r) : Bform hr u v = Bform hr v u := by
  unfold Bform
  rw [Hform_symm hr u v, Tr_frob hr]

private lemma Bform_smul_left (hr : 0 < r) {c : F2 p r} (hc : InK hr c) (u v : W3 p r) :
    Bform hr (c • u) v = c * Bform hr u v := by
  unfold Bform
  rw [Hform_smul_left hr, Tr_mul_inK hr hc]

private lemma Bform_smul_right (hr : 0 < r) {c : F2 p r} (hc : InK hr c) (u v : W3 p r) :
    Bform hr u (c • v) = c * Bform hr u v := by
  rw [Bform_symm hr, Bform_smul_left hr hc, Bform_symm hr]

private lemma card_U (hr : 0 < r) :
    (Finset.univ.filter (fun u : W3 p r => u ≠ 0 ∧ Qform hr u = 0)).card =
      ((p ^ r) ^ 2 - 1) * ((p ^ r) ^ 3 + 1) := by
  let q := p ^ r
  have hq_def : q = p ^ r := rfl
  have hq : 2 ≤ q := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨hK_card, hNm_card⟩ := card_InK_and_Nm_fibers (p := p) hr
  let Kset : Finset (F2 p r) := Finset.univ.filter (fun a => InK hr a)
  let Kz : Finset (F2 p r) := Kset.erase 0
  have h0K : (0 : F2 p r) ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, InK_zero hr⟩
  have hKz_card : Kz.card = q - 1 := by
    have h1 : Kz.card + 1 = Kset.card := Finset.card_erase_add_one h0K
    have h2 : Kset.card = q := hK_card
    omega
  -- Count all u : W3 with Qform hr u = 0 (including 0) by fiber over (Nm(u 0), Nm(u 1)) ∈ K × K
  let allZero := Finset.univ.filter (fun u : W3 p r => Qform hr u = 0)
  have h0_mem : (0 : W3 p r) ∈ allZero := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [Qform, Hform]
  have hU_eq : Finset.univ.filter (fun u : W3 p r => u ≠ 0 ∧ Qform hr u = 0) = allZero.erase 0 := by
    ext u
    simp [allZero, and_comm]
  have hfib_Nm : ∀ t : F2 p r, InK hr t →
      (Finset.univ.filter (fun a : F2 p r => Nm hr a = t)).card = if t = 0 then 1 else q + 1 := by
    intro t ht
    split_ifs with h0
    · subst h0
      have hsing : Finset.univ.filter (fun a : F2 p r => Nm hr a = 0) = {0} := by
        ext a; simp [Nm_eq_zero_iff hr]
      rw [hsing, Finset.card_singleton]
    · exact hNm_card t ht h0
  let fiber (t0 t1 : F2 p r) : Finset (W3 p r) :=
    allZero.filter (fun u => Nm hr (u 0) = t0 ∧ Nm hr (u 1) = t1)
  have hfiber_card : ∀ t0 ∈ Kset, ∀ t1 ∈ Kset,
      (fiber t0 t1).card =
        (if t0 = 0 then 1 else q + 1) * (if t1 = 0 then 1 else q + 1) *
          (if t0 + t1 = 0 then 1 else q + 1) := by
    intro t0 ht0 t1 ht1
    have ht0K : InK hr t0 := (Finset.mem_filter.mp ht0).2
    have ht1K : InK hr t1 := (Finset.mem_filter.mp ht1).2
    have ht2K : InK hr (-(t0 + t1)) := InK_neg hr (InK_add hr ht0K ht1K)
    let S0 := Finset.univ.filter (fun a : F2 p r => Nm hr a = t0)
    let S1 := Finset.univ.filter (fun a : F2 p r => Nm hr a = t1)
    let S2 := Finset.univ.filter (fun a : F2 p r => Nm hr a = -(t0 + t1))
    have hbij : (fiber t0 t1).card = ((S0 ×ˢ S1) ×ˢ S2).card := by
      refine Finset.card_bij (fun u _ => ((u 0, u 1), u 2)) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        have hQ : Nm hr (u 0) + Nm hr (u 1) + Nm hr (u 2) = 0 := by
          have h0 := (Finset.mem_filter.mp hu.1).2
          simpa [Qform, Hform, Nm, Fin.sum_univ_three] using h0
        have h2 : Nm hr (u 2) = -(t0 + t1) := by
          rw [hu.2.1, hu.2.2] at hQ
          exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hQ)
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      · intro u _ v _ huv
        ext i
        fin_cases i
        · exact congrArg (fun x => x.1.1) huv
        · exact congrArg (fun x => x.1.2) huv
        · exact congrArg Prod.snd huv
      · rintro ⟨⟨a0, a1⟩, a2⟩ hmem
        simp only [Finset.mem_product, S0, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        refine ⟨![a0, a1, a2], ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmem.1.1, hmem.1.2⟩
        simp only [Qform, Hform, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        change Nm hr a0 + Nm hr a1 + Nm hr a2 = 0
        rw [hmem.1.1, hmem.1.2, hmem.2, add_neg_cancel]
    rw [hbij, Finset.card_product, Finset.card_product, hfib_Nm t0 ht0K, hfib_Nm t1 ht1K,
      hfib_Nm (-(t0 + t1)) ht2K, neg_eq_zero]
  have hall_sum : allZero.card = ∑ t ∈ Kset ×ˢ Kset, (fiber t.1 t.2).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := allZero) (t := Kset ×ˢ Kset) (f := fun u => (Nm hr (u 0), Nm hr (u 1)))
      (fun u _ => Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nm_inK hr (u 0)⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nm_inK hr (u 1)⟩⟩)
    rw [h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1; ext u; simp [fiber, Prod.ext_iff]
  have hsum_val : ∑ t ∈ Kset ×ˢ Kset, (fiber t.1 t.2).card =
      1 + (q ^ 2 - 1) * (q ^ 3 + 1) := by
    rw [Finset.sum_product]
    have hrewrite : ∀ t0 ∈ Kset,
        ∑ t1 ∈ Kset, (fiber t0 t1).card =
          if t0 = 0 then 1 + (q - 1) * (q + 1) ^ 2
          else (q + 1) ^ 2 + (q + 1) ^ 2 + (q - 2) * (q + 1) ^ 3 := by
      intro t0 ht0
      have hterm : ∑ t1 ∈ Kset, (fiber t0 t1).card =
          ∑ t1 ∈ Kset, (if t0 = 0 then 1 else q + 1) * (if t1 = 0 then 1 else q + 1) *
            (if t0 + t1 = 0 then 1 else q + 1) :=
        Finset.sum_congr rfl fun t1 ht1 => hfiber_card t0 ht0 t1 ht1
      rw [hterm]
      split_ifs with h0
      · subst h0
        rw [← Finset.add_sum_erase _ _ h0K]
        have hrest : ∑ t1 ∈ Kz, (1 * (if t1 = 0 then 1 else q + 1) * (if 0 + t1 = 0 then 1 else q + 1)) =
            ∑ _t1 ∈ Kz, (q + 1) ^ 2 := by
          refine Finset.sum_congr rfl fun t1 ht1 => ?_
          have ht10 : t1 ≠ 0 := (Finset.mem_erase.mp ht1).1
          simp [ht10, sq]
        have hhead : (1 * (if (0 : F2 p r) = 0 then 1 else q + 1) *
            (if (0 : F2 p r) + 0 = 0 then 1 else q + 1)) = 1 := by simp
        rw [hhead, show Kset.erase 0 = Kz from rfl, hrest, Finset.sum_const, smul_eq_mul, hKz_card]
      · have hnegK : -t0 ∈ Kset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, InK_neg hr (Finset.mem_filter.mp ht0).2⟩
        have hneg_mem_Kz : -t0 ∈ Kz := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr h0, hnegK⟩
        rw [← Finset.add_sum_erase _ _ h0K, show Kset.erase 0 = Kz from rfl,
          ← Finset.add_sum_erase _ _ hneg_mem_Kz]
        have hrest : ∑ t1 ∈ Kz.erase (-t0),
            (q + 1) * (if t1 = 0 then 1 else q + 1) * (if t0 + t1 = 0 then 1 else q + 1) =
            ∑ _t1 ∈ Kz.erase (-t0), (q + 1) ^ 3 := by
          refine Finset.sum_congr rfl fun t1 ht1 => ?_
          have h1 : t1 ≠ -t0 := (Finset.mem_erase.mp ht1).1
          have h2 : t1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht1).2).1
          have h3 : t0 + t1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_right h)
          simp [h2, h3]; ring
        rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hneg_mem_Kz, hKz_card]
        have hne_neg : -t0 ≠ 0 := neg_ne_zero.mpr h0
        simp [h0, hne_neg, add_neg_cancel, Nat.sub_sub]
        ring
    rw [Finset.sum_congr rfl hrewrite, ← Finset.add_sum_erase _ _ h0K]
    have hrest : ∑ t0 ∈ Kz, (if t0 = 0 then 1 + (q - 1) * (q + 1) ^ 2
          else (q + 1) ^ 2 + (q + 1) ^ 2 + (q - 2) * (q + 1) ^ 3) =
        ∑ _t0 ∈ Kz, ((q + 1) ^ 2 + (q + 1) ^ 2 + (q - 2) * (q + 1) ^ 3) := by
      refine Finset.sum_congr rfl fun t0 ht0 => ?_
      simp [(Finset.mem_erase.mp ht0).1]
    rw [if_pos rfl, show Kset.erase 0 = Kz from rfl, hrest, Finset.sum_const, smul_eq_mul, hKz_card]
    zify [show 1 ≤ q by omega, show 2 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [hU_eq, Finset.card_erase_of_mem h0_mem, hall_sum, hsum_val, Nat.add_sub_cancel_left]

/-- Every `u ≠ 0` with `Q(u) = 0` extends to a hyperbolic Hermitian basis `(u, v1, w0)` of `W3`
    with `Q(u) = Q(v1) = 0`, `H(v1, u) = 1`, `H(w0, u) = H(w0, v1) = 0`, `Q(w0) = 1`. -/
private lemma exists_hyperbolic_basis (hr : 0 < r) (u : W3 p r) (hu0 : u ≠ 0) (huQ : Qform hr u = 0) :
    ∃ (v1 w0 : W3 p r),
      Qform hr v1 = 0 ∧ Hform hr v1 u = 1 ∧
      Hform hr w0 u = 0 ∧ Hform hr w0 v1 = 0 ∧ Qform hr w0 = 1 := by
  -- Pick i with u i ≠ 0, so H(e_i, u) = frob (u i) ≠ 0
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 3, u i0 ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hu0 (funext hall)
  let e : Fin 3 → W3 p r := fun k j => if j = k then 1 else 0
  have hHe : ∀ k, Hform hr (e k) u = frob hr (u k) := by
    intro k
    unfold Hform
    rw [Finset.sum_eq_single k]
    · simp [e]
    · intro j _ hne; simp [e, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfi0 : frob hr (u i0) ≠ 0 := (frob_eq_zero_iff hr _).not.mpr hi0
  let v0 : W3 p r := (frob hr (u i0))⁻¹ • e i0
  have hHv0 : Hform hr v0 u = 1 := by
    rw [Hform_smul_left hr, hHe, inv_mul_cancel₀ hfi0]
  -- Pick two distinct indices j1, j2 ≠ i0 and project e j1, e j2 onto u^⊥
  let proj (x : W3 p r) : W3 p r := x - Hform hr x u • v0
  have hproj_perp : ∀ x, Hform hr (proj x) u = 0 := by
    intro x
    simp only [proj, Hform_sub_left hr, Hform_smul_left hr, hHv0, mul_one, sub_self]
  -- At least one of proj (e 0), proj (e 1), proj (e 2) is not in F • u (since dim_F(W3) = 3)
  have hex_w : ∃ w : W3 p r, Hform hr w u = 0 ∧ ∀ c : F2 p r, w ≠ c • u := by
    by_contra hall
    push_neg at hall
    choose c hc using fun k : Fin 3 => hall (proj (e k)) (hproj_perp (e k))
    have hcard_W3 : Fintype.card (W3 p r) = (Fintype.card (F2 p r)) ^ 3 := by
      simp [W3]
    let f : F2 p r × F2 p r → W3 p r := fun ab => ab.1 • u + ab.2 • v0
    have hsurj : Function.Surjective f := by
      intro x
      refine ⟨(∑ k : Fin 3, x k * c k, ∑ k : Fin 3, x k * Hform hr (e k) u), ?_⟩
      ext j
      have hx : x = ∑ k : Fin 3, x k • e k := by
        ext m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hek : ∀ k : Fin 3, e k = c k • u + Hform hr (e k) u • v0 := by
        intro k
        have := hc k
        exact eq_add_of_sub_eq this
      have hrhs : x j = ∑ k : Fin 3, x k * (c k * u j + Hform hr (e k) u * v0 j) := by
        have h1 := congrFun hx j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2 := congrFun (hek k) j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
        rw [h2]
      rw [hrhs]
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_add, mul_assoc,
        Finset.sum_add_distrib]
    have hle := Fintype.card_le_of_surjective f hsurj
    rw [Fintype.card_prod, hcard_W3, card_F2 hr] at hle
    have hq : 2 ≤ p ^ r := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
    have hq2 : 4 ≤ (p ^ r) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨w, hwu, hw_nlin⟩ := hex_w
  -- Prove Q(w) ≠ 0!
  have hQw_ne : Qform hr w ≠ 0 := by
    intro hQw
    have hdet : ∃ i j : Fin 3, u i * w j - u j * w i ≠ 0 := by
      by_contra h0
      push_neg at h0
      apply hw_nlin (w i0 * (u i0)⁻¹)
      ext k
      have hk := h0 i0 k
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 : u i0 * w k = u k * w i0 := sub_eq_zero.mp hk
      field_simp [hi0]
      linear_combination h1
    obtain ⟨i1, i2, hminor⟩ := hdet
    have hfminor : frob hr (u i1) * frob hr (w i2) - frob hr (u i2) * frob hr (w i1) ≠ 0 := by
      rw [← frob_mul hr, ← frob_mul hr, ← frob_sub hr]
      exact (frob_eq_zero_iff hr _).not.mpr hminor
    let φ : W3 p r → F2 p r × F2 p r := fun x => (Hform hr x u, Hform hr x w)
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨a, b⟩
      let Δ := frob hr (u i1) * frob hr (w i2) - frob hr (u i2) * frob hr (w i1)
      let c1 := (a * frob hr (w i2) - b * frob hr (u i2)) * Δ⁻¹
      let c2 := (b * frob hr (u i1) - a * frob hr (w i1)) * Δ⁻¹
      refine ⟨c1 • e i1 + c2 • e i2, ?_⟩
      have hHw : ∀ k, Hform hr (e k) w = frob hr (w k) := by
        intro k; unfold Hform
        rw [Finset.sum_eq_single k]
        · simp [e]
        · intro j _ hne; simp [e, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [φ, Hform_add_left hr, Hform_smul_left hr, hHe, hHw]
      have hΔ : Δ ≠ 0 := hfminor
      ext
      · change c1 * frob hr (u i1) + c2 * frob hr (u i2) = a
        simp only [c1, c2]
        field_simp [hΔ]
        simp only [Δ]; ring
      · change c1 * frob hr (w i1) + c2 * frob hr (w i2) = b
        simp only [c1, c2]
        field_simp [hΔ]
        simp only [Δ]; ring
    let Kφ : Finset (W3 p r) := Finset.univ.filter (fun x => φ x = (0, 0))
    have hKφ_ge : (Fintype.card (F2 p r)) ^ 2 ≤ Kφ.card := by
      let g : F2 p r × F2 p r → W3 p r := fun ab => ab.1 • u + ab.2 • w
      have hginj : Function.Injective g := by
        rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        have hsub : (a1 - a2) • u + (b1 - b2) • w = 0 := by
          ext k
          have hk := congrFun h k
          simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
          linear_combination hk
        by_cases hb : b1 = b2
        · subst hb
          simp only [sub_self, zero_smul, add_zero] at hsub
          have ha : a1 - a2 = 0 := by
            by_contra hne
            have := congrFun hsub i0
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
            rcases this with h1 | h2
            · exact hne h1
            · exact hi0 h2
          exact Prod.ext (sub_eq_zero.mp ha) rfl
        · exfalso
          apply hw_nlin (-(a1 - a2) * (b1 - b2)⁻¹)
          have hne : b1 - b2 ≠ 0 := sub_ne_zero.mpr hb
          ext k
          have hk := congrFun hsub k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
          field_simp [hne]
          linear_combination hk
      have hg_mem : ∀ ab : F2 p r × F2 p r, g ab ∈ Kφ := by
        rintro ⟨a, b⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have huw : Hform hr u w = 0 := by rw [Hform_symm hr, hwu, frob_zero hr]
        simp only [φ, g, Hform_add_left hr, Hform_smul_left hr, huQ, hwu, huw, hQw, mul_zero, add_zero]
      have himg : (Finset.univ.image g).card ≤ Kφ.card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨ab, _, rfl⟩ := Finset.mem_image.mp hx
          exact hg_mem ab
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_prod, ← sq] at himg
      exact himg
    have hfib_eq : ∀ y : F2 p r × F2 p r,
        (Finset.univ.filter (fun x => φ x = y)).card = Kφ.card := by
      intro y
      obtain ⟨x0, hx0⟩ := hφ_surj y
      have hx01 : Hform hr x0 u = y.1 := congrArg Prod.fst hx0
      have hx02 : Hform hr x0 w = y.2 := congrArg Prod.snd hx0
      refine Finset.card_bij (fun x _ => x - x0) ?_ ?_ ?_
      · intro x hx
        have hfx : φ x = y := (Finset.mem_filter.mp hx).2
        have hfx1 : Hform hr x u = y.1 := congrArg Prod.fst hfx
        have hfx2 : Hform hr x w = y.2 := congrArg Prod.snd hfx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : Hform hr (x - x0) u = 0 := by
          rw [Hform_sub_left hr, hfx1, hx01, sub_self]
        have h2 : Hform hr (x - x0) w = 0 := by
          rw [Hform_sub_left hr, hfx2, hx02, sub_self]
        exact Prod.ext h1 h2
      · intro a _ b _ hab; exact sub_left_inj.mp hab
      · intro z hz
        have hfz := (Finset.mem_filter.mp hz).2
        have hfz1 : Hform hr z u = 0 := congrArg Prod.fst hfz
        have hfz2 : Hform hr z w = 0 := congrArg Prod.snd hfz
        refine ⟨z + x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right z x0⟩
        refine Prod.ext ?_ ?_
        · change Hform hr (z + x0) u = y.1
          rw [Hform_add_left hr, hfz1, hx01, zero_add]
        · change Hform hr (z + x0) w = y.2
          rw [Hform_add_left hr, hfz2, hx02, zero_add]
    have htotal : Fintype.card (W3 p r) = (Fintype.card (F2 p r)) ^ 2 * Kφ.card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (W3 p r)))
        (t := (Finset.univ : Finset (F2 p r × F2 p r))) (f := φ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ] at h1
      rw [h1, Finset.sum_congr rfl fun y _ => hfib_eq y, Finset.sum_const, smul_eq_mul,
        Finset.card_univ, Fintype.card_prod, ← sq]
    have hcard_W3 : Fintype.card (W3 p r) = (Fintype.card (F2 p r)) ^ 3 := by simp [W3]
    rw [hcard_W3] at htotal
    have hF_ge : 4 ≤ Fintype.card (F2 p r) := by
      rw [card_F2 hr]
      have hq : 2 ≤ p ^ r := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
      nlinarith
    have hle : (Fintype.card (F2 p r)) ^ 4 ≤ (Fintype.card (F2 p r)) ^ 3 := by
      calc (Fintype.card (F2 p r)) ^ 4
          = (Fintype.card (F2 p r)) ^ 2 * (Fintype.card (F2 p r)) ^ 2 := by ring
        _ ≤ (Fintype.card (F2 p r)) ^ 2 * Kφ.card := Nat.mul_le_mul_left _ hKφ_ge
        _ = (Fintype.card (F2 p r)) ^ 3 := htotal.symm
    nlinarith
  -- Normalize w so that Q(w0) = 1 using surjectivity of Nm : Fˣ → Kˣ
  have hNm_nonempty : (Finset.univ.filter (fun a : F2 p r => Nm hr a = (Qform hr w)⁻¹)).Nonempty := by
    rw [← Finset.card_pos, (card_InK_and_Nm_fibers hr).2 _ (InK_inv hr (Qform_inK hr w)) (inv_ne_zero hQw_ne)]
    omega
  obtain ⟨cw, hcw⟩ := hNm_nonempty
  have hcwNm : Nm hr cw = (Qform hr w)⁻¹ := (Finset.mem_filter.mp hcw).2
  let w0 : W3 p r := cw • w
  have hw0u : Hform hr w0 u = 0 := by rw [Hform_smul_left hr, hwu, mul_zero]
  have hw0Q : Qform hr w0 = 1 := by rw [Qform_smul hr, hcwNm, inv_mul_cancel₀ hQw_ne]
  -- Orthogonalize v0 against w0
  let v0' : W3 p r := v0 - Hform hr v0 w0 • w0
  have hv0'u : Hform hr v0' u = 1 := by
    simp only [v0', Hform_sub_left hr, Hform_smul_left hr, hHv0, hw0u, mul_zero, sub_zero]
  have hv0'w0 : Hform hr v0' w0 = 0 := by
    simp only [v0', Hform_sub_left hr, Hform_smul_left hr, hw0Q, mul_one, sub_self]
  -- Shift v0' by t • u so that Q(v1) = 0 using surjectivity of Tr : F → K
  have hTr_nonempty : (Finset.univ.filter (fun t : F2 p r => Tr hr t = -Qform hr v0')).Nonempty := by
    rw [← Finset.card_pos, card_Tr_fibers hr _ (InK_neg hr (Qform_inK hr v0'))]
    exact pow_pos (Fact.out : p.Prime).pos r
  obtain ⟨tv, htv⟩ := hTr_nonempty
  have htvT : Tr hr tv = -Qform hr v0' := (Finset.mem_filter.mp htv).2
  let v1 : W3 p r := v0' + tv • u
  refine ⟨v1, w0, ?_, ?_, hw0u, ?_, hw0Q⟩
  · -- Q(v1) = 0
    rw [Qform_add hr, Qform_smul hr, huQ, mul_zero, add_zero]
    unfold Bform
    rw [Hform_smul_right hr, hv0'u, mul_one, Tr_frob hr, htvT, add_neg_cancel]
  · -- H(v1, u) = 1
    have huH : Hform hr u u = 0 := huQ
    rw [Hform_add_left hr, Hform_smul_left hr, hv0'u, huH, mul_zero, add_zero]
  · -- H(w0, v1) = 0
    rw [Hform_add_right hr, Hform_smul_right hr, hw0u, mul_zero, add_zero, Hform_symm hr, hv0'w0, frob_zero hr]

/-- Every hyperbolic basis `(u, v1, w0)` gives a bijection `F × F × F ≃ W3` preserving `H` cleanly. -/
private lemma hyperbolic_basis_equiv (hr : 0 < r) {u v1 w0 : W3 p r}
    (huQ : Qform hr u = 0) (hvQ : Qform hr v1 = 0) (hvu : Hform hr v1 u = 1)
    (hwu : Hform hr w0 u = 0) (hwv : Hform hr w0 v1 = 0) (hwQ : Qform hr w0 = 1) :
    Function.Bijective (fun t : F2 p r × F2 p r × F2 p r => t.1 • u + t.2.1 • v1 + t.2.2 • w0) := by
  have huv : Hform hr u v1 = 1 := by rw [Hform_symm hr, hvu, frob_one hr]
  have huw : Hform hr u w0 = 0 := by rw [Hform_symm hr, hwu, frob_zero hr]
  have hvw : Hform hr v1 w0 = 0 := by rw [Hform_symm hr, hwv, frob_zero hr]
  have hinj : Function.Injective (fun t : F2 p r × F2 p r × F2 p r => t.1 • u + t.2.1 • v1 + t.2.2 • w0) := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
    have ha : a1 = a2 := by
      have h1 := congrArg (fun x => Hform hr x v1) h
      simp only [Hform_add_left hr, Hform_smul_left hr, huv, hvQ, hwv, mul_one, mul_zero, add_zero] at h1
      exact h1
    have hb : b1 = b2 := by
      have h1 := congrArg (fun x => Hform hr x u) h
      simp only [Hform_add_left hr, Hform_smul_left hr, huQ, hvu, hwu, mul_one, mul_zero, zero_add, add_zero] at h1
      exact h1
    have hc : c1 = c2 := by
      have h1 := congrArg (fun x => Hform hr x w0) h
      simp only [Hform_add_left hr, Hform_smul_left hr, huw, hvw, hwQ, mul_one, mul_zero, zero_add] at h1
      exact h1
    rw [ha, hb, hc]
  have hcard : Fintype.card (F2 p r × F2 p r × F2 p r) = Fintype.card (W3 p r) := by
    simp [W3, Fintype.card_prod]; ring
  exact ⟨hinj, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2⟩

private lemma hyperbolic_basis_eval (hr : 0 < r) {u v1 w0 : W3 p r}
    (huQ : Qform hr u = 0) (hvQ : Qform hr v1 = 0) (hvu : Hform hr v1 u = 1)
    (hwu : Hform hr w0 u = 0) (hwv : Hform hr w0 v1 = 0) (hwQ : Qform hr w0 = 1)
    (a b c : F2 p r) :
    let x := a • u + b • v1 + c • w0
    Hform hr x u = b ∧ Hform hr x v1 = a ∧ Hform hr x w0 = c ∧
    Qform hr x = Tr hr (a * frob hr b) + Nm hr c := by
  have huv : Hform hr u v1 = 1 := by rw [Hform_symm hr, hvu, frob_one hr]
  have huw : Hform hr u w0 = 0 := by rw [Hform_symm hr, hwu, frob_zero hr]
  have hvw : Hform hr v1 w0 = 0 := by rw [Hform_symm hr, hwv, frob_zero hr]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Hform_add_left hr, Hform_smul_left hr, huQ, hvu, hwu, mul_one, mul_zero, zero_add, add_zero]
  · simp only [Hform_add_left hr, Hform_smul_left hr, huv, hvQ, hwv, mul_one, mul_zero, add_zero]
  · simp only [Hform_add_left hr, Hform_smul_left hr, huw, hvw, hwQ, mul_one, mul_zero, zero_add]
  · unfold Qform Tr Nm
    simp only [Hform_add_left hr, Hform_add_right hr, Hform_smul_left hr, Hform_smul_right hr,
      huQ, hvQ, hvu, huv, hwu, huw, hwv, hvw, hwQ, frob_mul hr, frob_frob hr]
    ring

/-! ### The vertex set `V = U / Kˣ` and SRG collinearity relation `AdjA` -/

private abbrev Uset (p r : ℕ) [Fact p.Prime] (hr : 0 < r) :=
  {u : W3 p r // u ≠ 0 ∧ Qform hr u = 0}

private def Uequiv (hr : 0 < r) (u v : Uset p r hr) : Prop :=
  ∃ c : F2 p r, InK hr c ∧ c ≠ 0 ∧ v.1 = c • u.1

private lemma Uequiv_equivalence (hr : 0 < r) : Equivalence (Uequiv (p := p) hr) where
  refl u := ⟨1, InK_one hr, one_ne_zero, by simp⟩
  symm := by
    rintro u v ⟨c, hcK, hc0, hvu⟩
    refine ⟨c⁻¹, InK_inv hr hcK, inv_ne_zero hc0, ?_⟩
    rw [hvu, inv_smul_smul₀ hc0]
  trans := by
    rintro u v w ⟨c1, hc1K, hc10, hvu⟩ ⟨c2, hc2K, hc20, hwv⟩
    refine ⟨c2 * c1, InK_mul hr hc2K hc1K, mul_ne_zero hc20 hc10, ?_⟩
    rw [hwv, hvu, mul_smul]

private def Usetoid (hr : 0 < r) : Setoid (Uset p r hr) :=
  ⟨Uequiv hr, Uequiv_equivalence hr⟩

private abbrev Vert (p r : ℕ) [Fact p.Prime] (hr : 0 < r) := Quotient (Usetoid (p := p) hr)

/-- Every `Kˣ`-equivalence class in `U` has size `q - 1`, so `card(S / Kˣ) * (q - 1) = card S`
    for any `Kˣ`-invariant finset `S` of `U`. -/
private lemma card_quot_mul_sub_one (hr : 0 < r) (P : Vert p r hr → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card * (p ^ r - 1) =
      (Finset.univ.filter (fun u : Uset p r hr => P (Quotient.mk (Usetoid hr) u))).card := by
  classical
  let q := p ^ r
  let Kz : Finset (F2 p r) := (Finset.univ.filter (fun a => InK hr a)).erase 0
  have hKz_card : Kz.card = q - 1 := by
    have h0 : (0 : F2 p r) ∈ Finset.univ.filter (fun a => InK hr a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, InK_zero hr⟩
    have h1 : Kz.card + 1 = (Finset.univ.filter (fun a : F2 p r => InK hr a)).card :=
      Finset.card_erase_add_one h0
    have h2 : (Finset.univ.filter (fun a : F2 p r => InK hr a)).card = q :=
      (card_InK_and_Nm_fibers (p := p) hr).1
    omega
  let S_U := Finset.univ.filter (fun u : Uset p r hr => P (Quotient.mk (Usetoid hr) u))
  let S_V := Finset.univ.filter P
  have hmaps : ∀ u ∈ S_U, Quotient.mk (Usetoid hr) u ∈ S_V := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsum]
  have hfib : ∀ v ∈ S_V, (S_U.filter (fun u => Quotient.mk (Usetoid hr) u = v)).card = q - 1 := by
    intro v hv
    obtain ⟨u0, rfl⟩ := Quotient.exists_rep v
    rw [← hKz_card]
    refine Finset.card_bij (fun u hu => Classical.choose (Quotient.exact (Finset.mem_filter.mp hu).2)) ?_ ?_ ?_
    · intro u hu
      have heq : Uequiv hr u u0 := Quotient.exact (Finset.mem_filter.mp hu).2
      have hspec := Classical.choose_spec heq
      exact Finset.mem_erase.mpr ⟨hspec.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩⟩
    · intro u1 hu1 u2 hu2 hce
      have h1 := Classical.choose_spec (Quotient.exact (Finset.mem_filter.mp hu1).2)
      have h2 := Classical.choose_spec (Quotient.exact (Finset.mem_filter.mp hu2).2)
      apply Subtype.ext
      have hc0 : Classical.choose (Quotient.exact (Finset.mem_filter.mp hu1).2) ≠ 0 := h1.2.1
      have hsm : Classical.choose (Quotient.exact (Finset.mem_filter.mp hu1).2) • u1.1 =
          Classical.choose (Quotient.exact (Finset.mem_filter.mp hu1).2) • u2.1 := by
        rw [← h1.2.2, hce, ← h2.2.2]
      exact smul_right_injective (W3 p r) hc0 hsm
    · intro c hc
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      have hcK : InK hr c := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2
      have hu_ne : c⁻¹ • u0.1 ≠ 0 := smul_ne_zero (inv_ne_zero hc0) u0.2.1
      have hu_Q : Qform hr (c⁻¹ • u0.1) = 0 := by
        rw [Qform_smul hr, u0.2.2, mul_zero]
      let u : Uset p r hr := ⟨c⁻¹ • u0.1, hu_ne, hu_Q⟩
      have heq_u : Uequiv hr u u0 := ⟨c, hcK, hc0, by simp [u, smul_inv_smul₀ hc0]⟩
      have hmk : Quotient.mk (Usetoid hr) u = Quotient.mk (Usetoid hr) u0 := Quotient.sound heq_u
      have hu_mem : u ∈ S_U.filter (fun w => Quotient.mk (Usetoid hr) w = Quotient.mk (Usetoid hr) u0) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmk⟩
        rw [hmk]; exact (Finset.mem_filter.mp hv).2
      refine ⟨u, hu_mem, ?_⟩
      have hspec := Classical.choose_spec (Quotient.exact (Finset.mem_filter.mp hu_mem).2)
      have h1 : Classical.choose (Quotient.exact (Finset.mem_filter.mp hu_mem).2) • u.1 = c • u.1 := by
        rw [← hspec.2.2]; simp [u, smul_inv_smul₀ hc0]
      exact smul_left_injective (F2 p r) hu_ne h1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma card_Vert (hr : 0 < r) :
    Fintype.card (Vert p r hr) = ((p ^ r) ^ 3 + 1) * (p ^ r + 1) := by
  classical
  let q := p ^ r
  have hq : 2 ≤ q := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have h1 := card_quot_mul_sub_one (p := p) hr (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ] at h1
  have hU : Fintype.card (Uset p r hr) = (q ^ 2 - 1) * (q ^ 3 + 1) := by
    rw [Fintype.card_subtype]
    exact card_U hr
  rw [hU] at h1
  have hfac : (q ^ 2 - 1) * (q ^ 3 + 1) = ((q ^ 3 + 1) * (q + 1)) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [hfac] at h1
  exact Nat.eq_of_mul_eq_mul_right (by omega) h1

/-- Orthogonal/collinearity relation `AdjA` on `Vert`: distinct `Kˣ`-lines with `B(u, v) = 0`. -/
private def Bzero (hr : 0 < r) : Vert p r hr → Vert p r hr → Prop :=
  Quotient.lift₂ (fun u v => Bform hr u.1 v.1 = 0) (by
    rintro u1 v1 u2 v2 ⟨c1, hc1K, hc10, hu⟩ ⟨c2, hc2K, hc20, hv⟩
    apply propext
    rw [hu, hv, Bform_smul_left hr hc1K, Bform_smul_right hr hc2K,
      mul_eq_zero, mul_eq_zero]
    simp [hc10, hc20])

private def AdjA (hr : 0 < r) (x y : Vert p r hr) : Prop :=
  x ≠ y ∧ Bzero hr x y

private lemma AdjA_symm (hr : 0 < r) {x y : Vert p r hr} (h : AdjA hr x y) : AdjA hr y x := by
  refine ⟨h.1.symm, ?_⟩
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  obtain ⟨v, rfl⟩ := Quotient.exists_rep y
  change Bform hr v.1 u.1 = 0
  rw [Bform_symm hr]
  exact h.2

private lemma AdjA_irrefl (hr : 0 < r) (x : Vert p r hr) : ¬ AdjA hr x x :=
  fun h => h.1 rfl

private lemma deg_AdjA (hr : 0 < r) (x : Vert p r hr) :
    (Finset.univ.filter (AdjA hr x)).card = p ^ r * ((p ^ r) ^ 2 + 1) := by
  classical
  let q := p ^ r
  have hq : 2 ≤ q := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  have hmul := card_quot_mul_sub_one (p := p) hr (AdjA hr (Quotient.mk (Usetoid hr) u))
  -- Count vectors y ∈ W3 with y ≠ 0, Q(y) = 0, B(y, u) = 0, y ∉ Kˣ • u
  obtain ⟨v1, w0, hvQ, hvu, hwu, hwv, hwQ⟩ := exists_hyperbolic_basis hr u.1 u.2.1 u.2.2
  let φ : F2 p r × F2 p r × F2 p r → W3 p r := fun t => t.1 • u.1 + t.2.1 • v1 + t.2.2 • w0
  have hφ := hyperbolic_basis_equiv hr u.2.2 hvQ hvu hwu hwv hwQ
  let S_trip : Finset (F2 p r × F2 p r × F2 p r) :=
    Finset.univ.filter (fun t =>
      Tr hr t.2.1 = 0 ∧ Tr hr (t.1 * frob hr t.2.1) + Nm hr t.2.2 = 0 ∧
      ¬ (t.2.1 = 0 ∧ t.2.2 = 0 ∧ InK hr t.1))
  have hU_eq_S : (Finset.univ.filter (fun y : Uset p r hr =>
      AdjA hr (Quotient.mk (Usetoid hr) u) (Quotient.mk (Usetoid hr) y))).card = S_trip.card := by
    let e := Equiv.ofBijective φ hφ
    refine Finset.card_bij (fun y _ => e.symm y.1) ?_ ?_ ?_
    · intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      have hy_eq : φ (e.symm y.1) = y.1 := e.apply_symm_apply y.1
      set t := e.symm y.1
      have hev := hyperbolic_basis_eval hr u.2.2 hvQ hvu hwu hwv hwQ t.1 t.2.1 t.2.2
      have hHu : Hform hr y.1 u.1 = t.2.1 := by rw [← hy_eq]; exact hev.1
      have hQy : Qform hr y.1 = Tr hr (t.1 * frob hr t.2.1) + Nm hr t.2.2 := by
        rw [← hy_eq]; exact hev.2.2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · have hB : Bform hr y.1 u.1 = 0 := by rw [Bform_symm hr]; exact hadj.2
        simpa [Bform, hHu] using hB
      · rw [← hQy]; exact y.2.2
      · rintro ⟨hb0, hc0, haK⟩
        by_cases ha0 : t.1 = 0
        · apply y.2.1
          rw [← hy_eq]; simp [φ, ha0, hb0, hc0]
        · apply hadj.1
          exact Quotient.sound (s := Usetoid hr) ⟨t.1, haK, ha0, by rw [← hy_eq]; simp [φ, hb0, hc0]⟩
    · intro y1 _ y2 _ h
      exact Subtype.ext (e.symm.injective h)
    · intro t ht
      rw [Finset.mem_filter] at ht
      rcases ht.2 with ⟨hbT, hQ0, hnot⟩
      have hev := hyperbolic_basis_eval hr u.2.2 hvQ hvu hwu hwv hwQ t.1 t.2.1 t.2.2
      have hne0 : φ t ≠ 0 := by
        intro h0
        have hteq : t = (0, 0, 0) := hφ.1 (h0.trans (by simp [φ]))
        apply hnot
        rw [hteq]
        exact ⟨rfl, rfl, InK_zero hr⟩
      have hQ : Qform hr (φ t) = 0 := by rw [hev.2.2.2]; exact hQ0
      let y : Uset p r hr := ⟨φ t, hne0, hQ⟩
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.symm_apply_apply t⟩
      · intro heq
        obtain ⟨c, hcK, hc0, hyu⟩ := Quotient.exact heq
        have hteq : t = (c, 0, 0) := hφ.1 (by simpa [φ, y] using hyu)
        apply hnot
        rw [hteq]
        exact ⟨rfl, rfl, hcK⟩
      · change Bform hr u.1 (φ t) = 0
        rw [Bform_symm hr]
        have hHu : Hform hr (φ t) u.1 = t.2.1 := hev.1
        rw [Bform, hHu]
        exact hbT
  -- Count S_trip by splitting on b = 0 vs b ≠ 0!
  let S0 := S_trip.filter (fun t => t.2.1 = 0)
  let S1 := S_trip.filter (fun t => t.2.1 ≠ 0)
  have hS_split : S_trip.card = S0.card + S1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t; simp [S0, S1]; tauto
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hS0 : S0.card = q * (q - 1) := by
    have hbij : S0.card = (Finset.univ.filter (fun a : F2 p r => ¬ InK hr a)).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_filter] at ht
        have hb0 : t.2.1 = 0 := ht.2
        have hQ0 : Tr hr (t.1 * frob hr t.2.1) + Nm hr t.2.2 = 0 := ht.1.2.2.1
        rw [hb0, frob_zero hr, mul_zero, show Tr hr (0 : F2 p r) = 0 by simp [Tr, frob_zero hr],
          zero_add, Nm_eq_zero_iff hr] at hQ0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun haK => ht.1.2.2.2 ⟨hb0, hQ0, haK⟩⟩
      · intro t1 ht1 t2 ht2 ha
        have hb1 : t1.2.1 = 0 := (Finset.mem_filter.mp ht1).2
        have hb2 : t2.2.1 = 0 := (Finset.mem_filter.mp ht2).2
        have hc1 : t1.2.2 = 0 := by
          have h := (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).2.2.1
          rw [hb1, frob_zero hr, mul_zero, show Tr hr (0 : F2 p r) = 0 by simp [Tr, frob_zero hr],
            zero_add, Nm_eq_zero_iff hr] at h; exact h
        have hc2 : t2.2.2 = 0 := by
          have h := (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).2.2.1
          rw [hb2, frob_zero hr, mul_zero, show Tr hr (0 : F2 p r) = 0 by simp [Tr, frob_zero hr],
            zero_add, Nm_eq_zero_iff hr] at h; exact h
        exact Prod.ext ha (Prod.ext (hb1.trans hb2.symm) (hc1.trans hc2.symm))
      · intro a ha
        have haK : ¬ InK hr a := (Finset.mem_filter.mp ha).2
        refine ⟨(a, 0, 0), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, rfl⟩
        · simp [Tr, frob_zero hr]
        · simp [Tr, Nm, frob_zero hr]
        · rintro ⟨_, _, h⟩; exact haK h
    rw [hbij]
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F2 p r)))
      (p := fun a => InK hr a)
    rw [Finset.card_univ, card_F2 hr, (card_InK_and_Nm_fibers hr).1] at hcomp
    have hcomp' : q + (Finset.univ.filter (fun a : F2 p r => ¬ InK hr a)).card = q ^ 2 := hcomp
    zify [show 1 ≤ q by omega, show q ≤ q ^ 2 by nlinarith] at hcomp' ⊢
    nlinarith
  have hS1 : S1.card = (q - 1) * q ^ 3 := by
    let Bnz := (Finset.univ.filter (fun b : F2 p r => Tr hr b = 0)).erase 0
    have hBnz_card : Bnz.card = q - 1 := by
      have h0 : (0 : F2 p r) ∈ Finset.univ.filter (fun b : F2 p r => Tr hr b = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Tr, frob_zero hr]⟩
      rw [Finset.card_erase_of_mem h0, card_Tr_fibers hr 0 (InK_zero hr)]
    have hmaps : ∀ t ∈ S1, (t.2.1, t.2.2) ∈ Bnz ×ˢ (Finset.univ : Finset (F2 p r)) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_filter] at ht
      exact Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨ht.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1.2.1⟩⟩,
         Finset.mem_univ _⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ bc ∈ Bnz ×ˢ (Finset.univ : Finset (F2 p r)),
        (S1.filter (fun t => (t.2.1, t.2.2) = bc)).card = q := by
      rintro ⟨b, c⟩ hbc
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hbc).1).1
      have hbT : Tr hr b = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_product.mp hbc).1).2).2
      have hfb0 : frob hr b ≠ 0 := (frob_eq_zero_iff hr b).not.mpr hb0
      change (S1.filter (fun t => (t.2.1, t.2.2) = (b, c))).card = p ^ r
      rw [← card_Tr_fibers hr (-Nm hr c) (InK_neg hr (Nm_inK hr c))]
      refine Finset.card_bij (fun t _ => t.1 * frob hr b) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at ht
        have hb_eq : t.2.1 = b := congrArg Prod.fst ht.2
        have hc_eq : t.2.2 = c := congrArg Prod.snd ht.2
        have hQ0 := ht.1.1.2.2.1
        rw [hb_eq, hc_eq] at hQ0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_neg_of_add_eq_zero_left hQ0⟩
      · intro t1 ht1 t2 ht2 hmul
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        have ha : t1.1 = t2.1 := mul_right_cancel₀ hfb0 hmul
        exact Prod.ext ha (Prod.ext ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
          ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm))
      · intro z hz
        have hzT : Tr hr z = -Nm hr c := (Finset.mem_filter.mp hz).2
        refine ⟨(z * (frob hr b)⁻¹, b, c), ?_, by field_simp [hfb0]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hbT, ?_, fun h => hb0 h.1⟩, hb0⟩, rfl⟩
        have hmul : z * (frob hr b)⁻¹ * frob hr b = z := by field_simp [hfb0]
        rw [hmul, hzT, neg_add_cancel]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_product,
      hBnz_card, Finset.card_univ, card_F2 hr]
    ring
  rw [hU_eq_S, hS_split, hS0, hS1] at hmul
  have hfac : q * (q - 1) + (q - 1) * q ^ 3 = (q * (q ^ 2 + 1)) * (q - 1) := by ring
  rw [hfac] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private lemma common_neighbors_AdjA (hr : 0 < r) (x y : Vert p r hr) (hxy : x ≠ y) :
    (Finset.univ.filter (fun z => AdjA hr x z ∧ AdjA hr y z)).card =
      if AdjA hr x y then p ^ r - 1 else (p ^ r) ^ 2 + 1 := by
  classical
  let q := p ^ r
  have hq : 2 ≤ q := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  obtain ⟨v, rfl⟩ := Quotient.exists_rep y
  have hmul := card_quot_mul_sub_one (p := p) hr
    (fun z => AdjA hr (Quotient.mk (Usetoid hr) u) z ∧ AdjA hr (Quotient.mk (Usetoid hr) v) z)
  by_cases hline : ∃ lam : F2 p r, v.1 = lam • u.1
  · -- Subcase A: v = lam • u (same Fˣ-line!). Then B(u, v) = 0, so AdjA holds, and common neighbors = (Fˣ \ Kˣ \ Kˣ·lam) • u.
    obtain ⟨lam, hlam⟩ := hline
    have hlam0 : lam ≠ 0 := by
      rintro rfl; apply v.2.1; simpa using hlam
    have hlam_notK : ¬ InK hr lam := by
      intro hK
      apply hxy
      exact Quotient.sound (s := Usetoid hr) ⟨lam, hK, hlam0, hlam⟩
    have hadj : AdjA hr (Quotient.mk (Usetoid hr) u) (Quotient.mk (Usetoid hr) v) := by
      refine ⟨hxy, ?_⟩
      change Bform hr u.1 v.1 = 0
      have huH : Hform hr u.1 u.1 = 0 := u.2.2
      unfold Bform
      rw [hlam, Hform_smul_right hr, huH, mul_zero]
      simp [Tr, frob_zero hr]
    rw [if_pos hadj]
    obtain ⟨v1, w0, hvQ, hvu, hwu, hwv, hwQ⟩ := exists_hyperbolic_basis hr u.1 u.2.1 u.2.2
    let φ : F2 p r × F2 p r × F2 p r → W3 p r := fun t => t.1 • u.1 + t.2.1 • v1 + t.2.2 • w0
    have hφ := hyperbolic_basis_equiv hr u.2.2 hvQ hvu hwu hwv hwQ
    let e := Equiv.ofBijective φ hφ
    -- Any common neighbor z = φ(a, b, c) satisfies Tr(b) = 0 and Tr(b * frob lam) = 0, forcing b = 0, c = 0!
    let GoodA : Finset (F2 p r) :=
      Finset.univ.filter (fun a => a ≠ 0 ∧ ¬ InK hr a ∧ ¬ InK hr (a * lam⁻¹))
    have hcard_U : (Finset.univ.filter (fun z : Uset p r hr =>
        AdjA hr (Quotient.mk (Usetoid hr) u) (Quotient.mk (Usetoid hr) z) ∧
        AdjA hr (Quotient.mk (Usetoid hr) v) (Quotient.mk (Usetoid hr) z))).card = GoodA.card := by
      refine Finset.card_bij (fun z _ => (e.symm z.1).1) ?_ ?_ ?_
      · intro z hz
        have ⟨huz, hvz⟩ := (Finset.mem_filter.mp hz).2
        set t := e.symm z.1
        have hz_eq : φ t = z.1 := e.apply_symm_apply z.1
        have hev := hyperbolic_basis_eval hr u.2.2 hvQ hvu hwu hwv hwQ t.1 t.2.1 t.2.2
        have hHu : Hform hr z.1 u.1 = t.2.1 := by rw [← hz_eq]; exact hev.1
        have hBu : Tr hr t.2.1 = 0 := by
          have : Bform hr z.1 u.1 = 0 := by rw [Bform_symm hr]; exact huz.2
          simpa [Bform, hHu] using this
        have hBv : Tr hr (t.2.1 * frob hr lam) = 0 := by
          have : Bform hr z.1 v.1 = 0 := by rw [Bform_symm hr]; exact hvz.2
          unfold Bform at this
          rw [hlam, Hform_smul_right hr, hHu, mul_comm] at this
          exact this
        have hb0 : t.2.1 = 0 := by
          have hfb : frob hr t.2.1 = -t.2.1 := eq_neg_of_add_eq_zero_right hBu
          have h1 : t.2.1 * frob hr lam + (-t.2.1) * lam = 0 := by
            unfold Tr at hBv
            rw [frob_mul hr, frob_frob hr, hfb] at hBv
            exact hBv
          have h2 : t.2.1 * (frob hr lam - lam) = 0 := by linear_combination h1
          rcases mul_eq_zero.mp h2 with h | h
          · exact h
          · exact (hlam_notK (sub_eq_zero.mp h)).elim
        have hc0 : t.2.2 = 0 := by
          have hQ : Qform hr z.1 = 0 := z.2.2
          rw [← hz_eq, hev.2.2.2, hb0, frob_zero hr, mul_zero,
            show Tr hr (0 : F2 p r) = 0 by simp [Tr, frob_zero hr], zero_add, Nm_eq_zero_iff hr] at hQ
          exact hQ
        have ha0 : t.1 ≠ 0 := by
          intro h0; apply z.2.1; rw [← hz_eq]; simp [φ, h0, hb0, hc0]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, ?_, ?_⟩
        · intro haK
          apply huz.1
          exact Quotient.sound (s := Usetoid hr) ⟨t.1, haK, ha0, by rw [← hz_eq]; simp [φ, hb0, hc0]⟩
        · intro halK
          apply hvz.1
          refine Quotient.sound (s := Usetoid hr) ⟨t.1 * lam⁻¹, halK, mul_ne_zero ha0 (inv_ne_zero hlam0), ?_⟩
          rw [← hz_eq, hlam, smul_smul]
          simp [φ, hb0, hc0, inv_mul_cancel_right₀ hlam0]
      · intro z1 hz1 z2 hz2 ha
        have hbc : ∀ z ∈ Finset.univ.filter (fun z : Uset p r hr =>
            AdjA hr (Quotient.mk (Usetoid hr) u) (Quotient.mk (Usetoid hr) z) ∧
            AdjA hr (Quotient.mk (Usetoid hr) v) (Quotient.mk (Usetoid hr) z)),
            (e.symm z.1).2 = (0, 0) := by
          intro z hz
          have ⟨huz, hvz⟩ := (Finset.mem_filter.mp hz).2
          set t := e.symm z.1
          have hz_eq : φ t = z.1 := e.apply_symm_apply z.1
          have hev := hyperbolic_basis_eval hr u.2.2 hvQ hvu hwu hwv hwQ t.1 t.2.1 t.2.2
          have hHu : Hform hr z.1 u.1 = t.2.1 := by rw [← hz_eq]; exact hev.1
          have hBu : Tr hr t.2.1 = 0 := by
            have : Bform hr z.1 u.1 = 0 := by rw [Bform_symm hr]; exact huz.2
            simpa [Bform, hHu] using this
          have hBv : Tr hr (t.2.1 * frob hr lam) = 0 := by
            have : Bform hr z.1 v.1 = 0 := by rw [Bform_symm hr]; exact hvz.2
            unfold Bform at this
            rw [hlam, Hform_smul_right hr, hHu, mul_comm] at this
            exact this
          have hb0 : t.2.1 = 0 := by
            have hfb : frob hr t.2.1 = -t.2.1 := eq_neg_of_add_eq_zero_right hBu
            have h1 : t.2.1 * frob hr lam + (-t.2.1) * lam = 0 := by
              unfold Tr at hBv; rw [frob_mul hr, frob_frob hr, hfb] at hBv; exact hBv
            have h2 : t.2.1 * (frob hr lam - lam) = 0 := by linear_combination h1
            rcases mul_eq_zero.mp h2 with h | h
            · exact h
            · exact (hlam_notK (sub_eq_zero.mp h)).elim
          have hc0 : t.2.2 = 0 := by
            have hQ : Qform hr z.1 = 0 := z.2.2
            rw [← hz_eq, hev.2.2.2, hb0, frob_zero hr, mul_zero,
              show Tr hr (0 : F2 p r) = 0 by simp [Tr, frob_zero hr], zero_add, Nm_eq_zero_iff hr] at hQ
            exact hQ
          exact Prod.ext hb0 hc0
        apply Subtype.ext
        apply e.symm.injective
        exact Prod.ext ha ((hbc z1 hz1).trans (hbc z2 hz2).symm)
      · intro a ha
        rcases (Finset.mem_filter.mp ha).2 with ⟨ha0, haK, halK⟩
        let z : Uset p r hr := ⟨a • u.1, smul_ne_zero ha0 u.2.1, by rw [Qform_smul hr, u.2.2, mul_zero]⟩
        have hzt : e.symm z.1 = (a, 0, 0) := by
          apply e.injective
          simp [e, φ, z]
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by rw [hzt]⟩
        · refine ⟨?_, ?_⟩
          · intro heq
            obtain ⟨c, hcK, hc0, hzu⟩ := Quotient.exact heq
            have hca : a = c := smul_left_injective (F2 p r) u.2.1 hzu
            exact haK (hca ▸ hcK)
          · change Bform hr u.1 (a • u.1) = 0
            have huH : Hform hr u.1 u.1 = 0 := u.2.2
            unfold Bform; rw [Hform_smul_right hr, huH, mul_zero]; simp [Tr, frob_zero hr]
        · refine ⟨?_, ?_⟩
          · intro heq
            obtain ⟨c, hcK, hc0, hzv⟩ := Quotient.exact heq
            have h1 : a • u.1 = (c * lam) • u.1 := by rw [mul_smul, ← hlam]; exact hzv
            have hca : a = c * lam := smul_left_injective (F2 p r) u.2.1 h1
            have : a * lam⁻¹ = c := by rw [hca, mul_inv_cancel_right₀ hlam0]
            exact halK (this ▸ hcK)
          · change Bform hr v.1 (a • u.1) = 0
            have huH : Hform hr u.1 u.1 = 0 := u.2.2
            unfold Bform; rw [hlam, Hform_smul_left hr, Hform_smul_right hr, huH, mul_zero, mul_zero]
            simp [Tr, frob_zero hr]
    -- GoodA = F \ (K ∪ K*lam) where K ∩ (K*lam) = {0}, so |GoodA| = q^2 - (2q - 1) = (q - 1)^2!
    have hGoodA : GoodA.card = (q - 1) * (q - 1) := by
      let Kset : Finset (F2 p r) := Finset.univ.filter (fun a => InK hr a)
      let Klam : Finset (F2 p r) := Finset.univ.filter (fun a => InK hr (a * lam⁻¹))
      have hK_card : Kset.card = q := (card_InK_and_Nm_fibers hr).1
      have hKlam_card : Klam.card = q := by
        rw [← hK_card]
        refine Finset.card_bij (fun a _ => a * lam⁻¹) ?_ ?_ ?_
        · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
        · intro a _ b _ h; exact mul_right_cancel₀ (inv_ne_zero hlam0) h
        · intro c hc
          refine ⟨c * lam, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_right₀ hlam0 c⟩
          rw [mul_inv_cancel_right₀ hlam0]; exact (Finset.mem_filter.mp hc).2
      have hinter : Kset ∩ Klam = {0} := by
        ext a
        simp only [Finset.mem_inter, Kset, Klam, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨haK, halK⟩
          by_contra ha0
          have h1 : InK hr (a⁻¹ * (a * lam⁻¹)) := InK_mul hr (InK_inv hr haK) halK
          rw [inv_mul_cancel_left₀ ha0] at h1
          have h2 := InK_inv hr h1
          rw [inv_inv] at h2
          exact hlam_notK h2
        · rintro rfl
          exact ⟨InK_zero hr, by simp [InK_zero hr]⟩
      have hunion : (Kset ∪ Klam).card = 2 * q - 1 := by
        have h := Finset.card_union_add_card_inter Kset Klam
        rw [hK_card, hKlam_card, hinter, Finset.card_singleton] at h
        omega
      have hGood_eq : GoodA = Finset.univ \ (Kset ∪ Klam) := by
        ext a
        simp only [GoodA, Kset, Klam, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1, h2⟩
          rintro rfl; exact h1 (InK_zero hr)
      rw [hGood_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_F2 hr, hunion]
      have h2q_le : 2 * q - 1 ≤ q ^ 2 := by
        have h2q : 2 * q ≤ q ^ 2 := by nlinarith
        omega
      change q ^ 2 - (2 * q - 1) = (q - 1) * (q - 1)
      zify [show 1 ≤ q by omega, show 1 ≤ 2 * q by omega, h2q_le]
      ring
    rw [hcard_U, hGoodA] at hmul
    change (Finset.univ.filter (fun z => AdjA hr (Quotient.mk (Usetoid hr) u) z ∧
        AdjA hr (Quotient.mk (Usetoid hr) v) z)).card = q - 1
    exact Nat.eq_of_mul_eq_mul_right (show 0 < q - 1 by omega) hmul
  · -- Subcase B: v ∉ F • u! Then H(v, u) = b0 ≠ 0!
    -- Build a hyperbolic basis (u, v1, w0) with v1 = b0⁻¹ • v, so v = b0 • v1!
    have hHvu_ne : Hform hr v.1 u.1 ≠ 0 := by
      intro h0
      obtain ⟨v1, w0, hvQ, hvu, hwu, hwv, hwQ⟩ := exists_hyperbolic_basis hr u.1 u.2.1 u.2.2
      let φ : F2 p r × F2 p r × F2 p r → W3 p r := fun t => t.1 • u.1 + t.2.1 • v1 + t.2.2 • w0
      have hφ := hyperbolic_basis_equiv hr u.2.2 hvQ hvu hwu hwv hwQ
      obtain ⟨⟨a, b, c⟩, hveq⟩ := hφ.2 v.1
      have hveq' : a • u.1 + b • v1 + c • w0 = v.1 := hveq
      have hev := hyperbolic_basis_eval hr u.2.2 hvQ hvu hwu hwv hwQ a b c
      have hb0 : b = 0 := by rw [← hev.1, hveq']; exact h0
      have hc0 : c = 0 := by
        have hQ : Qform hr v.1 = 0 := v.2.2
        rw [← hveq', hev.2.2.2, hb0, frob_zero hr, mul_zero,
          show Tr hr (0 : F2 p r) = 0 by simp [Tr, frob_zero hr], zero_add, Nm_eq_zero_iff hr] at hQ
        exact hQ
      apply hline
      refine ⟨a, ?_⟩
      rw [← hveq']; simp [hb0, hc0]
    let b0 := Hform hr v.1 u.1
    let v1 : W3 p r := b0⁻¹ • v.1
    have hv1Q : Qform hr v1 = 0 := by rw [Qform_smul hr, v.2.2, mul_zero]
    have hv1u : Hform hr v1 u.1 = 1 := by
      rw [Hform_smul_left hr, inv_mul_cancel₀ hHvu_ne]
    obtain ⟨v_tmp, w_tmp, hv_tmpQ, hv_tmpu, hw_tmpu, hw_tmpv, hw_tmpQ⟩ :=
      exists_hyperbolic_basis hr u.1 u.2.1 u.2.2
    let w_perp : W3 p r := w_tmp - Hform hr w_tmp v1 • u.1
    have hwpu : Hform hr w_perp u.1 = 0 := by
      simp only [w_perp, Hform_sub_left hr, Hform_smul_left hr, hw_tmpu, u.2.2, mul_zero, sub_self]
    have hwpv1 : Hform hr w_perp v1 = 0 := by
      have huv1 : Hform hr u.1 v1 = 1 := by rw [Hform_symm hr, hv1u, frob_one hr]
      simp only [w_perp, Hform_sub_left hr, Hform_smul_left hr, huv1, mul_one, sub_self]
    have hwpQ : Qform hr w_perp = 1 := by
      have hw_eq : w_perp = w_tmp + (-Hform hr w_tmp v1) • u.1 := by
        simp only [w_perp, sub_eq_add_neg, neg_smul]
      rw [hw_eq, Qform_add hr, hw_tmpQ, Qform_smul hr, u.2.2, mul_zero, add_zero]
      unfold Bform
      rw [Hform_smul_right hr, hw_tmpu, mul_zero]
      simp [Tr, frob_zero hr]
    let w0 := w_perp
    let φ : F2 p r × F2 p r × F2 p r → W3 p r := fun t => t.1 • u.1 + t.2.1 • v1 + t.2.2 • w0
    have hφ := hyperbolic_basis_equiv hr u.2.2 hv1Q hv1u hwpu hwpv1 hwpQ
    let e := Equiv.ofBijective φ hφ
    have hv_eq_b0v1 : v.1 = b0 • v1 := by
      change v.1 = b0 • (b0⁻¹ • v.1)
      rw [smul_inv_smul₀ hHvu_ne]
    -- Translate common neighbors into triples (a, b, c):
    -- Tr(b) = 0, Tr(a * frob b0) = 0, Tr(a * frob b) + Nm(c) = 0, (a,b,c) ≠ (0,0,0),
    -- not in Kˣ·(1,0,0), not in Kˣ·(0,b0,0).
    let S_trip : Finset (F2 p r × F2 p r × F2 p r) :=
      Finset.univ.filter (fun t =>
        t ≠ (0, 0, 0) ∧ Tr hr t.2.1 = 0 ∧ Tr hr (t.1 * frob hr b0) = 0 ∧
        Tr hr (t.1 * frob hr t.2.1) + Nm hr t.2.2 = 0 ∧
        ¬ (t.2.1 = 0 ∧ t.2.2 = 0 ∧ InK hr t.1) ∧
        ¬ (t.1 = 0 ∧ t.2.2 = 0 ∧ InK hr (t.2.1 * b0⁻¹)))
    have hcard_U : (Finset.univ.filter (fun z : Uset p r hr =>
        AdjA hr (Quotient.mk (Usetoid hr) u) (Quotient.mk (Usetoid hr) z) ∧
        AdjA hr (Quotient.mk (Usetoid hr) v) (Quotient.mk (Usetoid hr) z))).card = S_trip.card := by
      refine Finset.card_bij (fun z _ => e.symm z.1) ?_ ?_ ?_
      · intro z hz
        have ⟨huz, hvz⟩ := (Finset.mem_filter.mp hz).2
        set t := e.symm z.1
        have hz_eq : φ t = z.1 := e.apply_symm_apply z.1
        have hev := hyperbolic_basis_eval hr u.2.2 hv1Q hv1u hwpu hwpv1 hwpQ t.1 t.2.1 t.2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0; apply z.2.1; rw [← hz_eq, h0]; simp [φ]
        · have hB : Bform hr z.1 u.1 = 0 := by rw [Bform_symm hr]; exact huz.2
          have hHu : Hform hr (φ t) u.1 = t.2.1 := hev.1
          rw [Bform, ← hz_eq, hHu] at hB
          exact hB
        · have hB : Bform hr z.1 v.1 = 0 := by rw [Bform_symm hr]; exact hvz.2
          have hHv1 : Hform hr (φ t) v1 = t.1 := hev.2.1
          unfold Bform at hB
          rw [hv_eq_b0v1, Hform_smul_right hr, ← hz_eq, hHv1, mul_comm] at hB
          exact hB
        · have hQ := z.2.2
          rw [← hz_eq, hev.2.2.2] at hQ; exact hQ
        · rintro ⟨hb0, hc0, haK⟩
          have ha0 : t.1 ≠ 0 := by
            intro h0; apply z.2.1; rw [← hz_eq]; simp [φ, h0, hb0, hc0]
          apply huz.1
          exact Quotient.sound (s := Usetoid hr) ⟨t.1, haK, ha0, by rw [← hz_eq]; simp [φ, hb0, hc0]⟩
        · rintro ⟨ha0, hc0, hbK⟩
          have hb_ne : t.2.1 ≠ 0 := by
            intro h0; apply z.2.1; rw [← hz_eq]; simp [φ, ha0, h0, hc0]
          apply hvz.1
          refine Quotient.sound (s := Usetoid hr) ⟨t.2.1 * b0⁻¹, hbK, mul_ne_zero hb_ne (inv_ne_zero hHvu_ne), ?_⟩
          rw [← hz_eq, hv_eq_b0v1, smul_smul, inv_mul_cancel_right₀ hHvu_ne]
          simp [φ, ha0, hc0]
      · intro z1 _ z2 _ h; exact Subtype.ext (e.symm.injective h)
      · intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨ht0, hbT, haT, hQ0, hnotu, hnotv⟩
        have hev := hyperbolic_basis_eval hr u.2.2 hv1Q hv1u hwpu hwpv1 hwpQ t.1 t.2.1 t.2.2
        have hne0 : φ t ≠ 0 := fun h0 => ht0 (hφ.1 (h0.trans (by simp [φ])))
        have hQ : Qform hr (φ t) = 0 := by rw [hev.2.2.2]; exact hQ0
        let z : Uset p r hr := ⟨φ t, hne0, hQ⟩
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, e.symm_apply_apply t⟩
        · intro heq
          obtain ⟨c, hcK, hc0, hzu⟩ := Quotient.exact heq
          have hteq : t = (c, 0, 0) := hφ.1 (by simpa [φ, z] using hzu)
          exact hnotu (by rw [hteq]; exact ⟨rfl, rfl, hcK⟩)
        · change Bform hr u.1 (φ t) = 0
          rw [Bform_symm hr]
          have hHu : Hform hr (φ t) u.1 = t.2.1 := hev.1
          rw [Bform, hHu]; exact hbT
        · intro heq
          obtain ⟨c, hcK, hc0, hzv⟩ := Quotient.exact heq
          have hteq : t = (0, c * b0, 0) := hφ.1 (by
            have : φ t = (c * b0) • v1 := by rw [mul_smul, ← hv_eq_b0v1]; exact hzv
            simpa [φ] using this)
          apply hnotv
          rw [hteq]
          exact ⟨rfl, rfl, by rw [mul_inv_cancel_right₀ hHvu_ne]; exact hcK⟩
        · change Bform hr v.1 (φ t) = 0
          rw [Bform_symm hr]
          unfold Bform
          have hHv1 : Hform hr (φ t) v1 = t.1 := hev.2.1
          rw [hv_eq_b0v1, Hform_smul_right hr, hHv1, mul_comm]
          exact haT
    -- Now split on whether AdjA x y holds (i.e. Tr b0 = 0 vs Tr b0 ≠ 0)!
    have hadj_iff : AdjA hr (Quotient.mk (Usetoid hr) u) (Quotient.mk (Usetoid hr) v) ↔ Tr hr b0 = 0 := by
      constructor
      · intro h
        have hB : Bform hr v.1 u.1 = 0 := by rw [Bform_symm hr]; exact h.2
        exact hB
      · intro h
        refine ⟨hxy, ?_⟩
        change Bform hr u.1 v.1 = 0
        rw [Bform_symm hr]
        exact h
    by_cases hTb0 : Tr hr b0 = 0
    · -- λ case: Tr b0 = 0!
      rw [if_pos (hadj_iff.mpr hTb0)]
      -- Since b0 ∈ ker(Tr) \ {0}, ker(Tr) = K • b0, so every (a,b,c) ∈ S_trip has b = t_b * b0, a = t_a (in K), c = 0!
      have hfb0 : frob hr b0 = -b0 := eq_neg_of_add_eq_zero_right hTb0
      let Kset : Finset (F2 p r) := Finset.univ.filter (fun a => InK hr a)
      let Kz : Finset (F2 p r) := Kset.erase 0
      have hKz_card : Kz.card = q - 1 := by
        have h0 : (0 : F2 p r) ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, InK_zero hr⟩
        have h1 : Kz.card + 1 = Kset.card := Finset.card_erase_add_one h0
        have h2 : Kset.card = q := (card_InK_and_Nm_fibers (p := p) hr).1
        omega
      have hS_card : S_trip.card = (q - 1) * (q - 1) := by
        rw [← hKz_card, ← Finset.card_product]
        refine Finset.card_bij (fun t _ => (t.1, t.2.1 * b0⁻¹)) ?_ ?_ ?_
        · intro t ht
          rcases (Finset.mem_filter.mp ht).2 with ⟨ht0, hbT, haT, hQ0, hnotu, hnotv⟩
          obtain ⟨tb, htbK, htb⟩ := (kerTr_eq_K_mul hr hHvu_ne hTb0 t.2.1).mp hbT
          have haT' : Tr hr (t.1 * b0) = 0 := by
            rw [hfb0, mul_neg, Tr_neg hr, neg_eq_zero] at haT; exact haT
          obtain ⟨ta, htaK, hta⟩ := (kerTr_eq_K_mul hr hHvu_ne hTb0 (t.1 * b0)).mp haT'
          have hta_eq : t.1 = ta := mul_right_cancel₀ hHvu_ne hta
          have htb_eq : t.2.1 * b0⁻¹ = tb := by rw [htb, mul_inv_cancel_right₀ hHvu_ne]
          have hc0 : t.2.2 = 0 := by
            have htr0 : Tr hr (t.1 * frob hr t.2.1) = 0 := by
              rw [hta_eq, htb, frob_mul hr, htbK, hfb0]
              have h1 : ta * (tb * -b0) = -(ta * tb) * b0 := by ring
              rw [h1, Tr_mul_inK hr (InK_neg hr (InK_mul hr htaK htbK)), hTb0, mul_zero]
            rw [htr0, zero_add, Nm_eq_zero_iff hr] at hQ0
            exact hQ0
          have hta0 : t.1 ≠ 0 := by
            intro h0
            apply hnotv
            exact ⟨h0, hc0, htb_eq ▸ htbK⟩
          have htb0 : t.2.1 * b0⁻¹ ≠ 0 := by
            intro h0
            have hb0' : t.2.1 = 0 := by
              rcases mul_eq_zero.mp h0 with h | h
              · exact h
              · exact (inv_ne_zero hHvu_ne h).elim
            apply hnotu
            exact ⟨hb0', hc0, hta_eq ▸ htaK⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨hta0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hta_eq ▸ htaK⟩⟩,
             Finset.mem_erase.mpr ⟨htb0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb_eq ▸ htbK⟩⟩⟩
        · intro t1 ht1 t2 ht2 hpair
          have ha : t1.1 = t2.1 := congrArg (fun p : F2 p r × F2 p r => p.1) hpair
          have hb : t1.2.1 = t2.2.1 :=
            mul_right_cancel₀ (inv_ne_zero hHvu_ne) (congrArg (fun p : F2 p r × F2 p r => p.2) hpair)
          have hc_zero : ∀ t ∈ S_trip, t.2.2 = 0 := by
            intro t ht
            rcases (Finset.mem_filter.mp ht).2 with ⟨_, hbT, haT, hQ0, _, _⟩
            obtain ⟨tb, htbK, htb⟩ := (kerTr_eq_K_mul hr hHvu_ne hTb0 t.2.1).mp hbT
            have haT' : Tr hr (t.1 * b0) = 0 := by
              rw [hfb0, mul_neg, Tr_neg hr, neg_eq_zero] at haT; exact haT
            obtain ⟨ta, htaK, hta⟩ := (kerTr_eq_K_mul hr hHvu_ne hTb0 (t.1 * b0)).mp haT'
            have hta_eq : t.1 = ta := mul_right_cancel₀ hHvu_ne hta
            have htr0 : Tr hr (t.1 * frob hr t.2.1) = 0 := by
              rw [hta_eq, htb, frob_mul hr, htbK, hfb0]
              have h1 : ta * (tb * -b0) = -(ta * tb) * b0 := by ring
              rw [h1, Tr_mul_inK hr (InK_neg hr (InK_mul hr htaK htbK)), hTb0, mul_zero]
            rw [htr0, zero_add, Nm_eq_zero_iff hr] at hQ0
            exact hQ0
          exact Prod.ext ha (Prod.ext hb ((hc_zero t1 ht1).trans (hc_zero t2 ht2).symm))
        · rintro ⟨ta, tb⟩ hmem
          have hta0 : ta ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hmem).1).1
          have htaK : InK hr ta := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_product.mp hmem).1).2).2
          have htb0 : tb ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hmem).2).1
          have htbK : InK hr tb := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_product.mp hmem).2).2).2
          refine ⟨(ta, tb * b0, 0), ?_, Prod.ext rfl (mul_inv_cancel_right₀ hHvu_ne tb)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro h0; exact hta0 (congrArg Prod.fst h0)
          · rw [Tr_mul_inK hr htbK, hTb0, mul_zero]
          · rw [Tr_mul_inK hr htaK, Tr_frob hr, hTb0, mul_zero]
          · rw [frob_mul hr, htbK, hfb0]
            have h1 : ta * (tb * -b0) = -(ta * tb) * b0 := by ring
            rw [h1, Tr_mul_inK hr (InK_neg hr (InK_mul hr htaK htbK)), hTb0, mul_zero, zero_add]
            simp [Nm, frob_zero hr]
          · rintro ⟨hb0, _, _⟩; exact mul_ne_zero htb0 hHvu_ne hb0
          · rintro ⟨ha0, _, _⟩; exact hta0 ha0
      rw [hcard_U, hS_card] at hmul
      change (Finset.univ.filter (fun z => AdjA hr (Quotient.mk (Usetoid hr) u) z ∧
          AdjA hr (Quotient.mk (Usetoid hr) v) z)).card = q - 1
      exact Nat.eq_of_mul_eq_mul_right (show 0 < q - 1 by omega) hmul
    · -- μ case: Tr b0 ≠ 0!
      rw [if_neg (hadj_iff.not.mpr hTb0)]
      obtain ⟨e0, he0_ne, he0_T⟩ := exists_nonzero_kerTr (p := p) hr
      have hfe0 : frob hr e0 = -e0 := eq_neg_of_add_eq_zero_right he0_T
      have hfb0_ne : frob hr b0 ≠ 0 := (frob_eq_zero_iff hr b0).not.mpr hHvu_ne
      let γ : F2 p r := Nm hr e0 * (Nm hr b0)⁻¹ * Tr hr b0
      have hγK : InK hr γ :=
        InK_mul hr (InK_mul hr (Nm_inK hr e0) (InK_inv hr (Nm_inK hr b0))) (Tr_inK hr b0)
      have hγ0 : γ ≠ 0 :=
        mul_ne_zero (mul_ne_zero ((Nm_eq_zero_iff hr e0).not.mpr he0_ne)
          (inv_ne_zero ((Nm_eq_zero_iff hr b0).not.mpr hHvu_ne))) hTb0
      have hTr_ab : ∀ s t : F2 p r, InK hr s → InK hr t →
          Tr hr ((s * e0 * (frob hr b0)⁻¹) * frob hr (t * e0)) = s * t * γ := by
        intro s t hsK htK
        have h1 : (s * e0 * (frob hr b0)⁻¹) * frob hr (t * e0) =
            (s * t * Nm hr e0) * (frob hr b0)⁻¹ := by
          rw [frob_mul hr, htK, hfe0]
          unfold Nm; rw [hfe0]; ring
        rw [h1, Tr_mul_inK hr (InK_mul hr (InK_mul hr hsK htK) (Nm_inK hr e0))]
        have hTr_inv : Tr hr (frob hr b0)⁻¹ = (Nm hr b0)⁻¹ * Tr hr b0 := by
          unfold Tr Nm
          rw [frob_inv hr, frob_frob hr]
          field_simp [hHvu_ne, hfb0_ne]
          rw [add_div, div_self hHvu_ne]
        rw [hTr_inv]
        simp only [γ]; ring
      let Kset : Finset (F2 p r) := Finset.univ.filter (fun a => InK hr a)
      let Kz : Finset (F2 p r) := Kset.erase 0
      have hK_card : Kset.card = q := (card_InK_and_Nm_fibers hr).1
      have h0K : (0 : F2 p r) ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, InK_zero hr⟩
      have hKz_card : Kz.card = q - 1 := by
        have h1 : Kz.card + 1 = Kset.card := Finset.card_erase_add_one h0K
        omega
      let Sols : Finset (F2 p r × F2 p r × F2 p r) :=
        Finset.univ.filter (fun stc =>
          stc ≠ (0, 0, 0) ∧ InK hr stc.1 ∧ InK hr stc.2.1 ∧
          stc.1 * stc.2.1 * γ + Nm hr stc.2.2 = 0)
      have hS_eq_Sols : S_trip.card = Sols.card := by
        refine Finset.card_bij (fun t _ => (t.1 * frob hr b0 * e0⁻¹, t.2.1 * e0⁻¹, t.2.2)) ?_ ?_ ?_
        · intro t ht
          rcases (Finset.mem_filter.mp ht).2 with ⟨ht0, hbT, haT, hQ0, _, _⟩
          obtain ⟨s, hsK, hs⟩ := (kerTr_eq_K_mul hr he0_ne he0_T (t.1 * frob hr b0)).mp haT
          obtain ⟨tb, htbK, htb⟩ := (kerTr_eq_K_mul hr he0_ne he0_T t.2.1).mp hbT
          have hs_eq : t.1 * frob hr b0 * e0⁻¹ = s := by rw [hs, mul_inv_cancel_right₀ he0_ne]
          have htb_eq : t.2.1 * e0⁻¹ = tb := by rw [htb, mul_inv_cancel_right₀ he0_ne]
          have ha_eq : t.1 = s * e0 * (frob hr b0)⁻¹ := by
            rw [← hs, mul_inv_cancel_right₀ hfb0_ne]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hs_eq ▸ hsK, htb_eq ▸ htbK, ?_⟩
          · intro h0
            apply ht0
            have h1 : s = 0 := hs_eq.symm.trans (congrArg Prod.fst h0)
            have h2 : tb = 0 := htb_eq.symm.trans (congrArg (fun x => x.2.1) h0)
            have h3 : t.2.2 = 0 := congrArg (fun x => x.2.2) h0
            exact Prod.ext (by rw [ha_eq, h1]; simp) (Prod.ext (by rw [htb, h2]; simp) h3)
          · rw [hs_eq, htb_eq, ← hTr_ab s tb hsK htbK, ← ha_eq, ← htb]
            exact hQ0
        · intro t1 _ t2 _ h
          have h1 : t1.1 * frob hr b0 * e0⁻¹ = t2.1 * frob hr b0 * e0⁻¹ := congrArg Prod.fst h
          have h2 : t1.2.1 * e0⁻¹ = t2.2.1 * e0⁻¹ := congrArg (fun x => x.2.1) h
          have h3 : t1.2.2 = t2.2.2 := congrArg (fun x => x.2.2) h
          exact Prod.ext (mul_right_cancel₀ hfb0_ne (mul_right_cancel₀ (inv_ne_zero he0_ne) h1))
            (Prod.ext (mul_right_cancel₀ (inv_ne_zero he0_ne) h2) h3)
        · rintro ⟨s, tb, c⟩ hmem
          rcases (Finset.mem_filter.mp hmem).2 with ⟨hne0, hsK, htbK, heq0⟩
          let a := s * e0 * (frob hr b0)⁻¹
          let b := tb * e0
          refine ⟨(a, b, c), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro h0
              apply hne0
              have ha0 : a = 0 := congrArg Prod.fst h0
              have hb0 : b = 0 := congrArg (fun x => x.2.1) h0
              have hc0 : c = 0 := congrArg (fun x => x.2.2) h0
              have hs0 : s = 0 := by
                have := mul_eq_zero.mp ha0
                rcases this with h | h
                · rcases mul_eq_zero.mp h with h1 | h2
                  · exact h1
                  · exact (he0_ne h2).elim
                · exact (inv_ne_zero hfb0_ne h).elim
              have htb0 : tb = 0 := (mul_eq_zero.mp hb0).resolve_right he0_ne
              exact Prod.ext hs0 (Prod.ext htb0 hc0)
            · exact (kerTr_eq_K_mul hr he0_ne he0_T b).mpr ⟨tb, htbK, rfl⟩
            · have : a * frob hr b0 = s * e0 := by simp [a, inv_mul_cancel_right₀ hfb0_ne]
              rw [this]; exact (kerTr_eq_K_mul hr he0_ne he0_T _).mpr ⟨s, hsK, rfl⟩
            · rw [hTr_ab s tb hsK htbK]; exact heq0
            · rintro ⟨hb0, hc0, haK⟩
              have hTr_a : Tr hr (a * frob hr b0) = 0 := by
                have : a * frob hr b0 = s * e0 := by simp [a, inv_mul_cancel_right₀ hfb0_ne]
                rw [this]; exact (kerTr_eq_K_mul hr he0_ne he0_T _).mpr ⟨s, hsK, rfl⟩
              rw [Tr_mul_inK hr haK, Tr_frob hr] at hTr_a
              have ha0 : a = 0 := (mul_eq_zero.mp hTr_a).resolve_right hTb0
              have hs0 : s = 0 := by
                rcases mul_eq_zero.mp ha0 with h | h
                · exact (mul_eq_zero.mp h).resolve_right he0_ne
                · exact (inv_ne_zero hfb0_ne h).elim
              have htb0 : tb = 0 := (mul_eq_zero.mp hb0).resolve_right he0_ne
              exact hne0 (Prod.ext hs0 (Prod.ext htb0 hc0))
            · rintro ⟨ha0, hc0, hbK⟩
              have hTr_b : Tr hr b = 0 := (kerTr_eq_K_mul hr he0_ne he0_T b).mpr ⟨tb, htbK, rfl⟩
              have hb_eq : b = (b * b0⁻¹) * b0 := by rw [inv_mul_cancel_right₀ hHvu_ne]
              rw [hb_eq, Tr_mul_inK hr hbK] at hTr_b
              have hbb0 : b * b0⁻¹ = 0 := (mul_eq_zero.mp hTr_b).resolve_right hTb0
              have hb0 : b = 0 := (mul_eq_zero.mp hbb0).resolve_right (inv_ne_zero hHvu_ne)
              have hs0 : s = 0 := by
                rcases mul_eq_zero.mp ha0 with h | h
                · exact (mul_eq_zero.mp h).resolve_right he0_ne
                · exact (inv_ne_zero hfb0_ne h).elim
              have htb0 : tb = 0 := (mul_eq_zero.mp hb0).resolve_right he0_ne
              exact hne0 (Prod.ext hs0 (Prod.ext htb0 hc0))
          · refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · simp [a, inv_mul_cancel_right₀ hfb0_ne, mul_inv_cancel_right₀ he0_ne]
            · simp [b, mul_inv_cancel_right₀ he0_ne]
      -- Count Sols by fiber over (s, tb) ∈ K × K!
      have hmaps : ∀ stc ∈ Sols, (stc.1, stc.2.1) ∈ Kset ×ˢ Kset := by
        intro stc h
        rcases (Finset.mem_filter.mp h).2 with ⟨_, hsK, htbK, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htbK⟩⟩
      have hSols_card : Sols.card = (q - 1) * (q ^ 2 + 1) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        have hfib : ∀ st ∈ Kset ×ˢ Kset,
            (Sols.filter (fun stc => (stc.1, stc.2.1) = st)).card =
              if st.1 = 0 ∧ st.2 = 0 then 0
              else if st.1 = 0 ∨ st.2 = 0 then 1
              else q + 1 := by
          rintro ⟨s, tb⟩ hst
          have hsK : InK hr s := (Finset.mem_filter.mp (Finset.mem_product.mp hst).1).2
          have htbK : InK hr tb := (Finset.mem_filter.mp (Finset.mem_product.mp hst).2).2
          split_ifs with hboth hone
          · rcases hboth with ⟨rfl, rfl⟩
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro stc hmem
            rw [Finset.mem_filter, Finset.mem_filter] at hmem
            have h1 : stc.1 = 0 := congrArg Prod.fst hmem.2
            have h2 : stc.2.1 = 0 := congrArg Prod.snd hmem.2
            have hQ := hmem.1.2.2.2.2
            rw [h1, zero_mul, zero_mul, zero_add, Nm_eq_zero_iff hr] at hQ
            exact hmem.1.2.1 (Prod.ext h1 (Prod.ext h2 hQ))
          · have hst0 : s * tb = 0 := by rcases hone with rfl | rfl <;> simp
            have hsing : Sols.filter (fun stc => (stc.1, stc.2.1) = (s, tb)) = {(s, tb, 0)} := by
              ext ⟨a, b, c⟩
              simp only [Finset.mem_filter, Finset.mem_singleton, Sols, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨_, _, _, hQ⟩, hpair⟩
                have ha : a = s := congrArg Prod.fst hpair
                have hb : b = tb := congrArg Prod.snd hpair
                subst ha; subst hb
                rw [hst0, zero_mul, zero_add, Nm_eq_zero_iff hr] at hQ
                exact Prod.ext rfl (Prod.ext rfl hQ)
              · rintro h
                cases h
                refine ⟨⟨?_, hsK, htbK, ?_⟩, rfl⟩
                · intro h0
                  exact hboth ⟨congrArg Prod.fst h0, congrArg (fun x => x.2.1) h0⟩
                · rw [hst0, zero_mul, zero_add]; simp [Nm, frob_zero hr]
            rw [hsing, Finset.card_singleton]
          · push_neg at hone
            have hne : -(s * tb * γ) ≠ 0 :=
              neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hone.1 hone.2) hγ0)
            have hinK : InK hr (-(s * tb * γ)) :=
              InK_neg hr (InK_mul hr (InK_mul hr hsK htbK) hγK)
            rw [← (card_InK_and_Nm_fibers hr).2 _ hinK hne]
            refine Finset.card_bij (fun stc _ => stc.2.2) ?_ ?_ ?_
            · intro stc hmem
              rw [Finset.mem_filter, Finset.mem_filter] at hmem
              have ha : stc.1 = s := congrArg Prod.fst hmem.2
              have hb : stc.2.1 = tb := congrArg Prod.snd hmem.2
              have hQ := hmem.1.2.2.2.2
              rw [ha, hb] at hQ
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_neg_of_add_eq_zero_right hQ⟩
            · intro x1 hx1 x2 hx2 hc
              have h1 := (Finset.mem_filter.mp hx1).2
              have h2 := (Finset.mem_filter.mp hx2).2
              exact Prod.ext ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
                (Prod.ext ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm) hc)
            · intro c hc
              have hNm : Nm hr c = -(s * tb * γ) := (Finset.mem_filter.mp hc).2
              refine ⟨(s, tb, c), ?_, rfl⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hsK, htbK, ?_⟩, rfl⟩
              · intro h0; exact hone.1 (congrArg Prod.fst h0)
              · rw [hNm, add_neg_cancel]
        rw [Finset.sum_congr rfl hfib, Finset.sum_product]
        rw [← Finset.add_sum_erase _ _ h0K]
        have h0row : ∑ tb ∈ Kset, (if (0 : F2 p r) = 0 ∧ tb = 0 then 0 else if (0 : F2 p r) = 0 ∨ tb = 0 then 1 else q + 1) = q - 1 := by
          rw [← Finset.add_sum_erase _ _ h0K]
          simp only [true_and, true_or, if_true]
          have hrest : ∑ tb ∈ Kz, (if tb = 0 then 0 else 1) = ∑ _tb ∈ Kz, 1 :=
            Finset.sum_congr rfl fun tb htb => if_neg (Finset.mem_erase.mp htb).1
          rw [hrest, Finset.sum_const, smul_eq_mul, mul_one, hKz_card, zero_add]
        have hnzrow : ∀ s ∈ Kz,
            ∑ tb ∈ Kset, (if s = 0 ∧ tb = 0 then 0 else if s = 0 ∨ tb = 0 then 1 else q + 1) =
              1 + (q - 1) * (q + 1) := by
          intro s hs
          have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
          rw [← Finset.add_sum_erase _ _ h0K]
          have hrest : ∑ tb ∈ Kz, (if s = 0 ∧ tb = 0 then 0 else if s = 0 ∨ tb = 0 then 1 else q + 1) =
              ∑ _tb ∈ Kz, (q + 1) :=
            Finset.sum_congr rfl fun tb htb => by simp [hs0, (Finset.mem_erase.mp htb).1]
          rw [show Kset.erase 0 = Kz from rfl, hrest, Finset.sum_const, smul_eq_mul, hKz_card]
          simp [hs0]
        rw [h0row, Finset.sum_congr rfl hnzrow, Finset.sum_const, smul_eq_mul, hKz_card]
        zify [show 1 ≤ q by omega]
        ring
      rw [hcard_U, hS_eq_Sols, hSols_card] at hmul
      have hmul' : (Finset.univ.filter (fun z => AdjA hr (Quotient.mk (Usetoid hr) u) z ∧
          AdjA hr (Quotient.mk (Usetoid hr) v) z)).card * (q - 1) = (q ^ 2 + 1) * (q - 1) := by
        rw [hmul]; ring
      change (Finset.univ.filter (fun z => AdjA hr (Quotient.mk (Usetoid hr) u) z ∧
          AdjA hr (Quotient.mk (Usetoid hr) v) z)).card = q ^ 2 + 1
      exact Nat.eq_of_mul_eq_mul_right (show 0 < q - 1 by omega) hmul'

/-! ### Projection matrix `P`, spectral embedding into `Point (q³ - q² + q)`, and chromatic number -/

private noncomputable def Pmat (hr : 0 < r) : Matrix (Vert p r hr) (Vert p r hr) ℝ :=
  fun i j =>
    let q : ℝ := (p ^ r : ℕ)
    if i = j then q / (q + 1) ^ 2
    else if AdjA hr i j then -(1 : ℝ) / (q + 1) ^ 2
    else 1 / (q * (q + 1) ^ 2)

private lemma Pmat_isHermitian (hr : 0 < r) : (Pmat (p := p) hr).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Pmat]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [if_neg hij, if_neg hji]
    by_cases hadj : AdjA hr j i
    · rw [if_pos hadj, if_pos (AdjA_symm hr hadj)]
    · rw [if_neg hadj, if_neg (fun h => hadj (AdjA_symm hr h))]

private lemma pmat_alg_adj {q : ℝ} (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) :
    q / (q + 1) ^ 2 * (-1 / (q + 1) ^ 2) +
      (-1 / (q + 1) ^ 2 * (q / (q + 1) ^ 2) +
        ((q - 1) * (-1 / (q + 1) ^ 2 * (-1 / (q + 1) ^ 2)) +
         q ^ 3 * (-1 / (q + 1) ^ 2 * (1 / (q * (q + 1) ^ 2))) +
         q ^ 3 * (1 / (q * (q + 1) ^ 2) * (-1 / (q + 1) ^ 2)) +
         (q ^ 4 - q ^ 3) * (1 / (q * (q + 1) ^ 2) * (1 / (q * (q + 1) ^ 2))))) =
      -1 / (q + 1) ^ 2 := by
  field_simp [hq, hq1]; ring

private lemma pmat_alg_nonadj {q : ℝ} (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) :
    q / (q + 1) ^ 2 * (1 / (q * (q + 1) ^ 2)) +
      (1 / (q * (q + 1) ^ 2) * (q / (q + 1) ^ 2) +
        ((q ^ 2 + 1) * (-1 / (q + 1) ^ 2 * (-1 / (q + 1) ^ 2)) +
         (q ^ 3 - q ^ 2 + q - 1) * (-1 / (q + 1) ^ 2 * (1 / (q * (q + 1) ^ 2))) +
         (q ^ 3 - q ^ 2 + q - 1) * (1 / (q * (q + 1) ^ 2) * (-1 / (q + 1) ^ 2)) +
         (q ^ 4 - q ^ 3 + q ^ 2 - q) * (1 / (q * (q + 1) ^ 2) * (1 / (q * (q + 1) ^ 2))))) =
      1 / (q * (q + 1) ^ 2) := by
  field_simp [hq, hq1]; ring

private lemma Pmat_mul_self (hr : 0 < r) : Pmat (p := p) hr * Pmat hr = Pmat hr := by
  classical
  let qN := p ^ r
  let q : ℝ := (qN : ℝ)
  have hq_ge : 2 ≤ qN := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < q + 1 := by linarith
  have hV_card : Fintype.card (Vert p r hr) = (qN ^ 3 + 1) * (qN + 1) := card_Vert hr
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · -- Diagonal entry (i, i)
    subst hij
    let N : Finset (Vert p r hr) := Finset.univ.filter (AdjA hr i)
    let M : Finset (Vert p r hr) := (Finset.univ.erase i).filter (fun k => ¬ AdjA hr i k)
    have hN_card : N.card = qN * (qN ^ 2 + 1) := deg_AdjA hr i
    have hdisj : Disjoint N M := by
      rw [Finset.disjoint_left]
      intro k hkN hkM
      exact (Finset.mem_filter.mp hkM).2 (Finset.mem_filter.mp hkN).2
    have hNM_union : N ∪ M = Finset.univ.erase i := by
      ext k
      simp only [Finset.mem_union, N, M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro (h | ⟨hk, _⟩)
        · exact ⟨h.1.symm, trivial⟩
        · exact hk
      · rintro ⟨hk, _⟩
        by_cases hadj : AdjA hr i k
        · exact Or.inl hadj
        · exact Or.inr ⟨⟨hk, trivial⟩, hadj⟩
    have hM_card : M.card = qN ^ 4 := by
      have h1 : N.card + M.card = (Finset.univ.erase i).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hNM_union]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV_card, hN_card] at h1
      have h1le : 1 ≤ (qN ^ 3 + 1) * (qN + 1) := by nlinarith
      zify [h1le] at h1 ⊢
      linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hNM_union, Finset.sum_union hdisj]
    have hsumN : ∑ k ∈ N, Pmat hr i k * Pmat hr k i = (N.card : ℝ) * (-(1 : ℝ) / (q + 1) ^ 2) ^ 2 := by
      trans ∑ _k ∈ N, (-(1 : ℝ) / (q + 1) ^ 2) ^ 2
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hadj : AdjA hr i k := (Finset.mem_filter.mp hk).2
        have hki : k ≠ i := hadj.1.symm
        simp only [Pmat, if_neg hadj.1, if_neg hki, if_pos hadj, if_pos (AdjA_symm hr hadj), sq]
        rfl
      · rw [Finset.sum_const, nsmul_eq_mul]
    have hsumM : ∑ k ∈ M, Pmat hr i k * Pmat hr k i = (M.card : ℝ) * (1 / (q * (q + 1) ^ 2)) ^ 2 := by
      trans ∑ _k ∈ M, (1 / (q * (q + 1) ^ 2)) ^ 2
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
        have hnot : ¬ AdjA hr i k := (Finset.mem_filter.mp hk).2
        have hnot' : ¬ AdjA hr k i := fun h => hnot (AdjA_symm hr h)
        simp only [Pmat, if_neg hki.symm, if_neg hki, if_neg hnot, if_neg hnot', sq]
        rfl
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsumN, hsumM, hN_card, hM_card]
    have hPii : Pmat hr i i = q / (q + 1) ^ 2 := by simp [Pmat, q, qN]
    rw [hPii]
    push_cast
    change (q / (q + 1) ^ 2) * (q / (q + 1) ^ 2) +
        ((q * (q ^ 2 + 1)) * (-(1 : ℝ) / (q + 1) ^ 2) ^ 2 +
         q ^ 4 * (1 / (q * (q + 1) ^ 2)) ^ 2) = q / (q + 1) ^ 2
    field_simp [hq_pos.ne', hq1_pos.ne']
    ring
  · -- Off-diagonal entry (i, j), i ≠ j
    let rest : Finset (Vert p r hr) := (Finset.univ.erase i).erase j
    let S11 := rest.filter (fun k => AdjA hr i k ∧ AdjA hr j k)
    let S10 := rest.filter (fun k => AdjA hr i k ∧ ¬ AdjA hr j k)
    let S01 := rest.filter (fun k => ¬ AdjA hr i k ∧ AdjA hr j k)
    let S00 := rest.filter (fun k => ¬ AdjA hr i k ∧ ¬ AdjA hr j k)
    have hrest_card : rest.card = (qN ^ 3 + 1) * (qN + 1) - 2 := by
      have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hV_card]
      omega
    have hS11_eq : S11 = Finset.univ.filter (fun k => AdjA hr i k ∧ AdjA hr j k) := by
      ext k
      simp only [S11, rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨⟨h.2.1.symm, h.1.1.symm⟩, h⟩
    have hS11_card : S11.card = if AdjA hr i j then qN - 1 else qN ^ 2 + 1 := by
      rw [hS11_eq]
      change (Finset.univ.filter (fun k => AdjA hr i k ∧ AdjA hr j k)).card =
        if AdjA hr i j then p ^ r - 1 else (p ^ r) ^ 2 + 1
      exact common_neighbors_AdjA hr i j hij
    have hNi_rest : (rest.filter (AdjA hr i)).card = qN * (qN ^ 2 + 1) - (if AdjA hr i j then 1 else 0) := by
      have h1 : rest.filter (AdjA hr i) = (Finset.univ.filter (AdjA hr i)).erase j := by
        ext k
        simp only [rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨⟨hkj, _⟩, h⟩; exact ⟨hkj, h⟩
        · rintro ⟨hkj, h⟩; exact ⟨⟨hkj, h.1.symm⟩, h⟩
      rw [h1]
      split_ifs with hadj
      · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩), deg_AdjA hr i]
      · rw [Finset.erase_eq_of_notMem (by simp [hadj]), deg_AdjA hr i, Nat.sub_zero]
    have hNj_rest : (rest.filter (AdjA hr j)).card = qN * (qN ^ 2 + 1) - (if AdjA hr i j then 1 else 0) := by
      have h1 : rest.filter (AdjA hr j) = (Finset.univ.filter (AdjA hr j)).erase i := by
        ext k
        simp only [rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨⟨_, hki⟩, h⟩; exact ⟨hki, h⟩
        · rintro ⟨hki, h⟩; exact ⟨⟨h.1.symm, hki⟩, h⟩
      rw [h1]
      split_ifs with hadj
      · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, AdjA_symm hr hadj⟩), deg_AdjA hr j]
      · have hnotji : ¬ AdjA hr j i := fun h => hadj (AdjA_symm hr h)
        rw [Finset.erase_eq_of_notMem (by simp [hnotji]), deg_AdjA hr j, Nat.sub_zero]
    have hS10_card : S10.card + S11.card = (rest.filter (AdjA hr i)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext k; simp only [Finset.mem_union, S10, S11, Finset.mem_filter]
        by_cases h1 : AdjA hr j k <;> simp [h1]
      · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1.2 h2.2
    have hS01_card : S01.card + S11.card = (rest.filter (AdjA hr j)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext k; simp only [Finset.mem_union, S01, S11, Finset.mem_filter]
        by_cases h1 : AdjA hr i k <;> simp [h1]
      · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1.1 h2.1
    have hrest_eq : rest = S11 ∪ S10 ∪ S01 ∪ S00 := by
      ext k
      simp only [Finset.mem_union, S11, S10, S01, S00, Finset.mem_filter]
      by_cases h1 : AdjA hr i k <;> by_cases h2 : AdjA hr j k <;> simp [h1, h2]
    have hd1 : Disjoint S11 S10 := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2.2 h1.2
    have hd2 : Disjoint (S11 ∪ S10) S01 := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have h1 : AdjA hr i k := by
        rcases Finset.mem_union.mp hk1 with h | h
        · exact (Finset.mem_filter.mp h).2.1
        · exact (Finset.mem_filter.mp h).2.1
      exact (Finset.mem_filter.mp hk2).2.1 h1
    have hd3 : Disjoint (S11 ∪ S10 ∪ S01) S00 := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have h2 := (Finset.mem_filter.mp hk2).2
      rcases Finset.mem_union.mp hk1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2'
        · exact h2.1 (Finset.mem_filter.mp h1).2.1
        · exact h2.1 (Finset.mem_filter.mp h2').2.1
      · exact h2.2 (Finset.mem_filter.mp h3).2.2
    have hpart_sum : S11.card + S10.card + S01.card + S00.card = rest.card := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
        ← Finset.card_union_of_disjoint hd3, ← hrest_eq]
    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_in]
    change Pmat hr i i * Pmat hr i j + (Pmat hr i j * Pmat hr j j + ∑ k ∈ rest, Pmat hr i k * Pmat hr k j) = Pmat hr i j
    rw [hrest_eq, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    have h11 : ∑ k ∈ S11, Pmat hr i k * Pmat hr k j =
        (S11.card : ℝ) * ((-(1 : ℝ) / (q + 1) ^ 2) * (-(1 : ℝ) / (q + 1) ^ 2)) := by
      trans ∑ _k ∈ S11, (-(1 : ℝ) / (q + 1) ^ 2) * (-(1 : ℝ) / (q + 1) ^ 2)
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hmem := Finset.mem_filter.mp hk
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem.1).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hmem.1).1
        simp only [Pmat, if_neg hki.symm, if_neg hkj, if_pos hmem.2.1, if_pos (AdjA_symm hr hmem.2.2)]
        rfl
      · rw [Finset.sum_const, nsmul_eq_mul]
    have h10 : ∑ k ∈ S10, Pmat hr i k * Pmat hr k j =
        (S10.card : ℝ) * ((-(1 : ℝ) / (q + 1) ^ 2) * (1 / (q * (q + 1) ^ 2))) := by
      trans ∑ _k ∈ S10, (-(1 : ℝ) / (q + 1) ^ 2) * (1 / (q * (q + 1) ^ 2))
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hmem := Finset.mem_filter.mp hk
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem.1).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hmem.1).1
        have hnj : ¬ AdjA hr k j := fun h => hmem.2.2 (AdjA_symm hr h)
        simp only [Pmat, if_neg hki.symm, if_neg hkj, if_pos hmem.2.1, if_neg hnj]
        rfl
      · rw [Finset.sum_const, nsmul_eq_mul]
    have h01 : ∑ k ∈ S01, Pmat hr i k * Pmat hr k j =
        (S01.card : ℝ) * ((1 / (q * (q + 1) ^ 2)) * (-(1 : ℝ) / (q + 1) ^ 2)) := by
      trans ∑ _k ∈ S01, (1 / (q * (q + 1) ^ 2)) * (-(1 : ℝ) / (q + 1) ^ 2)
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hmem := Finset.mem_filter.mp hk
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem.1).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hmem.1).1
        simp only [Pmat, if_neg hki.symm, if_neg hkj, if_neg hmem.2.1, if_pos (AdjA_symm hr hmem.2.2)]
        rfl
      · rw [Finset.sum_const, nsmul_eq_mul]
    have h00 : ∑ k ∈ S00, Pmat hr i k * Pmat hr k j =
        (S00.card : ℝ) * ((1 / (q * (q + 1) ^ 2)) * (1 / (q * (q + 1) ^ 2))) := by
      trans ∑ _k ∈ S00, (1 / (q * (q + 1) ^ 2)) * (1 / (q * (q + 1) ^ 2))
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hmem := Finset.mem_filter.mp hk
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem.1).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hmem.1).1
        have hnj : ¬ AdjA hr k j := fun h => hmem.2.2 (AdjA_symm hr h)
        simp only [Pmat, if_neg hki.symm, if_neg hkj, if_neg hmem.2.1, if_neg hnj]
        rfl
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [h11, h10, h01, h00]
    have hPii : Pmat hr i i = q / (q + 1) ^ 2 := by simp [Pmat, q, qN]
    have hPjj : Pmat hr j j = q / (q + 1) ^ 2 := by simp [Pmat, q, qN]
    by_cases hadj : AdjA hr i j
    · simp only [if_pos hadj] at hS11_card hNi_rest hNj_rest
      have hPij : Pmat hr i j = -(1 : ℝ) / (q + 1) ^ 2 := by
        simp only [Pmat, if_neg hij, if_pos hadj]; rfl
      have h11R : (S11.card : ℝ) = q - 1 := by
        rw [hS11_card, Nat.cast_sub (by omega)]; push_cast; rfl
      have h10n : S10.card = qN ^ 3 := by
        have : qN * (qN ^ 2 + 1) - 1 = qN ^ 3 + (qN - 1) := by
          zify [show 1 ≤ qN by omega, show 1 ≤ qN * (qN ^ 2 + 1) by nlinarith]; ring
        omega
      have h01n : S01.card = qN ^ 3 := by
        have : qN * (qN ^ 2 + 1) - 1 = qN ^ 3 + (qN - 1) := by
          zify [show 1 ≤ qN by omega, show 1 ≤ qN * (qN ^ 2 + 1) by nlinarith]; ring
        omega
      have h10R : (S10.card : ℝ) = q ^ 3 := by rw [h10n]; push_cast; rfl
      have h01R : (S01.card : ℝ) = q ^ 3 := by rw [h01n]; push_cast; rfl
      have h00R : (S00.card : ℝ) = q ^ 4 - q ^ 3 := by
        have hnat : S00.card + (qN ^ 3 + qN ^ 3 + (qN - 1)) = (qN ^ 3 + 1) * (qN + 1) - 2 := by omega
        have h2le : 2 ≤ (qN ^ 3 + 1) * (qN + 1) := by nlinarith
        have h1le : 1 ≤ qN := by omega
        have hint : (S00.card : ℤ) + ((qN : ℤ) ^ 3 + (qN : ℤ) ^ 3 + ((qN : ℤ) - 1)) =
            ((qN : ℤ) ^ 3 + 1) * ((qN : ℤ) + 1) - 2 := by
          zify [h1le, h2le] at hnat; exact hnat
        have hcast : (S00.card : ℝ) + ((q ^ 3 + q ^ 3 + (q - 1)) : ℝ) = (q ^ 3 + 1) * (q + 1) - 2 := by
          change (S00.card : ℝ) + (((qN : ℝ) ^ 3 + (qN : ℝ) ^ 3 + ((qN : ℝ) - 1))) =
            ((qN : ℝ) ^ 3 + 1) * ((qN : ℝ) + 1) - 2
          exact_mod_cast hint
        linarith
      rw [h11R, h10R, h01R, h00R, hPii, hPjj, hPij]
      exact pmat_alg_adj hq_pos.ne' hq1_pos.ne'
    · simp only [if_neg hadj, Nat.sub_zero] at hS11_card hNi_rest hNj_rest
      have hPij : Pmat hr i j = 1 / (q * (q + 1) ^ 2) := by
        simp only [Pmat, if_neg hij, if_neg hadj]; rfl
      have h11R : (S11.card : ℝ) = q ^ 2 + 1 := by rw [hS11_card]; push_cast; rfl
      have h10R : (S10.card : ℝ) = q ^ 3 - q ^ 2 + q - 1 := by
        have hnat : S10.card + (qN ^ 2 + 1) = qN * (qN ^ 2 + 1) := by omega
        have hcast : (S10.card : ℝ) + ((qN : ℝ) ^ 2 + 1) = (qN : ℝ) * ((qN : ℝ) ^ 2 + 1) := by
          exact_mod_cast hnat
        change (S10.card : ℝ) + (q ^ 2 + 1) = q * (q ^ 2 + 1) at hcast
        linarith
      have h01R : (S01.card : ℝ) = q ^ 3 - q ^ 2 + q - 1 := by
        have hnat : S01.card + (qN ^ 2 + 1) = qN * (qN ^ 2 + 1) := by omega
        have hcast : (S01.card : ℝ) + ((qN : ℝ) ^ 2 + 1) = (qN : ℝ) * ((qN : ℝ) ^ 2 + 1) := by
          exact_mod_cast hnat
        change (S01.card : ℝ) + (q ^ 2 + 1) = q * (q ^ 2 + 1) at hcast
        linarith
      have h00R : (S00.card : ℝ) = q ^ 4 - q ^ 3 + q ^ 2 - q := by
        have h2le : 2 ≤ (qN ^ 3 + 1) * (qN + 1) := by
          have h1 : 2 ≤ qN + 1 := by omega
          have h2 : 1 ≤ qN ^ 3 + 1 := by omega
          exact le_trans h1 (Nat.le_mul_of_pos_left _ h2)
        have hnat : S11.card + S10.card + S01.card + S00.card = (qN ^ 3 + 1) * (qN + 1) - 2 := by omega
        have hint : (S11.card : ℤ) + (S10.card : ℤ) + (S01.card : ℤ) + (S00.card : ℤ) =
            ((qN : ℤ) ^ 3 + 1) * ((qN : ℤ) + 1) - 2 := by
          zify [h2le] at hnat; exact hnat
        have hcast : (S11.card : ℝ) + (S10.card : ℝ) + (S01.card : ℝ) + (S00.card : ℝ) =
            (q ^ 3 + 1) * (q + 1) - 2 := by
          change (S11.card : ℝ) + (S10.card : ℝ) + (S01.card : ℝ) + (S00.card : ℝ) =
            ((qN : ℝ) ^ 3 + 1) * ((qN : ℝ) + 1) - 2
          exact_mod_cast hint
        linarith only [h11R, h10R, h01R, hcast]
      rw [h11R, h10R, h01R, h00R, hPii, hPjj, hPij]
      exact pmat_alg_nonadj hq_pos.ne' hq1_pos.ne'

private lemma Pmat_trace (hr : 0 < r) :
    Matrix.trace (Pmat (p := p) hr) = (((p ^ r) ^ 3 - (p ^ r) ^ 2 + p ^ r : ℕ) : ℝ) := by
  let qN := p ^ r
  let q : ℝ := (qN : ℝ)
  have hq_ge : 2 ≤ qN := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hq1_pos : (0 : ℝ) < q + 1 := by
    have : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    linarith
  rw [Matrix.trace]
  have hsum : ∑ x : Vert p r hr, Matrix.diag (Pmat hr) x =
      (((qN ^ 3 + 1) * (qN + 1) : ℕ) : ℝ) * (q / (q + 1) ^ 2) := by
    trans ∑ _x : Vert p r hr, q / (q + 1) ^ 2
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [Matrix.diag_apply, Pmat, q, qN]
    · rw [Finset.sum_const, Finset.card_univ, card_Vert hr, nsmul_eq_mul]
  rw [hsum]
  have hle : qN ^ 2 ≤ qN ^ 3 := by nlinarith
  change (((qN ^ 3 + 1) * (qN + 1) : ℕ) : ℝ) * (q / (q + 1) ^ 2) =
    ((qN ^ 3 - qN ^ 2 + qN : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
  simp only [q, qN, Nat.cast_pow]
  have hq1' : (p : ℝ) ^ r + 1 ≠ 0 := by simpa [q, qN] using hq1_pos.ne'
  field_simp [hq1']
  ring

/-- Spectral embedding of a real symmetric idempotent matrix `P` into `ℝ^(rank P)`. -/
private lemma exists_gram_embedding {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : P.IsHermitian) (hPid : P * P = P)
    (d : ℕ) (htr : Matrix.trace P = (d : ℝ)) :
    ∃ v : ι → Point d, ∀ i j : ι, ∑ t : Fin d, v i t * v j t = P i j := by
  classical
  let b := hP.eigenvectorBasis
  let ev := hP.eigenvalues
  -- Every eigenvalue is 0 or 1 because P * P = P
  have hev01 : ∀ k : ι, ev k = 0 ∨ ev k = 1 := by
    intro k
    have hmul : P *ᵥ ⇑(b k) = ev k • ⇑(b k) := hP.mulVec_eigenvectorBasis k
    have hmul2 : P *ᵥ (P *ᵥ ⇑(b k)) = (ev k * ev k) • ⇑(b k) := by
      rw [hmul, Matrix.mulVec_smul, hmul, smul_smul]
    rw [Matrix.mulVec_mulVec, hPid, hmul] at hmul2
    have hne : (⇑(b k) : ι → ℝ) ≠ 0 := by
      intro h0
      have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
      have hb0 : b k = 0 := by ext i; exact congrFun h0 i
      rw [hb0, norm_zero] at hnorm
      norm_num at hnorm
    have heq : ev k = ev k * ev k := smul_left_injective ℝ hne hmul2
    rcases mul_eq_zero.mp (show ev k * (ev k - 1) = 0 by linarith) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  -- Count of 1-eigenvalues equals trace P = d
  let S1 : Finset ι := Finset.univ.filter (fun k => ev k = 1)
  have hsum_ev : ∑ k : ι, ev k = (S1.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => ev k = 1)]
    have h1 : ∑ k ∈ S1, ev k = (S1.card : ℝ) := by
      rw [Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬ ev k = 1), ev k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      exact (hev01 k).resolve_right (Finset.mem_filter.mp hk).2
    change ∑ k ∈ S1, ev k + ∑ k ∈ Finset.univ.filter (fun k => ¬ ev k = 1), ev k = _
    rw [h1, h0, add_zero]
  have hS1_card : S1.card = d := by
    have htr_ev : Matrix.trace P = ∑ k : ι, ev k := by
      have h := hP.trace_eq_sum_eigenvalues
      simpa [ev] using h
    have h1 : (S1.card : ℝ) = (d : ℝ) := by
      rw [← hsum_ev, ← htr_ev, htr]
    exact Nat.cast_injective h1
  let eS1 : Fin d ≃ S1 := (S1.equivFin.trans (finCongr hS1_card)).symm
  -- Spectral expansion: P i j = ∑ k, ev k * b k i * b k j
  have hspec : ∀ i j : ι, P i j = ∑ k : ι, ev k * (b k i) * (b k j) := by
    intro i j
    let ej : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
    have hrepr : ∑ k : ι, (b k j) • b k = ej := by
      have h := b.sum_repr ej
      convert h using 2 with k
      rw [b.repr_apply_apply]
      have hinner : inner ℝ (b k) ej = b k j := by
        simp [ej, EuclideanSpace.inner_single_right]
      rw [hinner]
    have hrepr_fn : (∑ k : ι, (b k j) • (⇑(b k) : ι → ℝ)) = ⇑ej := by
      ext m
      have := congrArg (fun x : EuclideanSpace ℝ ι => x m) hrepr
      simpa using this
    have hmul_ej : (P *ᵥ ⇑ej) i = P i j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp [ej]
      · intro m _ hm; simp [ej, EuclideanSpace.single_apply, hm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hmul_ej, ← hrepr_fn, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmulk := congrFun (hP.mulVec_eigenvectorBasis k) i
    simp only [Pi.smul_apply, smul_eq_mul] at hmulk
    rw [hmulk]
    change (b k).ofLp j * (ev k * (b k).ofLp i) = ev k * (b k).ofLp i * (b k).ofLp j
    ring
  -- Define v i t := b (eS1 t).1 i
  let v : ι → Point d := fun i => WithLp.toLp 2 (fun t : Fin d => b (eS1 t).1 i)
  refine ⟨v, fun i j => ?_⟩
  rw [hspec i j]
  have hsum_S1 : ∑ k : ι, ev k * (b k i) * (b k j) = ∑ k ∈ S1, (b k i) * (b k j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => ev k = 1)]
    have h1 : ∑ k ∈ S1, ev k * (b k i) * (b k j) = ∑ k ∈ S1, (b k i) * (b k j) :=
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2, one_mul]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬ ev k = 1), ev k * (b k i) * (b k j) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [(hev01 k).resolve_right (Finset.mem_filter.mp hk).2]; ring
    change ∑ k ∈ S1, ev k * (b k i) * (b k j) + _ = _
    rw [h1, h0, add_zero]
  rw [hsum_S1, ← Finset.sum_attach S1]
  refine Fintype.sum_equiv eS1 _ _ fun t => rfl

/-- Explicit `(q³ + 1)`-coloring of the complement of `AdjA` using `Fˣ`-lines in `U`. -/
private lemma exists_coloring_complement_AdjA (hr : 0 < r) :
    ∃ f : Vert p r hr → Fin ((p ^ r) ^ 3 + 1),
      ∀ x y : Vert p r hr, x ≠ y → ¬ AdjA hr x y → f x ≠ f y := by
  classical
  let q := p ^ r
  have hq : 2 ≤ q := Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  -- Quotient of U by Fˣ has cardinality q³ + 1
  let Fequiv : Uset p r hr → Uset p r hr → Prop := fun u v => ∃ c : F2 p r, c ≠ 0 ∧ v.1 = c • u.1
  have hFequiv : Equivalence Fequiv := {
    refl := fun u => ⟨1, one_ne_zero, by simp⟩
    symm := by
      rintro u v ⟨c, hc0, hvu⟩
      exact ⟨c⁻¹, inv_ne_zero hc0, by rw [hvu, inv_smul_smul₀ hc0]⟩
    trans := by
      rintro u v w ⟨c1, hc10, hvu⟩ ⟨c2, hc20, hwv⟩
      exact ⟨c2 * c1, mul_ne_zero hc20 hc10, by rw [hwv, hvu, mul_smul]⟩
  }
  let Fsetoid : Setoid (Uset p r hr) := ⟨Fequiv, hFequiv⟩
  let Lines := Quotient Fsetoid
  -- Count Lines: each Fˣ-orbit has size q² - 1, and |U| = (q² - 1)(q³ + 1)
  have hcard_Lines : Fintype.card Lines = q ^ 3 + 1 := by
    let Fz : Finset (F2 p r) := Finset.univ.erase 0
    have hFz_card : Fz.card = q ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_F2 hr]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Uset p r hr)))
      (t := (Finset.univ : Finset Lines))
      (f := Quotient.mk Fsetoid) (fun _ _ => Finset.mem_univ _)
    have hfib : ∀ L : Lines,
        (Finset.univ.filter (fun u : Uset p r hr => Quotient.mk Fsetoid u = L)).card = q ^ 2 - 1 := by
      intro L
      obtain ⟨u0, rfl⟩ := Quotient.exists_rep L
      rw [← hFz_card]
      refine Finset.card_bij (fun u hu => Classical.choose (Quotient.exact (Finset.mem_filter.mp hu).2)) ?_ ?_ ?_
      · intro u hu
        have hspec := Classical.choose_spec (Quotient.exact (Finset.mem_filter.mp hu).2)
        exact Finset.mem_erase.mpr ⟨hspec.1, Finset.mem_univ _⟩
      · intro u1 hu1 u2 hu2 hce
        have h1 := Classical.choose_spec (Quotient.exact (Finset.mem_filter.mp hu1).2)
        have h2 := Classical.choose_spec (Quotient.exact (Finset.mem_filter.mp hu2).2)
        apply Subtype.ext
        have hsm : Classical.choose (Quotient.exact (Finset.mem_filter.mp hu1).2) • u1.1 =
            Classical.choose (Quotient.exact (Finset.mem_filter.mp hu1).2) • u2.1 := by
          rw [← h1.2, hce, ← h2.2]
        exact smul_right_injective (W3 p r) h1.1 hsm
      · intro c hc
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
        let u : Uset p r hr := ⟨c⁻¹ • u0.1, smul_ne_zero (inv_ne_zero hc0) u0.2.1,
          by rw [Qform_smul hr, u0.2.2, mul_zero]⟩
        have hmk : Quotient.mk Fsetoid u = Quotient.mk Fsetoid u0 :=
          Quotient.sound ⟨c, hc0, by simp [u, smul_inv_smul₀ hc0]⟩
        have hu_mem : u ∈ Finset.univ.filter (fun w => Quotient.mk Fsetoid w = Quotient.mk Fsetoid u0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩
        refine ⟨u, hu_mem, ?_⟩
        have hspec := Classical.choose_spec (Quotient.exact (Finset.mem_filter.mp hu_mem).2)
        have h1 : Classical.choose (Quotient.exact (Finset.mem_filter.mp hu_mem).2) • u.1 = c • u.1 := by
          rw [← hspec.2]; simp [u, smul_inv_smul₀ hc0]
        exact smul_left_injective (F2 p r) u.2.1 h1
    rw [Finset.card_univ, Fintype.card_subtype, card_U hr, Finset.sum_congr rfl fun L _ => hfib L,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hq2_pos : 0 < q ^ 2 - 1 := by
      have : 4 ≤ q ^ 2 := by nlinarith
      omega
    have hsum' : Fintype.card Lines * (q ^ 2 - 1) = (q ^ 3 + 1) * (q ^ 2 - 1) := by
      change (q ^ 2 - 1) * (q ^ 3 + 1) = Fintype.card Lines * (q ^ 2 - 1) at hsum
      rw [← hsum, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hq2_pos hsum'
  let eL : Lines ≃ Fin (q ^ 3 + 1) := Fintype.equivFinOfCardEq hcard_Lines
  let proj : Vert p r hr → Lines :=
    Quotient.lift (Quotient.mk Fsetoid) (by
      rintro u v ⟨c, _, hc0, hvu⟩
      exact Quotient.sound ⟨c, hc0, hvu⟩)
  refine ⟨fun x => eL (proj x), ?_⟩
  intro x y hxy hnadj heq
  apply hnadj
  refine ⟨hxy, ?_⟩
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  obtain ⟨v, rfl⟩ := Quotient.exists_rep y
  have hF : Fequiv u v := Quotient.exact (eL.injective heq)
  rcases hF with ⟨c, _, hvu⟩
  change Bform hr u.1 v.1 = 0
  have huH : Hform hr u.1 u.1 = 0 := u.2.2
  unfold Bform
  rw [hvu, Hform_smul_right hr, huH, mul_zero]
  simp [Tr, frob_zero hr]

private lemma exists_gq_construction (q : ℕ) (hq : IsPrimePow q) :
    ∃ x : Fin ((q ^ 3 + 1) * (q + 1)) → Point (q ^ 3 - q ^ 2 + q),
      Separated x ∧ (contactGraph x).chromaticNumber = ((q ^ 3 + 1 : ℕ) : ℕ∞) := by
  classical
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, r, hp, hr, rfl⟩
  haveI : Fact p.Prime := ⟨hp⟩
  let qN := p ^ r
  let qR : ℝ := (qN : ℝ)
  have hq_ge : 2 ≤ qN := Nat.le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hqR_ge : (2 : ℝ) ≤ qR := by
    change (2 : ℝ) ≤ (qN : ℝ)
    exact_mod_cast hq_ge
  have hqR_pos : (0 : ℝ) < qR := by linarith
  have hqR1_pos : (0 : ℝ) < qR + 1 := by linarith
  have hqRm1_pos : (0 : ℝ) < qR - 1 := by linarith
  let d : ℕ := qN ^ 3 - qN ^ 2 + qN
  -- Spectral embedding of Pmat into Point d
  obtain ⟨v, hv⟩ := exists_gram_embedding (Pmat (p := p) hr) (Pmat_isHermitian hr)
    (Pmat_mul_self hr) d (Pmat_trace hr)
  -- Scale by c = sqrt(q(q+1) / (2(q-1)))
  let c2 : ℝ := qR * (qR + 1) / (2 * (qR - 1))
  have hc2_pos : 0 < c2 := by positivity
  let c : ℝ := Real.sqrt c2
  have hc_sq : c ^ 2 = c2 := Real.sq_sqrt hc2_pos.le
  let eV : Fin ((qN ^ 3 + 1) * (qN + 1)) ≃ Vert p r hr :=
    (Fintype.equivFinOfCardEq (card_Vert (p := p) hr)).symm
  let x : Fin ((qN ^ 3 + 1) * (qN + 1)) → Point d := fun a => c • v (eV a)
  -- Compute dist² (x a) (x b)
  have hdist_sq : ∀ a b, (dist (x a) (x b)) ^ 2 =
      c2 * (Pmat hr (eV a) (eV a) + Pmat hr (eV b) (eV b) - 2 * Pmat hr (eV a) (eV b)) := by
    intro a b
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hexp : ∑ t : Fin d, (x a t - x b t) ^ 2 =
        c ^ 2 * (∑ t : Fin d, v (eV a) t * v (eV a) t +
                 ∑ t : Fin d, v (eV b) t * v (eV b) t -
                 2 * ∑ t : Fin d, v (eV a) t * v (eV b) t) := by
      have hterm : ∀ t : Fin d, (x a t - x b t) ^ 2 =
          c ^ 2 * (v (eV a) t * v (eV a) t + v (eV b) t * v (eV b) t -
            2 * (v (eV a) t * v (eV b) t)) := by
        intro t
        change (c * v (eV a) t - c * v (eV b) t) ^ 2 = _
        ring
      simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show (∑ t : Fin d, dist (x a t) (x b t) ^ 2) = ∑ t : Fin d, (x a t - x b t) ^ 2 by
      refine Finset.sum_congr rfl fun t _ => by rw [Real.dist_eq, sq_abs]]
    rw [hexp, hc_sq, hv, hv, hv]
  have hdist_nonadj : ∀ a b, a ≠ b → ¬ AdjA hr (eV a) (eV b) → dist (x a) (x b) = 1 := by
    intro a b hab hnadj
    have hne : eV a ≠ eV b := fun h => hab (eV.injective h)
    have hsq : (dist (x a) (x b)) ^ 2 = 1 := by
      rw [hdist_sq]
      simp only [Pmat, if_pos rfl, if_neg hne, if_neg hnadj]
      change c2 * (qR / (qR + 1) ^ 2 + qR / (qR + 1) ^ 2 - 2 * (1 / (qR * (qR + 1) ^ 2))) = 1
      simp only [c2]
      field_simp [hqR_pos.ne', hqR1_pos.ne', hqRm1_pos.ne']
      ring
    nlinarith [dist_nonneg (x := x a) (y := x b)]
  have hdist_adj : ∀ a b, AdjA hr (eV a) (eV b) → 1 < dist (x a) (x b) := by
    intro a b hadj
    have hsq : (dist (x a) (x b)) ^ 2 = qR / (qR - 1) := by
      rw [hdist_sq]
      simp only [Pmat, if_pos rfl, if_neg hadj.1, if_pos hadj]
      change c2 * (qR / (qR + 1) ^ 2 + qR / (qR + 1) ^ 2 - 2 * (-(1 : ℝ) / (qR + 1) ^ 2)) = qR / (qR - 1)
      simp only [c2]
      field_simp [hqR_pos.ne', hqR1_pos.ne', hqRm1_pos.ne']
      ring
    have hgt1 : 1 < (dist (x a) (x b)) ^ 2 := by
      rw [hsq, one_lt_div hqRm1_pos]; linarith
    nlinarith [dist_nonneg (x := x a) (y := x b)]
  have hsep : Separated x := by
    intro a b hab
    by_cases hadj : AdjA hr (eV a) (eV b)
    · exact (hdist_adj a b hadj).le
    · exact (hdist_nonadj a b hab hadj).ge
  have hadj_iff : ∀ a b, (contactGraph x).Adj a b ↔ a ≠ b ∧ ¬ AdjA hr (eV a) (eV b) := by
    intro a b
    constructor
    · rintro ⟨hab, hd1⟩
      refine ⟨hab, fun hadj => ?_⟩
      linarith [hdist_adj a b hadj]
    · rintro ⟨hab, hnadj⟩
      exact ⟨hab, hdist_nonadj a b hab hnadj⟩
  -- Upper bound: (contactGraph x).Colorable (q³ + 1)
  have hcol_le : (contactGraph x).Colorable (qN ^ 3 + 1) := by
    obtain ⟨f, hf⟩ := exists_coloring_complement_AdjA (p := p) hr
    refine ⟨SimpleGraph.Coloring.mk (fun a => f (eV a)) ?_⟩
    intro a b hab
    have ⟨hne, hnadj⟩ := (hadj_iff a b).mp hab
    exact hf (eV a) (eV b) (fun h => hne (eV.injective h)) hnadj
  -- Lower bound: any coloring of contactGraph x uses at least q³ + 1 colors (via PSD sum of Pmat!)
  have hcol_ge : ∀ m : ℕ, (contactGraph x).Colorable m → qN ^ 3 + 1 ≤ m := by
    intro m ⟨C⟩
    have hclass_le : ∀ col : Fin m, (Finset.univ.filter (fun a => C a = col)).card ≤ qN + 1 := by
      intro col
      let S := Finset.univ.filter (fun a => C a = col)
      -- S is an independent set in contactGraph x, hence a clique in AdjA!
      have hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → AdjA hr (eV a) (eV b) := by
        intro a ha b hb hab
        by_contra hnadj
        have hadj : (contactGraph x).Adj a b := (hadj_iff a b).mpr ⟨hab, hnadj⟩
        exact C.valid hadj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      -- 0 ≤ ∑ t, (∑ a ∈ S, v (eV a) t)^2 = ∑ a ∈ S, ∑ b ∈ S, P (eV a) (eV b)
      have hpsd : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, Pmat hr (eV a) (eV b) := by
        have h1 : ∑ t : Fin d, (∑ a ∈ S, v (eV a) t) ^ 2 =
            ∑ a ∈ S, ∑ b ∈ S, Pmat hr (eV a) (eV b) := by
          calc ∑ t : Fin d, (∑ a ∈ S, v (eV a) t) ^ 2
              = ∑ t : Fin d, ∑ a ∈ S, ∑ b ∈ S, v (eV a) t * v (eV b) t :=
                Finset.sum_congr rfl fun t _ => by simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
            _ = ∑ a ∈ S, ∑ t : Fin d, ∑ b ∈ S, v (eV a) t * v (eV b) t := Finset.sum_comm
            _ = ∑ a ∈ S, ∑ b ∈ S, ∑ t : Fin d, v (eV a) t * v (eV b) t :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ a ∈ S, ∑ b ∈ S, Pmat hr (eV a) (eV b) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hv (eV a) (eV b)
        rw [← h1]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsum_val : ∑ a ∈ S, ∑ b ∈ S, Pmat hr (eV a) (eV b) =
          (S.card : ℝ) * (qR / (qR + 1) ^ 2) +
          ((S.card : ℝ) * ((S.card : ℝ) - 1)) * (-(1 : ℝ) / (qR + 1) ^ 2) := by
        have hrow : ∀ a ∈ S, ∑ b ∈ S, Pmat hr (eV a) (eV b) =
            qR / (qR + 1) ^ 2 + (((S.card : ℝ) - 1) * (-(1 : ℝ) / (qR + 1) ^ 2)) := by
          intro a ha
          rw [← Finset.add_sum_erase _ _ ha]
          have hoff : ∑ b ∈ S.erase a, Pmat hr (eV a) (eV b) =
              ((S.erase a).card : ℝ) * (-(1 : ℝ) / (qR + 1) ^ 2) := by
            trans ∑ _b ∈ S.erase a, (-(1 : ℝ) / (qR + 1) ^ 2)
            · refine Finset.sum_congr rfl fun b hb => ?_
              have hba : b ≠ a := (Finset.mem_erase.mp hb).1
              have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
              have hadj := hclique a ha b hbS hba.symm
              simp only [Pmat, if_neg hadj.1, if_pos hadj]
              rfl
            · rw [Finset.sum_const, nsmul_eq_mul]
          rw [hoff, Finset.card_erase_of_mem ha]
          have hpos1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
          rw [Nat.cast_sub hpos1, Nat.cast_one]
          have hPaa : Pmat hr (eV a) (eV a) = qR / (qR + 1) ^ 2 := by simp [Pmat, qR, qN]
          rw [hPaa]
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum_val] at hpsd
      by_cases hS0 : S.card = 0
      · change S.card ≤ qN + 1; omega
      · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
        have hfac : (S.card : ℝ) * (qR + 1 - (S.card : ℝ)) / (qR + 1) ^ 2 =
            (S.card : ℝ) * (qR / (qR + 1) ^ 2) +
            ((S.card : ℝ) * ((S.card : ℝ) - 1)) * (-(1 : ℝ) / (qR + 1) ^ 2) := by ring
        rw [← hfac] at hpsd
        have hnum : 0 ≤ (S.card : ℝ) * (qR + 1 - (S.card : ℝ)) := by
          have := mul_nonneg hpsd (sq_nonneg (qR + 1))
          rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hqR1_pos.ne')] at this
        have hleR : (S.card : ℝ) ≤ (qN + 1 : ℕ) := by
          push_cast; change (S.card : ℝ) ≤ qR + 1; nlinarith
        exact Nat.cast_le.mp hleR
    have htot : (qN ^ 3 + 1) * (qN + 1) ≤ m * (qN + 1) := by
      have h1 : (qN ^ 3 + 1) * (qN + 1) =
          ∑ col : Fin m, (Finset.univ.filter (fun a => C a = col)).card := by
        have h := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin ((qN ^ 3 + 1) * (qN + 1)))))
          (t := (Finset.univ : Finset (Fin m)))
          (f := fun a => C a) (fun _ _ => Finset.mem_univ _)
        simpa using h
      calc (qN ^ 3 + 1) * (qN + 1)
          = ∑ col : Fin m, (Finset.univ.filter (fun a => C a = col)).card := h1
        _ ≤ ∑ _col : Fin m, (qN + 1) := Finset.sum_le_sum fun col _ => hclass_le col
        _ = m * (qN + 1) := by simp
    exact Nat.le_of_mul_le_mul_right htot (by omega)
  refine ⟨x, hsep, le_antisymm hcol_le.chromaticNumber_le ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨m, hm_eq, hm_lt⟩ : ∃ m : ℕ, (contactGraph x).chromaticNumber = m ∧ m < qN ^ 3 + 1 := by
    cases hcn : (contactGraph x).chromaticNumber with
    | top => rw [hcn] at hlt; exact (not_top_lt hlt).elim
    | coe m =>
      rw [hcn] at hlt
      exact ⟨m, rfl, WithTop.coe_lt_coe.mp hlt⟩
  have hcol_m : (contactGraph x).Colorable m :=
    (SimpleGraph.chromaticNumber_le_iff_colorable (G := contactGraph x)).mp (le_of_eq hm_eq)
  have := hcol_ge m hcol_m
  omega

end Part2

theorem main_proof : type_of% @OMA.S_mo_184908.main :=
  ⟨contactGraph_colorable_of_boundsHemisphere, exists_gq_construction⟩

end

end OMA.P_mo_184908

theorem OMA.solution : type_of% @OMA.S_mo_184908.main := OMA.P_mo_184908.main_proof
