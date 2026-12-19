import OMAStatements.S_oeis_a333886
import Mathlib

-- Credit: @Jakeybakeypants

namespace OMA.P_oeis_a333886

open Finset PowerSeries OMA.S_oeis_a333886

/-! ### Section 1: Burnside reduction of `a n` to 5 fixed-point counts -/

private abbrev Perm4 := Equiv.Perm (Fin 4)

private def AllMat (n : ℕ) : Type :=
  {M : Matrix (Fin 4) (Fin 4) ℕ // (∀ i, ∑ j, M i j = n) ∧ (∀ j, ∑ i, M i j = n)}

private lemma allMat_entry_le {n : ℕ} (M : AllMat n) (i j : Fin 4) : M.1 i j ≤ n := by
  have h1 : M.1 i j ≤ ∑ k : Fin 4, M.1 i k :=
    Finset.single_le_sum (f := fun k => M.1 i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : ∑ k : Fin 4, M.1 i k = n := M.2.1 i
  omega

private noncomputable instance instFintypeAllMat (n : ℕ) : Fintype (AllMat n) := by
  have hfin : Finite (AllMat n) := by
    refine Finite.of_injective
      (fun (M : AllMat n) (i j : Fin 4) =>
        (⟨M.1 i j, Nat.lt_succ_of_le (allMat_entry_le M i j)⟩ : Fin (n + 1))) ?_
    intro M₁ M₂ h
    apply Subtype.ext
    ext i j
    have hij := congrFun (congrFun h i) j
    exact congrArg Fin.val hij
  exact Fintype.ofFinite (AllMat n)

private def toAll {n : ℕ} (A : Mat n) : AllMat n := ⟨A.1, A.2.2⟩

private def act (p q : Perm4) {n : ℕ} (M : AllMat n) : AllMat n :=
  ⟨Matrix.of fun i j => M.1 (p i) (q j),
    fun i => by
      change ∑ j : Fin 4, M.1 (p i) (q j) = n
      rw [Equiv.sum_comp q (fun j => M.1 (p i) j)]
      exact M.2.1 (p i),
    fun j => by
      change ∑ i : Fin 4, M.1 (p i) (q j) = n
      rw [Equiv.sum_comp p (fun i => M.1 i (q j))]
      exact M.2.2 (q j)⟩

private lemma act_one {n : ℕ} (M : AllMat n) : act 1 1 M = M := by
  apply Subtype.ext; ext i j; rfl

private lemma act_comp (p₁ q₁ p₂ q₂ : Perm4) {n : ℕ} (M : AllMat n) :
    act p₁ q₁ (act p₂ q₂ M) = act (p₂ * p₁) (q₂ * q₁) M := by
  apply Subtype.ext; ext i j; rfl

private def trans {n : ℕ} (M : AllMat n) : AllMat n :=
  ⟨M.1.transpose, M.2.2, M.2.1⟩

private lemma trans_act (p q : Perm4) {n : ℕ} (M : AllMat n) :
    trans (act p q M) = act q p (trans M) := by
  apply Subtype.ext; ext i j; rfl

private def GEquiv {n : ℕ} (M N : AllMat n) : Prop :=
  ∃ p q : Perm4, N = act p q M

private lemma gEquiv_refl {n : ℕ} (M : AllMat n) : GEquiv M M :=
  ⟨1, 1, (act_one M).symm⟩

private lemma gEquiv_symm {n : ℕ} {M N : AllMat n} (h : GEquiv M N) : GEquiv N M := by
  rcases h with ⟨p, q, rfl⟩
  refine ⟨p⁻¹, q⁻¹, ?_⟩
  rw [act_comp, mul_inv_cancel, mul_inv_cancel, act_one]

private lemma gEquiv_trans {n : ℕ} {A B C : AllMat n} (h1 : GEquiv A B) (h2 : GEquiv B C) :
    GEquiv A C := by
  rcases h1 with ⟨p₁, q₁, rfl⟩
  rcases h2 with ⟨p₂, q₂, rfl⟩
  exact ⟨p₁ * p₂, q₁ * q₂, act_comp p₂ q₂ p₁ q₁ A⟩

private lemma rel_iff_gEquiv {n : ℕ} (A B : Mat n) :
    Rel n A B ↔ GEquiv (toAll A) (toAll B) := by
  constructor
  · rintro ⟨p, q, h⟩
    refine ⟨p, q, ?_⟩
    apply Subtype.ext; ext i j; exact h i j
  · rintro ⟨p, q, h⟩
    refine ⟨p, q, fun i j => ?_⟩
    have := congrArg (fun M : AllMat n => M.1 i j) h
    exact this

private lemma gEquiv_trans_iff {n : ℕ} {M N : AllMat n} (h : GEquiv M N) :
    GEquiv M (trans M) ↔ GEquiv N (trans N) := by
  have dir : ∀ {X Y : AllMat n}, GEquiv X Y → GEquiv X (trans X) → GEquiv Y (trans Y) := by
    intro X Y hXY hXt
    rcases hXY with ⟨p, q, rfl⟩
    rcases hXt with ⟨r, s, hrs⟩
    rw [trans_act, hrs, act_comp]
    refine ⟨p⁻¹ * (r * q), q⁻¹ * (s * p), ?_⟩
    rw [act_comp, ← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  exact ⟨dir h, dir (gEquiv_symm h)⟩

private def SelfTrans {n : ℕ} : Quot (@GEquiv n) → Prop :=
  Quot.lift (fun M => GEquiv M (trans M)) (fun _ _ h => propext (gEquiv_trans_iff h))

/-! #### The 5 conjugacy representatives in `S_4` and explicit symmetrizing column permutations -/

private def rep : Fin 5 → Perm4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Equiv.swap 0 1
  | ⟨2, _⟩ => Equiv.swap 0 1 * Equiv.swap 2 3
  | ⟨3, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2
  | ⟨4, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private def symCol : Fin 5 → Perm4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => Equiv.swap 0 1
  | ⟨3, _⟩ => Equiv.swap 0 1
  | ⟨4, _⟩ => Equiv.swap 0 1 * Equiv.swap 2 3

private def orbStep (σ : Perm4) (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 := (σ p.2, p.1)

private lemma symCol_same_orbit :
    ∀ k : Fin 5, ∀ i j : Fin 4,
      ∃ m : Fin 7, (orbStep (rep k))^[m.val] (i, symCol k j) = (j, symCol k i) := by
  decide

private lemma perm_apply_inv (p : Perm4) (x : Fin 4) : p (p⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl

private lemma perm_inv_apply (p : Perm4) (x : Fin 4) : p⁻¹ (p x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl

private def s4Table (i : Fin 24) : Perm4 × Fin 5 × Perm4 :=
  match i.val with
  | 0 => (1, 0, 1)
  | 1 => (Equiv.swap 2 3, 1, Equiv.swap 0 2 * Equiv.swap 1 3)
  | 2 => (Equiv.swap 1 2, 1, Equiv.swap 0 2)
  | 3 => (Equiv.swap 1 3, 1, Equiv.swap 0 3)
  | 4 => (Equiv.swap 0 1, 1, 1)
  | 5 => (Equiv.swap 0 2, 1, Equiv.swap 1 2)
  | 6 => (Equiv.swap 0 3, 1, Equiv.swap 1 3)
  | 7 => (Equiv.swap 0 1 * Equiv.swap 2 3, 2, 1)
  | 8 => (Equiv.swap 0 2 * Equiv.swap 1 3, 2, Equiv.swap 0 3)
  | 9 => (Equiv.swap 0 3 * Equiv.swap 1 2, 2, Equiv.swap 0 2)
  | 10 => (Equiv.swap 1 2 * Equiv.swap 2 3, 3, Equiv.swap 0 3)
  | 11 => (Equiv.swap 1 2 * Equiv.swap 1 3, 3, Equiv.swap 0 1 * Equiv.swap 0 3)
  | 12 => (Equiv.swap 0 1 * Equiv.swap 1 2, 3, 1)
  | 13 => (Equiv.swap 0 1 * Equiv.swap 1 3, 3, Equiv.swap 2 3)
  | 14 => (Equiv.swap 0 1 * Equiv.swap 0 2, 3, Equiv.swap 0 1)
  | 15 => (Equiv.swap 0 2 * Equiv.swap 2 3, 3, Equiv.swap 0 1 * Equiv.swap 1 3)
  | 16 => (Equiv.swap 0 1 * Equiv.swap 0 3, 3, Equiv.swap 0 1 * Equiv.swap 2 3)
  | 17 => (Equiv.swap 0 2 * Equiv.swap 0 3, 3, Equiv.swap 1 3)
  | 18 => (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, 4, 1)
  | 19 => (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 1 3, 4, Equiv.swap 2 3)
  | 20 => (Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 2 3, 4, Equiv.swap 0 1)
  | 21 => (Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 1 3, 4, Equiv.swap 1 2)
  | 22 => (Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 3, 4, Equiv.swap 0 2)
  | _ => (Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 1 2, 4, Equiv.swap 0 3)

private lemma s4Table_conj (i : Fin 24) :
    (s4Table i).2.2 * (s4Table i).1 * (s4Table i).2.2⁻¹ = rep (s4Table i).2.1 := by
  ext x
  revert i x
  decide

private lemma s4Table_inj : Function.Injective (fun i : Fin 24 => (s4Table i).1) := by
  have h : ∀ i j : Fin 24, (∀ x : Fin 4, (s4Table i).1 x = (s4Table j).1 x) → i = j := by decide
  intro i j hij
  exact h i j fun x => congrArg (fun σ : Perm4 => σ x) hij

private lemma s4Table_bij : Function.Bijective (fun i : Fin 24 => (s4Table i).1) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨s4Table_inj, ?_⟩
  simp [Perm4, Fintype.card_perm]
  decide

private lemma perm4_conj_rep :
    ∀ σ : Perm4, ∃ k : Fin 5, ∃ r : Perm4, r * σ * r⁻¹ = rep k := by
  intro σ
  obtain ⟨i, rfl⟩ := s4Table_bij.2 σ
  exact ⟨(s4Table i).2.1, (s4Table i).2.2, s4Table_conj i⟩

private lemma selfTrans_exists_symm {n : ℕ} {M : AllMat n} (hM : GEquiv M (trans M)) :
    ∃ A : Mat n, GEquiv (toAll A) M := by
  rcases hM with ⟨p, q, hpq⟩
  set N : AllMat n := act p 1 M
  set σ : Perm4 := (q * p)⁻¹
  have hN_step : ∀ i j : Fin 4, N.1 i j = N.1 (σ j) i := by
    intro i j
    have hij := congrArg (fun X : AllMat n => X.1 i (q⁻¹ j)) hpq
    change M.1 (q⁻¹ j) i = M.1 (p i) (q (q⁻¹ j)) at hij
    rw [perm_apply_inv] at hij
    change M.1 (p i) j = M.1 (p (σ j)) i
    have hps : p (σ j) = q⁻¹ j := by
      change p ((q * p)⁻¹ j) = q⁻¹ j
      rw [mul_inv_rev, Equiv.Perm.mul_apply, perm_apply_inv]
    rw [hps]
    exact hij.symm
  obtain ⟨k, r, hr⟩ := perm4_conj_rep σ
  set K : AllMat n := act r⁻¹ r⁻¹ N
  have hK_step : ∀ i j : Fin 4, K.1 i j = K.1 (rep k j) i := by
    intro i j
    change N.1 (r⁻¹ i) (r⁻¹ j) = N.1 (r⁻¹ (rep k j)) (r⁻¹ i)
    have hrep : r⁻¹ (rep k j) = σ (r⁻¹ j) := by
      rw [← hr]
      simp [Equiv.Perm.mul_apply]
    rw [hrep]
    exact hN_step (r⁻¹ i) (r⁻¹ j)
  have hK_iter : ∀ m : ℕ, ∀ p₀ : Fin 4 × Fin 4,
      K.1 ((orbStep (rep k))^[m] p₀).1 ((orbStep (rep k))^[m] p₀).2 = K.1 p₀.1 p₀.2 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro p₀
      rw [Function.iterate_succ_apply']
      change K.1 (rep k ((orbStep (rep k))^[m] p₀).2) ((orbStep (rep k))^[m] p₀).1 = K.1 p₀.1 p₀.2
      rw [← hK_step, ih]
  set B : AllMat n := act 1 (symCol k) K
  have hB_symm : B.1.IsSymm := by
    ext i j
    change K.1 j (symCol k i) = K.1 i (symCol k j)
    obtain ⟨m, hm⟩ := symCol_same_orbit k i j
    have := hK_iter m.val (i, symCol k j)
    rw [hm] at this
    exact this
  refine ⟨⟨B.1, hB_symm, B.2.1, B.2.2⟩, ?_⟩
  have hB_eq : toAll ⟨B.1, hB_symm, B.2.1, B.2.2⟩ = B := rfl
  rw [hB_eq]
  have hMN : GEquiv M N := ⟨p, 1, rfl⟩
  have hNK : GEquiv N K := ⟨r⁻¹, r⁻¹, rfl⟩
  have hKB : GEquiv K B := ⟨1, symCol k, rfl⟩
  exact gEquiv_symm (gEquiv_trans (gEquiv_trans hMN hNK) hKB)

private lemma gEquiv_quot_exact {n : ℕ} {M N : AllMat n}
    (h : Quot.mk (@GEquiv n) M = Quot.mk (@GEquiv n) N) : GEquiv M N := by
  have heqv : Equivalence (@GEquiv n) := ⟨gEquiv_refl, @gEquiv_symm n, @gEquiv_trans n⟩
  exact Quotient.exact (s := ⟨@GEquiv n, heqv⟩) h

private noncomputable instance instFintypeQuotGEquiv (n : ℕ) : Fintype (Quot (@GEquiv n)) :=
  Fintype.ofFinite (Quot (@GEquiv n))

open scoped Classical in
private lemma card_quot_rel_eq_selfTrans (n : ℕ) :
    a n = Fintype.card {c : Quot (@GEquiv n) // SelfTrans c} := by
  unfold a
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quot.lift (fun A : Mat n =>
      (⟨Quot.mk (@GEquiv n) (toAll A),
        ⟨1, 1, by apply Subtype.ext; ext i j; exact A.2.1.apply i j⟩⟩ :
        {c : Quot (@GEquiv n) // SelfTrans c}))
      (fun A B hAB => by
        apply Subtype.ext
        exact Quot.sound ((rel_iff_gEquiv A B).mp hAB)))
    ⟨?_, ?_⟩
  · intro x y hxy
    induction x using Quot.ind with
    | _ A =>
      induction y using Quot.ind with
      | _ B =>
        have hq : Quot.mk (@GEquiv n) (toAll A) = Quot.mk (@GEquiv n) (toAll B) :=
          congrArg Subtype.val hxy
        exact Quot.sound ((rel_iff_gEquiv A B).mpr (gEquiv_quot_exact hq))
  · rintro ⟨c, hc⟩
    refine Quot.inductionOn c (fun M hM => ?_) hc
    obtain ⟨A, hAM⟩ := selfTrans_exists_symm hM
    refine ⟨Quot.mk (Rel n) A, ?_⟩
    apply Subtype.ext
    exact Quot.sound hAM

private noncomputable def countFixed (n : ℕ) (σ : Perm4) : ℕ :=
  (@Finset.filter (AllMat n) (fun M => ∀ i j : Fin 4, M.1 i j = M.1 (σ j) i)
    (Classical.decPred _) Finset.univ).card

private lemma mem_countFixed_filter {n : ℕ} {σ : Perm4} {M : AllMat n}
    (h : ∀ i j : Fin 4, M.1 i j = M.1 (σ j) i) :
    M ∈ @Finset.filter (AllMat n) (fun M => ∀ i j : Fin 4, M.1 i j = M.1 (σ j) i)
      (Classical.decPred _) Finset.univ := by
  let inst : DecidablePred (fun M : AllMat n => ∀ i j : Fin 4, M.1 i j = M.1 (σ j) i) :=
    Classical.decPred _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ M, h⟩

private lemma countFixed_conj (n : ℕ) (σ r : Perm4) :
    countFixed n (r * σ * r⁻¹) = countFixed n σ := by
  unfold countFixed
  refine Finset.card_bij (fun M _ => act r r M) ?_ ?_ ?_
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM ⊢
    intro i j
    change M.1 (r i) (r j) = M.1 (r (σ j)) (r i)
    have h := hM (r i) (r j)
    have h1 : (r * σ * r⁻¹) (r j) = r (σ j) := by simp [Equiv.Perm.mul_apply]
    rw [h1] at h
    exact h
  · intro M₁ _ M₂ _ heq
    have := congrArg (act r⁻¹ r⁻¹) heq
    simpa only [act_comp, mul_inv_cancel, act_one] using this
  · intro N hN
    simp only [mem_filter, mem_univ, true_and] at hN
    refine ⟨act r⁻¹ r⁻¹ N, ?_, by rw [act_comp, inv_mul_cancel, act_one]⟩
    simp only [mem_filter, mem_univ, true_and]
    intro i j
    change N.1 (r⁻¹ i) (r⁻¹ j) = N.1 (r⁻¹ ((r * σ * r⁻¹) j)) (r⁻¹ i)
    have h1 : r⁻¹ ((r * σ * r⁻¹) j) = σ (r⁻¹ j) := by simp [Equiv.Perm.mul_apply]
    rw [h1]
    exact hN (r⁻¹ i) (r⁻¹ j)

private lemma card_perm4 : Fintype.card Perm4 = 24 := by
  simp [Perm4, Fintype.card_perm]
  decide

open scoped Classical in
private lemma burnside_selfTrans (n : ℕ) :
    24 * a n = ∑ σ : Perm4, countFixed n σ := by
  have h576 : 576 * a n =
      ∑ p : Perm4, ∑ q : Perm4,
        (Finset.univ.filter fun M : AllMat n => trans M = act p q M).card := by
    rw [card_quot_rel_eq_selfTrans n]
    let G := Perm4 × Perm4
    have hG : Fintype.card G = 576 := by
      simp [G, Fintype.card_prod, card_perm4]
    have hrhs : (∑ p : Perm4, ∑ q : Perm4,
        (Finset.univ.filter fun M : AllMat n => trans M = act p q M).card) =
        ∑ M : AllMat n,
          (Finset.univ.filter fun g : G => trans M = act g.1 g.2 M).card := by
      simp only [Finset.card_filter]
      rw [← Fintype.sum_prod_type (fun g : G => ∑ M : AllMat n, if trans M = act g.1 g.2 M then 1 else 0)]
      rw [Finset.sum_comm]
    rw [hrhs]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (AllMat n)) (Quot.mk (@GEquiv n))]
    have horb : ∀ c : Quot (@GEquiv n),
        (∑ M ∈ Finset.univ.filter (fun M => Quot.mk (@GEquiv n) M = c),
          (Finset.univ.filter fun g : G => trans M = act g.1 g.2 M).card) =
        if SelfTrans c then 576 else 0 := by
      intro c
      refine Quot.inductionOn c fun M₀ => ?_
      by_cases hst : SelfTrans (Quot.mk (@GEquiv n) M₀)
      · rw [if_pos hst]
        have hst' : GEquiv M₀ (trans M₀) := hst
        let orb := Finset.univ.filter (fun M : AllMat n => Quot.mk (@GEquiv n) M = Quot.mk (@GEquiv n) M₀)
        let stab := Finset.univ.filter (fun g : G => act g.1 g.2 M₀ = M₀)
        have hM_card : ∀ M ∈ orb,
            (Finset.univ.filter fun g : G => trans M = act g.1 g.2 M).card = stab.card := by
          intro M hM
          simp only [orb, mem_filter, mem_univ, true_and] at hM
          have hMM₀ : GEquiv M₀ M := gEquiv_symm (gEquiv_quot_exact hM)
          have hMt : GEquiv M (trans M) := (gEquiv_trans_iff hMM₀).mp hst'
          rcases hMM₀ with ⟨u, v, rfl⟩
          rcases hMt with ⟨a₀, b₀, hab⟩
          refine Finset.card_bij
            (fun g _ => (u * a₀ * g.1⁻¹ * u⁻¹, v * b₀ * g.2⁻¹ * v⁻¹)) ?_ ?_ ?_
          · intro g hg
            simp only [mem_filter, mem_univ, true_and] at hg
            simp only [stab, mem_filter, mem_univ, true_and]
            have h1 : act a₀ b₀ (act u v M₀) = act g.1 g.2 (act u v M₀) := hab.symm.trans hg
            have h2 := congrArg (act (g.1⁻¹ * u⁻¹) (g.2⁻¹ * v⁻¹)) h1
            simp only [act_comp] at h2
            have hu : u * g.1 * (g.1⁻¹ * u⁻¹) = 1 := by group
            have hv : v * g.2 * (g.2⁻¹ * v⁻¹) = 1 := by group
            rw [hu, hv, act_one] at h2
            simpa only [mul_assoc] using h2
          · intro g₁ _ g₂ _ heq
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            have hg1 : g₁.1 = g₂.1 := by
              have := congrArg (fun x => u⁻¹ * x * u) h1
              simp only [mul_assoc, inv_mul_cancel_left] at this
              have := congrArg (fun x => a₀⁻¹ * x) this
              simp only [← mul_assoc, inv_mul_cancel, one_mul] at this
              exact inv_injective this
            have hg2 : g₁.2 = g₂.2 := by
              have := congrArg (fun x => v⁻¹ * x * v) h2
              simp only [mul_assoc, inv_mul_cancel_left] at this
              have := congrArg (fun x => b₀⁻¹ * x) this
              simp only [← mul_assoc, inv_mul_cancel, one_mul] at this
              exact inv_injective this
            exact Prod.ext hg1 hg2
          · intro h hh
            simp only [stab, mem_filter, mem_univ, true_and] at hh
            refine ⟨(u⁻¹ * h.1⁻¹ * u * a₀, v⁻¹ * h.2⁻¹ * v * b₀), ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]
              rw [hab, act_comp, act_comp]
              have hleft : act (u * (u⁻¹ * h.1⁻¹ * u * a₀)) (v * (v⁻¹ * h.2⁻¹ * v * b₀)) M₀ =
                  act (h.1⁻¹ * (u * a₀)) (h.2⁻¹ * (v * b₀)) M₀ := by
                have h1 : u * (u⁻¹ * h.1⁻¹ * u * a₀) = h.1⁻¹ * (u * a₀) := by group
                have h2 : v * (v⁻¹ * h.2⁻¹ * v * b₀) = h.2⁻¹ * (v * b₀) := by group
                rw [h1, h2]
              have hh_inv : act h.1⁻¹ h.2⁻¹ M₀ = M₀ := by
                have htmp := congrArg (act h.1⁻¹ h.2⁻¹) hh
                simpa only [act_comp, mul_inv_cancel, act_one] using htmp.symm
              rw [hleft]
              calc act (u * a₀) (v * b₀) M₀
                  = act (u * a₀) (v * b₀) (act h.1⁻¹ h.2⁻¹ M₀) := by rw [hh_inv]
                _ = act (h.1⁻¹ * (u * a₀)) (h.2⁻¹ * (v * b₀)) M₀ := act_comp _ _ _ _ _
            · apply Prod.ext <;> group
        rw [Finset.sum_congr rfl hM_card, Finset.sum_const, smul_eq_mul]
        have hfib : (Finset.univ : Finset G).card =
            ∑ M ∈ orb, (Finset.univ.filter fun g : G => act g.1 g.2 M₀ = M).card := by
          rw [← Finset.card_eq_sum_card_fiberwise
            (f := fun g : G => act g.1 g.2 M₀) (s := (Finset.univ : Finset G)) (t := orb)]
          intro g _
          simp only [orb, Finset.mem_coe, mem_filter, mem_univ, true_and]
          exact Quot.sound (gEquiv_symm ⟨g.1, g.2, rfl⟩)
        have hfib_eq : ∀ M ∈ orb,
            (Finset.univ.filter fun g : G => act g.1 g.2 M₀ = M).card = stab.card := by
          intro M hM
          simp only [orb, mem_filter, mem_univ, true_and] at hM
          rcases gEquiv_symm (gEquiv_quot_exact hM) with ⟨u, v, rfl⟩
          refine Finset.card_bij (fun g _ => (g.1 * u⁻¹, g.2 * v⁻¹)) ?_ ?_ ?_
          · intro g hg
            simp only [mem_filter, mem_univ, true_and] at hg
            simp only [stab, mem_filter, mem_univ, true_and]
            have := congrArg (act u⁻¹ v⁻¹) hg
            simpa only [act_comp, mul_inv_cancel, act_one] using this
          · intro g₁ _ g₂ _ heq
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            exact Prod.ext (mul_right_cancel h1) (mul_right_cancel h2)
          · intro h hh
            simp only [stab, mem_filter, mem_univ, true_and] at hh
            refine ⟨(h.1 * u, h.2 * v), ?_, by ext <;> simp⟩
            simp only [mem_filter, mem_univ, true_and]
            rw [← act_comp, hh]
        rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul] at hfib
        rw [← hfib, Finset.card_univ, hG]
      · rw [if_neg hst]
        have hst' : ¬ GEquiv M₀ (trans M₀) := hst
        refine Finset.sum_eq_zero fun M hM => ?_
        simp only [mem_filter, mem_univ, true_and] at hM
        have hnot : ¬ GEquiv M (trans M) := by
          intro h
          exact hst' ((gEquiv_trans_iff (gEquiv_quot_exact hM)).mp h)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _ hg
        exact hnot ⟨g.1, g.2, hg⟩
    rw [Finset.sum_congr rfl fun c _ => horb c]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Fintype.card_subtype]
  have hinner : ∀ p q : Perm4,
      (Finset.univ.filter fun M : AllMat n => trans M = act p q M).card =
        countFixed n (q * p)⁻¹ := by
    intro p q
    unfold countFixed
    refine Finset.card_bij (fun M _ => act p 1 M) ?_ ?_ ?_
    · intro M hM
      simp only [mem_filter, mem_univ, true_and] at hM ⊢
      intro i j
      have hij := congrArg (fun X : AllMat n => X.1 i (q⁻¹ j)) hM
      change M.1 (q⁻¹ j) i = M.1 (p i) (q (q⁻¹ j)) at hij
      rw [perm_apply_inv] at hij
      change M.1 (p i) j = M.1 (p ((q * p)⁻¹ j)) i
      have hps : p ((q * p)⁻¹ j) = q⁻¹ j := by
        rw [mul_inv_rev, Equiv.Perm.mul_apply, perm_apply_inv]
      rw [hps]
      exact hij.symm
    · intro M₁ _ M₂ _ heq
      have := congrArg (act p⁻¹ 1) heq
      simpa only [act_comp, mul_inv_cancel, mul_one, act_one] using this
    · intro N hN
      simp only [mem_filter, mem_univ, true_and] at hN
      refine ⟨act p⁻¹ 1 N, ?_, by rw [act_comp, inv_mul_cancel, mul_one, act_one]⟩
      simp only [mem_filter, mem_univ, true_and]
      apply Subtype.ext; ext i j
      change N.1 (p⁻¹ j) i = N.1 (p⁻¹ (p i)) (q j)
      rw [perm_inv_apply]
      have h1 := hN i (q j)
      have h2 : (q * p)⁻¹ (q j) = p⁻¹ j := by
        rw [mul_inv_rev, Equiv.Perm.mul_apply, perm_inv_apply]
      rw [h2] at h1
      exact h1.symm
  have hrhs2 : (∑ p : Perm4, ∑ q : Perm4,
      (Finset.univ.filter fun M : AllMat n => trans M = act p q M).card) =
      ∑ p : Perm4, ∑ q : Perm4, countFixed n (q * p)⁻¹ :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hinner p q
  rw [hrhs2] at h576
  have hsum_q : ∀ p : Perm4,
      (∑ q : Perm4, countFixed n (q * p)⁻¹) = ∑ σ : Perm4, countFixed n σ := by
    intro p
    refine Equiv.sum_comp ((Equiv.mulRight p).trans (Equiv.inv Perm4)) (countFixed n)
  simp_rw [hsum_q] at h576
  rw [Finset.sum_const, Finset.card_univ, card_perm4, smul_eq_mul] at h576
  omega

private lemma sum_countFixed_five (n : ℕ) :
    (∑ σ : Perm4, countFixed n σ) =
      countFixed n (rep 0) + 6 * countFixed n (rep 1) + 3 * countFixed n (rep 2) +
        8 * countFixed n (rep 3) + 6 * countFixed n (rep 4) := by
  rw [← Fintype.sum_bijective (fun i : Fin 24 => (s4Table i).1) s4Table_bij _ _ (fun _ => rfl)]
  have hcf : ∀ i : Fin 24, countFixed n (s4Table i).1 = countFixed n (rep (s4Table i).2.1) := by
    intro i
    rw [← s4Table_conj i, countFixed_conj]
  rw [Finset.sum_congr rfl fun i _ => hcf i]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin 24)) (fun i => (s4Table i).2.1)]
  have hconst : ∀ k : Fin 5,
      (∑ i ∈ Finset.univ.filter (fun i : Fin 24 => (s4Table i).2.1 = k),
          countFixed n (rep (s4Table i).2.1)) =
        (Finset.univ.filter (fun i : Fin 24 => (s4Table i).2.1 = k)).card * countFixed n (rep k) := by
    intro k
    rw [Finset.sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]]
    rw [Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ => hconst k]
  rw [Fin.sum_univ_five]
  have hc0 : (Finset.univ.filter (fun i : Fin 24 => (s4Table i).2.1 = 0)).card = 1 := by decide
  have hc1 : (Finset.univ.filter (fun i : Fin 24 => (s4Table i).2.1 = 1)).card = 6 := by decide
  have hc2 : (Finset.univ.filter (fun i : Fin 24 => (s4Table i).2.1 = 2)).card = 3 := by decide
  have hc3 : (Finset.univ.filter (fun i : Fin 24 => (s4Table i).2.1 = 3)).card = 8 := by decide
  have hc4 : (Finset.univ.filter (fun i : Fin 24 => (s4Table i).2.1 = 4)).card = 6 := by decide
  rw [hc0, hc1, hc2, hc3, hc4]
  ring

/-! ### Section 2: Exact formulas for the 5 fixed-point counts -/

private lemma nat_eq_of_two_add {a b b' c : ℕ}
    (h1 : a + b + b + a = c) (h2 : a + b' + b' + a = c) : b = b' := by omega

private lemma nat_eq_of_sub_eq {n x y : ℕ}
    (hx : x ≤ n) (hy : y ≤ n) (h : n - x = n - y) : x = y := by omega

private lemma count_rep4 (n : ℕ) :
    countFixed n (rep 4) = if n % 2 = 0 then n / 2 + 1 else 0 := by
  unfold countFixed
  have r0 : rep 4 0 = 1 := by decide
  have r1 : rep 4 1 = 2 := by decide
  have r2 : rep 4 2 = 3 := by decide
  have r3 : rep 4 3 = 0 := by decide
  have hstep : ∀ M : AllMat n, (∀ i j : Fin 4, M.1 i j = M.1 (rep 4 j) i) →
      (M.1 0 0 = M.1 1 0 ∧ M.1 0 0 = M.1 1 1 ∧ M.1 0 0 = M.1 2 1 ∧ M.1 0 0 = M.1 2 2 ∧
       M.1 0 0 = M.1 3 2 ∧ M.1 0 0 = M.1 3 3 ∧ M.1 0 0 = M.1 0 3) ∧
      (M.1 0 1 = M.1 2 0 ∧ M.1 0 1 = M.1 1 2 ∧ M.1 0 1 = M.1 3 1 ∧ M.1 0 1 = M.1 2 3 ∧
       M.1 0 1 = M.1 0 2 ∧ M.1 0 1 = M.1 3 0 ∧ M.1 0 1 = M.1 1 3) := by
    intro M h
    have h00 := h 0 0; rw [r0] at h00
    have h10 := h 1 0; rw [r0] at h10
    have h11 := h 1 1; rw [r1] at h11
    have h21 := h 2 1; rw [r1] at h21
    have h22 := h 2 2; rw [r2] at h22
    have h32 := h 3 2; rw [r2] at h32
    have h33 := h 3 3; rw [r3] at h33
    have h01 := h 0 1; rw [r1] at h01
    have h20 := h 2 0; rw [r0] at h20
    have h12 := h 1 2; rw [r2] at h12
    have h31 := h 3 1; rw [r1] at h31
    have h23 := h 2 3; rw [r3] at h23
    have h02 := h 0 2; rw [r2] at h02
    have h30 := h 3 0; rw [r0] at h30
    refine ⟨⟨h00, h00.trans h10, h00.trans (h10.trans h11),
      h00.trans (h10.trans (h11.trans h21)),
      h00.trans (h10.trans (h11.trans (h21.trans h22))),
      h00.trans (h10.trans (h11.trans (h21.trans (h22.trans h32)))),
      h00.trans (h10.trans (h11.trans (h21.trans (h22.trans (h32.trans h33)))))⟩,
      ⟨h01, h01.trans h20, h01.trans (h20.trans h12),
      h01.trans (h20.trans (h12.trans h31)),
      h01.trans (h20.trans (h12.trans (h31.trans h23))),
      h01.trans (h20.trans (h12.trans (h31.trans (h23.trans h02)))),
      h01.trans (h20.trans (h12.trans (h31.trans (h23.trans (h02.trans h30)))))⟩⟩
  split_ifs with heven
  · rw [← Finset.card_range (n / 2 + 1)]
    refine Finset.card_bij (fun (M : AllMat n) _ => M.1 0 0) ?_ ?_ ?_
    · intro M hM
      simp only [mem_filter, mem_univ, true_and] at hM
      obtain ⟨ha, hb⟩ := hstep M hM
      have hrow := M.2.1 0
      rw [Fin.sum_univ_four, ← ha.2.2.2.2.2.2, ← hb.2.2.2.2.1] at hrow
      rw [mem_range]; omega
    · intro M₁ hM₁ M₂ hM₂ heq
      simp only [mem_filter, mem_univ, true_and] at hM₁ hM₂
      obtain ⟨⟨a10, a11, a21, a22, a32, a33, a03⟩, ⟨b20, b12, b31, b23, b02, b30, b13⟩⟩ := hstep M₁ hM₁
      obtain ⟨⟨c10, c11, c21, c22, c32, c33, c03⟩, ⟨d20, d12, d31, d23, d02, d30, d13⟩⟩ := hstep M₂ hM₂
      have hr1 := M₁.2.1 0; rw [Fin.sum_univ_four, ← a03, ← b02] at hr1
      have hr2 := M₂.2.1 0; rw [Fin.sum_univ_four, ← c03, ← d02] at hr2
      have hbe : M₁.1 0 1 = M₂.1 0 1 := nat_eq_of_two_add (by rw [heq] at hr1; exact hr1) hr2
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
      · exact heq
      · exact hbe
      · rw [← b02, ← d02, hbe]
      · rw [← a03, ← c03, heq]
      · rw [← a10, ← c10, heq]
      · rw [← a11, ← c11, heq]
      · rw [← b12, ← d12, hbe]
      · rw [← b13, ← d13, hbe]
      · rw [← b20, ← d20, hbe]
      · rw [← a21, ← c21, heq]
      · rw [← a22, ← c22, heq]
      · rw [← b23, ← d23, hbe]
      · rw [← b30, ← d30, hbe]
      · rw [← b31, ← d31, hbe]
      · rw [← a32, ← c32, heq]
      · rw [← a33, ← c33, heq]
    · intro a ha
      rw [mem_range] at ha
      let b := n / 2 - a
      let mat : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 2, 2 | 3, 2 | 3, 3 | 0, 3 => a
        | _, _ => b
      have hM : (∀ i, ∑ j, mat i j = n) ∧ (∀ j, ∑ i, mat i j = n) := by
        constructor <;> (intro k; fin_cases k <;> simp [mat, Fin.sum_univ_four, b] <;> omega)
      let M : AllMat n := ⟨mat, hM⟩
      refine ⟨M, mem_countFixed_filter ?_, rfl⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, r3] <;> rfl
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM
    obtain ⟨ha, hb⟩ := hstep M hM
    have hrow := M.2.1 0
    rw [Fin.sum_univ_four, ← ha.2.2.2.2.2.2, ← hb.2.2.2.2.1] at hrow
    omega

private lemma count_rep2 (n : ℕ) :
    countFixed n (rep 2) = ∑ a ∈ range (n / 2 + 1), (n - 2 * a + 1) := by
  unfold countFixed
  have r0 : rep 2 0 = 1 := by decide
  have r1 : rep 2 1 = 0 := by decide
  have r2 : rep 2 2 = 3 := by decide
  have r3 : rep 2 3 = 2 := by decide
  have hstep : ∀ M : AllMat n, (∀ i j : Fin 4, M.1 i j = M.1 (rep 2 j) i) →
      (M.1 0 0 = M.1 1 0 ∧ M.1 0 0 = M.1 0 1 ∧ M.1 0 0 = M.1 1 1) ∧
      (M.1 2 2 = M.1 3 2 ∧ M.1 2 2 = M.1 2 3 ∧ M.1 2 2 = M.1 3 3) ∧
      (M.1 0 2 = M.1 3 0 ∧ M.1 0 2 = M.1 1 3 ∧ M.1 0 2 = M.1 2 1) ∧
      (M.1 0 3 = M.1 2 0 ∧ M.1 0 3 = M.1 1 2 ∧ M.1 0 3 = M.1 3 1) := by
    intro M h
    have h00 := h 0 0; rw [r0] at h00
    have h10 := h 1 0; rw [r0] at h10
    have h01 := h 0 1; rw [r1] at h01
    have h22 := h 2 2; rw [r2] at h22
    have h32 := h 3 2; rw [r2] at h32
    have h23 := h 2 3; rw [r3] at h23
    have h02 := h 0 2; rw [r2] at h02
    have h30 := h 3 0; rw [r0] at h30
    have h13 := h 1 3; rw [r3] at h13
    have h03 := h 0 3; rw [r3] at h03
    have h20 := h 2 0; rw [r0] at h20
    have h12 := h 1 2; rw [r2] at h12
    exact ⟨⟨h00, h01.symm, h00.trans h10⟩,
      ⟨h22, h23.symm, h22.trans h32⟩,
      ⟨h02, h02.trans h30, h02.trans (h30.trans h13)⟩,
      ⟨h03, h03.trans h20, h03.trans (h20.trans h12)⟩⟩
  let S := (range (n / 2 + 1)).sigma fun a => range (n - 2 * a + 1)
  have hScard : S.card = ∑ a ∈ range (n / 2 + 1), (n - 2 * a + 1) := by
    simp [S]
  rw [← hScard]
  refine Finset.card_bij (fun (M : AllMat n) _ => Sigma.mk (M.1 0 0) (M.1 0 2)) ?_ ?_ ?_
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM
    obtain ⟨ha, hd, hb, hc⟩ := hstep M hM
    have hr0 := M.2.1 0; rw [Fin.sum_univ_four] at hr0
    simp only [S, mem_sigma, mem_range]
    omega
  · intro M₁ hM₁ M₂ hM₂ heq
    simp only [mem_filter, mem_univ, true_and] at hM₁ hM₂
    obtain ⟨ha1, hd1, hb1, hc1⟩ := hstep M₁ hM₁
    obtain ⟨ha2, hd2, hb2, hc2⟩ := hstep M₂ hM₂
    have hr01 := M₁.2.1 0; rw [Fin.sum_univ_four] at hr01
    have hr21 := M₁.2.1 2; rw [Fin.sum_univ_four] at hr21
    have hr02 := M₂.2.1 0; rw [Fin.sum_univ_four] at hr02
    have hr22 := M₂.2.1 2; rw [Fin.sum_univ_four] at hr22
    have h00 : M₁.1 0 0 = M₂.1 0 0 := congrArg Sigma.fst heq
    have h02 : M₁.1 0 2 = M₂.1 0 2 := by simpa using congrArg Sigma.snd heq
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · rintro ⟨a, b⟩ hab
    simp only [S, mem_sigma, mem_range] at hab
    let c := n - 2 * a - b
    let mat : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 | 1, 0 | 0, 1 | 1, 1 | 2, 2 | 3, 2 | 2, 3 | 3, 3 => a
      | 0, 2 | 3, 0 | 1, 3 | 2, 1 => b
      | _, _ => c
    have hM : (∀ i, ∑ j, mat i j = n) ∧ (∀ j, ∑ i, mat i j = n) := by
      constructor <;> (intro k; fin_cases k <;> simp [mat, Fin.sum_univ_four, c] <;> omega)
    let M : AllMat n := ⟨mat, hM⟩
    refine ⟨M, mem_countFixed_filter ?_, rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, r3] <;> rfl

private lemma count_rep3 (n : ℕ) :
    countFixed n (rep 3) = ∑ c ∈ range (n / 3 + 1), ((n - c) / 2 + 1) := by
  unfold countFixed
  have r0 : rep 3 0 = 1 := by decide
  have r1 : rep 3 1 = 2 := by decide
  have r2 : rep 3 2 = 0 := by decide
  have r3 : rep 3 3 = 3 := by decide
  have hstep : ∀ M : AllMat n, (∀ i j : Fin 4, M.1 i j = M.1 (rep 3 j) i) →
      (M.1 0 0 = M.1 1 0 ∧ M.1 0 0 = M.1 1 1 ∧ M.1 0 0 = M.1 2 1 ∧
       M.1 0 0 = M.1 2 2 ∧ M.1 0 0 = M.1 0 2) ∧
      (M.1 0 1 = M.1 2 0 ∧ M.1 0 1 = M.1 1 2) ∧
      (M.1 0 3 = M.1 3 0 ∧ M.1 0 3 = M.1 1 3 ∧ M.1 0 3 = M.1 3 1 ∧
       M.1 0 3 = M.1 2 3 ∧ M.1 0 3 = M.1 3 2) := by
    intro M h
    have h00 := h 0 0; rw [r0] at h00
    have h10 := h 1 0; rw [r0] at h10
    have h11 := h 1 1; rw [r1] at h11
    have h21 := h 2 1; rw [r1] at h21
    have h22 := h 2 2; rw [r2] at h22
    have h01 := h 0 1; rw [r1] at h01
    have h20 := h 2 0; rw [r0] at h20
    have h03 := h 0 3; rw [r3] at h03
    have h30 := h 3 0; rw [r0] at h30
    have h13 := h 1 3; rw [r3] at h13
    have h31 := h 3 1; rw [r1] at h31
    have h23 := h 2 3; rw [r3] at h23
    exact ⟨⟨h00, h00.trans h10, h00.trans (h10.trans h11),
      h00.trans (h10.trans (h11.trans h21)),
      h00.trans (h10.trans (h11.trans (h21.trans h22)))⟩,
      ⟨h01, h01.trans h20⟩,
      ⟨h03, h03.trans h30, h03.trans (h30.trans h13),
      h03.trans (h30.trans (h13.trans h31)),
      h03.trans (h30.trans (h13.trans (h31.trans h23)))⟩⟩
  let S := (range (n / 3 + 1)).sigma fun c => range ((n - c) / 2 + 1)
  have hScard : S.card = ∑ c ∈ range (n / 3 + 1), ((n - c) / 2 + 1) := by
    simp [S]
  rw [← hScard]
  refine Finset.card_bij (fun (M : AllMat n) _ => Sigma.mk (M.1 0 3) (M.1 0 0)) ?_ ?_ ?_
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM
    obtain ⟨ha, hb, hc⟩ := hstep M hM
    have hr0 := M.2.1 0; rw [Fin.sum_univ_four] at hr0
    have hr3 := M.2.1 3; rw [Fin.sum_univ_four] at hr3
    simp only [S, mem_sigma, mem_range]
    omega
  · intro M₁ hM₁ M₂ hM₂ heq
    simp only [mem_filter, mem_univ, true_and] at hM₁ hM₂
    obtain ⟨ha1, hb1, hc1⟩ := hstep M₁ hM₁
    obtain ⟨ha2, hb2, hc2⟩ := hstep M₂ hM₂
    have hr01 := M₁.2.1 0; rw [Fin.sum_univ_four] at hr01
    have hr31 := M₁.2.1 3; rw [Fin.sum_univ_four] at hr31
    have hr02 := M₂.2.1 0; rw [Fin.sum_univ_four] at hr02
    have hr32 := M₂.2.1 3; rw [Fin.sum_univ_four] at hr32
    have h03 : M₁.1 0 3 = M₂.1 0 3 := congrArg Sigma.fst heq
    have h00 : M₁.1 0 0 = M₂.1 0 0 := by simpa using congrArg Sigma.snd heq
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · rintro ⟨c, a⟩ hca
    simp only [S, mem_sigma, mem_range] at hca
    let b := n - c - 2 * a
    let d := n - 3 * c
    let mat : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 2, 2 | 0, 2 => a
      | 0, 1 | 2, 0 | 1, 2 => b
      | 0, 3 | 3, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => c
      | _, _ => d
    have hM : (∀ i, ∑ j, mat i j = n) ∧ (∀ j, ∑ i, mat i j = n) := by
      constructor <;> (intro k; fin_cases k <;> simp [mat, Fin.sum_univ_four, b, d] <;> omega)
    let M : AllMat n := ⟨mat, hM⟩
    refine ⟨M, mem_countFixed_filter ?_, rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, r3] <;> rfl

private def f211Sum (n : ℕ) : ℕ :=
  ∑ b ∈ range (n / 2 + 1), ∑ c ∈ range (n / 2 + 1),
    if (b + c) % 2 = n % 2 then min (n - 2 * b) (n - 2 * c) + 1 else 0

private lemma count_rep1 (n : ℕ) :
    countFixed n (rep 1) = f211Sum n := by
  unfold countFixed f211Sum
  have r0 : rep 1 0 = 1 := by decide
  have r1 : rep 1 1 = 0 := by decide
  have r2 : rep 1 2 = 2 := by decide
  have r3 : rep 1 3 = 3 := by decide
  have hstep : ∀ M : AllMat n, (∀ i j : Fin 4, M.1 i j = M.1 (rep 1 j) i) →
      (M.1 0 0 = M.1 1 0 ∧ M.1 0 0 = M.1 0 1 ∧ M.1 0 0 = M.1 1 1) ∧
      (M.1 0 2 = M.1 2 0 ∧ M.1 0 2 = M.1 1 2 ∧ M.1 0 2 = M.1 2 1) ∧
      (M.1 0 3 = M.1 3 0 ∧ M.1 0 3 = M.1 1 3 ∧ M.1 0 3 = M.1 3 1) ∧
      (M.1 2 3 = M.1 3 2) := by
    intro M h
    have h00 := h 0 0; rw [r0] at h00
    have h10 := h 1 0; rw [r0] at h10
    have h01 := h 0 1; rw [r1] at h01
    have h02 := h 0 2; rw [r2] at h02
    have h20 := h 2 0; rw [r0] at h20
    have h12 := h 1 2; rw [r2] at h12
    have h03 := h 0 3; rw [r3] at h03
    have h30 := h 3 0; rw [r0] at h30
    have h13 := h 1 3; rw [r3] at h13
    have h23 := h 2 3; rw [r3] at h23
    exact ⟨⟨h00, h01.symm, h00.trans h10⟩,
      ⟨h02, h02.trans h20, h02.trans (h20.trans h12)⟩,
      ⟨h03, h03.trans h30, h03.trans (h30.trans h13)⟩, h23⟩
  let P := ((range (n / 2 + 1)) ×ˢ (range (n / 2 + 1))).filter
    (fun p : ℕ × ℕ => (p.1 + p.2) % 2 = n % 2)
  let S := P.sigma fun p => range (min (n - 2 * p.1) (n - 2 * p.2) + 1)
  have hScard : S.card = ∑ b ∈ range (n / 2 + 1), ∑ c ∈ range (n / 2 + 1),
      if (b + c) % 2 = n % 2 then min (n - 2 * b) (n - 2 * c) + 1 else 0 := by
    simp only [S, P, Finset.card_sigma, Finset.card_range, Finset.sum_filter]
    rw [Finset.sum_product]
  rw [← hScard]
  refine Finset.card_bij (fun (M : AllMat n) _ => Sigma.mk (M.1 0 2, M.1 0 3) (M.1 2 3)) ?_ ?_ ?_
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM
    obtain ⟨ha, hb, hc, hf⟩ := hstep M hM
    have hr0 := M.2.1 0; rw [Fin.sum_univ_four] at hr0
    have hr2 := M.2.1 2; rw [Fin.sum_univ_four] at hr2
    have hr3 := M.2.1 3; rw [Fin.sum_univ_four] at hr3
    simp only [S, P, mem_sigma, mem_filter, mem_product, mem_range]
    omega
  · intro M₁ hM₁ M₂ hM₂ heq
    simp only [mem_filter, mem_univ, true_and] at hM₁ hM₂
    obtain ⟨ha1, hb1, hc1, hf1⟩ := hstep M₁ hM₁
    obtain ⟨ha2, hb2, hc2, hf2⟩ := hstep M₂ hM₂
    have hr01 := M₁.2.1 0; rw [Fin.sum_univ_four] at hr01
    have hr21 := M₁.2.1 2; rw [Fin.sum_univ_four] at hr21
    have hr31 := M₁.2.1 3; rw [Fin.sum_univ_four] at hr31
    have hr02 := M₂.2.1 0; rw [Fin.sum_univ_four] at hr02
    have hr22 := M₂.2.1 2; rw [Fin.sum_univ_four] at hr22
    have hr32 := M₂.2.1 3; rw [Fin.sum_univ_four] at hr32
    have hp : (M₁.1 0 2, M₁.1 0 3) = (M₂.1 0 2, M₂.1 0 3) := congrArg Sigma.fst heq
    have h02 : M₁.1 0 2 = M₂.1 0 2 := congrArg Prod.fst hp
    have h03 : M₁.1 0 3 = M₂.1 0 3 := congrArg Prod.snd hp
    have h23 : M₁.1 2 3 = M₂.1 2 3 := by simpa using congrArg Sigma.snd heq
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · rintro ⟨⟨b, c⟩, f⟩ hbcf
    simp only [S, P, mem_sigma, mem_filter, mem_product, mem_range] at hbcf
    let a := (n - b - c) / 2
    let d := n - 2 * b - f
    let e := n - 2 * c - f
    let mat : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 | 1, 0 | 0, 1 | 1, 1 => a
      | 0, 2 | 2, 0 | 1, 2 | 2, 1 => b
      | 0, 3 | 3, 0 | 1, 3 | 3, 1 => c
      | 2, 2 => d
      | 3, 3 => e
      | _, _ => f
    have hM : (∀ i, ∑ j, mat i j = n) ∧ (∀ j, ∑ i, mat i j = n) := by
      constructor <;> (intro k; fin_cases k <;> simp [mat, Fin.sum_univ_four, a, d, e] <;> omega)
    let M : AllMat n := ⟨mat, hM⟩
    refine ⟨M, mem_countFixed_filter ?_, rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, r3] <;> rfl

private def G_AF (A F : ℕ) : ℕ :=
  ∑ b ∈ range (min A F + 1), ∑ e ∈ range (min A F + 1),
    (min (A - b) (F - e) + 1) * (min (A - e) (F - b) + 1)

private lemma count_rep0 (n : ℕ) :
    countFixed n (rep 0) = ∑ A ∈ range (n + 1), ∑ F ∈ range (n + 1), G_AF A F := by
  unfold countFixed G_AF
  let AF := (range (n + 1)) ×ˢ (range (n + 1))
  let BE (af : ℕ × ℕ) := (range (min af.1 af.2 + 1)) ×ˢ (range (min af.1 af.2 + 1))
  let CD (af : ℕ × ℕ) (be : ℕ × ℕ) :=
    (range (min (af.1 - be.1) (af.2 - be.2) + 1)) ×ˢ (range (min (af.1 - be.2) (af.2 - be.1) + 1))
  let S := (AF.sigma BE).sigma fun x => CD x.1 x.2
  have hScard : S.card = ∑ A ∈ range (n + 1), ∑ F ∈ range (n + 1),
      ∑ b ∈ range (min A F + 1), ∑ e ∈ range (min A F + 1),
        (min (A - b) (F - e) + 1) * (min (A - e) (F - b) + 1) := by
    simp only [S, CD, BE, AF, Finset.card_sigma, Finset.card_product, Finset.card_range,
      Finset.sum_sigma, Finset.sum_product]
  rw [← hScard]
  refine Finset.card_bij
    (fun (M : AllMat n) _ =>
      Sigma.mk (Sigma.mk (n - M.1 0 1, n - M.1 2 3) (M.1 0 2, M.1 1 3)) (M.1 0 3, M.1 1 2))
    ?_ ?_ ?_
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM
    have hsym : ∀ i j : Fin 4, M.1 i j = M.1 j i := fun i j => hM i j
    have hr0 := M.2.1 0; rw [Fin.sum_univ_four] at hr0
    have hr1 := M.2.1 1; rw [Fin.sum_univ_four] at hr1
    have hr2 := M.2.1 2; rw [Fin.sum_univ_four] at hr2
    have hr3 := M.2.1 3; rw [Fin.sum_univ_four] at hr3
    have h10 := hsym 1 0; have h20 := hsym 2 0; have h30 := hsym 3 0
    have h21 := hsym 2 1; have h31 := hsym 3 1; have h32 := hsym 3 2
    simp only [S, CD, BE, AF, mem_sigma, mem_product, mem_range]
    omega
  · intro M₁ hM₁ M₂ hM₂ heq
    simp only [mem_filter, mem_univ, true_and] at hM₁ hM₂
    have hs1 : ∀ i j : Fin 4, M₁.1 i j = M₁.1 j i := fun i j => hM₁ i j
    have hs2 : ∀ i j : Fin 4, M₂.1 i j = M₂.1 j i := fun i j => hM₂ i j
    have hr01 := M₁.2.1 0; rw [Fin.sum_univ_four] at hr01
    have hr11 := M₁.2.1 1; rw [Fin.sum_univ_four] at hr11
    have hr21 := M₁.2.1 2; rw [Fin.sum_univ_four] at hr21
    have hr31 := M₁.2.1 3; rw [Fin.sum_univ_four] at hr31
    have hr02 := M₂.2.1 0; rw [Fin.sum_univ_four] at hr02
    have hr12 := M₂.2.1 1; rw [Fin.sum_univ_four] at hr12
    have hr22 := M₂.2.1 2; rw [Fin.sum_univ_four] at hr22
    have hr32 := M₂.2.1 3; rw [Fin.sum_univ_four] at hr32
    have h1 := congrArg Sigma.fst heq
    have h2 : (M₁.1 0 3, M₁.1 1 2) = (M₂.1 0 3, M₂.1 1 2) := by simpa using congrArg Sigma.snd heq
    have h11 : (n - M₁.1 0 1, n - M₁.1 2 3) = (n - M₂.1 0 1, n - M₂.1 2 3) := congrArg Sigma.fst h1
    have h12 : (M₁.1 0 2, M₁.1 1 3) = (M₂.1 0 2, M₂.1 1 3) := by simpa using congrArg Sigma.snd h1
    have ha1 : n - M₁.1 0 1 = n - M₂.1 0 1 := congrArg Prod.fst h11
    have hf1 : n - M₁.1 2 3 = n - M₂.1 2 3 := congrArg Prod.snd h11
    have hb : M₁.1 0 2 = M₂.1 0 2 := congrArg Prod.fst h12
    have he : M₁.1 1 3 = M₂.1 1 3 := congrArg Prod.snd h12
    have hc : M₁.1 0 3 = M₂.1 0 3 := congrArg Prod.fst h2
    have hd : M₁.1 1 2 = M₂.1 1 2 := congrArg Prod.snd h2
    have ha : M₁.1 0 1 = M₂.1 0 1 :=
      nat_eq_of_sub_eq (allMat_entry_le M₁ 0 1) (allMat_entry_le M₂ 0 1) ha1
    have hf : M₁.1 2 3 = M₂.1 2 3 :=
      nat_eq_of_sub_eq (allMat_entry_le M₁ 2 3) (allMat_entry_le M₂ 2 3) hf1
    have h10 : M₁.1 1 0 = M₂.1 1 0 := by rw [hs1 1 0, hs2 1 0, ha]
    have h20 : M₁.1 2 0 = M₂.1 2 0 := by rw [hs1 2 0, hs2 2 0, hb]
    have h30 : M₁.1 3 0 = M₂.1 3 0 := by rw [hs1 3 0, hs2 3 0, hc]
    have h21 : M₁.1 2 1 = M₂.1 2 1 := by rw [hs1 2 1, hs2 2 1, hd]
    have h31 : M₁.1 3 1 = M₂.1 3 1 := by rw [hs1 3 1, hs2 3 1, he]
    have h32 : M₁.1 3 2 = M₂.1 3 2 := by rw [hs1 3 2, hs2 3 2, hf]
    have hm00 : M₁.1 0 0 = M₂.1 0 0 := by
      rw [ha, hb, hc] at hr01
      exact Nat.add_right_cancel (Nat.add_right_cancel (Nat.add_right_cancel (hr01.trans hr02.symm)))
    have hm11 : M₁.1 1 1 = M₂.1 1 1 := by
      rw [h10, hd, he] at hr11
      exact Nat.add_left_cancel (Nat.add_right_cancel (Nat.add_right_cancel (hr11.trans hr12.symm)))
    have hm22 : M₁.1 2 2 = M₂.1 2 2 := by
      rw [h20, h21, hf] at hr21
      exact Nat.add_left_cancel (Nat.add_right_cancel (hr21.trans hr22.symm))
    have hm33 : M₁.1 3 3 = M₂.1 3 3 := by
      rw [h30, h31, h32] at hr31
      exact Nat.add_left_cancel (hr31.trans hr32.symm)
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · exact hm00
    · exact ha
    · exact hb
    · exact hc
    · exact h10
    · exact hm11
    · exact hd
    · exact he
    · exact h20
    · exact h21
    · exact hm22
    · exact hf
    · exact h30
    · exact h31
    · exact h32
    · exact hm33
  · rintro ⟨⟨⟨A, F⟩, ⟨b, e⟩⟩, ⟨c, d⟩⟩ hmem
    simp only [S, CD, BE, AF, mem_sigma, mem_product, mem_range] at hmem
    let a := n - A
    let f := n - F
    let m00 := A - b - c
    let m11 := A - d - e
    let m22 := F - b - d
    let m33 := F - c - e
    let mat : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => m00
      | 1, 1 => m11
      | 2, 2 => m22
      | 3, 3 => m33
      | 0, 1 | 1, 0 => a
      | 0, 2 | 2, 0 => b
      | 0, 3 | 3, 0 => c
      | 1, 2 | 2, 1 => d
      | 1, 3 | 3, 1 => e
      | _, _ => f
    have hM : (∀ i, ∑ j, mat i j = n) ∧ (∀ j, ∑ i, mat i j = n) := by
      constructor <;> (intro k; fin_cases k <;> simp [mat, Fin.sum_univ_four, a, f, m00, m11, m22, m33] <;> omega)
    let M : AllMat n := ⟨mat, hM⟩
    refine ⟨M, mem_countFixed_filter ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, rep, Equiv.Perm.one_apply] <;> rfl
    · have hA : n - (n - A) = A := by omega
      have hF : n - (n - F) = F := by omega
      have h01 : M.1 0 1 = n - A := rfl
      have h23 : M.1 2 3 = n - F := rfl
      have h02 : M.1 0 2 = b := rfl
      have h13 : M.1 1 3 = e := rfl
      have h03 : M.1 0 3 = c := rfl
      have h12 : M.1 1 2 = d := rfl
      simp only [h01, h23, h02, h13, h03, h12, hA, hF]

/-! ### Section 3: Closed-form quasipolynomial evaluations in `ℚ` -/

private lemma G_AF_symm (A F : ℕ) : G_AF A F = G_AF F A := by
  unfold G_AF
  rw [min_comm A F]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
  rw [min_comm (A - b) (F - e), min_comm (A - e) (F - b), mul_comm]

private lemma sum_range_tri (m : ℕ) :
    (∑ k ∈ range (m + 1), ((m - k + 1 : ℕ) : ℚ)) = ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    push_cast
    ring

private lemma sum_range_k_mul (m : ℕ) :
    (∑ k ∈ range m, ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) * ((m - k : ℕ) : ℚ)) =
      (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3) / 12 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hsplit : ∀ k ∈ range (m + 1),
        ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) * ((m + 1 - k : ℕ) : ℚ) =
          ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) * ((m - k : ℕ) : ℚ) +
          ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hsub : ((m + 1 - k : ℕ) : ℚ) = ((m - k : ℕ) : ℚ) + 1 := by
        have : m + 1 - k = (m - k) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsub]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 : (∑ k ∈ range (m + 1), ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) * ((m - k : ℕ) : ℚ)) =
        (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3) / 12 := by
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
      exact ih
    have h2 : ∀ r : ℕ, (∑ k ∈ range r, ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ)) =
        (r : ℚ) * ((r : ℚ) + 1) * ((r : ℚ) + 2) / 3 := by
      intro r
      induction r with
      | zero => norm_num
      | succ r ihr => rw [Finset.sum_range_succ, ihr]; push_cast; ring
    rw [h1, h2 (m + 1)]
    push_cast
    ring

private lemma G_AF_eval {A F : ℕ} (hAF : A ≤ F) :
    (G_AF A F : ℚ) = (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2 -
      if F ≤ 2 * A then
        let m : ℚ := ((2 * A - F : ℕ) : ℚ)
        m * (m + 1) * (m + 2) * (m + 3) / 12
      else 0 := by
  unfold G_AF
  rw [min_eq_left hAF]
  have hbase : (∑ b ∈ range (A + 1), ∑ e ∈ range (A + 1),
      (((A - b + 1 : ℕ) : ℚ) * ((A - e + 1 : ℕ) : ℚ))) =
      (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2 := by
    rw [← Finset.sum_mul_sum, sum_range_tri, sq]
  let D := F - A
  have hF : F = A + D := by omega
  have hdiff : (∑ b ∈ range (A + 1), ∑ e ∈ range (A + 1),
      (((A - b + 1 : ℕ) : ℚ) * ((A - e + 1 : ℕ) : ℚ))) -
      (∑ b ∈ range (A + 1), ∑ e ∈ range (A + 1),
        (((min (A - b) (F - e) + 1 : ℕ) : ℚ) * ((min (A - e) (F - b) + 1 : ℕ) : ℚ))) =
      if F ≤ 2 * A then
        let m : ℚ := ((2 * A - F : ℕ) : ℚ)
        m * (m + 1) * (m + 2) * (m + 3) / 12
      else 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hterm : ∀ b ∈ range (A + 1), ∀ e ∈ range (A + 1),
        (((A - b + 1 : ℕ) : ℚ) * ((A - e + 1 : ℕ) : ℚ) -
          ((min (A - b) (F - e) + 1 : ℕ) : ℚ) * ((min (A - e) (F - b) + 1 : ℕ) : ℚ)) =
        (if b + D < e then ((e - D - b : ℕ) : ℚ) * ((A - e + 1 : ℕ) : ℚ) else 0) +
        (if e + D < b then ((b - D - e : ℕ) : ℚ) * ((A - b + 1 : ℕ) : ℚ) else 0) := by
      intro b hb e he
      have hbA : b ≤ A := Nat.lt_succ_iff.mp (mem_range.mp hb)
      have heA : e ≤ A := Nat.lt_succ_iff.mp (mem_range.mp he)
      by_cases h1 : b + D < e
      · have hnot2 : ¬ e + D < b := by omega
        rw [if_pos h1, if_neg hnot2, add_zero]
        have hm1 : min (A - b) (F - e) = F - e := min_eq_right (by omega)
        have hm2 : min (A - e) (F - b) = A - e := min_eq_left (by omega)
        rw [hm1, hm2]
        have hsub : ((A - b + 1 : ℕ) : ℚ) - ((F - e + 1 : ℕ) : ℚ) = ((e - D - b : ℕ) : ℚ) := by
          have : A - b + 1 = (F - e + 1) + (e - D - b) := by omega
          rw [this]; push_cast; ring
        linear_combination ((A - e + 1 : ℕ) : ℚ) * hsub
      · by_cases h2 : e + D < b
        · rw [if_neg h1, if_pos h2, zero_add]
          have hm1 : min (A - b) (F - e) = A - b := min_eq_left (by omega)
          have hm2 : min (A - e) (F - b) = F - b := min_eq_right (by omega)
          rw [hm1, hm2]
          have hsub : ((A - e + 1 : ℕ) : ℚ) - ((F - b + 1 : ℕ) : ℚ) = ((b - D - e : ℕ) : ℚ) := by
            have : A - e + 1 = (F - b + 1) + (b - D - e) := by omega
            rw [this]; push_cast; ring
          linear_combination ((A - b + 1 : ℕ) : ℚ) * hsub
        · rw [if_neg h1, if_neg h2, add_zero]
          have hm1 : min (A - b) (F - e) = A - b := min_eq_left (by omega)
          have hm2 : min (A - e) (F - b) = A - e := min_eq_left (by omega)
          rw [hm1, hm2, sub_self]
    rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun e he => hterm b hb e he]
    simp_rw [Finset.sum_add_distrib]
    have hsym : (∑ b ∈ range (A + 1), ∑ e ∈ range (A + 1),
        if e + D < b then ((b - D - e : ℕ) : ℚ) * ((A - b + 1 : ℕ) : ℚ) else 0) =
        ∑ b ∈ range (A + 1), ∑ e ∈ range (A + 1),
          if b + D < e then ((e - D - b : ℕ) : ℚ) * ((A - e + 1 : ℕ) : ℚ) else 0 := by
      rw [Finset.sum_comm]
    rw [hsym, ← two_mul]
    rw [Finset.sum_comm]
    split_ifs with hle
    · let m := 2 * A - F
      have hm_eq : m = A - D := by omega
      have hinner : ∀ e ∈ range (A + 1),
          (∑ b ∈ range (A + 1), if b + D < e then ((e - D - b : ℕ) : ℚ) * ((A - e + 1 : ℕ) : ℚ) else 0) =
          if D < e then
            (((e - D : ℕ) : ℚ) * (((e - D : ℕ) : ℚ) + 1) / 2) * ((A - e + 1 : ℕ) : ℚ)
          else 0 := by
        intro e he
        have heA : e ≤ A := Nat.lt_succ_iff.mp (mem_range.mp he)
        split_ifs with hDe
        · rw [← Finset.sum_filter]
          have hflt : (range (A + 1)).filter (fun b => b + D < e) = range (e - D) := by
            ext b; simp only [mem_filter, mem_range]; omega
          rw [hflt, ← Finset.sum_mul]
          congr 1
          have htri := sum_range_tri (e - D - 1)
          have hsub1 : e - D - 1 + 1 = e - D := by omega
          rw [hsub1] at htri
          have hcong : ∀ b ∈ range (e - D),
              ((e - D - b : ℕ) : ℚ) = ((e - D - 1 - b + 1 : ℕ) : ℚ) := by
            intro b hb
            have hlt : b < e - D := mem_range.mp hb
            have : e - D - b = e - D - 1 - b + 1 := by omega
            rw [this]
          rw [Finset.sum_congr rfl hcong, htri]
          have hcast : ((e - D - 1 : ℕ) : ℚ) + 1 = ((e - D : ℕ) : ℚ) := by
            have : e - D - 1 + 1 = e - D := by omega
            rw [← Nat.cast_add_one, this]
          have hcast1 : ((e - D - 1 : ℕ) : ℚ) = ((e - D : ℕ) : ℚ) - 1 := by linarith
          rw [hcast1]
          ring
        · refine Finset.sum_eq_zero fun b _ => if_neg (by omega)
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hflt : (range (A + 1)).filter (fun e => D < e) = Icc (D + 1) A := by
        ext e; simp only [mem_filter, mem_range, mem_Icc]; omega
      rw [hflt]
      have hbij : (∑ e ∈ Icc (D + 1) A,
          (((e - D : ℕ) : ℚ) * (((e - D : ℕ) : ℚ) + 1) / 2) * ((A - e + 1 : ℕ) : ℚ)) =
          (1 / 2 : ℚ) * ∑ k ∈ range m,
            ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) * ((m - k : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun e _ => e - D - 1) ?_ ?_ ?_ ?_
        · intro e he; simp only [mem_Icc] at he; rw [mem_range]; omega
        · intro e₁ he₁ e₂ he₂ heq; simp only [mem_Icc] at he₁ he₂; omega
        · intro k hk; rw [mem_range] at hk
          exact ⟨k + D + 1, by simp only [mem_Icc]; omega, by omega⟩
        · intro e he
          simp only [mem_Icc] at he
          have h1 : e - D - 1 + 1 = e - D := by omega
          have h2 : e - D - 1 + 2 = e - D + 1 := by omega
          have h3 : m - (e - D - 1) = A - e + 1 := by omega
          rw [h1, h2, h3]
          push_cast
          ring
      rw [hbij, sum_range_k_mul m]
      ring
    · have hzero : ∀ e ∈ range (A + 1), ∀ b ∈ range (A + 1), ¬ b + D < e := by
        intro e he b _
        have heA : e ≤ A := Nat.lt_succ_iff.mp (mem_range.mp he)
        omega
      have hsum0 : (∑ e ∈ range (A + 1), ∑ b ∈ range (A + 1),
          if b + D < e then ((e - D - b : ℕ) : ℚ) * ((A - e + 1 : ℕ) : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun b hb => if_neg (hzero e he b hb)
      rw [hsum0, mul_zero]
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_sum, Nat.cast_mul]
  linarith

private lemma sum_falling4 (r : ℕ) :
    (∑ m ∈ range r, (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3)) =
      ((r : ℚ) - 1) * (r : ℚ) * ((r : ℚ) + 1) * ((r : ℚ) + 2) * ((r : ℚ) + 3) / 5 := by
  induction r with
  | zero => norm_num
  | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_S1 (m : ℕ) :
    (∑ A ∈ range (m + 1), ((((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2)) =
      (60 + 182 * (m : ℚ) + 210 * (m : ℚ) ^ 2 + 115 * (m : ℚ) ^ 3 +
        30 * (m : ℚ) ^ 4 + 3 * (m : ℚ) ^ 5) / 60 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_S2 (m : ℕ) :
    (∑ A ∈ range (m + 1), (A : ℚ) * ((((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2)) =
      (114 * (m : ℚ) + 335 * (m : ℚ) ^ 2 + 375 * (m : ℚ) ^ 3 +
        200 * (m : ℚ) ^ 4 + 51 * (m : ℚ) ^ 5 + 5 * (m : ℚ) ^ 6) / 120 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_S3 (m : ℕ) :
    (∑ A ∈ range (m + 1),
      ((A : ℚ) * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + 3) / 12 +
       ((A : ℚ) - 1) * (A : ℚ) * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + 3) / 30)) =
      (48 * (m : ℚ) + 124 * (m : ℚ) ^ 2 + 120 * (m : ℚ) ^ 3 +
        55 * (m : ℚ) ^ 4 + 12 * (m : ℚ) ^ 5 + (m : ℚ) ^ 6) / 180 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_S4_even (q : ℕ) :
    (∑ k ∈ range q,
      (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3) *
        (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 5) / 30) =
      (-18 * (q : ℚ) - 13 * (q : ℚ) ^ 2 + 60 * (q : ℚ) ^ 3 +
        95 * (q : ℚ) ^ 4 + 48 * (q : ℚ) ^ 5 + 8 * (q : ℚ) ^ 6) / 45 := by
  induction q with
  | zero => norm_num
  | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_S4_odd (q : ℕ) :
    (∑ k ∈ range (q + 1),
      (2 * (k : ℚ)) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2) *
        (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 4) / 30) =
      (78 * (q : ℚ) + 287 * (q : ℚ) ^ 2 + 390 * (q : ℚ) ^ 3 +
        245 * (q : ℚ) ^ 4 + 72 * (q : ℚ) ^ 5 + 8 * (q : ℚ) ^ 6) / 45 := by
  induction q with
  | zero => norm_num
  | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma f14_split_rat (n : ℕ) :
    (countFixed n (rep 0) : ℚ) =
      (2 * (n : ℚ) + 1) * (∑ A ∈ range (n + 1), (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2) -
      2 * (∑ A ∈ range (n + 1), (A : ℚ) * (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2) -
      (∑ A ∈ range (n + 1),
        ((A : ℚ) * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + 3) / 12 +
         ((A : ℚ) - 1) * (A : ℚ) * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + 3) / 30)) +
      (∑ A ∈ Icc (n / 2 + 1) n,
        (2 * (A : ℚ) - (n : ℚ) - 1) * (2 * (A : ℚ) - (n : ℚ)) *
          (2 * (A : ℚ) - (n : ℚ) + 1) * (2 * (A : ℚ) - (n : ℚ) + 2) *
          (2 * (A : ℚ) - (n : ℚ) + 3) / 30) := by
  rw [count_rep0]
  push_cast
  have hdiag_split : (∑ A ∈ range (n + 1), ∑ F ∈ range (n + 1), (G_AF A F : ℚ)) =
      (∑ A ∈ range (n + 1), (G_AF A A : ℚ)) +
      2 * (∑ A ∈ range (n + 1), ∑ F ∈ Icc (A + 1) n, (G_AF A F : ℚ)) := by
    have h1 : ∀ A ∈ range (n + 1),
        (∑ F ∈ range (n + 1), (G_AF A F : ℚ)) =
          (G_AF A A : ℚ) +
          (∑ F ∈ range (n + 1), if A < F then (G_AF A F : ℚ) else 0) +
          (∑ F ∈ range (n + 1), if F < A then (G_AF A F : ℚ) else 0) := by
      intro A hA
      have hterm : ∀ F ∈ range (n + 1), (G_AF A F : ℚ) =
          (if F = A then (G_AF A F : ℚ) else 0) +
          (if A < F then (G_AF A F : ℚ) else 0) +
          (if F < A then (G_AF A F : ℚ) else 0) := by
        intro F _
        rcases lt_trichotomy F A with hlt | rfl | hgt
        · rw [if_neg (ne_of_lt hlt), if_neg (not_lt.mpr hlt.le), if_pos hlt]; ring
        · rw [if_pos rfl, if_neg (lt_irrefl F)]; ring
        · rw [if_neg (ne_of_gt hgt), if_pos hgt, if_neg (not_lt.mpr hgt.le)]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' (range (n + 1)) A (fun F => (G_AF A F : ℚ)), if_pos hA]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsym_tri : (∑ A ∈ range (n + 1), ∑ F ∈ range (n + 1), if F < A then (G_AF A F : ℚ) else 0) =
        ∑ A ∈ range (n + 1), ∑ F ∈ range (n + 1), if A < F then (G_AF A F : ℚ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun F _ => ?_
      rw [G_AF_symm]
    rw [hsym_tri, add_assoc, ← two_mul]
    congr 2
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext F; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [hdiag_split]
  have hdiag : ∀ A ∈ range (n + 1), (G_AF A A : ℚ) =
      (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2 -
        (A : ℚ) * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + 3) / 12 := by
    intro A _
    rw [G_AF_eval le_rfl, if_pos (by omega)]
    have h2A : 2 * A - A = A := by omega
    rw [h2A]
  have hoff : ∀ A ∈ range (n + 1),
      (∑ F ∈ Icc (A + 1) n, (G_AF A F : ℚ)) =
        ((n : ℚ) - (A : ℚ)) * (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2 -
        ((A : ℚ) - 1) * (A : ℚ) * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + 3) / 60 +
        if n / 2 + 1 ≤ A then
          (2 * (A : ℚ) - (n : ℚ) - 1) * (2 * (A : ℚ) - (n : ℚ)) *
            (2 * (A : ℚ) - (n : ℚ) + 1) * (2 * (A : ℚ) - (n : ℚ) + 2) *
            (2 * (A : ℚ) - (n : ℚ) + 3) / 60
        else 0 := by
    intro A hA
    have hAn : A ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hA)
    have hterm : ∀ F ∈ Icc (A + 1) n, (G_AF A F : ℚ) =
        (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2 -
        if F ≤ 2 * A then
          ((2 * A - F : ℕ) : ℚ) * (((2 * A - F : ℕ) : ℚ) + 1) *
            (((2 * A - F : ℕ) : ℚ) + 2) * (((2 * A - F : ℕ) : ℚ) + 3) / 12
        else 0 := by
      intro F hF
      simp only [mem_Icc] at hF
      exact G_AF_eval (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    have hcard : n + 1 - (A + 1) = n - A := by omega
    rw [hcard, nsmul_eq_mul, Nat.cast_sub hAn]
    rw [← Finset.sum_filter]
    have hflt : (Icc (A + 1) n).filter (fun F => F ≤ 2 * A) = Icc (A + 1) (min n (2 * A)) := by
      ext F; simp only [mem_filter, mem_Icc]; omega
    rw [hflt]
    let lo := 2 * A - n
    have hbij : (∑ F ∈ Icc (A + 1) (min n (2 * A)),
        ((2 * A - F : ℕ) : ℚ) * (((2 * A - F : ℕ) : ℚ) + 1) *
          (((2 * A - F : ℕ) : ℚ) + 2) * (((2 * A - F : ℕ) : ℚ) + 3) / 12) =
        (1 / 12 : ℚ) *
          ((∑ m ∈ range A, (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3)) -
           (∑ m ∈ range lo, (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3))) := by
      have hloA : lo ≤ A := by omega
      have hdiff_rng : (∑ m ∈ range A, (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3)) -
          (∑ m ∈ range lo, (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3)) =
          ∑ m ∈ Ico lo A, (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3) := by
        have hdisj : Disjoint (range lo) (Ico lo A) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
        have hun : range lo ∪ Ico lo A = range A := by
          ext x; simp only [mem_union, mem_range, mem_Ico]; omega
        rw [← hun, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hdiff_rng, Finset.mul_sum]
      refine Finset.sum_bij (fun F _ => 2 * A - F) ?_ ?_ ?_ ?_
      · intro F hF; simp only [mem_Icc] at hF; rw [mem_Ico]; omega
      · intro F₁ hF₁ F₂ hF₂ heq; simp only [mem_Icc] at hF₁ hF₂; omega
      · intro m hm; simp only [mem_Ico] at hm
        exact ⟨2 * A - m, by simp only [mem_Icc]; omega, by omega⟩
      · intro F _; ring
    rw [hbij, sum_falling4 A, sum_falling4 lo]
    split_ifs with hhalf
    · have hlo_cast : (lo : ℚ) = 2 * (A : ℚ) - (n : ℚ) := by
        have : n ≤ 2 * A := by omega
        dsimp only [lo]
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hlo_cast]
      ring
    · have hlo0 : lo = 0 := by omega
      rw [hlo0]
      norm_num
      ring
  rw [Finset.sum_congr rfl hdiag, Finset.sum_congr rfl hoff]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpart4 : (∑ A ∈ range (n + 1), if n / 2 + 1 ≤ A then
      (2 * (A : ℚ) - (n : ℚ) - 1) * (2 * (A : ℚ) - (n : ℚ)) *
        (2 * (A : ℚ) - (n : ℚ) + 1) * (2 * (A : ℚ) - (n : ℚ) + 2) *
        (2 * (A : ℚ) - (n : ℚ) + 3) / 60 else 0) =
      (1 / 2 : ℚ) * ∑ A ∈ Icc (n / 2 + 1) n,
        (2 * (A : ℚ) - (n : ℚ) - 1) * (2 * (A : ℚ) - (n : ℚ)) *
          (2 * (A : ℚ) - (n : ℚ) + 1) * (2 * (A : ℚ) - (n : ℚ) + 2) *
          (2 * (A : ℚ) - (n : ℚ) + 3) / 30 := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hflt : (range (n + 1)).filter (fun A => n / 2 + 1 ≤ A) = Icc (n / 2 + 1) n := by
      ext A; simp only [mem_filter, mem_range, mem_Icc]; omega
    rw [hflt]
    refine Finset.sum_congr rfl fun A _ => by ring
  rw [hpart4]
  have hlin : (∑ A ∈ range (n + 1),
      ((n : ℚ) - (A : ℚ)) * (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2) =
      (n : ℚ) * (∑ A ∈ range (n + 1), (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2) -
      (∑ A ∈ range (n + 1), (A : ℚ) * (((A : ℚ) + 1) * ((A : ℚ) + 2) / 2) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  rw [hlin]
  have h260 : 2 * (∑ A ∈ range (n + 1),
        ((A : ℚ) - 1) * (A : ℚ) * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + 3) / 60) =
      ∑ A ∈ range (n + 1),
        ((A : ℚ) - 1) * (A : ℚ) * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + 3) / 30 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => by ring
  linarith [h260]

private lemma count_rep0_even (q : ℕ) :
    (countFixed (2 * q) (rep 0) : ℚ) =
      (9 + 48 * (q : ℚ) + 116 * (q : ℚ) ^ 2 + 156 * (q : ℚ) ^ 3 +
        119 * (q : ℚ) ^ 4 + 48 * (q : ℚ) ^ 5 + 8 * (q : ℚ) ^ 6) / 9 := by
  rw [f14_split_rat (2 * q), sum_S1, sum_S2, sum_S3]
  have hhalf : 2 * q / 2 + 1 = q + 1 := by omega
  rw [hhalf]
  have hS4 : (∑ A ∈ Icc (q + 1) (2 * q),
      (2 * (A : ℚ) - ((2 * q : ℕ) : ℚ) - 1) * (2 * (A : ℚ) - ((2 * q : ℕ) : ℚ)) *
        (2 * (A : ℚ) - ((2 * q : ℕ) : ℚ) + 1) * (2 * (A : ℚ) - ((2 * q : ℕ) : ℚ) + 2) *
        (2 * (A : ℚ) - ((2 * q : ℕ) : ℚ) + 3) / 30) =
      ∑ k ∈ range q,
        (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3) *
          (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 5) / 30 := by
    refine Finset.sum_bij (fun A _ => A - (q + 1)) ?_ ?_ ?_ ?_
    · intro A hA; simp only [mem_Icc] at hA; rw [mem_range]; omega
    · intro A₁ hA₁ A₂ hA₂ heq; simp only [mem_Icc] at hA₁ hA₂; omega
    · intro k hk; rw [mem_range] at hk
      exact ⟨q + 1 + k, by simp only [mem_Icc]; omega, by omega⟩
    · intro A hA
      simp only [mem_Icc] at hA
      have hcast : ((A - (q + 1) : ℕ) : ℚ) = (A : ℚ) - (q : ℚ) - 1 := by
        rw [Nat.cast_sub hA.1]; push_cast; ring
      rw [hcast]; push_cast; ring
  rw [hS4, sum_S4_even]
  push_cast
  ring

private lemma count_rep0_odd (q : ℕ) :
    (countFixed (2 * q + 1) (rep 0) : ℚ) =
      (90 + 357 * (q : ℚ) + 596 * (q : ℚ) ^ 2 + 534 * (q : ℚ) ^ 3 +
        269 * (q : ℚ) ^ 4 + 72 * (q : ℚ) ^ 5 + 8 * (q : ℚ) ^ 6) / 9 := by
  rw [f14_split_rat (2 * q + 1), sum_S1, sum_S2, sum_S3]
  have hhalf : (2 * q + 1) / 2 + 1 = q + 1 := by omega
  rw [hhalf]
  have hS4 : (∑ A ∈ Icc (q + 1) (2 * q + 1),
      (2 * (A : ℚ) - ((2 * q + 1 : ℕ) : ℚ) - 1) * (2 * (A : ℚ) - ((2 * q + 1 : ℕ) : ℚ)) *
        (2 * (A : ℚ) - ((2 * q + 1 : ℕ) : ℚ) + 1) * (2 * (A : ℚ) - ((2 * q + 1 : ℕ) : ℚ) + 2) *
        (2 * (A : ℚ) - ((2 * q + 1 : ℕ) : ℚ) + 3) / 30) =
      ∑ k ∈ range (q + 1),
        (2 * (k : ℚ)) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2) *
          (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 4) / 30 := by
    refine Finset.sum_bij (fun A _ => A - (q + 1)) ?_ ?_ ?_ ?_
    · intro A hA; simp only [mem_Icc] at hA; rw [mem_range]; omega
    · intro A₁ hA₁ A₂ hA₂ heq; simp only [mem_Icc] at hA₁ hA₂; omega
    · intro k hk; rw [mem_range] at hk
      exact ⟨q + 1 + k, by simp only [mem_Icc]; omega, by omega⟩
    · intro A hA
      simp only [mem_Icc] at hA
      have hcast : ((A - (q + 1) : ℕ) : ℚ) = (A : ℚ) - (q : ℚ) - 1 := by
        rw [Nat.cast_sub hA.1]; push_cast; ring
      rw [hcast]; push_cast; ring
  rw [hS4, sum_S4_odd]
  push_cast
  ring

/-! #### Closed forms for `rep 1`, `rep 2`, `rep 3`, `rep 4` -/

private lemma card_parity_range (M r : ℕ) (hr : r < 2) :
    ((range (M + 1)).filter fun x => x % 2 = r).card =
      if r = 0 then M / 2 + 1 else (M + 1) / 2 := by
  induction M with
  | zero =>
    interval_cases r <;> decide
  | succ M ih =>
    rw [range_add_one, filter_insert]
    by_cases h : (M + 1) % 2 = r
    · rw [if_pos h, card_insert_of_notMem (by simp), ih]
      split_ifs <;> omega
    · rw [if_neg h, ih]
      split_ifs <;> omega

private lemma f211Sum_step (n : ℕ) :
    f211Sum (n + 2) = f211Sum n +
      (if n % 2 = 0 then
        2 * ((n / 2 / 2 + 1) ^ 2 + ((n / 2 + 1) / 2) ^ 2) +
          2 * (if (n / 2 + 1) % 2 = 0 then n / 2 / 2 + 1 else (n / 2 + 1) / 2) + 1
      else
        4 * (n / 2 / 2 + 1) * ((n / 2 + 1) / 2) +
          4 * (if (n / 2 + 1) % 2 = 0 then (n / 2 + 1) / 2 else n / 2 / 2 + 1)) := by
  unfold f211Sum
  set M := n / 2
  have hM2 : (n + 2) / 2 = M + 1 := by omega
  have hmod : (n + 2) % 2 = n % 2 := by omega
  rw [hM2, hmod]
  rw [Finset.sum_range_succ]
  have hrow_split : ∀ b : ℕ,
      (∑ c ∈ range (M + 1 + 1),
        if (b + c) % 2 = n % 2 then min (n + 2 - 2 * b) (n + 2 - 2 * c) + 1 else 0) =
      (∑ c ∈ range (M + 1),
        if (b + c) % 2 = n % 2 then min (n + 2 - 2 * b) (n + 2 - 2 * c) + 1 else 0) +
      (if (b + (M + 1)) % 2 = n % 2 then min (n + 2 - 2 * b) (n + 2 - 2 * (M + 1)) + 1 else 0) :=
    fun b => Finset.sum_range_succ _ (M + 1)
  rw [Finset.sum_congr rfl fun b _ => hrow_split b, hrow_split (M + 1), Finset.sum_add_distrib]
  have hinner : (∑ b ∈ range (M + 1), ∑ c ∈ range (M + 1),
      if (b + c) % 2 = n % 2 then min (n + 2 - 2 * b) (n + 2 - 2 * c) + 1 else 0) =
      (∑ b ∈ range (M + 1), ∑ c ∈ range (M + 1),
        if (b + c) % 2 = n % 2 then min (n - 2 * b) (n - 2 * c) + 1 else 0) +
      2 * (∑ b ∈ range (M + 1), ∑ c ∈ range (M + 1),
        if (b + c) % 2 = n % 2 then 1 else 0) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hbM : b ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have hcM : c ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hc)
    split_ifs <;> omega
  have hside1 : (∑ b ∈ range (M + 1),
      if (b + (M + 1)) % 2 = n % 2 then min (n + 2 - 2 * b) (n + 2 - 2 * (M + 1)) + 1 else 0) =
      (n % 2 + 1) * (∑ b ∈ range (M + 1), if (b + (M + 1)) % 2 = n % 2 then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbM : b ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hb)
    split_ifs <;> omega
  have hside2 : (∑ c ∈ range (M + 1),
      if (M + 1 + c) % 2 = n % 2 then min (n + 2 - 2 * (M + 1)) (n + 2 - 2 * c) + 1 else 0) =
      (n % 2 + 1) * (∑ b ∈ range (M + 1), if (b + (M + 1)) % 2 = n % 2 then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcM : c ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hc)
    rw [add_comm (M + 1) c]
    split_ifs <;> omega
  have hcorner : (if (M + 1 + (M + 1)) % 2 = n % 2 then
      min (n + 2 - 2 * (M + 1)) (n + 2 - 2 * (M + 1)) + 1 else 0) =
      if n % 2 = 0 then 1 else 0 := by
    split_ifs <;> omega
  rw [hinner, hside1, hside2, hcorner]
  have hpair : (∑ b ∈ range (M + 1), ∑ c ∈ range (M + 1), if (b + c) % 2 = n % 2 then 1 else 0) =
      if n % 2 = 0 then (M / 2 + 1) ^ 2 + ((M + 1) / 2) ^ 2
      else 2 * (M / 2 + 1) * ((M + 1) / 2) := by
    have hsplit : ∀ b ∈ range (M + 1),
        (∑ c ∈ range (M + 1), if (b + c) % 2 = n % 2 then 1 else 0) =
        if b % 2 = 0 then
          ((range (M + 1)).filter fun c => c % 2 = n % 2).card
        else
          ((range (M + 1)).filter fun c => c % 2 = (1 - n % 2)).card := by
      intro b _
      rw [← Finset.card_filter]
      split_ifs with hb0
      · congr 1; ext c; simp only [mem_filter, and_congr_right_iff]; intro _; omega
      · congr 1; ext c; simp only [mem_filter, and_congr_right_iff]; intro _; omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul]
    have hbe := card_parity_range M 0 (by omega)
    have hbo : ((range (M + 1)).filter fun b => ¬ b % 2 = 0).card = (M + 1) / 2 := by
      have : (range (M + 1)).filter (fun b => ¬ b % 2 = 0) =
          (range (M + 1)).filter (fun b => b % 2 = 1) := by
        ext b; simp only [mem_filter, and_congr_right_iff]; intro _; omega
      rw [this, card_parity_range M 1 (by omega)]; simp
    rw [hbe, hbo, card_parity_range M (n % 2) (by omega),
      card_parity_range M (1 - n % 2) (by omega)]
    simp only [if_true]
    split_ifs <;> first | omega | ring
  have hside_cnt : (∑ b ∈ range (M + 1), if (b + (M + 1)) % 2 = n % 2 then 1 else 0) =
      if n % 2 = 0 then (if (M + 1) % 2 = 0 then M / 2 + 1 else (M + 1) / 2)
      else (if (M + 1) % 2 = 0 then (M + 1) / 2 else M / 2 + 1) := by
    rw [← Finset.card_filter]
    by_cases hn0 : n % 2 = 0
    · rw [if_pos hn0]
      by_cases hm0 : (M + 1) % 2 = 0
      · rw [if_pos hm0]
        have : (range (M + 1)).filter (fun b => (b + (M + 1)) % 2 = n % 2) =
            (range (M + 1)).filter (fun b => b % 2 = 0) := by
          ext b; simp only [mem_filter, and_congr_right_iff]; intro _; omega
        rw [this, card_parity_range M 0 (by omega)]; simp
      · rw [if_neg hm0]
        have : (range (M + 1)).filter (fun b => (b + (M + 1)) % 2 = n % 2) =
            (range (M + 1)).filter (fun b => b % 2 = 1) := by
          ext b; simp only [mem_filter, and_congr_right_iff]; intro _; omega
        rw [this, card_parity_range M 1 (by omega)]; simp
    · rw [if_neg hn0]
      by_cases hm0 : (M + 1) % 2 = 0
      · rw [if_pos hm0]
        have : (range (M + 1)).filter (fun b => (b + (M + 1)) % 2 = n % 2) =
            (range (M + 1)).filter (fun b => b % 2 = 1) := by
          ext b; simp only [mem_filter, and_congr_right_iff]; intro _; omega
        rw [this, card_parity_range M 1 (by omega)]; simp
      · rw [if_neg hm0]
        have : (range (M + 1)).filter (fun b => (b + (M + 1)) % 2 = n % 2) =
            (range (M + 1)).filter (fun b => b % 2 = 0) := by
          ext b; simp only [mem_filter, and_congr_right_iff]; intro _; omega
        rw [this, card_parity_range M 0 (by omega)]; simp
  rw [hpair, hside_cnt]
  by_cases hn0 : n % 2 = 0
  · rw [if_pos hn0, if_pos hn0, if_pos hn0, if_pos hn0, hn0]
    ring
  · have hn1 : n % 2 = 1 := by omega
    rw [if_neg hn0, if_neg hn0, if_neg hn0, if_neg hn0, hn1]
    ring

private lemma count_rep1_mod4 (q : ℕ) :
    (countFixed (4 * q) (rep 1) : ℚ) = (3 + 10 * (q : ℚ) + 12 * (q : ℚ) ^ 2 + 8 * (q : ℚ) ^ 3) / 3 ∧
    (countFixed (4 * q + 1) (rep 1) : ℚ) = (10 * (q : ℚ) + 18 * (q : ℚ) ^ 2 + 8 * (q : ℚ) ^ 3) / 3 ∧
    (countFixed (4 * q + 2) (rep 1) : ℚ) = (12 + 28 * (q : ℚ) + 24 * (q : ℚ) ^ 2 + 8 * (q : ℚ) ^ 3) / 3 ∧
    (countFixed (4 * q + 3) (rep 1) : ℚ) = (12 + 34 * (q : ℚ) + 30 * (q : ℚ) ^ 2 + 8 * (q : ℚ) ^ 3) / 3 := by
  simp_rw [count_rep1]
  induction q with
  | zero =>
    have h0 : f211Sum 0 = 1 := by decide
    have h1 : f211Sum 1 = 0 := by decide
    have h2 : f211Sum 2 = 4 := by decide
    have h3 : f211Sum 3 = 4 := by decide
    simp [h0, h1, h2, h3]
    norm_num
  | succ q ih =>
    obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
    have s0 : f211Sum (4 * (q + 1)) = f211Sum (4 * q + 2) + (4 * q ^ 2 + 10 * q + 7) := by
      have h := f211Sum_step (4 * q + 2)
      have heq : 4 * q + 2 + 2 = 4 * (q + 1) := by omega
      rw [heq] at h
      have hm1 : (4 * q + 2) % 2 = 0 := by omega
      have hd1 : (4 * q + 2) / 2 = 2 * q + 1 := by omega
      have hd2 : (2 * q + 1) / 2 = q := by omega
      have hd3 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have hm2 : (2 * q + 1 + 1) % 2 = 0 := by omega
      rw [h, if_pos hm1, hd1, hd2, hd3, if_pos hm2]
      ring
    have s1 : f211Sum (4 * (q + 1) + 1) = f211Sum (4 * q + 3) + (4 * q ^ 2 + 12 * q + 8) := by
      have h := f211Sum_step (4 * q + 3)
      have heq : 4 * q + 3 + 2 = 4 * (q + 1) + 1 := by omega
      rw [heq] at h
      have hm1 : ¬ (4 * q + 3) % 2 = 0 := by omega
      have hd1 : (4 * q + 3) / 2 = 2 * q + 1 := by omega
      have hd2 : (2 * q + 1) / 2 = q := by omega
      have hd3 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have hm2 : (2 * q + 1 + 1) % 2 = 0 := by omega
      rw [h, if_neg hm1, hd1, hd2, hd3, if_pos hm2]
      ring
    have s2 : f211Sum (4 * (q + 1) + 2) = f211Sum (4 * (q + 1)) + (4 * q ^ 2 + 14 * q + 13) := by
      have h := f211Sum_step (4 * (q + 1))
      have hm1 : (4 * (q + 1)) % 2 = 0 := by omega
      have hd1 : (4 * (q + 1)) / 2 = 2 * q + 2 := by omega
      have hd2 : (2 * q + 2) / 2 = q + 1 := by omega
      have hd3 : (2 * q + 2 + 1) / 2 = q + 1 := by omega
      have hm2 : ¬ (2 * q + 2 + 1) % 2 = 0 := by omega
      rw [h, if_pos hm1, hd1, hd2, hd3, if_neg hm2]
      ring
    have s3 : f211Sum (4 * (q + 1) + 3) = f211Sum (4 * (q + 1) + 1) + (4 * q ^ 2 + 16 * q + 16) := by
      have h := f211Sum_step (4 * (q + 1) + 1)
      have heq : 4 * (q + 1) + 1 + 2 = 4 * (q + 1) + 3 := by omega
      rw [heq] at h
      have hm1 : ¬ (4 * (q + 1) + 1) % 2 = 0 := by omega
      have hd1 : (4 * (q + 1) + 1) / 2 = 2 * q + 2 := by omega
      have hd2 : (2 * q + 2) / 2 = q + 1 := by omega
      have hd3 : (2 * q + 2 + 1) / 2 = q + 1 := by omega
      have hm2 : ¬ (2 * q + 2 + 1) % 2 = 0 := by omega
      rw [h, if_neg hm1, hd1, hd2, hd3, if_neg hm2]
      ring
    have h0' : (f211Sum (4 * (q + 1)) : ℚ) =
        (3 + 10 * ((q + 1 : ℕ) : ℚ) + 12 * ((q + 1 : ℕ) : ℚ) ^ 2 + 8 * ((q + 1 : ℕ) : ℚ) ^ 3) / 3 := by
      rw [s0]; push_cast; rw [ih2]; ring
    have h1' : (f211Sum (4 * (q + 1) + 1) : ℚ) =
        (10 * ((q + 1 : ℕ) : ℚ) + 18 * ((q + 1 : ℕ) : ℚ) ^ 2 + 8 * ((q + 1 : ℕ) : ℚ) ^ 3) / 3 := by
      rw [s1]; push_cast; rw [ih3]; ring
    have h2' : (f211Sum (4 * (q + 1) + 2) : ℚ) =
        (12 + 28 * ((q + 1 : ℕ) : ℚ) + 24 * ((q + 1 : ℕ) : ℚ) ^ 2 + 8 * ((q + 1 : ℕ) : ℚ) ^ 3) / 3 := by
      rw [s2]; push_cast; rw [h0']; push_cast; ring
    have h3' : (f211Sum (4 * (q + 1) + 3) : ℚ) =
        (12 + 34 * ((q + 1 : ℕ) : ℚ) + 30 * ((q + 1 : ℕ) : ℚ) ^ 2 + 8 * ((q + 1 : ℕ) : ℚ) ^ 3) / 3 := by
      rw [s3]; push_cast; rw [h1']; push_cast; ring
    exact ⟨h0', h1', h2', h3'⟩

private lemma count_rep2_even (q : ℕ) :
    (countFixed (2 * q) (rep 2) : ℚ) = ((q : ℚ) + 1) ^ 2 := by
  rw [count_rep2, show 2 * q / 2 = q by omega]
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [Finset.sum_range_succ']
    have hcongr : ∀ k ∈ range (q + 1), (2 * (q + 1) - 2 * (k + 1) + 1) = (2 * q - 2 * k + 1) := by
      intro k _; omega
    rw [Finset.sum_congr rfl hcongr, Nat.cast_add, ih]
    simp only [mul_zero, Nat.sub_zero]
    push_cast
    ring

private lemma count_rep2_odd (q : ℕ) :
    (countFixed (2 * q + 1) (rep 2) : ℚ) = ((q : ℚ) + 1) * ((q : ℚ) + 2) := by
  rw [count_rep2, show (2 * q + 1) / 2 = q by omega]
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [Finset.sum_range_succ']
    have hcongr : ∀ k ∈ range (q + 1),
        (2 * (q + 1) + 1 - 2 * (k + 1) + 1) = (2 * q + 1 - 2 * k + 1) := by
      intro k _; omega
    rw [Finset.sum_congr rfl hcongr, Nat.cast_add, ih]
    simp only [mul_zero, Nat.sub_zero]
    push_cast
    ring

private lemma count_rep3_step (n : ℕ) :
    countFixed (n + 6) (rep 3) = countFixed n (rep 3) + 3 * (n / 3 + 1) +
      ((n + 6 - (n / 3 + 1)) / 2 + 1) + ((n + 6 - (n / 3 + 2)) / 2 + 1) := by
  simp_rw [count_rep3]
  have hd : (n + 6) / 3 = n / 3 + 2 := by omega
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ]
  have hinner : (∑ c ∈ range (n / 3 + 1), ((n + 6 - c) / 2 + 1)) =
      (∑ c ∈ range (n / 3 + 1), ((n - c) / 2 + 1)) + 3 * (n / 3 + 1) := by
    have hstep : ∀ c ∈ range (n / 3 + 1),
        ((n + 6 - c) / 2 + 1) = ((n - c) / 2 + 1) + 3 := by
      intro c hc; rw [mem_range] at hc; omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_comm]
  rw [hinner]

private lemma count_rep3_mod6 (q : ℕ) :
    (countFixed (6 * q) (rep 3) : ℚ) = 1 + 4 * (q : ℚ) + 5 * (q : ℚ) ^ 2 ∧
    (countFixed (6 * q + 1) (rep 3) : ℚ) = 1 + 5 * (q : ℚ) + 5 * (q : ℚ) ^ 2 ∧
    (countFixed (6 * q + 2) (rep 3) : ℚ) = 2 + 6 * (q : ℚ) + 5 * (q : ℚ) ^ 2 ∧
    (countFixed (6 * q + 3) (rep 3) : ℚ) = 4 + 9 * (q : ℚ) + 5 * (q : ℚ) ^ 2 ∧
    (countFixed (6 * q + 4) (rep 3) : ℚ) = 5 + 10 * (q : ℚ) + 5 * (q : ℚ) ^ 2 ∧
    (countFixed (6 * q + 5) (rep 3) : ℚ) = 6 + 11 * (q : ℚ) + 5 * (q : ℚ) ^ 2 := by
  induction q with
  | zero =>
    simp_rw [count_rep3]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · simp [Finset.sum_range_succ]
    · simp [Finset.sum_range_succ]
    · simp [Finset.sum_range_succ]
  | succ q ih =>
    obtain ⟨ih0, ih1, ih2, ih3, ih4, ih5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hs : countFixed (6 * (q + 1)) (rep 3) = countFixed (6 * q) (rep 3) + (10 * q + 9) := by
        have h := count_rep3_step (6 * q)
        rw [show 6 * q + 6 = 6 * (q + 1) by omega] at h
        omega
      rw [hs]; push_cast; rw [ih0]; ring
    · have hs : countFixed (6 * (q + 1) + 1) (rep 3) = countFixed (6 * q + 1) (rep 3) + (10 * q + 10) := by
        have h := count_rep3_step (6 * q + 1)
        rw [show 6 * q + 1 + 6 = 6 * (q + 1) + 1 by omega] at h
        omega
      rw [hs]; push_cast; rw [ih1]; ring
    · have hs : countFixed (6 * (q + 1) + 2) (rep 3) = countFixed (6 * q + 2) (rep 3) + (10 * q + 11) := by
        have h := count_rep3_step (6 * q + 2)
        rw [show 6 * q + 2 + 6 = 6 * (q + 1) + 2 by omega] at h
        omega
      rw [hs]; push_cast; rw [ih2]; ring
    · have hs : countFixed (6 * (q + 1) + 3) (rep 3) = countFixed (6 * q + 3) (rep 3) + (10 * q + 14) := by
        have h := count_rep3_step (6 * q + 3)
        rw [show 6 * q + 3 + 6 = 6 * (q + 1) + 3 by omega] at h
        omega
      rw [hs]; push_cast; rw [ih3]; ring
    · have hs : countFixed (6 * (q + 1) + 4) (rep 3) = countFixed (6 * q + 4) (rep 3) + (10 * q + 15) := by
        have h := count_rep3_step (6 * q + 4)
        rw [show 6 * q + 4 + 6 = 6 * (q + 1) + 4 by omega] at h
        omega
      rw [hs]; push_cast; rw [ih4]; ring
    · have hs : countFixed (6 * (q + 1) + 5) (rep 3) = countFixed (6 * q + 5) (rep 3) + (10 * q + 16) := by
        have h := count_rep3_step (6 * q + 5)
        rw [show 6 * q + 5 + 6 = 6 * (q + 1) + 5 by omega] at h
        omega
      rw [hs]; push_cast; rw [ih5]; ring

private lemma a_rat_eq (n : ℕ) :
    (a n : ℚ) =
      ((countFixed n (rep 0) : ℚ) + 6 * (countFixed n (rep 1) : ℚ) +
        3 * (countFixed n (rep 2) : ℚ) + 8 * (countFixed n (rep 3) : ℚ) +
        6 * (countFixed n (rep 4) : ℚ)) / 24 := by
  have h := burnside_selfTrans n
  rw [sum_countFixed_five] at h
  have hq : (24 : ℚ) * (a n : ℚ) =
      (countFixed n (rep 0) : ℚ) + 6 * (countFixed n (rep 1) : ℚ) +
        3 * (countFixed n (rep 2) : ℚ) + 8 * (countFixed n (rep 3) : ℚ) +
        6 * (countFixed n (rep 4) : ℚ) := by
    exact_mod_cast h
  linarith

/-! ### Section 4: Explicit formula for `a (12 * k + r)` and final PowerSeries identity -/

private def aFormula (n : ℕ) : ℚ :=
  let f0 : ℚ :=
    if n % 2 = 0 then
      let m : ℚ := ((n / 2 : ℕ) : ℚ)
      (9 + 48 * m + 116 * m ^ 2 + 156 * m ^ 3 + 119 * m ^ 4 + 48 * m ^ 5 + 8 * m ^ 6) / 9
    else
      let m : ℚ := ((n / 2 : ℕ) : ℚ)
      (90 + 357 * m + 596 * m ^ 2 + 534 * m ^ 3 + 269 * m ^ 4 + 72 * m ^ 5 + 8 * m ^ 6) / 9
  let f1 : ℚ :=
    let m : ℚ := ((n / 4 : ℕ) : ℚ)
    if n % 4 = 0 then (3 + 10 * m + 12 * m ^ 2 + 8 * m ^ 3) / 3
    else if n % 4 = 1 then (10 * m + 18 * m ^ 2 + 8 * m ^ 3) / 3
    else if n % 4 = 2 then (12 + 28 * m + 24 * m ^ 2 + 8 * m ^ 3) / 3
    else (12 + 34 * m + 30 * m ^ 2 + 8 * m ^ 3) / 3
  let f2 : ℚ :=
    let m : ℚ := ((n / 2 : ℕ) : ℚ)
    if n % 2 = 0 then (m + 1) ^ 2 else (m + 1) * (m + 2)
  let f3 : ℚ :=
    let m : ℚ := ((n / 6 : ℕ) : ℚ)
    if n % 6 = 0 then 1 + 4 * m + 5 * m ^ 2
    else if n % 6 = 1 then 1 + 5 * m + 5 * m ^ 2
    else if n % 6 = 2 then 2 + 6 * m + 5 * m ^ 2
    else if n % 6 = 3 then 4 + 9 * m + 5 * m ^ 2
    else if n % 6 = 4 then 5 + 10 * m + 5 * m ^ 2
    else 6 + 11 * m + 5 * m ^ 2
  let f4 : ℚ := if n % 2 = 0 then ((n / 2 : ℕ) : ℚ) + 1 else 0
  (f0 + 6 * f1 + 3 * f2 + 8 * f3 + 6 * f4) / 24

private lemma a_eq_aFormula (n : ℕ) : (a n : ℚ) = aFormula n := by
  rw [a_rat_eq]
  unfold aFormula
  have hf0 : (countFixed n (rep 0) : ℚ) =
      if n % 2 = 0 then
        let m : ℚ := ((n / 2 : ℕ) : ℚ)
        (9 + 48 * m + 116 * m ^ 2 + 156 * m ^ 3 + 119 * m ^ 4 + 48 * m ^ 5 + 8 * m ^ 6) / 9
      else
        let m : ℚ := ((n / 2 : ℕ) : ℚ)
        (90 + 357 * m + 596 * m ^ 2 + 534 * m ^ 3 + 269 * m ^ 4 + 72 * m ^ 5 + 8 * m ^ 6) / 9 := by
    split_ifs with h
    · have hn : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn]
      exact count_rep0_even (n / 2)
    · have hn : n = 2 * (n / 2) + 1 := by omega
      conv_lhs => rw [hn]
      exact count_rep0_odd (n / 2)
  have hf1 : (countFixed n (rep 1) : ℚ) =
      let m : ℚ := ((n / 4 : ℕ) : ℚ)
      if n % 4 = 0 then (3 + 10 * m + 12 * m ^ 2 + 8 * m ^ 3) / 3
      else if n % 4 = 1 then (10 * m + 18 * m ^ 2 + 8 * m ^ 3) / 3
      else if n % 4 = 2 then (12 + 28 * m + 24 * m ^ 2 + 8 * m ^ 3) / 3
      else (12 + 34 * m + 30 * m ^ 2 + 8 * m ^ 3) / 3 := by
    obtain ⟨h0, h1, h2, h3⟩ := count_rep1_mod4 (n / 4)
    split_ifs with r0 r1 r2
    · have hn : n = 4 * (n / 4) := by omega
      conv_lhs => rw [hn]
      exact h0
    · have hn : n = 4 * (n / 4) + 1 := by omega
      conv_lhs => rw [hn]
      exact h1
    · have hn : n = 4 * (n / 4) + 2 := by omega
      conv_lhs => rw [hn]
      exact h2
    · have hn : n = 4 * (n / 4) + 3 := by omega
      conv_lhs => rw [hn]
      exact h3
  have hf2 : (countFixed n (rep 2) : ℚ) =
      let m : ℚ := ((n / 2 : ℕ) : ℚ)
      if n % 2 = 0 then (m + 1) ^ 2 else (m + 1) * (m + 2) := by
    split_ifs with h
    · have hn : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn]
      exact count_rep2_even (n / 2)
    · have hn : n = 2 * (n / 2) + 1 := by omega
      conv_lhs => rw [hn]
      exact count_rep2_odd (n / 2)
  have hf3 : (countFixed n (rep 3) : ℚ) =
      let m : ℚ := ((n / 6 : ℕ) : ℚ)
      if n % 6 = 0 then 1 + 4 * m + 5 * m ^ 2
      else if n % 6 = 1 then 1 + 5 * m + 5 * m ^ 2
      else if n % 6 = 2 then 2 + 6 * m + 5 * m ^ 2
      else if n % 6 = 3 then 4 + 9 * m + 5 * m ^ 2
      else if n % 6 = 4 then 5 + 10 * m + 5 * m ^ 2
      else 6 + 11 * m + 5 * m ^ 2 := by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := count_rep3_mod6 (n / 6)
    split_ifs with r0 r1 r2 r3 r4
    · have hn : n = 6 * (n / 6) := by omega
      conv_lhs => rw [hn]
      exact h0
    · have hn : n = 6 * (n / 6) + 1 := by omega
      conv_lhs => rw [hn]
      exact h1
    · have hn : n = 6 * (n / 6) + 2 := by omega
      conv_lhs => rw [hn]
      exact h2
    · have hn : n = 6 * (n / 6) + 3 := by omega
      conv_lhs => rw [hn]
      exact h3
    · have hn : n = 6 * (n / 6) + 4 := by omega
      conv_lhs => rw [hn]
      exact h4
    · have hn : n = 6 * (n / 6) + 5 := by omega
      conv_lhs => rw [hn]
      exact h5
  have hf4 : (countFixed n (rep 4) : ℚ) =
      if n % 2 = 0 then ((n / 2 : ℕ) : ℚ) + 1 else 0 := by
    rw [count_rep4]
    split_ifs <;> push_cast <;> ring
  rw [hf0, hf1, hf2, hf3, hf4]

private def denomCoeff (k : ℕ) : ℚ :=
  match k with
  | 0 => 1 | 1 => -3 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => -5 | 7 => 3
  | 8 => -3 | 9 => 5 | 10 => 0 | 11 => -2 | 12 => 0 | 13 => -2 | 14 => 3 | 15 => -1
  | _ => 0

private def numerCoeff (n : ℕ) : ℚ :=
  match n with
  | 0 => 1 | 1 => -2 | 2 => 4 | 3 => -1 | 4 => 9 | 5 => 1 | 6 => 12
  | 7 => 0 | 8 => 6 | 9 => -1 | 10 => 1
  | _ => 0

private lemma denom_eq_mk :
    ((1 - X) ^ 3 * (1 - X ^ 2) * (1 - X ^ 3) ^ 2 * (1 - X ^ 4) : ℚ⟦X⟧) =
      PowerSeries.mk denomCoeff := by
  have hexp : ((1 - X) ^ 3 * (1 - X ^ 2) * (1 - X ^ 3) ^ 2 * (1 - X ^ 4) : ℚ⟦X⟧) =
      1 - C 3 * X + C 2 * X ^ 2 + C 2 * X ^ 4 - C 5 * X ^ 6 + C 3 * X ^ 7 - C 3 * X ^ 8 +
        C 5 * X ^ 9 - C 2 * X ^ 11 - C 2 * X ^ 13 + C 3 * X ^ 14 - X ^ 15 := by
    simp only [map_ofNat]
    ring
  rw [hexp]
  ext n
  rw [coeff_mk]
  simp only [map_sub, map_add, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : n ≤ 15
  · interval_cases n <;> norm_num [denomCoeff]
  · rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    all_goals first | omega | (simp [denomCoeff])

private lemma numer_eq_mk :
    (1 - 2 * X + 4 * X ^ 2 - X ^ 3 + 9 * X ^ 4 + X ^ 5 + 12 * X ^ 6 +
      6 * X ^ 8 - X ^ 9 + X ^ 10 : ℚ⟦X⟧) = PowerSeries.mk numerCoeff := by
  have hexp : (1 - 2 * X + 4 * X ^ 2 - X ^ 3 + 9 * X ^ 4 + X ^ 5 + 12 * X ^ 6 +
      6 * X ^ 8 - X ^ 9 + X ^ 10 : ℚ⟦X⟧) =
      1 - C 2 * X + C 4 * X ^ 2 - X ^ 3 + C 9 * X ^ 4 + X ^ 5 + C 12 * X ^ 6 +
        C 6 * X ^ 8 - X ^ 9 + X ^ 10 := by
    simp only [map_ofNat]
  rw [hexp]
  ext n
  rw [coeff_mk]
  simp only [map_sub, map_add, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : n ≤ 10
  · interval_cases n <;> norm_num [numerCoeff]
  · rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    all_goals first | omega | (simp [numerCoeff])

private lemma aFormula_12k_0 (k : ℕ) :
    aFormula (12 * k) =
      (1 : ℚ) + (19 / 2 : ℚ) * (k : ℚ) + (79 / 2 : ℚ) * (k : ℚ) ^ 2 + (174 : ℚ) * (k : ℚ) ^ 3 +
        (714 : ℚ) * (k : ℚ) ^ 4 + (1728 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show 12 * k % 2 = 0 by omega, show 12 * k / 2 = 6 * k by omega,
      show 12 * k % 4 = 0 by omega, show 12 * k / 4 = 3 * k by omega,
      show 12 * k % 6 = 0 by omega, show 12 * k / 6 = 2 * k by omega]
  simp only [↓reduceIte]; push_cast; ring

private lemma aFormula_12k_1 (k : ℕ) :
    aFormula (12 * k + 1) =
      (1 : ℚ) + (18 : ℚ) * (k : ℚ) + (124 : ℚ) * (k : ℚ) ^ 2 + (552 : ℚ) * (k : ℚ) ^ 3 +
        (1614 : ℚ) * (k : ℚ) ^ 4 + (2592 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 1) % 2 = 1 by omega, show (12 * k + 1) / 2 = 6 * k by omega,
      show (12 * k + 1) % 4 = 1 by omega, show (12 * k + 1) / 4 = 3 * k by omega,
      show (12 * k + 1) % 6 = 1 by omega, show (12 * k + 1) / 6 = 2 * k by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_2 (k : ℕ) :
    aFormula (12 * k + 2) =
      (5 : ℚ) + (115 / 2 : ℚ) * (k : ℚ) + (691 / 2 : ℚ) * (k : ℚ) ^ 2 + (1290 : ℚ) * (k : ℚ) ^ 3 +
        (2874 : ℚ) * (k : ℚ) ^ 4 + (3456 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 2) % 2 = 0 by omega, show (12 * k + 2) / 2 = 6 * k + 1 by omega,
      show (12 * k + 2) % 4 = 2 by omega, show (12 * k + 2) / 4 = 3 * k by omega,
      show (12 * k + 2) % 6 = 2 by omega, show (12 * k + 2) / 6 = 2 * k by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_3 (k : ℕ) :
    aFormula (12 * k + 3) =
      (12 : ℚ) + (147 : ℚ) * (k : ℚ) + (809 : ℚ) * (k : ℚ) ^ 2 + (2508 : ℚ) * (k : ℚ) ^ 3 +
        (4494 : ℚ) * (k : ℚ) ^ 4 + (4320 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 3) % 2 = 1 by omega, show (12 * k + 3) / 2 = 6 * k + 1 by omega,
      show (12 * k + 3) % 4 = 3 by omega, show (12 * k + 3) / 4 = 3 * k by omega,
      show (12 * k + 3) % 6 = 3 by omega, show (12 * k + 3) / 6 = 2 * k by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_4 (k : ℕ) :
    aFormula (12 * k + 4) =
      (33 : ℚ) + (697 / 2 : ℚ) * (k : ℚ) + (3299 / 2 : ℚ) * (k : ℚ) ^ 2 + (4326 : ℚ) * (k : ℚ) ^ 3 +
        (6474 : ℚ) * (k : ℚ) ^ 4 + (5184 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 4) % 2 = 0 by omega, show (12 * k + 4) / 2 = 6 * k + 2 by omega,
      show (12 * k + 4) % 4 = 0 by omega, show (12 * k + 4) / 4 = 3 * k + 1 by omega,
      show (12 * k + 4) % 6 = 4 by omega, show (12 * k + 4) / 6 = 2 * k by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_5 (k : ℕ) :
    aFormula (12 * k + 5) =
      (74 : ℚ) + (726 : ℚ) * (k : ℚ) + (3032 : ℚ) * (k : ℚ) ^ 2 + (6864 : ℚ) * (k : ℚ) ^ 3 +
        (8814 : ℚ) * (k : ℚ) ^ 4 + (6048 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 5) % 2 = 1 by omega, show (12 * k + 5) / 2 = 6 * k + 2 by omega,
      show (12 * k + 5) % 4 = 1 by omega, show (12 * k + 5) / 4 = 3 * k + 1 by omega,
      show (12 * k + 5) % 6 = 5 by omega, show (12 * k + 5) / 6 = 2 * k by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_6 (k : ℕ) :
    aFormula (12 * k + 6) =
      (163 : ℚ) + (2801 / 2 : ℚ) * (k : ℚ) + (10303 / 2 : ℚ) * (k : ℚ) ^ 2 + (10242 : ℚ) * (k : ℚ) ^ 3 +
        (11514 : ℚ) * (k : ℚ) ^ 4 + (6912 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 6) % 2 = 0 by omega, show (12 * k + 6) / 2 = 6 * k + 3 by omega,
      show (12 * k + 6) % 4 = 2 by omega, show (12 * k + 6) / 4 = 3 * k + 1 by omega,
      show (12 * k + 6) % 6 = 0 by omega, show (12 * k + 6) / 6 = 2 * k + 1 by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_7 (k : ℕ) :
    aFormula (12 * k + 7) =
      (319 : ℚ) + (2497 : ℚ) * (k : ℚ) + (8233 : ℚ) * (k : ℚ) ^ 2 + (14580 : ℚ) * (k : ℚ) ^ 3 +
        (14574 : ℚ) * (k : ℚ) ^ 4 + (7776 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 7) % 2 = 1 by omega, show (12 * k + 7) / 2 = 6 * k + 3 by omega,
      show (12 * k + 7) % 4 = 3 by omega, show (12 * k + 7) / 4 = 3 * k + 1 by omega,
      show (12 * k + 7) % 6 = 1 by omega, show (12 * k + 7) / 6 = 2 * k + 1 by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_8 (k : ℕ) :
    aFormula (12 * k + 8) =
      (596 : ℚ) + (8423 / 2 : ℚ) * (k : ℚ) + (25063 / 2 : ℚ) * (k : ℚ) ^ 2 + (19998 : ℚ) * (k : ℚ) ^ 3 +
        (17994 : ℚ) * (k : ℚ) ^ 4 + (8640 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 8) % 2 = 0 by omega, show (12 * k + 8) / 2 = 6 * k + 4 by omega,
      show (12 * k + 8) % 4 = 0 by omega, show (12 * k + 8) / 4 = 3 * k + 2 by omega,
      show (12 * k + 8) % 6 = 2 by omega, show (12 * k + 8) / 6 = 2 * k + 1 by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_9 (k : ℕ) :
    aFormula (12 * k + 9) =
      (1044 : ℚ) + (6758 : ℚ) * (k : ℚ) + (18332 : ℚ) * (k : ℚ) ^ 2 + (26616 : ℚ) * (k : ℚ) ^ 3 +
        (21774 : ℚ) * (k : ℚ) ^ 4 + (9504 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 9) % 2 = 1 by omega, show (12 * k + 9) / 2 = 6 * k + 4 by omega,
      show (12 * k + 9) % 4 = 1 by omega, show (12 * k + 9) / 4 = 3 * k + 2 by omega,
      show (12 * k + 9) % 6 = 3 by omega, show (12 * k + 9) / 6 = 2 * k + 1 by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_10 (k : ℕ) :
    aFormula (12 * k + 10) =
      (1754 : ℚ) + (20847 / 2 : ℚ) * (k : ℚ) + (51899 / 2 : ℚ) * (k : ℚ) ^ 2 + (34554 : ℚ) * (k : ℚ) ^ 3 +
        (25914 : ℚ) * (k : ℚ) ^ 4 + (10368 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 10) % 2 = 0 by omega, show (12 * k + 10) / 2 = 6 * k + 5 by omega,
      show (12 * k + 10) % 4 = 2 by omega, show (12 * k + 10) / 4 = 3 * k + 2 by omega,
      show (12 * k + 10) % 6 = 4 by omega, show (12 * k + 10) / 6 = 2 * k + 1 by omega]
  norm_num; push_cast; ring

private lemma aFormula_12k_11 (k : ℕ) :
    aFormula (12 * k + 11) =
      (2820 : ℚ) + (15527 : ℚ) * (k : ℚ) + (35729 : ℚ) * (k : ℚ) ^ 2 + (43932 : ℚ) * (k : ℚ) ^ 3 +
        (30414 : ℚ) * (k : ℚ) ^ 4 + (11232 : ℚ) * (k : ℚ) ^ 5 + (1728 : ℚ) * (k : ℚ) ^ 6 := by
  unfold aFormula
  rw [show (12 * k + 11) % 2 = 1 by omega, show (12 * k + 11) / 2 = 6 * k + 5 by omega,
      show (12 * k + 11) % 4 = 3 by omega, show (12 * k + 11) / 4 = 3 * k + 2 by omega,
      show (12 * k + 11) % 6 = 5 by omega, show (12 * k + 11) / 6 = 2 * k + 1 by omega]
  norm_num; push_cast; ring

private lemma recur_mod12_0 (k : ℕ) :
    aFormula (12 * (k + 1) + 3) - 3 * aFormula (12 * (k + 1) + 2) +
      2 * aFormula (12 * (k + 1) + 1) + 2 * aFormula (12 * k + 11) -
      5 * aFormula (12 * k + 9) + 3 * aFormula (12 * k + 8) -
      3 * aFormula (12 * k + 7) + 5 * aFormula (12 * k + 6) -
      2 * aFormula (12 * k + 4) - 2 * aFormula (12 * k + 2) +
      3 * aFormula (12 * k + 1) - aFormula (12 * k) = 0 := by
  rw [aFormula_12k_3, aFormula_12k_2, aFormula_12k_1, aFormula_12k_11,
      aFormula_12k_9, aFormula_12k_8, aFormula_12k_7, aFormula_12k_6,
      aFormula_12k_4, aFormula_12k_2, aFormula_12k_1, aFormula_12k_0]
  push_cast; ring

private lemma recur_mod12_1 (k : ℕ) :
    aFormula (12 * (k + 1) + 4) - 3 * aFormula (12 * (k + 1) + 3) +
      2 * aFormula (12 * (k + 1) + 2) + 2 * aFormula (12 * (k + 1)) -
      5 * aFormula (12 * k + 10) + 3 * aFormula (12 * k + 9) -
      3 * aFormula (12 * k + 8) + 5 * aFormula (12 * k + 7) -
      2 * aFormula (12 * k + 5) - 2 * aFormula (12 * k + 3) +
      3 * aFormula (12 * k + 2) - aFormula (12 * k + 1) = 0 := by
  rw [aFormula_12k_4, aFormula_12k_3, aFormula_12k_2, aFormula_12k_0,
      aFormula_12k_10, aFormula_12k_9, aFormula_12k_8, aFormula_12k_7,
      aFormula_12k_5, aFormula_12k_3, aFormula_12k_2, aFormula_12k_1]
  push_cast; ring

private lemma recur_mod12_2 (k : ℕ) :
    aFormula (12 * (k + 1) + 5) - 3 * aFormula (12 * (k + 1) + 4) +
      2 * aFormula (12 * (k + 1) + 3) + 2 * aFormula (12 * (k + 1) + 1) -
      5 * aFormula (12 * k + 11) + 3 * aFormula (12 * k + 10) -
      3 * aFormula (12 * k + 9) + 5 * aFormula (12 * k + 8) -
      2 * aFormula (12 * k + 6) - 2 * aFormula (12 * k + 4) +
      3 * aFormula (12 * k + 3) - aFormula (12 * k + 2) = 0 := by
  rw [aFormula_12k_5, aFormula_12k_4, aFormula_12k_3, aFormula_12k_1,
      aFormula_12k_11, aFormula_12k_10, aFormula_12k_9, aFormula_12k_8,
      aFormula_12k_6, aFormula_12k_4, aFormula_12k_3, aFormula_12k_2]
  push_cast; ring

private lemma recur_mod12_3 (k : ℕ) :
    aFormula (12 * (k + 1) + 6) - 3 * aFormula (12 * (k + 1) + 5) +
      2 * aFormula (12 * (k + 1) + 4) + 2 * aFormula (12 * (k + 1) + 2) -
      5 * aFormula (12 * (k + 1)) + 3 * aFormula (12 * k + 11) -
      3 * aFormula (12 * k + 10) + 5 * aFormula (12 * k + 9) -
      2 * aFormula (12 * k + 7) - 2 * aFormula (12 * k + 5) +
      3 * aFormula (12 * k + 4) - aFormula (12 * k + 3) = 0 := by
  rw [aFormula_12k_6, aFormula_12k_5, aFormula_12k_4, aFormula_12k_2,
      aFormula_12k_0, aFormula_12k_11, aFormula_12k_10, aFormula_12k_9,
      aFormula_12k_7, aFormula_12k_5, aFormula_12k_4, aFormula_12k_3]
  push_cast; ring

private lemma recur_mod12_4 (k : ℕ) :
    aFormula (12 * (k + 1) + 7) - 3 * aFormula (12 * (k + 1) + 6) +
      2 * aFormula (12 * (k + 1) + 5) + 2 * aFormula (12 * (k + 1) + 3) -
      5 * aFormula (12 * (k + 1) + 1) + 3 * aFormula (12 * (k + 1)) -
      3 * aFormula (12 * k + 11) + 5 * aFormula (12 * k + 10) -
      2 * aFormula (12 * k + 8) - 2 * aFormula (12 * k + 6) +
      3 * aFormula (12 * k + 5) - aFormula (12 * k + 4) = 0 := by
  rw [aFormula_12k_7, aFormula_12k_6, aFormula_12k_5, aFormula_12k_3,
      aFormula_12k_1, aFormula_12k_0, aFormula_12k_11, aFormula_12k_10,
      aFormula_12k_8, aFormula_12k_6, aFormula_12k_5, aFormula_12k_4]
  push_cast; ring

private lemma recur_mod12_5 (k : ℕ) :
    aFormula (12 * (k + 1) + 8) - 3 * aFormula (12 * (k + 1) + 7) +
      2 * aFormula (12 * (k + 1) + 6) + 2 * aFormula (12 * (k + 1) + 4) -
      5 * aFormula (12 * (k + 1) + 2) + 3 * aFormula (12 * (k + 1) + 1) -
      3 * aFormula (12 * (k + 1)) + 5 * aFormula (12 * k + 11) -
      2 * aFormula (12 * k + 9) - 2 * aFormula (12 * k + 7) +
      3 * aFormula (12 * k + 6) - aFormula (12 * k + 5) = 0 := by
  rw [aFormula_12k_8, aFormula_12k_7, aFormula_12k_6, aFormula_12k_4,
      aFormula_12k_2, aFormula_12k_1, aFormula_12k_0, aFormula_12k_11,
      aFormula_12k_9, aFormula_12k_7, aFormula_12k_6, aFormula_12k_5]
  push_cast; ring

private lemma recur_mod12_6 (k : ℕ) :
    aFormula (12 * (k + 1) + 9) - 3 * aFormula (12 * (k + 1) + 8) +
      2 * aFormula (12 * (k + 1) + 7) + 2 * aFormula (12 * (k + 1) + 5) -
      5 * aFormula (12 * (k + 1) + 3) + 3 * aFormula (12 * (k + 1) + 2) -
      3 * aFormula (12 * (k + 1) + 1) + 5 * aFormula (12 * (k + 1)) -
      2 * aFormula (12 * k + 10) - 2 * aFormula (12 * k + 8) +
      3 * aFormula (12 * k + 7) - aFormula (12 * k + 6) = 0 := by
  rw [aFormula_12k_9, aFormula_12k_8, aFormula_12k_7, aFormula_12k_5,
      aFormula_12k_3, aFormula_12k_2, aFormula_12k_1, aFormula_12k_0,
      aFormula_12k_10, aFormula_12k_8, aFormula_12k_7, aFormula_12k_6]
  push_cast; ring

private lemma recur_mod12_7 (k : ℕ) :
    aFormula (12 * (k + 1) + 10) - 3 * aFormula (12 * (k + 1) + 9) +
      2 * aFormula (12 * (k + 1) + 8) + 2 * aFormula (12 * (k + 1) + 6) -
      5 * aFormula (12 * (k + 1) + 4) + 3 * aFormula (12 * (k + 1) + 3) -
      3 * aFormula (12 * (k + 1) + 2) + 5 * aFormula (12 * (k + 1) + 1) -
      2 * aFormula (12 * k + 11) - 2 * aFormula (12 * k + 9) +
      3 * aFormula (12 * k + 8) - aFormula (12 * k + 7) = 0 := by
  rw [aFormula_12k_10, aFormula_12k_9, aFormula_12k_8, aFormula_12k_6,
      aFormula_12k_4, aFormula_12k_3, aFormula_12k_2, aFormula_12k_1,
      aFormula_12k_11, aFormula_12k_9, aFormula_12k_8, aFormula_12k_7]
  push_cast; ring

private lemma recur_mod12_8 (k : ℕ) :
    aFormula (12 * (k + 1) + 11) - 3 * aFormula (12 * (k + 1) + 10) +
      2 * aFormula (12 * (k + 1) + 9) + 2 * aFormula (12 * (k + 1) + 7) -
      5 * aFormula (12 * (k + 1) + 5) + 3 * aFormula (12 * (k + 1) + 4) -
      3 * aFormula (12 * (k + 1) + 3) + 5 * aFormula (12 * (k + 1) + 2) -
      2 * aFormula (12 * (k + 1)) - 2 * aFormula (12 * k + 10) +
      3 * aFormula (12 * k + 9) - aFormula (12 * k + 8) = 0 := by
  rw [aFormula_12k_11, aFormula_12k_10, aFormula_12k_9, aFormula_12k_7,
      aFormula_12k_5, aFormula_12k_4, aFormula_12k_3, aFormula_12k_2,
      aFormula_12k_0, aFormula_12k_10, aFormula_12k_9, aFormula_12k_8]
  push_cast; ring

private lemma recur_mod12_9 (k : ℕ) :
    aFormula (12 * (k + 2)) - 3 * aFormula (12 * (k + 1) + 11) +
      2 * aFormula (12 * (k + 1) + 10) + 2 * aFormula (12 * (k + 1) + 8) -
      5 * aFormula (12 * (k + 1) + 6) + 3 * aFormula (12 * (k + 1) + 5) -
      3 * aFormula (12 * (k + 1) + 4) + 5 * aFormula (12 * (k + 1) + 3) -
      2 * aFormula (12 * (k + 1) + 1) - 2 * aFormula (12 * k + 11) +
      3 * aFormula (12 * k + 10) - aFormula (12 * k + 9) = 0 := by
  rw [aFormula_12k_0, aFormula_12k_11, aFormula_12k_10, aFormula_12k_8,
      aFormula_12k_6, aFormula_12k_5, aFormula_12k_4, aFormula_12k_3,
      aFormula_12k_1, aFormula_12k_11, aFormula_12k_10, aFormula_12k_9]
  push_cast; ring

private lemma recur_mod12_10 (k : ℕ) :
    aFormula (12 * (k + 2) + 1) - 3 * aFormula (12 * (k + 2)) +
      2 * aFormula (12 * (k + 1) + 11) + 2 * aFormula (12 * (k + 1) + 9) -
      5 * aFormula (12 * (k + 1) + 7) + 3 * aFormula (12 * (k + 1) + 6) -
      3 * aFormula (12 * (k + 1) + 5) + 5 * aFormula (12 * (k + 1) + 4) -
      2 * aFormula (12 * (k + 1) + 2) - 2 * aFormula (12 * (k + 1)) +
      3 * aFormula (12 * k + 11) - aFormula (12 * k + 10) = 0 := by
  rw [aFormula_12k_1, aFormula_12k_0, aFormula_12k_11, aFormula_12k_9,
      aFormula_12k_7, aFormula_12k_6, aFormula_12k_5, aFormula_12k_4,
      aFormula_12k_2, aFormula_12k_0, aFormula_12k_11, aFormula_12k_10]
  push_cast; ring

private lemma recur_mod12_11 (k : ℕ) :
    aFormula (12 * (k + 2) + 2) - 3 * aFormula (12 * (k + 2) + 1) +
      2 * aFormula (12 * (k + 2)) + 2 * aFormula (12 * (k + 1) + 10) -
      5 * aFormula (12 * (k + 1) + 8) + 3 * aFormula (12 * (k + 1) + 7) -
      3 * aFormula (12 * (k + 1) + 6) + 5 * aFormula (12 * (k + 1) + 5) -
      2 * aFormula (12 * (k + 1) + 3) - 2 * aFormula (12 * (k + 1) + 1) +
      3 * aFormula (12 * (k + 1)) - aFormula (12 * k + 11) = 0 := by
  rw [aFormula_12k_2, aFormula_12k_1, aFormula_12k_0, aFormula_12k_10,
      aFormula_12k_8, aFormula_12k_7, aFormula_12k_6, aFormula_12k_5,
      aFormula_12k_3, aFormula_12k_1, aFormula_12k_0, aFormula_12k_11]
  push_cast; ring

private lemma recur_ge_15 (n : ℕ) (hn : 15 ≤ n) :
    aFormula n - 3 * aFormula (n - 1) + 2 * aFormula (n - 2) + 2 * aFormula (n - 4) -
      5 * aFormula (n - 6) + 3 * aFormula (n - 7) - 3 * aFormula (n - 8) +
      5 * aFormula (n - 9) - 2 * aFormula (n - 11) - 2 * aFormula (n - 13) +
      3 * aFormula (n - 14) - aFormula (n - 15) = 0 := by
  set k := (n - 15) / 12
  set r := (n - 15) % 12
  have hdiv : n - 15 = 12 * k + r := by omega
  have hr : r < 12 := Nat.mod_lt _ (by omega)
  interval_cases r
  · rw [show n - 1 = 12 * (k + 1) + 2 by omega, show n - 2 = 12 * (k + 1) + 1 by omega,
        show n - 4 = 12 * k + 11 by omega, show n - 6 = 12 * k + 9 by omega,
        show n - 7 = 12 * k + 8 by omega, show n - 8 = 12 * k + 7 by omega,
        show n - 9 = 12 * k + 6 by omega, show n - 11 = 12 * k + 4 by omega,
        show n - 13 = 12 * k + 2 by omega, show n - 14 = 12 * k + 1 by omega,
        show n - 15 = 12 * k by omega, show n = 12 * (k + 1) + 3 by omega]
    exact recur_mod12_0 k
  · rw [show n - 1 = 12 * (k + 1) + 3 by omega, show n - 2 = 12 * (k + 1) + 2 by omega,
        show n - 4 = 12 * (k + 1) by omega, show n - 6 = 12 * k + 10 by omega,
        show n - 7 = 12 * k + 9 by omega, show n - 8 = 12 * k + 8 by omega,
        show n - 9 = 12 * k + 7 by omega, show n - 11 = 12 * k + 5 by omega,
        show n - 13 = 12 * k + 3 by omega, show n - 14 = 12 * k + 2 by omega,
        show n - 15 = 12 * k + 1 by omega, show n = 12 * (k + 1) + 4 by omega]
    exact recur_mod12_1 k
  · rw [show n - 1 = 12 * (k + 1) + 4 by omega, show n - 2 = 12 * (k + 1) + 3 by omega,
        show n - 4 = 12 * (k + 1) + 1 by omega, show n - 6 = 12 * k + 11 by omega,
        show n - 7 = 12 * k + 10 by omega, show n - 8 = 12 * k + 9 by omega,
        show n - 9 = 12 * k + 8 by omega, show n - 11 = 12 * k + 6 by omega,
        show n - 13 = 12 * k + 4 by omega, show n - 14 = 12 * k + 3 by omega,
        show n - 15 = 12 * k + 2 by omega, show n = 12 * (k + 1) + 5 by omega]
    exact recur_mod12_2 k
  · rw [show n - 1 = 12 * (k + 1) + 5 by omega, show n - 2 = 12 * (k + 1) + 4 by omega,
        show n - 4 = 12 * (k + 1) + 2 by omega, show n - 6 = 12 * (k + 1) by omega,
        show n - 7 = 12 * k + 11 by omega, show n - 8 = 12 * k + 10 by omega,
        show n - 9 = 12 * k + 9 by omega, show n - 11 = 12 * k + 7 by omega,
        show n - 13 = 12 * k + 5 by omega, show n - 14 = 12 * k + 4 by omega,
        show n - 15 = 12 * k + 3 by omega, show n = 12 * (k + 1) + 6 by omega]
    exact recur_mod12_3 k
  · rw [show n - 1 = 12 * (k + 1) + 6 by omega, show n - 2 = 12 * (k + 1) + 5 by omega,
        show n - 4 = 12 * (k + 1) + 3 by omega, show n - 6 = 12 * (k + 1) + 1 by omega,
        show n - 7 = 12 * (k + 1) by omega, show n - 8 = 12 * k + 11 by omega,
        show n - 9 = 12 * k + 10 by omega, show n - 11 = 12 * k + 8 by omega,
        show n - 13 = 12 * k + 6 by omega, show n - 14 = 12 * k + 5 by omega,
        show n - 15 = 12 * k + 4 by omega, show n = 12 * (k + 1) + 7 by omega]
    exact recur_mod12_4 k
  · rw [show n - 1 = 12 * (k + 1) + 7 by omega, show n - 2 = 12 * (k + 1) + 6 by omega,
        show n - 4 = 12 * (k + 1) + 4 by omega, show n - 6 = 12 * (k + 1) + 2 by omega,
        show n - 7 = 12 * (k + 1) + 1 by omega, show n - 8 = 12 * (k + 1) by omega,
        show n - 9 = 12 * k + 11 by omega, show n - 11 = 12 * k + 9 by omega,
        show n - 13 = 12 * k + 7 by omega, show n - 14 = 12 * k + 6 by omega,
        show n - 15 = 12 * k + 5 by omega, show n = 12 * (k + 1) + 8 by omega]
    exact recur_mod12_5 k
  · rw [show n - 1 = 12 * (k + 1) + 8 by omega, show n - 2 = 12 * (k + 1) + 7 by omega,
        show n - 4 = 12 * (k + 1) + 5 by omega, show n - 6 = 12 * (k + 1) + 3 by omega,
        show n - 7 = 12 * (k + 1) + 2 by omega, show n - 8 = 12 * (k + 1) + 1 by omega,
        show n - 9 = 12 * (k + 1) by omega, show n - 11 = 12 * k + 10 by omega,
        show n - 13 = 12 * k + 8 by omega, show n - 14 = 12 * k + 7 by omega,
        show n - 15 = 12 * k + 6 by omega, show n = 12 * (k + 1) + 9 by omega]
    exact recur_mod12_6 k
  · rw [show n - 1 = 12 * (k + 1) + 9 by omega, show n - 2 = 12 * (k + 1) + 8 by omega,
        show n - 4 = 12 * (k + 1) + 6 by omega, show n - 6 = 12 * (k + 1) + 4 by omega,
        show n - 7 = 12 * (k + 1) + 3 by omega, show n - 8 = 12 * (k + 1) + 2 by omega,
        show n - 9 = 12 * (k + 1) + 1 by omega, show n - 11 = 12 * k + 11 by omega,
        show n - 13 = 12 * k + 9 by omega, show n - 14 = 12 * k + 8 by omega,
        show n - 15 = 12 * k + 7 by omega, show n = 12 * (k + 1) + 10 by omega]
    exact recur_mod12_7 k
  · rw [show n - 1 = 12 * (k + 1) + 10 by omega, show n - 2 = 12 * (k + 1) + 9 by omega,
        show n - 4 = 12 * (k + 1) + 7 by omega, show n - 6 = 12 * (k + 1) + 5 by omega,
        show n - 7 = 12 * (k + 1) + 4 by omega, show n - 8 = 12 * (k + 1) + 3 by omega,
        show n - 9 = 12 * (k + 1) + 2 by omega, show n - 11 = 12 * (k + 1) by omega,
        show n - 13 = 12 * k + 10 by omega, show n - 14 = 12 * k + 9 by omega,
        show n - 15 = 12 * k + 8 by omega, show n = 12 * (k + 1) + 11 by omega]
    exact recur_mod12_8 k
  · rw [show n - 1 = 12 * (k + 1) + 11 by omega, show n - 2 = 12 * (k + 1) + 10 by omega,
        show n - 4 = 12 * (k + 1) + 8 by omega, show n - 6 = 12 * (k + 1) + 6 by omega,
        show n - 7 = 12 * (k + 1) + 5 by omega, show n - 8 = 12 * (k + 1) + 4 by omega,
        show n - 9 = 12 * (k + 1) + 3 by omega, show n - 11 = 12 * (k + 1) + 1 by omega,
        show n - 13 = 12 * k + 11 by omega, show n - 14 = 12 * k + 10 by omega,
        show n - 15 = 12 * k + 9 by omega, show n = 12 * (k + 2) by omega]
    exact recur_mod12_9 k
  · rw [show n - 1 = 12 * (k + 2) by omega, show n - 2 = 12 * (k + 1) + 11 by omega,
        show n - 4 = 12 * (k + 1) + 9 by omega, show n - 6 = 12 * (k + 1) + 7 by omega,
        show n - 7 = 12 * (k + 1) + 6 by omega, show n - 8 = 12 * (k + 1) + 5 by omega,
        show n - 9 = 12 * (k + 1) + 4 by omega, show n - 11 = 12 * (k + 1) + 2 by omega,
        show n - 13 = 12 * (k + 1) by omega, show n - 14 = 12 * k + 11 by omega,
        show n - 15 = 12 * k + 10 by omega, show n = 12 * (k + 2) + 1 by omega]
    exact recur_mod12_10 k
  · rw [show n - 1 = 12 * (k + 2) + 1 by omega, show n - 2 = 12 * (k + 2) by omega,
        show n - 4 = 12 * (k + 1) + 10 by omega, show n - 6 = 12 * (k + 1) + 8 by omega,
        show n - 7 = 12 * (k + 1) + 7 by omega, show n - 8 = 12 * (k + 1) + 6 by omega,
        show n - 9 = 12 * (k + 1) + 5 by omega, show n - 11 = 12 * (k + 1) + 3 by omega,
        show n - 13 = 12 * (k + 1) + 1 by omega, show n - 14 = 12 * (k + 1) by omega,
        show n - 15 = 12 * k + 11 by omega, show n = 12 * (k + 2) + 2 by omega]
    exact recur_mod12_11 k

theorem main_proof :
    (PowerSeries.mk (fun n => (a n : ℚ))) *
      ((1 - PowerSeries.X) ^ 3 * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) ^ 2
        * (1 - PowerSeries.X ^ 4))
    = 1 - 2 * PowerSeries.X + 4 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3
      + 9 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + 12 * PowerSeries.X ^ 6
      + 6 * PowerSeries.X ^ 8 - PowerSeries.X ^ 9 + PowerSeries.X ^ 10 := by
  rw [denom_eq_mk, numer_eq_mk]
  ext n
  rw [coeff_mul, coeff_mk, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk fun m => (a m : ℚ)) * coeff j (mk denomCoeff))]
  simp only [coeff_mk]
  have hconv : (∑ k ∈ range (n + 1), (a k : ℚ) * denomCoeff (n - k)) =
      ∑ j ∈ range (n + 1), denomCoeff j * aFormula (n - j) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_range] at hk₁ hk₂; omega
    · intro j hj; rw [mem_range] at hj
      exact ⟨n - j, by rw [mem_range]; omega, by omega⟩
    · intro k hk
      rw [mem_range] at hk
      have hsub : n - (n - k) = k := by omega
      rw [hsub, a_eq_aFormula, mul_comm]
  rw [hconv]
  by_cases hn : n < 15
  · have ha0 : aFormula 0 = 1 := by have h := aFormula_12k_0 0; norm_num at h; exact h
    have ha1 : aFormula 1 = 1 := by have h := aFormula_12k_1 0; norm_num at h; exact h
    have ha2 : aFormula 2 = 5 := by have h := aFormula_12k_2 0; norm_num at h; exact h
    have ha3 : aFormula 3 = 12 := by have h := aFormula_12k_3 0; norm_num at h; exact h
    have ha4 : aFormula 4 = 33 := by have h := aFormula_12k_4 0; norm_num at h; exact h
    have ha5 : aFormula 5 = 74 := by have h := aFormula_12k_5 0; norm_num at h; exact h
    have ha6 : aFormula 6 = 163 := by have h := aFormula_12k_6 0; norm_num at h; exact h
    have ha7 : aFormula 7 = 319 := by have h := aFormula_12k_7 0; norm_num at h; exact h
    have ha8 : aFormula 8 = 596 := by have h := aFormula_12k_8 0; norm_num at h; exact h
    have ha9 : aFormula 9 = 1044 := by have h := aFormula_12k_9 0; norm_num at h; exact h
    have ha10 : aFormula 10 = 1754 := by have h := aFormula_12k_10 0; norm_num at h; exact h
    have ha11 : aFormula 11 = 2820 := by have h := aFormula_12k_11 0; norm_num at h; exact h
    have ha12 : aFormula 12 = 4394 := by
      have h := aFormula_12k_0 1; norm_num at h; exact h
    have ha13 : aFormula 13 = 6629 := by
      have h := aFormula_12k_1 1; norm_num at h; exact h
    have ha14 : aFormula 14 = 9756 := by
      have h := aFormula_12k_2 1; norm_num at h; exact h
    interval_cases n <;> (
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.reduceSub, Nat.sub_zero, denomCoeff, numerCoeff,
        ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14]
      norm_num)
  · have hge : 15 ≤ n := by omega
    have htrunc : (∑ j ∈ range (n + 1), denomCoeff j * aFormula (n - j)) =
        ∑ j ∈ range 16, denomCoeff j * aFormula (n - j) := by
      symm
      refine Finset.sum_subset (range_mono (by omega)) ?_
      intro j _ hnot
      rw [mem_range] at hnot
      have hj : 16 ≤ j := by omega
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
      all_goals first | omega | (simp [denomCoeff])
    rw [htrunc]
    have hnum0 : numerCoeff n = 0 := by
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
      all_goals first | omega | rfl
    rw [hnum0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, denomCoeff,
      zero_add, zero_mul, one_mul, neg_mul, Nat.sub_zero]
    linarith [recur_ge_15 n hge]

end OMA.P_oeis_a333886

theorem OMA.solution : type_of% @OMA.S_oeis_a333886.main :=
  OMA.P_oeis_a333886.main_proof
