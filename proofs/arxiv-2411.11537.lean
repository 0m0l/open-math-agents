import OMAStatements.S_arxiv_2411_11537
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_arxiv_2411_11537

open OMA.S_arxiv_2411_11537

/-! ### Part 1: Generalized Koszul homology on monomial subquotients -/

private def subVec {n : ℕ} (a : Exponent n) (S : Support n) : Exponent n :=
  fun u => a u - if u ∈ S then 1 else 0

private def addVec {n : ℕ} (a b : Exponent n) : Exponent n :=
  fun u => a u + b u

private def eVec {n : ℕ} (v : Fin n) : Exponent n :=
  fun u => if u = v then 1 else 0

private def leVec {n : ℕ} (a b : Exponent n) : Prop :=
  ∀ u, a u ≤ b u

private lemma leVec_refl {n : ℕ} (a : Exponent n) : leVec a a := fun _ => le_rfl

private lemma leVec_trans {n : ℕ} {a b c : Exponent n} (h1 : leVec a b) (h2 : leVec b c) :
    leVec a c := fun u => le_trans (h1 u) (h2 u)

private lemma subVec_le_of_subset {n : ℕ} (a : Exponent n) {S T : Support n} (h : S ⊆ T) :
    leVec (subVec a T) (subVec a S) := by
  intro u
  simp only [subVec]
  by_cases huS : u ∈ S
  · simp [huS, h huS]
  · by_cases huT : u ∈ T <;> simp [huS, huT]

private lemma subVec_insert_le {n : ℕ} (a : Exponent n) (u : Fin n) (S : Support n) :
    leVec (subVec a (insert u S)) (subVec a S) :=
  subVec_le_of_subset a (Finset.subset_insert u S)

private def IsMonomialIdeal {n : ℕ} (I : Exponent n → Prop) : Prop :=
  ∀ a b, leVec a b → I a → I b

private def IsMonomialQuot {n : ℕ} (M : Exponent n → Prop) : Prop :=
  ∀ a b c, leVec a b → leVec b c → M a → M c → M b

private lemma IsMonomialIdeal.isQuot {n : ℕ} {I : Exponent n → Prop} (hI : IsMonomialIdeal I) :
    IsMonomialQuot I := fun _ _ _ hab _ ha _ => hI _ _ hab ha

private lemma isMonomialQuot_not_ideal {n : ℕ} {I : Exponent n → Prop} (hI : IsMonomialIdeal I) :
    IsMonomialQuot (fun a => ¬ I a) :=
  fun _ _ _ _ hbc _ hc hb => hc (hI _ _ hbc hb)

private lemma isMonomialQuot_diff {n : ℕ} {L J : Exponent n → Prop}
    (hL : IsMonomialIdeal L) (hJ : IsMonomialIdeal J) :
    IsMonomialQuot (fun a => L a ∧ ¬ J a) :=
  fun _ _ _ hab hbc ha hc => ⟨hL _ _ hab ha.1, fun hb => hc.2 (hJ _ _ hbc hb)⟩

private def ksign {n : ℕ} {K : Type} [Field K] (S : Support n) (u : Fin n) : K :=
  (-1 : K) ^ (S.filter (fun v => v < u)).card

private lemma ksign_mul_self {n : ℕ} {K : Type} [Field K] (S : Support n) (u : Fin n) :
    ksign (K := K) S u * ksign (K := K) S u = 1 := by
  simp only [ksign, ← pow_add]
  rw [← two_mul, pow_mul]
  norm_num

private lemma ksign_swap {n : ℕ} {K : Type} [Field K] (S : Support n) {u v : Fin n}
    (huv : u ≠ v) (hu : u ∉ S) (hv : v ∉ S) :
    ksign (K := K) S u * ksign (K := K) (insert u S) v +
      ksign (K := K) S v * ksign (K := K) (insert v S) u = 0 := by
  simp only [ksign]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have h1 : ((insert u S).filter (fun w => w < v)).card = (S.filter (fun w => w < v)).card + 1 := by
      rw [Finset.filter_insert, if_pos hlt, Finset.card_insert_of_notMem]
      simp [hu]
    have h2 : ((insert v S).filter (fun w => w < u)).card = (S.filter (fun w => w < u)).card := by
      rw [Finset.filter_insert, if_neg (not_lt.mpr hlt.le)]
    rw [h1, h2, pow_succ]
    ring
  · have h1 : ((insert u S).filter (fun w => w < v)).card = (S.filter (fun w => w < v)).card := by
      rw [Finset.filter_insert, if_neg (not_lt.mpr hgt.le)]
    have h2 : ((insert v S).filter (fun w => w < u)).card = (S.filter (fun w => w < u)).card + 1 := by
      rw [Finset.filter_insert, if_pos hgt, Finset.card_insert_of_notMem]
      simp [hv]
    rw [h1, h2, pow_succ]
    ring

private lemma boundary_eq_ksign {n : ℕ} {K : Type} [Field K] (z : Support n → K) (S : Support n) :
    boundary z S = ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), ksign S u * z (insert u S) := rfl

private lemma boundary_zero {n : ℕ} {K : Type} [Field K] (S : Support n) :
    boundary (fun _ : Support n => (0 : K)) S = 0 := by
  simp [boundary]

private lemma boundary_add {n : ℕ} {K : Type} [Field K] (z₁ z₂ : Support n → K) (S : Support n) :
    boundary (fun T => z₁ T + z₂ T) S = boundary z₁ S + boundary z₂ S := by
  simp only [boundary, mul_add, Finset.sum_add_distrib]

private lemma boundary_sub {n : ℕ} {K : Type} [Field K] (z₁ z₂ : Support n → K) (S : Support n) :
    boundary (fun T => z₁ T - z₂ T) S = boundary z₁ S - boundary z₂ S := by
  simp only [boundary, mul_sub, Finset.sum_sub_distrib]

private lemma boundary_neg {n : ℕ} {K : Type} [Field K] (z : Support n → K) (S : Support n) :
    boundary (fun T => -z T) S = -boundary z S := by
  simp only [boundary, mul_neg, Finset.sum_neg_distrib]

private lemma boundary_boundary {n : ℕ} {K : Type} [Field K] (z : Support n → K) (S : Support n) :
    boundary (boundary z) S = 0 := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter (fun u => u ∉ S)
  let F : Fin n × Fin n → K := fun p =>
    ksign S p.1 * ksign (insert p.1 S) p.2 * z (insert p.2 (insert p.1 S))
  have hexp : boundary (boundary z) S = ∑ p ∈ T.offDiag, F p := by
    simp only [boundary_eq_ksign]
    calc ∑ u ∈ T, ksign S u * ∑ v ∈ Finset.univ.filter (fun v => v ∉ insert u S),
            ksign (insert u S) v * z (insert v (insert u S))
        = ∑ u ∈ T, ∑ v ∈ T.filter (fun v => v ≠ u), F (u, v) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.mul_sum]
          have hfilt : Finset.univ.filter (fun v => v ∉ insert u S) = T.filter (fun v => v ≠ u) := by
            ext v; simp [T, Finset.mem_insert, and_comm]
          rw [hfilt]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [F, mul_assoc]
      _ = ∑ p ∈ T.offDiag, F p := by
          have hoff : T.offDiag = T.biUnion (fun u => (T.filter (fun v => v ≠ u)).image (fun v => (u, v))) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨ha, hb, hab⟩; exact ⟨a, ha, b, ⟨hb, hab.symm⟩, rfl⟩
            · rintro ⟨u, hu, v, ⟨hv, hvu⟩, hEq⟩
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact ⟨hu, hv, hvu.symm⟩
          rw [hoff, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_image (f := F) (g := fun v => (u, v)) (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
          · intro u _ v _ huv
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_image] at hp1 hp2
            obtain ⟨a, _, rfl⟩ := hp1
            obtain ⟨b, _, hEq⟩ := hp2
            exact huv (Prod.mk.inj hEq).1.symm
  rw [hexp]
  let A := T.offDiag.filter (fun p => p.1 < p.2)
  let B := T.offDiag.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB
    exact lt_asymm hpA.2 hpB.2
  have hunion : A ∪ B = T.offDiag := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
      · left; exact ⟨h, hlt⟩
      · right; exact ⟨h, hgt⟩
  have hB : ∑ p ∈ B, F p = ∑ p ∈ A, F p.swap := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p _; simp
  rw [← hunion, Finset.sum_union hdisj, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [A, Finset.mem_filter, Finset.mem_offDiag, T, Finset.mem_univ, true_and] at hp
  simp only [F, Prod.fst_swap, Prod.snd_swap]
  rw [Finset.insert_comm p.1 p.2 S, ← add_mul]
  rw [ksign_swap S hp.1.2.2 hp.1.1 hp.1.2.1, zero_mul]

private def HasNonzeroQHom {n : ℕ} (K : Type) [Field K]
    (M : Exponent n → Prop) (a : Exponent n) (i : ℕ) : Prop :=
  ∃ z : Support n → K, IsKoszulChain M a i z ∧
    (∀ S, M (subVec a S) → boundary z S = 0) ∧
    ¬ ∃ w : Support n → K, IsKoszulChain M a (i + 1) w ∧
      (∀ S, M (subVec a S) → boundary w S = z S)

private def QRegLe {n : ℕ} (K : Type) [Field K]
    (M : Exponent n → Prop) (r : ℤ) : Prop :=
  ∀ (a : Exponent n) (i : ℕ), HasNonzeroQHom K M a i →
    ((∑ u : Fin n, a u : ℕ) : ℤ) - (i : ℤ) ≤ r

private lemma hasNonzeroQHom_iff_ideal {n : ℕ} (K : Type) [Field K]
    {I : Exponent n → Prop} (hI : IsMonomialIdeal I) (a : Exponent n) (i : ℕ) :
    HasNonzeroQHom K I a i ↔ HasNonzeroKoszulHomology K I a i := by
  have hb0 : ∀ (j : ℕ) (f : Support n → K), IsKoszulChain I a j f →
      ∀ S, ¬ I (subVec a S) → boundary f S = 0 := by
    intro j f hf S hS
    refine Finset.sum_eq_zero fun u _ => ?_
    have hfz : f (insert u S) = 0 := by
      by_contra hne
      exact hS (hI _ _ (subVec_insert_le a u S) (hf _ hne).2.2)
    rw [hfz, mul_zero]
  constructor
  · rintro ⟨z, hz, hcyc, hnb⟩
    refine ⟨z, hz, ?_, ?_⟩
    · intro S
      by_cases hS : I (subVec a S)
      · exact hcyc S hS
      · exact hb0 i z hz S hS
    · rintro ⟨w, hw, hbw⟩
      exact hnb ⟨w, hw, fun S _ => hbw S⟩
  · rintro ⟨z, hz, hcyc, hnb⟩
    refine ⟨z, hz, fun S _ => hcyc S, ?_⟩
    rintro ⟨w, hw, hbw⟩
    refine hnb ⟨w, hw, fun S => ?_⟩
    by_cases hS : I (subVec a S)
    · exact hbw S hS
    · rw [hb0 (i + 1) w hw S hS]
      by_contra hne
      exact hS (hz S (Ne.symm hne)).2.2

private lemma qRegLe_iff_ideal {n : ℕ} (K : Type) [Field K]
    {I : Exponent n → Prop} (hI : IsMonomialIdeal I) (r : ℤ) :
    QRegLe K I r ↔ RegularityAtMost K I r := by
  simp only [QRegLe, RegularityAtMost, hasNonzeroQHom_iff_ideal K hI]

private lemma isKoszulChain_zero {n : ℕ} {K : Type} [Field K]
    (M : Exponent n → Prop) (a : Exponent n) (i : ℕ) :
    IsKoszulChain M a i (fun _ : Support n => (0 : K)) :=
  fun _ h => absurd rfl h

private lemma isKoszulChain_add {n : ℕ} {K : Type} [Field K]
    {M : Exponent n → Prop} {a : Exponent n} {i : ℕ} {z₁ z₂ : Support n → K}
    (h1 : IsKoszulChain M a i z₁) (h2 : IsKoszulChain M a i z₂) :
    IsKoszulChain M a i (fun S => z₁ S + z₂ S) := by
  intro S hne
  dsimp only at hne
  by_cases h : z₁ S = 0
  · rw [h, zero_add] at hne; exact h2 S hne
  · exact h1 S h

private lemma isKoszulChain_sub {n : ℕ} {K : Type} [Field K]
    {M : Exponent n → Prop} {a : Exponent n} {i : ℕ} {z₁ z₂ : Support n → K}
    (h1 : IsKoszulChain M a i z₁) (h2 : IsKoszulChain M a i z₂) :
    IsKoszulChain M a i (fun S => z₁ S - z₂ S) := by
  intro S hne
  dsimp only at hne
  by_cases h : z₁ S = 0
  · rw [h, zero_sub, neg_ne_zero] at hne; exact h2 S hne
  · exact h1 S h

private lemma isKoszulChain_mono {n : ℕ} {K : Type} [Field K]
    {M₁ M₂ : Exponent n → Prop} (h : ∀ x, M₁ x → M₂ x)
    {a : Exponent n} {i : ℕ} {z : Support n → K} (hz : IsKoszulChain M₁ a i z) :
    IsKoszulChain M₂ a i z :=
  fun S hne => let ⟨h1, h2, h3⟩ := hz S hne; ⟨h1, h2, h _ h3⟩

private noncomputable def qboundary {n : ℕ} {K : Type} [Field K]
    (M : Exponent n → Prop) (a : Exponent n) (z : Support n → K) (S : Support n) : K := by
  classical
  exact if M (subVec a S) then boundary z S else 0

private lemma isKoszulChain_qboundary {n : ℕ} {K : Type} [Field K]
    {M : Exponent n → Prop} {a : Exponent n} {i : ℕ} {w : Support n → K}
    (hw : IsKoszulChain M a (i + 1) w) :
    IsKoszulChain M a i (qboundary M a w) := by
  classical
  intro S hne
  simp only [qboundary] at hne
  split_ifs at hne with hMS
  · simp only [boundary] at hne
    obtain ⟨u, hu, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hwu : w (insert u S) ≠ 0 := right_ne_zero_of_mul hterm
    have ⟨hcard, hpos, _⟩ := hw (insert u S) hwu
    have huS : u ∉ S := (Finset.mem_filter.mp hu).2
    rw [Finset.card_insert_of_notMem huS] at hcard
    exact ⟨Nat.succ.inj hcard, fun v hv => hpos v (Finset.mem_insert_of_mem hv), hMS⟩
  · exact absurd rfl hne

private lemma boundary_qboundary_zero {n : ℕ} {K : Type} [Field K]
    {M : Exponent n → Prop} (hM : IsMonomialQuot M) {a : Exponent n} {i : ℕ}
    {w : Support n → K} (hw : IsKoszulChain M a i w) {S : Support n} (hMS : M (subVec a S)) :
    boundary (qboundary M a w) S = 0 := by
  classical
  have heq : boundary (qboundary M a w) S = boundary (boundary w) S := by
    refine Finset.sum_congr rfl fun u hu => ?_
    congr 1
    simp only [qboundary]
    split_ifs with hMu
    · rfl
    · symm
      refine Finset.sum_eq_zero fun v _ => ?_
      have hwv : w (insert v (insert u S)) = 0 := by
        by_contra hne
        have hMvu := (hw _ hne).2.2
        exact hMu (hM _ _ _ (subVec_insert_le a v (insert u S)) (subVec_insert_le a u S) hMvu hMS)
      rw [hwv, mul_zero]
  rw [heq, boundary_boundary]

private lemma boundary_sub_vanish_on_quot {n : ℕ} {K : Type} [Field K]
    {U M W : Exponent n → Prop}
    (hMW : ∀ x, W x → M x) (hdisj : ∀ x, ¬ (U x ∧ W x))
    (hU_up : ∀ x y, leVec x y → U x → M y → U y)
    {a : Exponent n} {i : ℕ} {z : Support n → K} (hz : IsKoszulChain U a i z)
    {S : Support n} (hWS : W (subVec a S)) :
    boundary z S = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  have hzu : z (insert u S) = 0 := by
    by_contra hne
    have hU := (hz _ hne).2.2
    exact hdisj _ ⟨hU_up _ _ (subVec_insert_le a u S) hU (hMW _ hWS), hWS⟩
  rw [hzu, mul_zero]

/-! Short exact sequence diagram chase for `0 → U → M → W → 0`. -/

private lemma ses_hom_M {n : ℕ} (K : Type) [Field K]
    {U M W : Exponent n → Prop} (hM : IsMonomialQuot M)
    (hcov : ∀ x, M x ↔ U x ∨ W x) (hdisj : ∀ x, ¬ (U x ∧ W x))
    (hU_up : ∀ x y, leVec x y → U x → M y → U y)
    {a : Exponent n} {i : ℕ} (h : HasNonzeroQHom K M a i) :
    HasNonzeroQHom K U a i ∨ HasNonzeroQHom K W a i := by
  classical
  have hMU : ∀ x, U x → M x := fun x hx => (hcov x).mpr (Or.inl hx)
  have hMW : ∀ x, W x → M x := fun x hx => (hcov x).mpr (Or.inr hx)
  obtain ⟨z, hz, hcyc, hnb⟩ := h
  let zW : Support n → K := fun S => if W (subVec a S) then z S else 0
  let zU : Support n → K := fun S => if U (subVec a S) then z S else 0
  have hzW : IsKoszulChain W a i zW := by
    intro S hne
    simp only [zW] at hne
    split_ifs at hne with hW
    · exact ⟨(hz S hne).1, (hz S hne).2.1, hW⟩
    · exact absurd rfl hne
  have hzU : IsKoszulChain U a i zU := by
    intro S hne
    simp only [zU] at hne
    split_ifs at hne with hU
    · exact ⟨(hz S hne).1, (hz S hne).2.1, hU⟩
    · exact absurd rfl hne
  have hz_split : ∀ S, z S = zU S + zW S := by
    intro S
    by_cases hM_S : M (subVec a S)
    · rcases (hcov _).mp hM_S with hU | hW
      · have hnotW : ¬ W (subVec a S) := fun h => hdisj _ ⟨hU, h⟩
        simp [zU, zW, hU, hnotW]
      · have hnotU : ¬ U (subVec a S) := fun h => hdisj _ ⟨h, hW⟩
        simp [zU, zW, hW, hnotU]
    · have h0 : z S = 0 := by by_contra hne; exact hM_S (hz S hne).2.2
      have hnotU : ¬ U (subVec a S) := fun h => hM_S (hMU _ h)
      have hnotW : ¬ W (subVec a S) := fun h => hM_S (hMW _ h)
      simp [zU, zW, h0, hnotU, hnotW]
  have hcycW : ∀ S, W (subVec a S) → boundary zW S = 0 := by
    intro S hWS
    have hb : boundary z S = boundary zU S + boundary zW S := by
      have : z = fun T => zU T + zW T := funext hz_split
      rw [this, boundary_add]
    have hbU : boundary zU S = 0 := boundary_sub_vanish_on_quot hMW hdisj hU_up hzU hWS
    have hbM : boundary z S = 0 := hcyc S (hMW _ hWS)
    rw [hbM, hbU, zero_add] at hb
    exact hb.symm
  by_cases hW_bd : ∃ wW : Support n → K, IsKoszulChain W a (i + 1) wW ∧
      (∀ S, W (subVec a S) → boundary wW S = zW S)
  · left
    obtain ⟨wW, hwW, hbwW⟩ := hW_bd
    have hwW_M : IsKoszulChain M a (i + 1) wW := isKoszulChain_mono hMW hwW
    let z' : Support n → K := fun S => z S - qboundary M a wW S
    have hz'_U : IsKoszulChain U a i z' := by
      intro S hne
      have hq := isKoszulChain_qboundary hwW_M
      have hM_chain := isKoszulChain_sub hz hq S hne
      refine ⟨hM_chain.1, hM_chain.2.1, ?_⟩
      rcases (hcov _).mp hM_chain.2.2 with hU | hW
      · exact hU
      · exfalso
        change W (subVec a S) at hW
        apply hne
        simp only [z', qboundary, if_pos (hMW _ hW), hbwW S hW, zW, if_pos hW, sub_self]
    have hcyc' : ∀ S, U (subVec a S) → boundary z' S = 0 := by
      intro S hUS
      have hMS := hMU _ hUS
      change boundary (fun T => z T - qboundary M a wW T) S = 0
      rw [boundary_sub, hcyc S hMS, boundary_qboundary_zero hM hwW_M hMS, sub_self]
    refine ⟨z', hz'_U, hcyc', ?_⟩
    rintro ⟨wU, hwU, hbwU⟩
    refine hnb ⟨fun S => wU S + wW S, isKoszulChain_add (isKoszulChain_mono hMU hwU) hwW_M, ?_⟩
    intro S hMS
    rw [boundary_add]
    rcases (hcov _).mp hMS with hU | hW
    · rw [hbwU S hU]
      simp only [z', qboundary, if_pos hMS]
      ring
    · rw [boundary_sub_vanish_on_quot hMW hdisj hU_up hwU hW, zero_add, hbwW S hW]
      have hnotU : ¬ U (subVec a S) := fun h => hdisj _ ⟨h, hW⟩
      rw [hz_split S]
      simp [zU, hnotU]
  · exact Or.inr ⟨zW, hzW, hcycW, hW_bd⟩

private lemma ses_hom_W {n : ℕ} (K : Type) [Field K]
    {U M W : Exponent n → Prop} (hM : IsMonomialQuot M)
    (hcov : ∀ x, M x ↔ U x ∨ W x) (hdisj : ∀ x, ¬ (U x ∧ W x))
    (hU_up : ∀ x y, leVec x y → U x → M y → U y)
    {a : Exponent n} {i : ℕ} (h : HasNonzeroQHom K W a i) :
    HasNonzeroQHom K M a i ∨ (0 < i ∧ HasNonzeroQHom K U a (i - 1)) := by
  classical
  have hMU : ∀ x, U x → M x := fun x hx => (hcov x).mpr (Or.inl hx)
  have hMW : ∀ x, W x → M x := fun x hx => (hcov x).mpr (Or.inr hx)
  obtain ⟨zW, hzW, hcycW, hnbW⟩ := h
  have hzW_M : IsKoszulChain M a i zW := isKoszulChain_mono hMW hzW
  let δ : Support n → K := fun S => if U (subVec a S) then boundary zW S else 0
  have hδ_eq_qb : ∀ S, δ S = qboundary M a zW S := by
    intro S
    simp only [δ, qboundary]
    by_cases hU : U (subVec a S)
    · simp [hU, hMU _ hU]
    · by_cases hM_S : M (subVec a S)
      · have hW : W (subVec a S) := ((hcov _).mp hM_S).resolve_left hU
        simp [hU, hM_S, hcycW S hW]
      · simp [hU, hM_S]
  by_cases hδ0 : ∀ S, δ S = 0
  · left
    refine ⟨zW, hzW_M, ?_, ?_⟩
    · intro S hMS
      rcases (hcov _).mp hMS with hU | hW
      · have := hδ0 S; simp [δ, hU] at this; exact this
      · exact hcycW S hW
    · rintro ⟨w, hw, hbw⟩
      let wW : Support n → K := fun S => if W (subVec a S) then w S else 0
      let wU : Support n → K := fun S => if U (subVec a S) then w S else 0
      have hwW : IsKoszulChain W a (i + 1) wW := by
        intro S hne; simp only [wW] at hne; split_ifs at hne with hW
        · exact ⟨(hw S hne).1, (hw S hne).2.1, hW⟩
        · exact absurd rfl hne
      have hwU : IsKoszulChain U a (i + 1) wU := by
        intro S hne; simp only [wU] at hne; split_ifs at hne with hU
        · exact ⟨(hw S hne).1, (hw S hne).2.1, hU⟩
        · exact absurd rfl hne
      have hw_split : w = fun S => wU S + wW S := by
        funext S
        by_cases hM_S : M (subVec a S)
        · rcases (hcov _).mp hM_S with hU | hW
          · have hnotW : ¬ W (subVec a S) := fun h => hdisj _ ⟨hU, h⟩
            simp [wU, wW, hU, hnotW]
          · have hnotU : ¬ U (subVec a S) := fun h => hdisj _ ⟨h, hW⟩
            simp [wU, wW, hW, hnotU]
        · have h0 : w S = 0 := by by_contra hne; exact hM_S (hw S hne).2.2
          simp [wU, wW, h0]
      refine hnbW ⟨wW, hwW, fun S hWS => ?_⟩
      have hb := hbw S (hMW _ hWS)
      rw [hw_split, boundary_add, boundary_sub_vanish_on_quot hMW hdisj hU_up hwU hWS, zero_add] at hb
      exact hb
  · push Not at hδ0
    obtain ⟨S₀, hδ_ne⟩ := hδ0
    have hi_pos : 0 < i := by
      simp only [δ] at hδ_ne
      split_ifs at hδ_ne with hU
      · obtain ⟨u, hu, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ_ne
        have hzu := (hzW _ (right_ne_zero_of_mul hterm)).1
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hu).2] at hzu
        omega
      · exact absurd rfl hδ_ne
    have hi_eq : (i - 1) + 1 = i := by omega
    have hδ_chain : IsKoszulChain U a (i - 1) δ := by
      intro S hne
      simp only [δ] at hne
      split_ifs at hne with hU
      · obtain ⟨u, hu, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have ⟨hc, hp, _⟩ := hzW _ (right_ne_zero_of_mul hterm)
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hu).2] at hc
        exact ⟨by omega, fun v hv => hp v (Finset.mem_insert_of_mem hv), hU⟩
      · exact absurd rfl hne
    have hδ_cyc : ∀ S, U (subVec a S) → boundary δ S = 0 := by
      intro S hUS
      have : δ = qboundary M a zW := funext hδ_eq_qb
      rw [this]
      exact boundary_qboundary_zero hM hzW_M (hMU _ hUS)
    by_cases hδ_bd : ∃ wU : Support n → K, IsKoszulChain U a ((i - 1) + 1) wU ∧
        (∀ S, U (subVec a S) → boundary wU S = δ S)
    · left
      obtain ⟨wU, hwU, hbwU⟩ := hδ_bd
      rw [hi_eq] at hwU
      let z' : Support n → K := fun S => zW S - wU S
      have hz' : IsKoszulChain M a i z' := isKoszulChain_sub hzW_M (isKoszulChain_mono hMU hwU)
      have hcyc' : ∀ S, M (subVec a S) → boundary z' S = 0 := by
        intro S hMS
        change boundary (fun T => zW T - wU T) S = 0
        rw [boundary_sub]
        rcases (hcov _).mp hMS with hU | hW
        · rw [hbwU S hU]; simp [δ, hU]
        · rw [hcycW S hW, boundary_sub_vanish_on_quot hMW hdisj hU_up hwU hW, sub_self]
      refine ⟨z', hz', hcyc', ?_⟩
      rintro ⟨w, hw, hbw⟩
      let wW : Support n → K := fun S => if W (subVec a S) then w S else 0
      let wU2 : Support n → K := fun S => if U (subVec a S) then w S else 0
      have hwW : IsKoszulChain W a (i + 1) wW := by
        intro S hne; simp only [wW] at hne; split_ifs at hne with hW
        · exact ⟨(hw S hne).1, (hw S hne).2.1, hW⟩
        · exact absurd rfl hne
      have hwU2 : IsKoszulChain U a (i + 1) wU2 := by
        intro S hne; simp only [wU2] at hne; split_ifs at hne with hU
        · exact ⟨(hw S hne).1, (hw S hne).2.1, hU⟩
        · exact absurd rfl hne
      have hw_split : w = fun S => wU2 S + wW S := by
        funext S
        by_cases hM_S : M (subVec a S)
        · rcases (hcov _).mp hM_S with hU | hW
          · have hnotW : ¬ W (subVec a S) := fun h => hdisj _ ⟨hU, h⟩
            simp [wU2, wW, hU, hnotW]
          · have hnotU : ¬ U (subVec a S) := fun h => hdisj _ ⟨h, hW⟩
            simp [wU2, wW, hW, hnotU]
        · have h0 : w S = 0 := by by_contra hne; exact hM_S (hw S hne).2.2
          simp [wU2, wW, h0]
      refine hnbW ⟨wW, hwW, fun S hWS => ?_⟩
      have hb := hbw S (hMW _ hWS)
      rw [hw_split, boundary_add, boundary_sub_vanish_on_quot hMW hdisj hU_up hwU2 hWS, zero_add] at hb
      have hwU0 : wU S = 0 := by by_contra hne; exact hdisj _ ⟨(hwU S hne).2.2, hWS⟩
      simpa [z', hwU0] using hb
    · exact Or.inr ⟨hi_pos, δ, hδ_chain, hδ_cyc, hδ_bd⟩

private lemma ses_hom_U {n : ℕ} (K : Type) [Field K]
    {U M W : Exponent n → Prop} (hM : IsMonomialQuot M)
    (hcov : ∀ x, M x ↔ U x ∨ W x) (hdisj : ∀ x, ¬ (U x ∧ W x))
    (hU_up : ∀ x y, leVec x y → U x → M y → U y)
    {a : Exponent n} {i : ℕ} (h : HasNonzeroQHom K U a i) :
    HasNonzeroQHom K M a i ∨ HasNonzeroQHom K W a (i + 1) := by
  classical
  have hMU : ∀ x, U x → M x := fun x hx => (hcov x).mpr (Or.inl hx)
  have hMW : ∀ x, W x → M x := fun x hx => (hcov x).mpr (Or.inr hx)
  obtain ⟨zU, hzU, hcycU, hnbU⟩ := h
  have hzU_M : IsKoszulChain M a i zU := isKoszulChain_mono hMU hzU
  have hcycM : ∀ S, M (subVec a S) → boundary zU S = 0 := by
    intro S hMS
    rcases (hcov _).mp hMS with hU | hW
    · exact hcycU S hU
    · exact boundary_sub_vanish_on_quot hMW hdisj hU_up hzU hW
  by_cases hM_bd : ∃ w : Support n → K, IsKoszulChain M a (i + 1) w ∧
      (∀ S, M (subVec a S) → boundary w S = zU S)
  · right
    obtain ⟨w, hw, hbw⟩ := hM_bd
    let wW : Support n → K := fun S => if W (subVec a S) then w S else 0
    let wU : Support n → K := fun S => if U (subVec a S) then w S else 0
    have hwW : IsKoszulChain W a (i + 1) wW := by
      intro S hne; simp only [wW] at hne; split_ifs at hne with hW
      · exact ⟨(hw S hne).1, (hw S hne).2.1, hW⟩
      · exact absurd rfl hne
    have hwU : IsKoszulChain U a (i + 1) wU := by
      intro S hne; simp only [wU] at hne; split_ifs at hne with hU
      · exact ⟨(hw S hne).1, (hw S hne).2.1, hU⟩
      · exact absurd rfl hne
    have hw_split : w = fun S => wU S + wW S := by
      funext S
      by_cases hM_S : M (subVec a S)
      · rcases (hcov _).mp hM_S with hU | hW
        · have hnotW : ¬ W (subVec a S) := fun h => hdisj _ ⟨hU, h⟩
          simp [wU, wW, hU, hnotW]
        · have hnotU : ¬ U (subVec a S) := fun h => hdisj _ ⟨h, hW⟩
          simp [wU, wW, hW, hnotU]
      · have h0 : w S = 0 := by by_contra hne; exact hM_S (hw S hne).2.2
        simp [wU, wW, h0]
    have hcycW : ∀ S, W (subVec a S) → boundary wW S = 0 := by
      intro S hWS
      have hb := hbw S (hMW _ hWS)
      rw [hw_split, boundary_add, boundary_sub_vanish_on_quot hMW hdisj hU_up hwU hWS, zero_add] at hb
      have hz0 : zU S = 0 := by by_contra hne; exact hdisj _ ⟨(hzU S hne).2.2, hWS⟩
      rw [hb, hz0]
    refine ⟨wW, hwW, hcycW, ?_⟩
    rintro ⟨vW, hvW, hbvW⟩
    have hvW_M : IsKoszulChain M a (i + 2) vW := isKoszulChain_mono hMW hvW
    let w' : Support n → K := fun S => w S - qboundary M a vW S
    have hw'_U : IsKoszulChain U a (i + 1) w' := by
      intro S hne
      have hq := isKoszulChain_qboundary hvW_M
      have hM_c := isKoszulChain_sub hw hq S hne
      refine ⟨hM_c.1, hM_c.2.1, ?_⟩
      rcases (hcov _).mp hM_c.2.2 with hU | hW
      · exact hU
      · exfalso
        change W (subVec a S) at hW
        apply hne
        simp only [w', qboundary, if_pos (hMW _ hW), hbvW S hW, wW, if_pos hW, sub_self]
    refine hnbU ⟨w', hw'_U, fun S hUS => ?_⟩
    have hMS := hMU _ hUS
    change boundary (fun T => w T - qboundary M a vW T) S = zU S
    rw [boundary_sub, hbw S hMS, boundary_qboundary_zero hM hvW_M hMS, sub_zero]
  · exact Or.inl ⟨zU, hzU_M, hcycM, hM_bd⟩

private lemma qreg_extension {n : ℕ} (K : Type) [Field K]
    {U M W : Exponent n → Prop} (hM : IsMonomialQuot M)
    (hcov : ∀ x, M x ↔ U x ∨ W x) (hdisj : ∀ x, ¬ (U x ∧ W x))
    (hU_up : ∀ x y, leVec x y → U x → M y → U y) {r : ℤ}
    (hU : QRegLe K U r) (hW : QRegLe K W r) : QRegLe K M r := by
  intro a i h
  rcases ses_hom_M K hM hcov hdisj hU_up h with h1 | h2
  · exact hU a i h1
  · exact hW a i h2

private lemma qreg_quotient {n : ℕ} (K : Type) [Field K]
    {U M W : Exponent n → Prop} (hM : IsMonomialQuot M)
    (hcov : ∀ x, M x ↔ U x ∨ W x) (hdisj : ∀ x, ¬ (U x ∧ W x))
    (hU_up : ∀ x y, leVec x y → U x → M y → U y) {r : ℤ}
    (hM_reg : QRegLe K M r) (hU_reg : QRegLe K U (r + 1)) : QRegLe K W r := by
  intro a i h
  rcases ses_hom_W K hM hcov hdisj hU_up h with h1 | ⟨hi_pos, h2⟩
  · exact hM_reg a i h1
  · have hle := hU_reg a (i - 1) h2
    have hi_cast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    linarith

private lemma qreg_sub {n : ℕ} (K : Type) [Field K]
    {U M W : Exponent n → Prop} (hM : IsMonomialQuot M)
    (hcov : ∀ x, M x ↔ U x ∨ W x) (hdisj : ∀ x, ¬ (U x ∧ W x))
    (hU_up : ∀ x y, leVec x y → U x → M y → U y) {r : ℤ}
    (hM_reg : QRegLe K M r) (hW_reg : QRegLe K W (r - 1)) : QRegLe K U r := by
  intro a i h
  rcases ses_hom_U K hM hcov hdisj hU_up h with h1 | h2
  · exact hM_reg a i h1
  · have hle := hW_reg a (i + 1) h2
    rw [Nat.cast_add, Nat.cast_one] at hle
    linarith

/-! Contracting homotopy for the ambient polynomial ring `S` (`M = True`). -/

private lemma ambient_qhom_zero {n : ℕ} (K : Type) [Field K]
    (a : Exponent n) (i : ℕ) (h : HasNonzeroQHom K (fun _ => True) a i) :
    (∀ u, a u = 0) ∧ i = 0 := by
  classical
  obtain ⟨z, hz, hcyc, hnb⟩ := h
  by_cases ha : ∀ u, a u = 0
  · refine ⟨ha, ?_⟩
    by_contra hi
    have hz0 : ∀ S, z S = 0 := by
      intro S
      by_contra hne
      have ⟨hcard, hpos, _⟩ := hz S hne
      have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hneS
      have := hpos u hu
      have := ha u
      omega
    exact hnb ⟨fun _ => 0, isKoszulChain_zero _ _ _, fun S _ => by rw [boundary_zero, hz0 S]⟩
  · exfalso
    push Not at ha
    obtain ⟨v, hv⟩ := ha
    have hv_pos : 0 < a v := Nat.pos_of_ne_zero hv
    let w : Support n → K := fun T =>
      if v ∈ T then ksign (T.erase v) v * z (T.erase v) else 0
    have hw : IsKoszulChain (fun _ => True) a (i + 1) w := by
      intro T hne
      simp only [w] at hne
      split_ifs at hne with hvT
      · have hze : z (T.erase v) ≠ 0 := right_ne_zero_of_mul hne
        have ⟨hc, hp, _⟩ := hz (T.erase v) hze
        refine ⟨?_, ?_, trivial⟩
        · have := Finset.card_erase_add_one hvT; omega
        · intro u hu
          by_cases huv : u = v
          · subst huv; exact hv_pos
          · exact hp u (Finset.mem_erase.mpr ⟨huv, hu⟩)
      · exact absurd rfl hne
    refine hnb ⟨w, hw, fun S _ => ?_⟩
    by_cases hvS : v ∈ S
    · have h1 : boundary w S =
          ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
            ksign S u * (ksign ((insert u S).erase v) v * z ((insert u S).erase v)) := by
        rw [boundary_eq_ksign]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [w, if_pos (Finset.mem_insert_of_mem hvS)]
      have h2 : boundary z (S.erase v) = 0 := hcyc (S.erase v) trivial
      have hfilt : Finset.univ.filter (fun u => u ∉ S.erase v) =
          insert v (Finset.univ.filter (fun u => u ∉ S)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, not_and]
        by_cases huv : u = v
        · subst huv; simp [hvS]
        · simp [huv]
      have hv_not : v ∉ Finset.univ.filter (fun u => u ∉ S) := by simp [hvS]
      rw [boundary_eq_ksign, hfilt, Finset.sum_insert hv_not, Finset.insert_erase hvS] at h2
      have hrest : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
          ksign S u * (ksign ((insert u S).erase v) v * z ((insert u S).erase v)) =
          - ksign (S.erase v) v *
            ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
              ksign (S.erase v) u * z (insert u (S.erase v)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have huS : u ∉ S := (Finset.mem_filter.mp hu).2
        have huv : u ≠ v := fun h => huS (h ▸ hvS)
        have her : (insert u S).erase v = insert u (S.erase v) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert]
          by_cases hxu : x = u <;> simp [hxu, huv]
        rw [her]
        have hswap := ksign_swap (K := K) (S.erase v) huv
          (fun h => huS (Finset.mem_of_mem_erase h)) (Finset.notMem_erase v S)
        rw [Finset.insert_erase hvS] at hswap
        have hrel : ksign (K := K) (S.erase v) v * ksign S u =
            -(ksign (S.erase v) u * ksign (insert u (S.erase v)) v) := by
          linear_combination hswap
        have hks : ksign (K := K) S u * ksign (insert u (S.erase v)) v =
            -(ksign (S.erase v) v * ksign (S.erase v) u) := by
          have h1' := congrArg (fun t => ksign (K := K) (S.erase v) v * t) hrel
          have hs' := ksign_mul_self (K := K) (S.erase v) v
          have h2' : ksign (K := K) S u =
              -(ksign (S.erase v) v * ksign (S.erase v) u * ksign (insert u (S.erase v)) v) := by
            linear_combination h1' - ksign S u * hs'
          have hs3' := ksign_mul_self (K := K) (insert u (S.erase v)) v
          linear_combination ksign (insert u (S.erase v)) v * h2' -
            ksign (S.erase v) v * ksign (S.erase v) u * hs3'
        rw [← mul_assoc, hks]
        ring
      rw [h1, hrest]
      have hs' := ksign_mul_self (K := K) (S.erase v) v
      have hsum_eq : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
          ksign (S.erase v) u * z (insert u (S.erase v)) = -(ksign (S.erase v) v * z S) := by
        linear_combination h2
      rw [hsum_eq]
      linear_combination z S * hs'
    · have h1 : boundary w S = ksign S v * w (insert v S) := by
        rw [boundary_eq_ksign, Finset.sum_eq_single v]
        · intro u hu huv
          have hnotv : v ∉ insert u S := by simp [hvS, huv.symm]
          simp [w, hnotv]
        · intro hv_not; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS⟩) hv_not
      rw [h1]
      simp only [w, if_pos (Finset.mem_insert_self v S), Finset.erase_insert hvS]
      rw [← mul_assoc, ksign_mul_self, one_mul]

private lemma qreg_ambient {n : ℕ} (K : Type) [Field K] : QRegLe (n := n) K (fun _ => True) 0 := by
  intro a i h
  obtain ⟨ha, rfl⟩ := ambient_qhom_zero K a i h
  simp [ha]

private lemma qreg_ideal_iff_quot {n : ℕ} (K : Type) [Field K]
    {I : Exponent n → Prop} (hI : IsMonomialIdeal I) {r : ℤ} (hr : 1 ≤ r) :
    QRegLe K I r ↔ QRegLe K (fun a => ¬ I a) (r - 1) := by
  have hM : IsMonomialQuot (n := n) (fun _ => True) := fun _ _ _ _ _ _ _ => trivial
  have hcov : ∀ x : Exponent n, True ↔ I x ∨ ¬ I x := fun x => by simp [em]
  have hdisj : ∀ x : Exponent n, ¬ (I x ∧ ¬ I x) := fun _ h => h.2 h.1
  have hU_up : ∀ x y : Exponent n, leVec x y → I x → True → I y := fun x y hxy hx _ => hI x y hxy hx
  constructor
  · intro hreg
    have hM_reg : QRegLe (n := n) K (fun _ => True) (r - 1) := fun a i h =>
      le_trans (qreg_ambient K a i h) (by omega)
    exact qreg_quotient K hM hcov hdisj hU_up hM_reg (by simpa using hreg)
  · intro hqreg
    have hM_reg : QRegLe (n := n) K (fun _ => True) r := fun a i h =>
      le_trans (qreg_ambient K a i h) (by omega)
    exact qreg_sub K hM hcov hdisj hU_up hM_reg hqreg

/-! Direct sum & filtration regularity bounds. -/

private lemma qreg_empty {n : ℕ} (K : Type) [Field K] (r : ℤ) :
    QRegLe (n := n) K (fun _ => False) r := by
  intro a i ⟨z, hz, _, hnb⟩
  exfalso
  refine hnb ⟨fun _ => 0, isKoszulChain_zero _ _ _, fun _ h => False.elim h⟩

private lemma qreg_mono_r {n : ℕ} (K : Type) [Field K] {M : Exponent n → Prop} {r₁ r₂ : ℤ}
    (h : QRegLe K M r₁) (hle : r₁ ≤ r₂) : QRegLe K M r₂ :=
  fun a i hhom => le_trans (h a i hhom) hle

private lemma qreg_iff_eq {n : ℕ} (K : Type) [Field K] {M₁ M₂ : Exponent n → Prop}
    (heq : ∀ a, M₁ a ↔ M₂ a) (r : ℤ) : QRegLe K M₁ r ↔ QRegLe K M₂ r := by
  have : M₁ = M₂ := funext fun a => propext (heq a)
  rw [this]

/-! Direct sum of disconnected pieces (no single variable step crosses pieces). -/

private lemma qreg_disjoint_pieces {n : ℕ} (K : Type) [Field K] {ι : Type*}
    {M : Exponent n → Prop} {P : ι → Exponent n → Prop}
    (hcov : ∀ a, M a → ∃ t, P t a)
    (hsub : ∀ t a, P t a → M a)
    (hdisj : ∀ t₁ t₂ a, P t₁ a → P t₂ a → t₁ = t₂)
    (_hsep : ∀ t a b, leVec a b → P t a → M b → P t b)
    (hsep' : ∀ t a b, leVec a b → M a → P t b → P t a)
    {r : ℤ} (hP : ∀ t, QRegLe K (P t) r) : QRegLe K M r := by
  classical
  intro a i ⟨z, hz, hcyc, hnb⟩
  have hne_S : ∃ S, z S ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnb ⟨fun _ => 0, isKoszulChain_zero _ _ _, fun S _ => by rw [boundary_zero, hall S]⟩
  obtain ⟨S₀, hS₀⟩ := hne_S
  -- Actually z could span multiple pieces! Restrict z to each piece t; at least one is non-bounding!
  have hex : ∃ t, HasNonzeroQHom K (P t) a i := by
    by_contra hall
    push Not at hall
    -- For every t, z restricted to P t is a cycle in P t, hence a boundary w_t in P t.
    have hpiece : ∀ t, ∃ w : Support n → K, IsKoszulChain (P t) a (i + 1) w ∧
        (∀ S, P t (subVec a S) → boundary w S = z S) := by
      intro t
      let zt : Support n → K := fun S => if P t (subVec a S) then z S else 0
      have hzt : IsKoszulChain (P t) a i zt := by
        intro S hne; simp only [zt] at hne; split_ifs at hne with hPt
        · exact ⟨(hz S hne).1, (hz S hne).2.1, hPt⟩
        · exact absurd rfl hne
      have hcyct : ∀ S, P t (subVec a S) → boundary zt S = 0 := by
        intro S hPtS
        have heq : boundary zt S = boundary z S := by
          refine Finset.sum_congr rfl fun u _ => ?_
          congr 1
          simp only [zt]
          split_ifs with hPu
          · rfl
          · symm
            by_contra hne
            exact hPu (hsep' t _ _ (subVec_insert_le a u S) (hz _ hne).2.2 hPtS)
        rw [heq, hcyc S (hsub t _ hPtS)]
      have hnot := hall t
      simp only [HasNonzeroQHom] at hnot
      push Not at hnot
      obtain ⟨w, hw, hbw⟩ := hnot zt hzt hcyct
      refine ⟨w, hw, fun S hPtS => ?_⟩
      simpa [zt, hPtS] using hbw S hPtS
    choose wt hwt hbwt using hpiece
    let w : Support n → K := fun S =>
      if h : M (subVec a S) then wt (Classical.choose (hcov _ h)) S else 0
    have hw : IsKoszulChain M a (i + 1) w := by
      intro S hne
      simp only [w] at hne
      split_ifs at hne with hMS
      · let t := Classical.choose (hcov _ hMS)
        exact isKoszulChain_mono (hsub t) (hwt t) S hne
      · exact absurd rfl hne
    refine hnb ⟨w, hw, fun S hMS => ?_⟩
    let t := Classical.choose (hcov _ hMS)
    have hPtS : P t (subVec a S) := Classical.choose_spec (hcov _ hMS)
    have heq : boundary w S = boundary (wt t) S := by
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      simp only [w]
      split_ifs with hMu
      · let t' := Classical.choose (hcov _ hMu)
        have hPt'u : P t' (subVec a (insert u S)) := Classical.choose_spec (hcov _ hMu)
        have hPtu : P t (subVec a (insert u S)) := hsep' t _ _ (subVec_insert_le a u S) hMu hPtS
        have htt' : Classical.choose (hcov _ hMu) = t := hdisj _ t _ hPt'u hPtu
        rw [htt']
      · symm
        by_contra hne
        exact hMu (hsub t _ (hwt t _ hne).2.2)
    rw [heq, hbwt t S hPtS]
  obtain ⟨t, ht⟩ := hex
  exact hP t a i ht

/-! Coordinate shift, fixed-coordinate restriction, Lemma 2.7, Mayer-Vietoris. -/

private lemma qreg_fix_coord {n : ℕ} (K : Type) [Field K]
    (v : Fin n) (c : ℕ) {M M' : Exponent n → Prop}
    (hM' : ∀ a, M' a ↔ a v = c ∧ M (fun u => if u = v then 0 else a u))
    {r : ℤ} (hreg : QRegLe K M r) :
    QRegLe K M' (r + (c : ℤ)) := by
  classical
  intro a i ⟨z, hz, hcyc, hnb⟩
  let a' : Exponent n := fun u => if u = v then 0 else a u
  have hsum_a : (∑ u : Fin n, a u) = (∑ u : Fin n, a' u) + a v := by
    have hv_mem : v ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ v
    rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ a' hv_mem]
    have hrest : ∑ u ∈ Finset.univ.erase v, a u = ∑ u ∈ Finset.univ.erase v, a' u :=
      Finset.sum_congr rfl fun u hu => by simp [a', (Finset.mem_erase.mp hu).1]
    simp only [a', if_pos rfl, zero_add, hrest, add_comm]
  have hne : ∃ S, z S ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnb ⟨fun _ => 0, isKoszulChain_zero _ _ _, fun S _ => by rw [boundary_zero, hall S]⟩
  obtain ⟨S₀, hS₀⟩ := hne
  have hsub_v : ∀ S, (subVec a S) v = a v - if v ∈ S then 1 else 0 := fun _ => rfl
  have hsub_eq : ∀ S, (fun u => if u = v then 0 else (subVec a S) u) = subVec a' (S.erase v) := by
    intro S; funext u
    by_cases huv : u = v
    · subst huv; simp [subVec, a']
    · simp [subVec, a', huv, Finset.mem_erase]
  have hav_cases : a v = c ∨ a v = c + 1 := by
    have h1 := ((hM' (subVec a S₀)).mp (hz S₀ hS₀).2.2).1
    have hpos := (hz S₀ hS₀).2.1
    rw [hsub_v] at h1
    by_cases hvS : v ∈ S₀
    · have := hpos v hvS; simp [hvS] at h1; right; omega
    · simp [hvS] at h1; left; omega
  rcases hav_cases with hav | hav
  · -- Case a v = c: every nonzero chain term has v ∉ S
    have hnotv : ∀ (j : ℕ) (f : Support n → K), IsKoszulChain M' a j f →
        ∀ S, f S ≠ 0 → v ∉ S := by
      intro j f hf S hne hvS
      have hpos := (hf S hne).2.1 v hvS
      have hc := ((hM' (subVec a S)).mp (hf S hne).2.2).1
      rw [hsub_v, hav, if_pos hvS] at hc
      omega
    have hz_a' : IsKoszulChain M a' i z := by
      intro S hne
      have hvS : v ∉ S := hnotv i z hz S hne
      have ⟨hcard, hpos, hMS⟩ := hz S hne
      refine ⟨hcard, ?_, ?_⟩
      · intro u hu
        have huv : u ≠ v := fun h => hvS (h ▸ hu)
        simpa [a', huv] using hpos u hu
      · have := ((hM' (subVec a S)).mp hMS).2
        rwa [hsub_eq, Finset.erase_eq_of_notMem hvS] at this
    have hcyc_a' : ∀ S, M (subVec a' S) → boundary z S = 0 := by
      intro S hMS
      by_cases hvS : v ∈ S
      · refine Finset.sum_eq_zero fun u _ => ?_
        have h0 : z (insert u S) = 0 := by
          by_contra hne
          exact hnotv i z hz _ hne (Finset.mem_insert_of_mem hvS)
        rw [h0, mul_zero]
      · apply hcyc S
        rw [hM', hsub_v, hsub_eq, hav, if_neg hvS, Nat.sub_zero, Finset.erase_eq_of_notMem hvS]
        exact ⟨rfl, hMS⟩
    have hnb_a' : ¬ ∃ w : Support n → K, IsKoszulChain M a' (i + 1) w ∧
        (∀ S, M (subVec a' S) → boundary w S = z S) := by
      rintro ⟨w, hw, hbw⟩
      have hw_notv : ∀ S, w S ≠ 0 → v ∉ S := by
        intro S hne hvS
        have := (hw S hne).2.1 v hvS
        simp [a'] at this
      have hw_M' : IsKoszulChain M' a (i + 1) w := by
        intro S hne
        have hvS : v ∉ S := hw_notv S hne
        have ⟨hcard, hpos, hMS⟩ := hw S hne
        refine ⟨hcard, ?_, ?_⟩
        · intro u hu
          have huv : u ≠ v := fun h => hvS (h ▸ hu)
          simpa [a', huv] using hpos u hu
        · change M' (subVec a S)
          rw [hM', hsub_v, hsub_eq, hav, if_neg hvS, Nat.sub_zero, Finset.erase_eq_of_notMem hvS]
          exact ⟨rfl, hMS⟩
      refine hnb ⟨w, hw_M', fun S hMS => ?_⟩
      by_cases hvS : v ∈ S
      · have hz0 : z S = 0 := by by_contra hne; exact hnotv i z hz S hne hvS
        rw [hz0]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hw0 : w (insert u S) = 0 := by
          by_contra hne; exact hw_notv _ hne (Finset.mem_insert_of_mem hvS)
        rw [hw0, mul_zero]
      · have hMa' : M (subVec a' S) := by
          have := ((hM' (subVec a S)).mp hMS).2
          rwa [hsub_eq, Finset.erase_eq_of_notMem hvS] at this
        exact hbw S hMa'
    have hle := hreg a' i ⟨z, hz_a', hcyc_a', hnb_a'⟩
    rw [hsum_a, hav, Nat.cast_add]
    linarith
  · -- Case a v = c + 1: every valid S has v ∈ S
    have hmemv : ∀ S, M' (subVec a S) → v ∈ S := by
      intro S hMS
      have hc := ((hM' (subVec a S)).mp hMS).1
      rw [hsub_v, hav] at hc
      by_contra hvS
      simp [hvS] at hc
    have hi_pos : 0 < i := by
      have hvS0 : v ∈ S₀ := hmemv S₀ (hz S₀ hS₀).2.2
      have hcard := (hz S₀ hS₀).1
      have := Finset.card_pos.mpr ⟨v, hvS0⟩
      omega
    have hi_eq : (i - 1) + 1 = i := by omega
    let z' : Support n → K := fun T => if v ∈ T then 0 else ksign T v * z (insert v T)
    have hz' : IsKoszulChain M a' (i - 1) z' := by
      intro T hne
      simp only [z'] at hne
      split_ifs at hne with hvT
      · exact absurd rfl hne
      · have hzv : z (insert v T) ≠ 0 := right_ne_zero_of_mul hne
        have ⟨hcard, hpos, hMS⟩ := hz (insert v T) hzv
        rw [Finset.card_insert_of_notMem hvT] at hcard
        refine ⟨by omega, ?_, ?_⟩
        · intro u hu
          have huv : u ≠ v := fun h => hvT (h ▸ hu)
          simpa [a', huv] using hpos u (Finset.mem_insert_of_mem hu)
        · have := ((hM' (subVec a (insert v T))).mp hMS).2
          rwa [hsub_eq, Finset.erase_insert hvT] at this
    have hcyc' : ∀ T, M (subVec a' T) → boundary z' T = 0 := by
      intro T hMT
      by_cases hvT : v ∈ T
      · refine Finset.sum_eq_zero fun u _ => ?_
        simp [z', Finset.mem_insert_of_mem hvT]
      · have hMvT : M' (subVec a (insert v T)) := by
          rw [hM', hsub_v, hsub_eq, hav, if_pos (Finset.mem_insert_self v T),
            Finset.erase_insert hvT]
          exact ⟨by omega, hMT⟩
        have hb0 : boundary z (insert v T) = 0 := hcyc (insert v T) hMvT
        have hrel : boundary z' T = - ksign T v * boundary z (insert v T) := by
          rw [boundary_eq_ksign, boundary_eq_ksign, Finset.mul_sum]
          have hfilt : Finset.univ.filter (fun u => u ∉ T) =
              insert v (Finset.univ.filter (fun u => u ∉ insert v T)) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
            by_cases huv : u = v
            · subst huv; simp [hvT]
            · simp [huv]
          have hv_not : v ∉ Finset.univ.filter (fun u => u ∉ insert v T) := by simp
          rw [hfilt, Finset.sum_insert hv_not]
          simp only [z', if_pos (Finset.mem_insert_self v T), mul_zero, zero_add]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu' := (Finset.mem_filter.mp hu).2
          have huv : u ≠ v := fun h => hu' (h ▸ Finset.mem_insert_self v T)
          have huT : u ∉ T := fun h => hu' (Finset.mem_insert_of_mem h)
          have hv_not_uT : v ∉ insert u T := by simp [hvT, huv.symm]
          simp only [if_neg hv_not_uT]
          have hswap := ksign_swap (K := K) T huv huT hvT
          rw [Finset.insert_comm v u T]
          have hs : ksign (K := K) T u * ksign (insert u T) v =
              - (ksign T v * ksign (insert v T) u) := by linear_combination hswap
          linear_combination z (insert u (insert v T)) * hs
        rw [hrel, hb0, mul_zero]
    have hnb' : ¬ ∃ w' : Support n → K, IsKoszulChain M a' ((i - 1) + 1) w' ∧
        (∀ T, M (subVec a' T) → boundary w' T = z' T) := by
      rintro ⟨w', hw', hbw'⟩
      rw [hi_eq] at hw'
      have hw'_notv : ∀ T, w' T ≠ 0 → v ∉ T := by
        intro T hne hvT
        have := (hw' T hne).2.1 v hvT
        simp [a'] at this
      let w : Support n → K := fun S =>
        if v ∈ S then - ksign (S.erase v) v * w' (S.erase v) else 0
      have hw : IsKoszulChain M' a (i + 1) w := by
        intro S hne
        simp only [w] at hne
        split_ifs at hne with hvS
        · have hwne : w' (S.erase v) ≠ 0 := right_ne_zero_of_mul hne
          have ⟨hcard, hpos, hMT⟩ := hw' (S.erase v) hwne
          refine ⟨?_, ?_, ?_⟩
          · have := Finset.card_erase_add_one hvS; omega
          · intro u hu
            by_cases huv : u = v
            · subst huv; omega
            · simpa [a', huv] using hpos u (Finset.mem_erase.mpr ⟨huv, hu⟩)
          · change M' (subVec a S)
            rw [hM', hsub_v, hsub_eq, hav, if_pos hvS]
            exact ⟨by omega, hMT⟩
        · exact absurd rfl hne
      refine hnb ⟨w, hw, fun S hMS => ?_⟩
      have hvS : v ∈ S := hmemv S hMS
      let T := S.erase v
      have hvT : v ∉ T := Finset.notMem_erase v S
      have hST : insert v T = S := Finset.insert_erase hvS
      have hMT : M (subVec a' T) := by
        have := ((hM' (subVec a S)).mp hMS).2
        rwa [hsub_eq] at this
      have hb' := hbw' T hMT
      have hrel : boundary w (insert v T) = ksign T v * boundary w' T := by
        rw [boundary_eq_ksign, boundary_eq_ksign, Finset.mul_sum]
        have hfilt : Finset.univ.filter (fun u => u ∉ T) =
            insert v (Finset.univ.filter (fun u => u ∉ insert v T)) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
          by_cases huv : u = v
          · subst huv; simp [hvT]
          · simp [huv]
        have hv_not : v ∉ Finset.univ.filter (fun u => u ∉ insert v T) := by simp
        rw [hfilt, Finset.sum_insert hv_not]
        have hw0 : w' (insert v T) = 0 := by
          by_contra hne; exact hw'_notv _ hne (Finset.mem_insert_self v T)
        rw [hw0, mul_zero, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := (Finset.mem_filter.mp hu).2
        have huv : u ≠ v := fun h => hu' (h ▸ Finset.mem_insert_self v T)
        have huT : u ∉ T := fun h => hu' (Finset.mem_insert_of_mem h)
        have hv_mem : v ∈ insert u (insert v T) := Finset.mem_insert_of_mem (Finset.mem_insert_self v T)
        have her : (insert u (insert v T)).erase v = insert u T := by
          rw [Finset.insert_comm u v T, Finset.erase_insert (by simp [hvT, huv.symm])]
        simp only [w, if_pos hv_mem, her]
        have hswap := ksign_swap (K := K) T huv huT hvT
        have hs : ksign (K := K) (insert v T) u * (-ksign (insert u T) v) =
            ksign T v * ksign T u := by
          have h1 : ksign (K := K) T v * ksign (insert v T) u =
              - (ksign T u * ksign (insert u T) v) := by linear_combination hswap
          have hs1 := ksign_mul_self (K := K) T v
          have hs2 := ksign_mul_self (K := K) (insert u T) v
          have h2 : ksign (K := K) (insert v T) u =
              - (ksign T v * ksign T u * ksign (insert u T) v) := by
            linear_combination ksign T v * h1 - ksign (insert v T) u * hs1
          linear_combination (-ksign (insert u T) v) * h2 + ksign T v * ksign T u * hs2
        linear_combination w' (insert u T) * hs
      rw [← hST, hrel, hb']
      simp only [z', if_neg hvT]
      rw [← mul_assoc, ksign_mul_self, one_mul]
    have hle := hreg a' (i - 1) ⟨z', hz', hcyc', hnb'⟩
    have hi_cast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    rw [hsum_a, hav, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith

private lemma qreg_fix_coords {n : ℕ} (K : Type) [Field K] :
    ∀ (D : Finset (Fin n)) (α : Exponent n) (M M' : Exponent n → Prop),
      (∀ a, M' a ↔ (∀ u ∈ D, a u = α u) ∧ M (fun u => if u ∈ D then 0 else a u)) →
      ∀ r : ℤ, QRegLe K M r →
        QRegLe K M' (r + ((∑ u ∈ D, α u : ℕ) : ℤ)) := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro α M M' hM' r hreg
    have heq : ∀ a, M' a ↔ M a := by
      intro a
      simpa using hM' a
    simpa [qreg_iff_eq K heq] using hreg
  | @insert v D hv ih =>
    intro α M M' hM' r hreg
    let M₁ : Exponent n → Prop := fun a =>
      (∀ u ∈ D, a u = α u) ∧ M (fun u => if u ∈ D then 0 else a u)
    have hM₁ : QRegLe K M₁ (r + ((∑ u ∈ D, α u : ℕ) : ℤ)) := ih α M M₁ (fun _ => Iff.rfl) r hreg
    have hstep : ∀ a, M' a ↔ a v = α v ∧ M₁ (fun u => if u = v then 0 else a u) := by
      intro a
      rw [hM']
      simp only [M₁, Finset.mem_insert]
      constructor
      · rintro ⟨hall, hMa⟩
        refine ⟨hall v (Or.inl rfl), fun u huD => ?_, ?_⟩
        · have huv : u ≠ v := fun h => hv (h ▸ huD)
          simp [huv, hall u (Or.inr huD)]
        · convert hMa using 1
          funext u
          by_cases huD : u ∈ D
          · simp [huD]
          · by_cases huv : u = v <;> simp [huD, huv]
      · rintro ⟨hav, hD, hMa⟩
        refine ⟨fun u hu => ?_, ?_⟩
        · rcases hu with rfl | huD
          · exact hav
          · have huv : u ≠ v := fun h => hv (h ▸ huD)
            simpa [huv] using hD u huD
        · convert hMa using 1
          funext u
          by_cases huD : u ∈ D
          · simp [huD]
          · by_cases huv : u = v <;> simp [huD, huv]
    have hres := qreg_fix_coord K v (α v) hstep hM₁
    rw [Finset.sum_insert hv, Nat.cast_add]
    exact qreg_mono_r K hres (by linarith)

/-! Lemma 2.7: Adjoining variables and taking colons by monomials preserve regularity bounds. -/

private def addVarIdeal {n : ℕ} (I : Exponent n → Prop) (v : Fin n) : Exponent n → Prop :=
  fun a => I a ∨ 0 < a v

private def colonVarIdeal {n : ℕ} (I : Exponent n → Prop) (v : Fin n) : Exponent n → Prop :=
  fun a => I (addVec a (eVec v))

private def colonMonIdeal {n : ℕ} (I : Exponent n → Prop) (p : Exponent n) : Exponent n → Prop :=
  fun a => I (addVec a p)

private lemma isMonomialIdeal_addVar {n : ℕ} {I : Exponent n → Prop} (hI : IsMonomialIdeal I)
    (v : Fin n) : IsMonomialIdeal (addVarIdeal I v) := by
  intro a b hab ha
  rcases ha with h1 | h2
  · exact Or.inl (hI a b hab h1)
  · exact Or.inr (lt_of_lt_of_le h2 (hab v))

private lemma isMonomialIdeal_colonMon {n : ℕ} {I : Exponent n → Prop} (hI : IsMonomialIdeal I)
    (p : Exponent n) : IsMonomialIdeal (colonMonIdeal I p) := by
  intro a b hab ha
  exact hI _ _ (fun u => Nat.add_le_add_right (hab u) (p u)) ha

private lemma qreg_add_var {n : ℕ} (K : Type) [Field K]
    {I : Exponent n → Prop} (v : Fin n) {r : ℤ}
    (hreg : QRegLe K (fun a => ¬ I a) r) :
    QRegLe K (fun a => ¬ addVarIdeal I v a) r := by
  have hM' : ∀ a, (¬ addVarIdeal I v a) ↔
      a v = 0 ∧ (¬ I (fun u => if u = v then 0 else a u)) := by
    intro a
    simp only [addVarIdeal, not_or, not_lt, Nat.le_zero]
    constructor
    · rintro ⟨hnotI, hav⟩
      refine ⟨hav, ?_⟩
      convert hnotI using 2
      funext u
      by_cases huv : u = v
      · subst huv; simp [hav]
      · simp [huv]
    · rintro ⟨hav, hnotI⟩
      refine ⟨?_, hav⟩
      convert hnotI using 2
      funext u
      by_cases huv : u = v
      · subst huv; simp [hav]
      · simp [huv]
  simpa using qreg_fix_coord K v 0 hM' hreg

private lemma qreg_shift_monomial {n : ℕ} (K : Type) [Field K]
    (g : Exponent n) {M M' : Exponent n → Prop}
    (hM' : ∀ a, M' a ↔ leVec g a ∧ M (fun u => a u - g u)) {r : ℤ}
    (hreg : QRegLe K M r) :
    QRegLe K M' (r + ((∑ u : Fin n, g u : ℕ) : ℤ)) := by
  intro a i ⟨z, hz, hcyc, hnb⟩
  by_cases hga : leVec g a
  · let a' : Exponent n := fun u => a u - g u
    have hsum : (∑ u : Fin n, a u) = (∑ u : Fin n, a' u) + ∑ u : Fin n, g u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have := hga u; simp [a']; omega
    have hsub_iff : ∀ S, (∀ u ∈ S, 0 < a u) → (M' (subVec a S) ↔ (∀ u ∈ S, 0 < a' u) ∧ M (subVec a' S)) := by
      intro S hpos_a
      rw [hM']
      have hge : leVec g (subVec a S) ↔ ∀ u ∈ S, 0 < a' u := by
        constructor
        · intro h u hu
          have h1 : g u ≤ a u - 1 := by simpa [subVec, hu] using h u
          have hposu : 0 < a u := hpos_a u hu
          simp only [a']; omega
        · intro h u
          simp only [subVec]
          by_cases hu : u ∈ S
          · have h1 := h u hu; simp only [a'] at h1; simp [hu]; omega
          · simp [hu, hga u]
      have hsub_eq : (fun u => (subVec a S) u - g u) = subVec a' S := by
        funext u; simp only [subVec, a']; omega
      rw [hge, hsub_eq]
    have hz' : IsKoszulChain M a' i z := by
      intro S hne
      have ⟨hcard, hposa, hMS⟩ := hz S hne
      have ⟨hpos', hM⟩ := (hsub_iff S hposa).mp hMS
      exact ⟨hcard, hpos', hM⟩
    have hcyc' : ∀ S, M (subVec a' S) → boundary z S = 0 := by
      intro S hMS
      by_cases hpos' : ∀ u ∈ S, 0 < a' u
      · have hposa : ∀ u ∈ S, 0 < a u := fun u hu => by have := hpos' u hu; simp only [a'] at this; omega
        exact hcyc S ((hsub_iff S hposa).mpr ⟨hpos', hMS⟩)
      · push Not at hpos'
        obtain ⟨v, hvS, hv0⟩ := hpos'
        refine Finset.sum_eq_zero fun u _ => ?_
        have h0 : z (insert u S) = 0 := by
          by_contra hne
          have := (hz' _ hne).2.1 v (Finset.mem_insert_of_mem hvS)
          omega
        rw [h0, mul_zero]
    have hnb' : ¬ ∃ w : Support n → K, IsKoszulChain M a' (i + 1) w ∧
        (∀ S, M (subVec a' S) → boundary w S = z S) := by
      rintro ⟨w, hw, hbw⟩
      have hw' : IsKoszulChain M' a (i + 1) w := by
        intro S hne
        have ⟨hcard, hpos', hMS⟩ := hw S hne
        have hposa : ∀ u ∈ S, 0 < a u := fun u hu => by have := hpos' u hu; simp only [a'] at this; omega
        exact ⟨hcard, hposa, (hsub_iff S hposa).mpr ⟨hpos', hMS⟩⟩
      refine hnb ⟨w, hw', fun S hMS => ?_⟩
      by_cases hposa : ∀ u ∈ S, 0 < a u
      · exact hbw S ((hsub_iff S hposa).mp hMS).2
      · push Not at hposa
        obtain ⟨v, hvS, hv0⟩ := hposa
        have hz0 : z S = 0 := by by_contra hne; have := (hz S hne).2.1 v hvS; omega
        rw [hz0]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hw0 : w (insert u S) = 0 := by
          by_contra hne; have := (hw' _ hne).2.1 v (Finset.mem_insert_of_mem hvS); omega
        rw [hw0, mul_zero]
    have hle := hreg a' i ⟨z, hz', hcyc', hnb'⟩
    rw [hsum, Nat.cast_add]
    linarith
  · exfalso
    have hne : ∃ S, z S ≠ 0 := by
      by_contra hall; push Not at hall
      exact hnb ⟨fun _ => 0, isKoszulChain_zero _ _ _, fun S _ => by rw [boundary_zero, hall S]⟩
    obtain ⟨S₀, hS₀⟩ := hne
    have h1 := ((hM' _).mp (hz S₀ hS₀).2.2).1
    exact hga (fun u => le_trans (h1 u) (Nat.sub_le _ _))

private lemma qreg_shift_monomial_inv {n : ℕ} (K : Type) [Field K]
    (g : Exponent n) {M M' : Exponent n → Prop}
    (hM' : ∀ a, M' a ↔ leVec g a ∧ M (fun u => a u - g u)) {r : ℤ}
    (hreg : QRegLe K M' (r + ((∑ u : Fin n, g u : ℕ) : ℤ))) :
    QRegLe K M r := by
  intro a' i ⟨z, hz, hcyc, hnb⟩
  let a : Exponent n := addVec a' g
  have hsum : (∑ u : Fin n, a u) = (∑ u : Fin n, a' u) + ∑ u : Fin n, g u := by
    simp only [a, addVec, Finset.sum_add_distrib]
  have ha'_eq : (fun u => a u - g u) = a' := by funext u; simp [a, addVec]
  have hsub_iff : ∀ S, (∀ u ∈ S, 0 < a u) → (M' (subVec a S) ↔ (∀ u ∈ S, 0 < a' u) ∧ M (subVec a' S)) := by
    intro S hpos_a
    rw [hM']
    have hge : leVec g (subVec a S) ↔ ∀ u ∈ S, 0 < a' u := by
      constructor
      · intro h u hu
        have h1 : g u ≤ a' u + g u - 1 := by simpa [subVec, a, addVec, hu] using h u
        have hposu : 0 < a' u + g u := hpos_a u hu
        omega
      · intro h u
        simp only [subVec, a, addVec]
        by_cases hu : u ∈ S
        · have := h u hu; simp [hu]; omega
        · simp [hu]
    have hsub_eq : (fun u => (subVec a S) u - g u) = subVec a' S := by
      funext u; simp only [subVec, a, addVec]; omega
    rw [hge, hsub_eq]
  have hz' : IsKoszulChain M' a i z := by
    intro S hne
    have ⟨hcard, hpos', hMS⟩ := hz S hne
    have hposa : ∀ u ∈ S, 0 < a u := fun u hu => by have := hpos' u hu; simp only [a, addVec]; omega
    exact ⟨hcard, hposa, (hsub_iff S hposa).mpr ⟨hpos', hMS⟩⟩
  have hcyc' : ∀ S, M' (subVec a S) → boundary z S = 0 := by
    intro S hMS
    by_cases hposa : ∀ u ∈ S, 0 < a u
    · exact hcyc S ((hsub_iff S hposa).mp hMS).2
    · push Not at hposa
      obtain ⟨v, hvS, hv0⟩ := hposa
      refine Finset.sum_eq_zero fun u _ => ?_
      have h0 : z (insert u S) = 0 := by
        by_contra hne; have := (hz' _ hne).2.1 v (Finset.mem_insert_of_mem hvS); omega
      rw [h0, mul_zero]
  have hnb' : ¬ ∃ w : Support n → K, IsKoszulChain M' a (i + 1) w ∧
      (∀ S, M' (subVec a S) → boundary w S = z S) := by
    rintro ⟨w, hw, hbw⟩
    have hw' : IsKoszulChain M a' (i + 1) w := by
      intro S hne
      have ⟨hcard, hposa, hMS⟩ := hw S hne
      have ⟨hpos', hM⟩ := (hsub_iff S hposa).mp hMS
      exact ⟨hcard, hpos', hM⟩
    refine hnb ⟨w, hw', fun S hMS => ?_⟩
    by_cases hpos' : ∀ u ∈ S, 0 < a' u
    · have hposa : ∀ u ∈ S, 0 < a u := fun u hu => by have := hpos' u hu; simp only [a, addVec]; omega
      exact hbw S ((hsub_iff S hposa).mpr ⟨hpos', hMS⟩)
    · push Not at hpos'
      obtain ⟨v, hvS, hv0⟩ := hpos'
      have hz0 : z S = 0 := by by_contra hne; have := (hz S hne).2.1 v hvS; omega
      rw [hz0]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hw0 : w (insert u S) = 0 := by
        by_contra hne; have := (hw' _ hne).2.1 v (Finset.mem_insert_of_mem hvS); omega
      rw [hw0, mul_zero]
  have hle := hreg a i ⟨z, hz', hcyc', hnb'⟩
  rw [hsum, Nat.cast_add] at hle
  linarith

private lemma qreg_colon_var {n : ℕ} (K : Type) [Field K]
    {I : Exponent n → Prop} (hI : IsMonomialIdeal I) (v : Fin n) {r : ℤ}
    (hreg : QRegLe K (fun a => ¬ I a) r) :
    QRegLe K (fun a => ¬ colonVarIdeal I v a) r := by
  let U : Exponent n → Prop := fun a => ¬ I a ∧ 0 < a v
  let M : Exponent n → Prop := fun a => ¬ I a
  let W : Exponent n → Prop := fun a => ¬ addVarIdeal I v a
  have hM : IsMonomialQuot M := isMonomialQuot_not_ideal hI
  have hcov : ∀ a, M a ↔ U a ∨ W a := by
    intro a; simp only [M, U, W, addVarIdeal, not_or, not_lt, Nat.le_zero]
    by_cases h : a v = 0 <;> simp [h, Nat.pos_iff_ne_zero]
  have hdisj : ∀ a, ¬ (U a ∧ W a) := by
    intro a ⟨⟨_, hpos⟩, hW⟩; exact hW (Or.inr hpos)
  have hU_up : ∀ x y, leVec x y → U x → M y → U y :=
    fun x y hxy hx hy => ⟨hy, lt_of_lt_of_le hx.2 (hxy v)⟩
  have hW_reg : QRegLe K W r := qreg_add_var K v hreg
  have hU_reg : QRegLe K U (r + 1) :=
    qreg_sub K hM hcov hdisj hU_up (qreg_mono_r K hreg (by omega)) (by simpa using hW_reg)
  have hshift : ∀ a, U a ↔ leVec (eVec v) a ∧ ¬ colonVarIdeal I v (fun u => a u - eVec v u) := by
    intro a
    have hge : leVec (eVec v) a ↔ 0 < a v := by
      constructor
      · intro h
        have h1 : 1 ≤ a v := by simpa [eVec] using h v
        omega
      · intro h u; by_cases huv : u = v <;> simp [eVec, huv]; omega
    constructor
    · rintro ⟨hnotI, hpos⟩
      refine ⟨hge.mpr hpos, ?_⟩
      simp only [colonVarIdeal]
      convert hnotI using 2
      funext u; by_cases huv : u = v <;> simp [addVec, eVec, huv]; omega
    · rintro ⟨hlev, hnotC⟩
      have hpos := hge.mp hlev
      refine ⟨?_, hpos⟩
      simp only [colonVarIdeal] at hnotC
      convert hnotC using 2
      funext u; by_cases huv : u = v <;> simp [addVec, eVec, huv]; omega
  have hsum_e : ((∑ u : Fin n, eVec v u : ℕ) : ℤ) = 1 := by
    simp [eVec]
  rw [← hsum_e] at hU_reg
  exact qreg_shift_monomial_inv K (eVec v) hshift hU_reg

private lemma qreg_add_vars {n : ℕ} (K : Type) [Field K]
    {I : Exponent n → Prop} (hI : IsMonomialIdeal I) (L : Finset (Fin n)) {r : ℤ}
    (hreg : QRegLe K (fun a => ¬ I a) r) :
    QRegLe K (fun a => ¬ (I a ∨ ∃ v ∈ L, 0 < a v)) r := by
  classical
  induction L using Finset.induction_on generalizing I with
  | empty => simpa using hreg
  | @insert v L hv ih =>
    have h1 := ih hI hreg
    have hIL : IsMonomialIdeal (fun a => I a ∨ ∃ u ∈ L, 0 < a u) := by
      intro a b hab ha
      rcases ha with h | ⟨u, hu, hpos⟩
      · exact Or.inl (hI a b hab h)
      · exact Or.inr ⟨u, hu, lt_of_lt_of_le hpos (hab u)⟩
    have h2 := qreg_add_var K v h1
    refine (qreg_iff_eq K ?_ r).mp h2
    intro a
    simp only [addVarIdeal, Finset.mem_insert, exists_eq_or_imp]
    by_cases h1 : I a <;> by_cases h2 : 0 < a v <;> by_cases h3 : ∃ x ∈ L, 0 < a x <;>
      simp [h1, h2, h3]

private lemma qreg_colon_monomial_aux {n : ℕ} (K : Type) [Field K] :
    ∀ (d : ℕ) (I : Exponent n → Prop), IsMonomialIdeal I →
      ∀ (p : Exponent n), (∑ u : Fin n, p u) = d →
      ∀ {r : ℤ}, QRegLe K (fun a => ¬ I a) r →
        QRegLe K (fun a => ¬ colonMonIdeal I p a) r := by
  intro d
  induction d with
  | zero =>
    intro I _ p hp r hreg
    have hp0 : ∀ u, p u = 0 := fun u =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans hp.le)
    refine (qreg_iff_eq K ?_ r).mp hreg
    intro a
    have : addVec a p = a := by funext u; simp [addVec, hp0 u]
    simp [colonMonIdeal, this]
  | succ d ih =>
    intro I hI p hp r hreg
    have hne : ∃ v : Fin n, 0 < p v := by
      by_contra hall; push Not at hall
      have h0 : ∑ u : Fin n, p u = 0 := Finset.sum_eq_zero fun u _ => Nat.eq_zero_of_le_zero (hall u)
      omega
    obtain ⟨v, hv⟩ := hne
    let p' : Exponent n := fun u => p u - eVec v u
    have hp'_sum : ∑ u : Fin n, p' u = d := by
      have hadd : ∑ u : Fin n, (p' u + eVec v u) = ∑ u : Fin n, p u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases huv : u = v <;> simp [p', eVec, huv]; omega
      rw [Finset.sum_add_distrib] at hadd
      have he : ∑ u : Fin n, eVec v u = 1 := by simp [eVec]
      omega
    have hstep : QRegLe K (fun a => ¬ colonVarIdeal I v a) r := qreg_colon_var K hI v hreg
    have hIv : IsMonomialIdeal (colonVarIdeal I v) := isMonomialIdeal_colonMon hI (eVec v)
    have hrec := ih (colonVarIdeal I v) hIv p' hp'_sum hstep
    refine (qreg_iff_eq K ?_ r).mp hrec
    intro a
    have hadd_eq : addVec (addVec a p') (eVec v) = addVec a p := by
      funext u; by_cases huv : u = v <;> simp [addVec, p', eVec, huv]; omega
    simp [colonMonIdeal, colonVarIdeal, hadd_eq]

private lemma qreg_colon_monomial {n : ℕ} (K : Type) [Field K]
    {I : Exponent n → Prop} (hI : IsMonomialIdeal I) (p : Exponent n) {r : ℤ}
    (hreg : QRegLe K (fun a => ¬ I a) r) :
    QRegLe K (fun a => ¬ colonMonIdeal I p a) r :=
  qreg_colon_monomial_aux K (∑ u, p u) I hI p rfl hreg

private lemma qreg_mayer_vietoris {n : ℕ} (K : Type) [Field K]
    {I₁ I₂ : Exponent n → Prop} (h1 : IsMonomialIdeal I₁) (h2 : IsMonomialIdeal I₂) {r : ℤ}
    (hr1 : QRegLe K (fun a => ¬ I₁ a) r)
    (hr2 : QRegLe K (fun a => ¬ I₂ a) r)
    (hr12 : QRegLe K (fun a => ¬ (I₁ a ∨ I₂ a)) (r - 1)) :
    QRegLe K (fun a => ¬ (I₁ a ∧ I₂ a)) r := by
  let U : Exponent n → Prop := fun a => ¬ I₁ a ∧ I₂ a
  have hU_reg : QRegLe K U r := by
    have hM1 : IsMonomialQuot (fun a => ¬ I₁ a) := isMonomialQuot_not_ideal h1
    have hcov1 : ∀ a, (¬ I₁ a) ↔ U a ∨ ¬ (I₁ a ∨ I₂ a) := by
      intro a; simp only [U, not_or]; tauto
    have hdisj1 : ∀ a, ¬ (U a ∧ ¬ (I₁ a ∨ I₂ a)) := by
      intro a ⟨⟨_, h2a⟩, hnot⟩; exact hnot (Or.inr h2a)
    have hU_up1 : ∀ x y, leVec x y → U x → (¬ I₁ y) → U y :=
      fun x y hxy hx hy => ⟨hy, h2 x y hxy hx.2⟩
    exact qreg_sub K hM1 hcov1 hdisj1 hU_up1 hr1 hr12
  have hI12 : IsMonomialIdeal (fun a => I₁ a ∧ I₂ a) :=
    fun a b hab ha => ⟨h1 a b hab ha.1, h2 a b hab ha.2⟩
  have hM : IsMonomialQuot (fun a => ¬ (I₁ a ∧ I₂ a)) := isMonomialQuot_not_ideal hI12
  have hcov2 : ∀ a, (¬ (I₁ a ∧ I₂ a)) ↔ U a ∨ ¬ I₂ a := by
    intro a; simp only [U]; tauto
  have hdisj2 : ∀ a, ¬ (U a ∧ ¬ I₂ a) := fun _ ⟨⟨_, h2a⟩, hn2⟩ => hn2 h2a
  have hU_up2 : ∀ x y, leVec x y → U x → (¬ (I₁ y ∧ I₂ y)) → U y := by
    intro x y hxy hx hy
    have hy2 : I₂ y := h2 x y hxy hx.2
    exact ⟨fun hy1 => hy ⟨hy1, hy2⟩, hy2⟩
  exact qreg_extension K hM hcov2 hdisj2 hU_up2 hU_reg hr2

/-! ### Part 2: Induced subgraphs, edge adjunction, and matching-plus-residual lower bound -/

private lemma koszul_adjoin_edge {n : ℕ} (K : Type) [Field K]
    (u v : Fin n) (huv : u ≠ v) (a : Exponent n) (ha_u : 0 < a u) (ha_v : 0 < a v)
    {MH M : Exponent n → Prop}
    (hsplit : ∀ S, M (subVec a S) ↔
      (u ∈ S ∨ v ∈ S) ∧ MH (subVec (fun w => if w = u ∨ w = v then 0 else a w) (S \ {u, v})))
    {i : ℕ}
    (hH : HasNonzeroQHom K MH (fun w => if w = u ∨ w = v then 0 else a w) i) :
    HasNonzeroQHom K M a (i + 1) := by
  classical
  let aH : Exponent n := fun w => if w = u ∨ w = v then 0 else a w
  obtain ⟨zH, hzH, hcycH, hnbH⟩ := hH
  have hzH_disj : ∀ T, zH T ≠ 0 → u ∉ T ∧ v ∉ T := by
    intro T hne
    have hp := (hzH T hne).2.1
    refine ⟨fun hu => ?_, fun hv => ?_⟩
    · have := hp u hu; simp at this
    · have := hp v hv; simp at this
  let z : Support n → K := fun S =>
    if u ∈ S ∧ v ∉ S then ksign (S.erase u) u * zH (S.erase u) else 0
  have hz : IsKoszulChain M a (i + 1) z := by
    intro S hne
    simp only [z] at hne
    split_ifs at hne with hcond
    · obtain ⟨huS, hvS⟩ := hcond
      have hze : zH (S.erase u) ≠ 0 := right_ne_zero_of_mul hne
      have ⟨hcard, hpos, hMH⟩ := hzH (S.erase u) hze
      refine ⟨?_, ?_, ?_⟩
      · have := Finset.card_erase_add_one huS; omega
      · intro w hw
        by_cases hwu : w = u
        · subst hwu; exact ha_u
        · have hw' : w ∈ S.erase u := Finset.mem_erase.mpr ⟨hwu, hw⟩
          have hwv : w ≠ v := fun h => hvS (h ▸ hw)
          simpa [aH, hwu, hwv] using hpos w hw'
      · change M (subVec a S)
        rw [hsplit]
        have hsdiff : S \ {u, v} = S.erase u := by
          ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase, not_or]
          constructor
          · rintro ⟨hwS, hwu, _⟩; exact ⟨hwu, hwS⟩
          · rintro ⟨hwu, hwS⟩; exact ⟨hwS, hwu, fun hwv => hvS (hwv ▸ hwS)⟩
        rw [hsdiff]
        exact ⟨Or.inl huS, hMH⟩
    · exact absurd rfl hne
  have hcyc : ∀ S, M (subVec a S) → boundary z S = 0 := by
    intro S hMS
    obtain ⟨huvS, hMH⟩ := (hsplit S).mp hMS
    by_cases hvS : v ∈ S
    · refine Finset.sum_eq_zero fun w _ => ?_
      have hv' : v ∈ insert w S := Finset.mem_insert_of_mem hvS
      simp [z, hv']
    · have huS : u ∈ S := huvS.resolve_right hvS
      let T := S.erase u
      have huT : u ∉ T := Finset.notMem_erase u S
      have hvT : v ∉ T := fun h => hvS (Finset.mem_of_mem_erase h)
      have hST : insert u T = S := Finset.insert_erase huS
      have hsdiff : S \ {u, v} = T := by
        ext w; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase, not_or]
        constructor
        · rintro ⟨hwS, hwu, _⟩; exact ⟨hwu, hwS⟩
        · rintro ⟨hwu, hwS⟩; exact ⟨hwS, hwu, fun hwv => hvS (hwv ▸ hwS)⟩
      rw [hsdiff] at hMH
      have hb0 : boundary zH T = 0 := hcycH T hMH
      have hrel : boundary z (insert u T) = - ksign T u * boundary zH T := by
        rw [boundary_eq_ksign, boundary_eq_ksign, Finset.mul_sum]
        have hfilt : Finset.univ.filter (fun w => w ∉ T) =
            insert u (Finset.univ.filter (fun w => w ∉ insert u T)) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
          by_cases hwu : w = u
          · subst hwu; simp [huT]
          · simp [hwu]
        have hu_not : u ∉ Finset.univ.filter (fun w => w ∉ insert u T) := by simp
        rw [hfilt, Finset.sum_insert hu_not]
        have hzH0 : zH (insert u T) = 0 := by
          by_contra hne; exact (hzH_disj _ hne).1 (Finset.mem_insert_self u T)
        rw [hzH0, mul_zero, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw' := (Finset.mem_filter.mp hw).2
        have hwu : w ≠ u := fun h => hw' (h ▸ Finset.mem_insert_self u T)
        have hwT : w ∉ T := fun h => hw' (Finset.mem_insert_of_mem h)
        by_cases hwv : w = v
        · rw [hwv]
          have hzH_v : zH (insert v T) = 0 := by
            by_contra hne; exact (hzH_disj _ hne).2 (Finset.mem_insert_self v T)
          simp [z, hzH_v]
        · have hu_in : u ∈ insert w (insert u T) := Finset.mem_insert_of_mem (Finset.mem_insert_self u T)
          have hv_out : v ∉ insert w (insert u T) := by
            simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hwv, huv.symm, hvT⟩
          have her : (insert w (insert u T)).erase u = insert w T := by
            rw [Finset.insert_comm w u T, Finset.erase_insert (by simp [huT, hwu.symm])]
          simp only [z]
          rw [if_pos ⟨hu_in, hv_out⟩, her]
          have hswap := ksign_swap (K := K) T hwu hwT huT
          have hs : ksign (K := K) (insert u T) w * ksign (insert w T) u =
              - (ksign T u * ksign T w) := by
            have h1 : ksign (K := K) T u * ksign (insert u T) w =
                - (ksign T w * ksign (insert w T) u) := by linear_combination hswap
            have hs1 := ksign_mul_self (K := K) T u
            have hs2 := ksign_mul_self (K := K) (insert w T) u
            have h2 : ksign (K := K) (insert u T) w =
                - (ksign T u * ksign T w * ksign (insert w T) u) := by
              linear_combination ksign T u * h1 - ksign (insert u T) w * hs1
            linear_combination ksign (insert w T) u * h2 - ksign T u * ksign T w * hs2
          linear_combination zH (insert w T) * hs
      rw [← hST, hrel, hb0, mul_zero]
  refine ⟨z, hz, hcyc, ?_⟩
  rintro ⟨w, hw, hbw⟩
  let wH : Support n → K := fun T =>
    if u ∉ T ∧ v ∉ T then
      - (ksign T u * w (insert u T) + ksign T v * w (insert v T))
    else 0
  have hwH : IsKoszulChain MH aH (i + 1) wH := by
    intro T hne
    simp only [wH] at hne
    split_ifs at hne with hcond
    · obtain ⟨huT, hvT⟩ := hcond
      have hor : w (insert u T) ≠ 0 ∨ w (insert v T) ≠ 0 := by
        by_contra hboth; push Not at hboth; apply hne; simp [hboth.1, hboth.2]
      rcases hor with hwu | hwv
      · have ⟨hcard, hpos, hMS⟩ := hw (insert u T) hwu
        rw [Finset.card_insert_of_notMem huT] at hcard
        have ⟨_, hMH⟩ := (hsplit _).mp hMS
        have hsdiff : insert u T \ {u, v} = T := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨rfl | hxT, hxu, _⟩
            · exact absurd rfl hxu
            · exact hxT
          · intro hxT; exact ⟨Or.inr hxT, fun h => huT (h ▸ hxT), fun h => hvT (h ▸ hxT)⟩
        rw [hsdiff] at hMH
        refine ⟨Nat.succ.inj hcard, fun x hx => ?_, hMH⟩
        have hxu : x ≠ u := fun h => huT (h ▸ hx)
        have hxv : x ≠ v := fun h => hvT (h ▸ hx)
        simpa [aH, hxu, hxv] using hpos x (Finset.mem_insert_of_mem hx)
      · have ⟨hcard, hpos, hMS⟩ := hw (insert v T) hwv
        rw [Finset.card_insert_of_notMem hvT] at hcard
        have ⟨_, hMH⟩ := (hsplit _).mp hMS
        have hsdiff : insert v T \ {u, v} = T := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨rfl | hxT, _, hxv⟩
            · exact absurd rfl hxv
            · exact hxT
          · intro hxT; exact ⟨Or.inr hxT, fun h => huT (h ▸ hxT), fun h => hvT (h ▸ hxT)⟩
        rw [hsdiff] at hMH
        refine ⟨Nat.succ.inj hcard, fun x hx => ?_, hMH⟩
        have hxu : x ≠ u := fun h => huT (h ▸ hx)
        have hxv : x ≠ v := fun h => hvT (h ▸ hx)
        simpa [aH, hxu, hxv] using hpos x (Finset.mem_insert_of_mem hx)
    · exact absurd rfl hne
  refine hnbH ⟨wH, hwH, fun T hMHT => ?_⟩
  by_cases huvT : u ∉ T ∧ v ∉ T
  · obtain ⟨huT, hvT⟩ := huvT
    have hdiff_u : insert u T \ {u, v} = T := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | hxT, hxu, _⟩
        · exact absurd rfl hxu
        · exact hxT
      · intro hxT; exact ⟨Or.inr hxT, fun h => huT (h ▸ hxT), fun h => hvT (h ▸ hxT)⟩
    have hdiff_v : insert v T \ {u, v} = T := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | hxT, _, hxv⟩
        · exact absurd rfl hxv
        · exact hxT
      · intro hxT; exact ⟨Or.inr hxT, fun h => huT (h ▸ hxT), fun h => hvT (h ▸ hxT)⟩
    have hMu : M (subVec a (insert u T)) := (hsplit _).mpr ⟨Or.inl (Finset.mem_insert_self u T), by rwa [hdiff_u]⟩
    have hMv : M (subVec a (insert v T)) := (hsplit _).mpr ⟨Or.inr (Finset.mem_insert_self v T), by rwa [hdiff_v]⟩
    have hbu := hbw (insert u T) hMu
    have hbv := hbw (insert v T) hMv
    -- Linear combination: ksign T u * hbu + ksign T v * hbv
    have hfilt_u : Finset.univ.filter (fun x => x ∉ insert u T) =
        insert v (Finset.univ.filter (fun x => x ∉ insert u (insert v T))) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      by_cases hxv : x = v
      · subst hxv; simp [huv.symm, hvT]
      · simp [hxv]
    have hfilt_v : Finset.univ.filter (fun x => x ∉ insert v T) =
        insert u (Finset.univ.filter (fun x => x ∉ insert u (insert v T))) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      by_cases hxu : x = u
      · subst hxu; simp [huv, huT]
      · simp [hxu]
    have hrest_set : Finset.univ.filter (fun x => x ∉ insert u (insert v T)) =
        (Finset.univ.filter (fun x => x ∉ T)).filter (fun x => x ≠ u ∧ x ≠ v) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      tauto
    have hv_not : v ∉ Finset.univ.filter (fun x => x ∉ insert u (insert v T)) := by simp
    have hu_not : u ∉ Finset.univ.filter (fun x => x ∉ insert u (insert v T)) := by simp
    have hlhs : ksign T u * boundary w (insert u T) + ksign T v * boundary w (insert v T) =
        zH T := by
      rw [hbu, hbv]
      have hzu : z (insert u T) = ksign T u * zH T := by
        simp [z, Finset.mem_insert_self u T, hvT, huv.symm, Finset.erase_insert huT]
      have hzv : z (insert v T) = 0 := by
        simp [z, Finset.mem_insert_self v T]
      rw [hzu, hzv, mul_zero, add_zero, ← mul_assoc, ksign_mul_self, one_mul]
    have hrhs : ksign T u * boundary w (insert u T) + ksign T v * boundary w (insert v T) =
        boundary wH T := by
      rw [boundary_eq_ksign, boundary_eq_ksign, hfilt_u, hfilt_v,
        Finset.sum_insert hv_not, Finset.sum_insert hu_not, mul_add, mul_add,
        Finset.mul_sum, Finset.mul_sum]
      have hcancel : ksign (K := K) T u * (ksign (insert u T) v * w (insert v (insert u T))) +
          ksign T v * (ksign (insert v T) u * w (insert u (insert v T))) = 0 := by
        rw [Finset.insert_comm v u T]
        have hsw := ksign_swap (K := K) T huv huT hvT
        linear_combination w (insert u (insert v T)) * hsw
      have hcomb :
          (ksign (K := K) T u * (ksign (insert u T) v * w (insert v (insert u T))) +
            ∑ x ∈ Finset.univ.filter (fun x => x ∉ insert u (insert v T)),
              ksign T u * (ksign (insert u T) x * w (insert x (insert u T)))) +
          (ksign T v * (ksign (insert v T) u * w (insert u (insert v T))) +
            ∑ x ∈ Finset.univ.filter (fun x => x ∉ insert u (insert v T)),
              ksign T v * (ksign (insert v T) x * w (insert x (insert v T)))) =
          ∑ x ∈ Finset.univ.filter (fun x => x ∉ insert u (insert v T)),
            (ksign T u * (ksign (insert u T) x * w (insert x (insert u T))) +
              ksign T v * (ksign (insert v T) x * w (insert x (insert v T)))) := by
        rw [Finset.sum_add_distrib]
        linear_combination hcancel
      rw [hcomb, boundary_eq_ksign]
      have hfiltT : Finset.univ.filter (fun x => x ∉ T) =
          insert u (insert v (Finset.univ.filter (fun x => x ∉ insert u (insert v T)))) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
        by_cases hxu : x = u
        · subst hxu; simp [huT]
        · by_cases hxv : x = v
          · subst hxv; simp [hvT, huv.symm]
          · simp [hxu, hxv]
      have hu_not2 : u ∉ insert v (Finset.univ.filter (fun x => x ∉ insert u (insert v T))) := by
        simp [huv]
      rw [hfiltT, Finset.sum_insert hu_not2, Finset.sum_insert hv_not]
      have hwHu : wH (insert u T) = 0 := by simp [wH]
      have hwHv : wH (insert v T) = 0 := by simp [wH]
      rw [hwHu, hwHv, mul_zero, mul_zero, zero_add, zero_add]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      have hxu : x ≠ u := fun h => hx' (by simp [h])
      have hxv : x ≠ v := fun h => hx' (by simp [h])
      have hxT : x ∉ T := fun h => hx' (by simp [h])
      have hu_nx : u ∉ insert x T := by simp [huT, hxu.symm]
      have hv_nx : v ∉ insert x T := by simp [hvT, hxv.symm]
      simp only [wH]
      rw [if_pos ⟨hu_nx, hv_nx⟩, Finset.insert_comm x u T, Finset.insert_comm x v T]
      have h1 : ksign (K := K) T u * ksign (insert u T) x = -(ksign T x * ksign (insert x T) u) := by
        linear_combination ksign_swap (K := K) T hxu.symm huT hxT
      have h2 : ksign (K := K) T v * ksign (insert v T) x = -(ksign T x * ksign (insert x T) v) := by
        linear_combination ksign_swap (K := K) T hxv.symm hvT hxT
      linear_combination w (insert u (insert x T)) * h1 + w (insert v (insert x T)) * h2
    rw [← hrhs, hlhs]
  · have hzH0 : zH T = 0 := by
      by_contra hne; exact huvT (hzH_disj T hne)
    rw [hzH0]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hwH0 : wH (insert x T) = 0 := by
      simp only [wH]
      split_ifs with hcond
      · exfalso
        exact huvT ⟨fun hu => hcond.1 (Finset.mem_insert_of_mem hu),
                    fun hv => hcond.2 (Finset.mem_insert_of_mem hv)⟩
      · rfl
    rw [hwH0, mul_zero]

/-! Induced subgraph + disjoint matching lower bound on symbolic power regularity (Lemma 2.10). -/

private lemma isMonomialIdeal_symbolic {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    IsMonomialIdeal (IsSymbolicMonomial G k) := by
  intro a b hab ha C hC
  exact le_trans (ha C hC) (Finset.sum_le_sum fun u _ => hab u)

private lemma isMonomialIdeal_ordinary {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    IsMonomialIdeal (IsOrdinaryMonomial G k) := by
  intro a b hab ⟨edges, hadj, hcap⟩
  exact ⟨edges, hadj, fun u => le_trans (hcap u) (hab u)⟩

private def indGraph {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ∈ V ∧ v ∈ V ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.2.2⟩

private lemma qhom_eq_zero_of_indep_coord {n : ℕ} (K : Type) [Field K]
    {M : Exponent n → Prop} (v : Fin n)
    (hindep : ∀ a c, M (Function.update a v c) ↔ M a)
    {a : Exponent n} {i : ℕ} (h : HasNonzeroQHom K M a i) : a v = 0 := by
  classical
  by_contra hav
  have hv_pos : 0 < a v := Nat.pos_of_ne_zero hav
  obtain ⟨z, hz, hcyc, hnb⟩ := h
  have hM_eq : ∀ S, M (subVec a (S.erase v)) ↔ M (subVec a S) := by
    intro S
    have h1 : subVec a (S.erase v) = Function.update (subVec a S) v (a v) := by
      funext u
      by_cases huv : u = v
      · subst huv; simp [subVec]
      · simp [subVec, huv, Finset.mem_erase]
    rw [h1, hindep]
  have hM_ins : ∀ S, M (subVec a (insert v S)) ↔ M (subVec a S) := by
    intro S
    have h1 : subVec a (insert v S) = Function.update (subVec a S) v (a v - 1) := by
      funext u
      by_cases huv : u = v
      · subst huv; simp [subVec]
      · simp [subVec, huv]
    rw [h1, hindep]
  let w : Support n → K := fun T =>
    if v ∈ T then ksign (T.erase v) v * z (T.erase v) else 0
  have hw : IsKoszulChain M a (i + 1) w := by
    intro T hne
    simp only [w] at hne
    split_ifs at hne with hvT
    · have hze : z (T.erase v) ≠ 0 := right_ne_zero_of_mul hne
      have ⟨hc, hp, hMT⟩ := hz (T.erase v) hze
      refine ⟨?_, ?_, (hM_eq T).mp hMT⟩
      · have := Finset.card_erase_add_one hvT; omega
      · intro u hu
        by_cases huv : u = v
        · subst huv; exact hv_pos
        · exact hp u (Finset.mem_erase.mpr ⟨huv, hu⟩)
    · exact absurd rfl hne
  refine hnb ⟨w, hw, fun S hMS => ?_⟩
  by_cases hvS : v ∈ S
  · have h1 : boundary w S =
        ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
          ksign S u * (ksign ((insert u S).erase v) v * z ((insert u S).erase v)) := by
      rw [boundary_eq_ksign]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [w, if_pos (Finset.mem_insert_of_mem hvS)]
    have h2 : boundary z (S.erase v) = 0 := hcyc (S.erase v) ((hM_eq S).mpr hMS)
    have hfilt : Finset.univ.filter (fun u => u ∉ S.erase v) =
        insert v (Finset.univ.filter (fun u => u ∉ S)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, not_and]
      by_cases huv : u = v
      · subst huv; simp [hvS]
      · simp [huv]
    have hv_not : v ∉ Finset.univ.filter (fun u => u ∉ S) := by simp [hvS]
    rw [boundary_eq_ksign, hfilt, Finset.sum_insert hv_not, Finset.insert_erase hvS] at h2
    have hrest : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
        ksign S u * (ksign ((insert u S).erase v) v * z ((insert u S).erase v)) =
        - ksign (S.erase v) v *
          ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
            ksign (S.erase v) u * z (insert u (S.erase v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huS : u ∉ S := (Finset.mem_filter.mp hu).2
      have huv : u ≠ v := fun h => huS (h ▸ hvS)
      have her : (insert u S).erase v = insert u (S.erase v) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        by_cases hxu : x = u <;> simp [hxu, huv]
      rw [her]
      have hswap := ksign_swap (K := K) (S.erase v) huv
        (fun h => huS (Finset.mem_of_mem_erase h)) (Finset.notMem_erase v S)
      rw [Finset.insert_erase hvS] at hswap
      have hrel : ksign (K := K) (S.erase v) v * ksign S u =
          -(ksign (S.erase v) u * ksign (insert u (S.erase v)) v) := by linear_combination hswap
      have hks : ksign (K := K) S u * ksign (insert u (S.erase v)) v =
          -(ksign (S.erase v) v * ksign (S.erase v) u) := by
        have h1' := congrArg (fun t => ksign (K := K) (S.erase v) v * t) hrel
        have hs' := ksign_mul_self (K := K) (S.erase v) v
        have h2' : ksign (K := K) S u =
            -(ksign (S.erase v) v * ksign (S.erase v) u * ksign (insert u (S.erase v)) v) := by
          linear_combination h1' - ksign S u * hs'
        have hs3' := ksign_mul_self (K := K) (insert u (S.erase v)) v
        linear_combination ksign (insert u (S.erase v)) v * h2' -
          ksign (S.erase v) v * ksign (S.erase v) u * hs3'
      rw [← mul_assoc, hks]
      ring
    rw [h1, hrest]
    have hs' := ksign_mul_self (K := K) (S.erase v) v
    have hsum_eq : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
        ksign (S.erase v) u * z (insert u (S.erase v)) = -(ksign (S.erase v) v * z S) := by
      linear_combination h2
    rw [hsum_eq]
    linear_combination z S * hs'
  · have h1 : boundary w S = ksign S v * w (insert v S) := by
      rw [boundary_eq_ksign, Finset.sum_eq_single v]
      · intro u hu huv
        have hnotv : v ∉ insert u S := by simp [hvS, huv.symm]
        simp [w, hnotv]
      · intro hv_not; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS⟩) hv_not
    rw [h1]
    simp only [w, if_pos (Finset.mem_insert_self v S), Finset.erase_insert hvS]
    rw [← mul_assoc, ksign_mul_self, one_mul]

private lemma matching_plus_residual_lower_bound {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) (s : ℕ) (hs : 0 < s)
    (H : Finset (Fin n)) (m : ℕ) (hm : 0 < m)
    (eu ev : Fin m → Fin n)
    (he_adj : ∀ t, G.Adj (eu t) (ev t))
    (he_disj_H : ∀ t, ∀ w ∈ H, ¬ G.Adj (eu t) w ∧ ¬ G.Adj (ev t) w ∧ eu t ≠ w ∧ ev t ≠ w)
    (he_ind : ∀ t₁ t₂, t₁ ≠ t₂ →
      eu t₁ ≠ eu t₂ ∧ eu t₁ ≠ ev t₂ ∧ ev t₁ ≠ eu t₂ ∧ ev t₁ ≠ ev t₂ ∧
      ¬ G.Adj (eu t₁) (eu t₂) ∧ ¬ G.Adj (eu t₁) (ev t₂) ∧
      ¬ G.Adj (ev t₁) (eu t₂) ∧ ¬ G.Adj (ev t₁) (ev t₂))
    {r : ℤ} (hregG : QRegLe K (fun a => ¬ IsSymbolicMonomial G s a) r) :
    QRegLe K (fun a => ¬ IsSymbolicMonomial (indGraph G H) 1 a) (r - ((2 * s + m - 2 : ℕ) : ℤ)) := by
  classical
  intro aH i hH
  -- First, aH vanishes outside H since indGraph G H has no edges outside H
  have haH_zero : ∀ w ∉ H, aH w = 0 := by
    intro w hw
    refine qhom_eq_zero_of_indep_coord K w (fun a c => ?_) hH
    apply not_iff_not.mpr
    constructor <;> intro h C hC
    · have hC' : ∀ u v, (indGraph G H).Adj u v → u ∈ C.erase w ∨ v ∈ C.erase w := by
        intro u v huv
        rcases hC u v huv with hu | hv
        · left; exact Finset.mem_erase.mpr ⟨fun h => hw (h ▸ huv.1), hu⟩
        · right; exact Finset.mem_erase.mpr ⟨fun h => hw (h ▸ huv.2.1), hv⟩
      have hle := h (C.erase w) hC'
      have hsum_eq : ∑ u ∈ C.erase w, Function.update a w c u = ∑ u ∈ C.erase w, a u :=
        Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
      rw [hsum_eq] at hle
      exact le_trans hle (Finset.sum_le_sum_of_subset (Finset.erase_subset w C))
    · have hC' : ∀ u v, (indGraph G H).Adj u v → u ∈ C.erase w ∨ v ∈ C.erase w := by
        intro u v huv
        rcases hC u v huv with hu | hv
        · left; exact Finset.mem_erase.mpr ⟨fun h => hw (h ▸ huv.1), hu⟩
        · right; exact Finset.mem_erase.mpr ⟨fun h => hw (h ▸ huv.2.1), hv⟩
      have hle := h (C.erase w) hC'
      have hsum_eq : ∑ u ∈ C.erase w, Function.update a w c u = ∑ u ∈ C.erase w, a u :=
        Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
      rw [← hsum_eq] at hle
      exact le_trans hle (Finset.sum_le_sum_of_subset (Finset.erase_subset w C))
  -- Define cap(t) = s if t = 0 else 1, and inductive multidegrees a_k and predicates M_k for k ≤ m
  let cap : Fin m → ℕ := fun t => if t.val = 0 then s else 1
  let aK : ℕ → Exponent n := fun k w =>
    if h : ∃ t : Fin m, t.val < k ∧ (w = eu t ∨ w = ev t) then cap (Classical.choose h) else aH w
  let MK : ℕ → Exponent n → Prop := fun k b =>
    (∀ t : Fin m, t.val < k → b (eu t) < cap t ∨ b (ev t) < cap t) ∧
    ¬ IsSymbolicMonomial (indGraph G H) 1 b
  have haK_H : ∀ k, k ≤ m → ∀ w ∈ H, aK k w = aH w := by
    intro k _ w hw
    simp only [aK]
    split_ifs with h
    · exfalso; obtain ⟨t, _, h1 | h2⟩ := h
      · exact (he_disj_H t w hw).2.2.1 h1.symm
      · exact (he_disj_H t w hw).2.2.2 h2.symm
    · rfl
  have haK_edge : ∀ k, k ≤ m → ∀ t : Fin m, t.val < k → aK k (eu t) = cap t ∧ aK k (ev t) = cap t := by
    intro k _ t ht
    constructor
    · simp only [aK]
      have hex : ∃ t' : Fin m, t'.val < k ∧ (eu t = eu t' ∨ eu t = ev t') := ⟨t, ht, Or.inl rfl⟩
      rw [dif_pos hex]
      have hspec := Classical.choose_spec hex
      have heq : Classical.choose hex = t := by
        by_contra hne
        rcases hspec.2 with h1 | h2
        · exact (he_ind t _ (Ne.symm hne)).1 h1
        · exact (he_ind t _ (Ne.symm hne)).2.1 h2
      rw [heq]
    · simp only [aK]
      have hex : ∃ t' : Fin m, t'.val < k ∧ (ev t = eu t' ∨ ev t = ev t') := ⟨t, ht, Or.inr rfl⟩
      rw [dif_pos hex]
      have hspec := Classical.choose_spec hex
      have heq : Classical.choose hex = t := by
        by_contra hne
        rcases hspec.2 with h1 | h2
        · exact (he_ind t _ (Ne.symm hne)).2.2.1 h1
        · exact (he_ind t _ (Ne.symm hne)).2.2.2.1 h2
      rw [heq]
  have haK_out : ∀ k, k ≤ m → ∀ w, w ∉ H → (∀ t : Fin m, t.val < k → w ≠ eu t ∧ w ≠ ev t) → aK k w = 0 := by
    intro k _ w hw hne
    simp only [aK]
    have hnot : ¬ ∃ t : Fin m, t.val < k ∧ (w = eu t ∨ w = ev t) := by
      rintro ⟨t, ht, h1 | h2⟩
      · exact (hne t ht).1 h1
      · exact (hne t ht).2 h2
    rw [dif_neg hnot, haH_zero w hw]
  have hstep : ∀ k (hk : k ≤ m), HasNonzeroQHom K (MK k) (aK k) (i + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have ha0 : aK 0 = aH := by
        funext w; simp [aK]
      have hM0 : MK 0 = fun b => ¬ IsSymbolicMonomial (indGraph G H) 1 b := by
        funext b; simp [MK]
      rw [ha0, hM0, add_zero]
      exact hH
    | succ k ih =>
      intro hk
      have hk_lt : k < m := by omega
      let t₀ : Fin m := ⟨k, hk_lt⟩
      have huv : eu t₀ ≠ ev t₀ := G.ne_of_adj (he_adj t₀)
      have ha_step : (fun w => if w = eu t₀ ∨ w = ev t₀ then 0 else aK (k + 1) w) = aK k := by
        funext w
        by_cases hw0 : w = eu t₀ ∨ w = ev t₀
        · rw [if_pos hw0]
          symm
          apply haK_out k (by omega)
          · intro hwH
            rcases hw0 with rfl | rfl
            · exact (he_disj_H t₀ _ hwH).2.2.1 rfl
            · exact (he_disj_H t₀ _ hwH).2.2.2 rfl
          · intro t ht
            have hne : t ≠ t₀ := fun h => by subst h; simp [t₀] at ht
            rcases hw0 with rfl | rfl
            · exact ⟨(he_ind t₀ t hne.symm).1, (he_ind t₀ t hne.symm).2.1⟩
            · exact ⟨(he_ind t₀ t hne.symm).2.2.1, (he_ind t₀ t hne.symm).2.2.2.1⟩
        · rw [if_neg hw0]
          push Not at hw0
          by_cases hwH : w ∈ H
          · rw [haK_H (k + 1) hk w hwH, haK_H k (by omega) w hwH]
          · by_cases hex : ∃ t : Fin m, t.val < k ∧ (w = eu t ∨ w = ev t)
            · obtain ⟨t, ht, h1 | h2⟩ := hex
              · subst h1; rw [(haK_edge (k + 1) hk t (by omega)).1, (haK_edge k (by omega) t ht).1]
              · subst h2; rw [(haK_edge (k + 1) hk t (by omega)).2, (haK_edge k (by omega) t ht).2]
            · push Not at hex
              have hne1 : ∀ t : Fin m, t.val < k + 1 → w ≠ eu t ∧ w ≠ ev t := by
                intro t ht
                by_cases htk : t.val < k
                · exact hex t htk
                · have : t = t₀ := Fin.ext (by simp [t₀]; omega)
                  subst this; exact hw0
              rw [haK_out (k + 1) hk w hwH hne1, haK_out k (by omega) w hwH hex]
      have hcap_pos : 0 < cap t₀ := by simp only [cap]; split_ifs <;> omega
      have ha_u : 0 < aK (k + 1) (eu t₀) := by rw [(haK_edge (k + 1) hk t₀ (by simp [t₀])).1]; exact hcap_pos
      have ha_v : 0 < aK (k + 1) (ev t₀) := by rw [(haK_edge (k + 1) hk t₀ (by simp [t₀])).2]; exact hcap_pos
      have hsplit : ∀ S, MK (k + 1) (subVec (aK (k + 1)) S) ↔
          (eu t₀ ∈ S ∨ ev t₀ ∈ S) ∧
            MK k (subVec (fun w => if w = eu t₀ ∨ w = ev t₀ then 0 else aK (k + 1) w) (S \ {eu t₀, ev t₀})) := by
        intro S
        rw [ha_step]
        have hsub_t0_u : (subVec (aK (k + 1)) S) (eu t₀) < cap t₀ ↔ eu t₀ ∈ S := by
          simp only [subVec, (haK_edge (k + 1) hk t₀ (by simp [t₀])).1]
          by_cases h : eu t₀ ∈ S
          · simp [h]; omega
          · simp [h]
        have hsub_t0_v : (subVec (aK (k + 1)) S) (ev t₀) < cap t₀ ↔ ev t₀ ∈ S := by
          simp only [subVec, (haK_edge (k + 1) hk t₀ (by simp [t₀])).2]
          by_cases h : ev t₀ ∈ S
          · simp [h]; omega
          · simp [h]
        have hsub_other : ∀ w, w ≠ eu t₀ → w ≠ ev t₀ →
            subVec (aK (k + 1)) S w = subVec (aK k) (S \ {eu t₀, ev t₀}) w := by
          intro w hwu hwv
          have haw : aK (k + 1) w = aK k w := by
            have := congrFun ha_step w
            simpa [hwu, hwv] using this
          simp [subVec, haw, Finset.mem_sdiff, hwu, hwv]
        have hsym_eq : IsSymbolicMonomial (indGraph G H) 1 (subVec (aK (k + 1)) S) ↔
            IsSymbolicMonomial (indGraph G H) 1 (subVec (aK k) (S \ {eu t₀, ev t₀})) := by
          constructor <;> intro h C hC
          · have hC' : ∀ u v, (indGraph G H).Adj u v → u ∈ C ∩ H ∨ v ∈ C ∩ H := by
              intro u v huv; rcases hC u v huv with hu | hv
              · left; exact Finset.mem_inter.mpr ⟨hu, huv.1⟩
              · right; exact Finset.mem_inter.mpr ⟨hv, huv.2.1⟩
            have hle := h (C ∩ H) hC'
            have hsum : ∑ w ∈ C ∩ H, subVec (aK (k + 1)) S w =
                ∑ w ∈ C ∩ H, subVec (aK k) (S \ {eu t₀, ev t₀}) w :=
              Finset.sum_congr rfl fun w hw => by
                have hwH := (Finset.mem_inter.mp hw).2
                exact hsub_other w (he_disj_H t₀ w hwH).2.2.1.symm (he_disj_H t₀ w hwH).2.2.2.symm
            rw [hsum] at hle
            exact le_trans hle (Finset.sum_le_sum_of_subset Finset.inter_subset_left)
          · have hC' : ∀ u v, (indGraph G H).Adj u v → u ∈ C ∩ H ∨ v ∈ C ∩ H := by
              intro u v huv; rcases hC u v huv with hu | hv
              · left; exact Finset.mem_inter.mpr ⟨hu, huv.1⟩
              · right; exact Finset.mem_inter.mpr ⟨hv, huv.2.1⟩
            have hle := h (C ∩ H) hC'
            have hsum : ∑ w ∈ C ∩ H, subVec (aK (k + 1)) S w =
                ∑ w ∈ C ∩ H, subVec (aK k) (S \ {eu t₀, ev t₀}) w :=
              Finset.sum_congr rfl fun w hw => by
                have hwH := (Finset.mem_inter.mp hw).2
                exact hsub_other w (he_disj_H t₀ w hwH).2.2.1.symm (he_disj_H t₀ w hwH).2.2.2.symm
            rw [← hsum] at hle
            exact le_trans hle (Finset.sum_le_sum_of_subset Finset.inter_subset_left)
        simp only [MK]
        constructor
        · rintro ⟨hall, hns⟩
          refine ⟨?_, fun t ht => ?_, fun h => hns (hsym_eq.mpr h)⟩
          · have := hall t₀ (by simp [t₀])
            rwa [hsub_t0_u, hsub_t0_v] at this
          · have hne : t ≠ t₀ := fun h => by subst h; simp [t₀] at ht
            have := hall t (by omega)
            rw [hsub_other (eu t) (he_ind t t₀ hne).1 (he_ind t t₀ hne).2.1,
                hsub_other (ev t) (he_ind t t₀ hne).2.2.1 (he_ind t t₀ hne).2.2.2.1] at this
            exact this
        · rintro ⟨h0, hall, hns⟩
          refine ⟨fun t ht => ?_, fun h => hns (hsym_eq.mp h)⟩
          by_cases htk : t.val < k
          · have hne : t ≠ t₀ := fun h => by subst h; simp [t₀] at htk
            have := hall t htk
            rw [← hsub_other (eu t) (he_ind t t₀ hne).1 (he_ind t t₀ hne).2.1,
                ← hsub_other (ev t) (he_ind t t₀ hne).2.2.1 (he_ind t t₀ hne).2.2.2.1] at this
            exact this
          · have ht0 : t = t₀ := Fin.ext (by simp [t₀]; omega)
            subst ht0
            rwa [hsub_t0_u, hsub_t0_v]
      have hres := koszul_adjoin_edge K (eu t₀) (ev t₀) huv (aK (k + 1)) ha_u ha_v hsplit
        (by rw [ha_step]; exact ih (by omega))
      simpa [add_assoc] using hres
  have hMm := hstep m le_rfl
  -- Now prove MK m (subVec (aK m) S) ↔ ¬ IsSymbolicMonomial G s (subVec (aK m) S) for ALL S!
  have hiff_G : ∀ S, MK m (subVec (aK m) S) ↔ ¬ IsSymbolicMonomial G s (subVec (aK m) S) := by
    intro S
    let b := subVec (aK m) S
    have hb_out : ∀ w, w ∉ H → (∀ t : Fin m, w ≠ eu t ∧ w ≠ ev t) → b w = 0 := by
      intro w hw hne
      have := haK_out m le_rfl w hw (fun t _ => hne t)
      simp [b, subVec, this]
    have hb_edge : ∀ t : Fin m,
        (b (eu t) = cap t ∨ b (eu t) = cap t - 1) ∧ (b (ev t) = cap t ∨ b (ev t) = cap t - 1) := by
      intro t
      have ⟨hu, hv⟩ := haK_edge m le_rfl t t.isLt
      constructor
      · by_cases h : eu t ∈ S <;> simp [b, subVec, hu, h]
      · by_cases h : ev t ∈ S <;> simp [b, subVec, hv, h]
    constructor
    · rintro ⟨hall, hns⟩ hsym
      -- From ¬ IsSymbolicMonomial (indGraph G H) 1 b, pick vertex cover C_H of G[H] with sum = 0!
      simp only [IsSymbolicMonomial] at hns
      push Not at hns
      obtain ⟨CH, hCH_cov, hCH_lt⟩ := hns
      change ∑ w ∈ CH, b w < 1 at hCH_lt
      have hCH_0 : ∑ w ∈ CH, b w = 0 := by omega
      -- Choose for each t : Fin m one endpoint c(t) ∈ {eu t, ev t} with b (c t) < cap t
      let pick : Fin m → Fin n := fun t => if b (eu t) < cap t then eu t else ev t
      have hpick_val : ∀ t : Fin m, b (pick t) = cap t - 1 := by
        intro t
        have hlt : b (eu t) < cap t ∨ b (ev t) < cap t := hall t t.isLt
        have ⟨hu, hv⟩ := hb_edge t
        have hcpos : 0 < cap t := by simp only [cap]; split_ifs <;> omega
        simp only [pick]
        by_cases h : b (eu t) < cap t
        · rw [if_pos h]; omega
        · rw [if_neg h]; have h2 := hlt.resolve_left h; omega
      -- Build vertex cover C of G: (CH ∩ H) ∪ {pick t : t} ∪ (univ \ (H ∪ {eu t, ev t}))
      let Eset : Finset (Fin n) := Finset.univ.image eu ∪ Finset.univ.image ev
      let C : Finset (Fin n) := (CH ∩ H) ∪ Finset.univ.image pick ∪ (Finset.univ \ (H ∪ Eset))
      have hC_cov : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := by
        intro u v huv
        by_cases huH : u ∈ H
        · by_cases hvH : v ∈ H
          · rcases hCH_cov u v ⟨huH, hvH, huv⟩ with hu | hv
            · left; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huH⟩))
            · right; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvH⟩))
          · right
            have hvE : v ∉ Eset := by
              simp only [Eset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
              refine ⟨fun t ht => ?_, fun t ht => ?_⟩
              · rw [← ht] at huv; exact (he_disj_H t u huH).1 huv.symm
              · rw [← ht] at huv; exact (he_disj_H t u huH).2.1 huv.symm
            exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvH, hvE]⟩)
        · by_cases huE : u ∈ Eset
          · by_cases hvH : v ∈ H
            · exfalso
              simp only [Eset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at huE
              rcases huE with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact (he_disj_H t v hvH).1 huv
              · exact (he_disj_H t v hvH).2.1 huv
            · by_cases hvE : v ∈ Eset
              · simp only [Eset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at huE hvE
                rcases huE with ⟨t₁, rfl⟩ | ⟨t₁, rfl⟩ <;> rcases hvE with ⟨t₂, rfl⟩ | ⟨t₂, rfl⟩
                · exfalso
                  by_cases h12 : t₁ = t₂
                  · subst h12; exact G.loopless.irrefl _ huv
                  · exact (he_ind t₁ t₂ h12).2.2.2.2.1 huv
                · have h12 : t₁ = t₂ := by
                    by_contra hne; exact (he_ind t₁ t₂ hne).2.2.2.2.2.1 huv
                  subst h12
                  by_cases hp : b (eu t₁) < cap t₁
                  · left; exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨t₁, Finset.mem_univ _, by simp [pick, hp]⟩))
                  · right; exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨t₁, Finset.mem_univ _, by simp [pick, hp]⟩))
                · have h12 : t₁ = t₂ := by
                    by_contra hne; exact (he_ind t₁ t₂ hne).2.2.2.2.2.2.1 huv
                  subst h12
                  by_cases hp : b (eu t₁) < cap t₁
                  · right; exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨t₁, Finset.mem_univ _, by simp [pick, hp]⟩))
                  · left; exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨t₁, Finset.mem_univ _, by simp [pick, hp]⟩))
                · exfalso
                  by_cases h12 : t₁ = t₂
                  · subst h12; exact G.loopless.irrefl _ huv
                  · exact (he_ind t₁ t₂ h12).2.2.2.2.2.2.2 huv
              · right; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvH, hvE]⟩)
          · left; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huH, huE]⟩)
      have hC_sum : ∑ w ∈ C, b w ≤ s - 1 := by
        have hsum_un : ∀ (A B : Finset (Fin n)), ∑ w ∈ A ∪ B, b w ≤ ∑ w ∈ A, b w + ∑ w ∈ B, b w := by
          intro A B; have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := b); omega
        have h1 : ∑ w ∈ C, b w ≤ (∑ w ∈ CH ∩ H, b w) + (∑ w ∈ Finset.univ.image pick, b w) +
            (∑ w ∈ Finset.univ \ (H ∪ Eset), b w) := by
          calc ∑ w ∈ C, b w
              ≤ ∑ w ∈ (CH ∩ H) ∪ Finset.univ.image pick, b w + ∑ w ∈ Finset.univ \ (H ∪ Eset), b w :=
                hsum_un _ _
            _ ≤ (∑ w ∈ CH ∩ H, b w + ∑ w ∈ Finset.univ.image pick, b w) +
                  ∑ w ∈ Finset.univ \ (H ∪ Eset), b w :=
                Nat.add_le_add_right (hsum_un _ _) _
        have hCH_sub : ∑ w ∈ CH ∩ H, b w = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans hCH_0.le)
        have hout_zero : ∑ w ∈ Finset.univ \ (H ∪ Eset), b w = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Eset,
            Finset.mem_image, not_or, not_exists] at hw
          exact hb_out w hw.1 (fun t => ⟨fun h => hw.2.1 t h.symm, fun h => hw.2.2 t h.symm⟩)
        have hpick_le : ∑ w ∈ Finset.univ.image pick, b w ≤ s - 1 := by
          have hle := Finset.sum_image_le_of_nonneg (f := b) (g := pick) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
          refine le_trans hle ?_
          have hsum_t : ∑ t : Fin m, b (pick t) = s - 1 := by
            let t0 : Fin m := ⟨0, hm⟩
            rw [Finset.sum_eq_single t0]
            · rw [hpick_val t0]; simp [cap, t0]
            · intro t _ hne
              rw [hpick_val t]
              have ht0 : t.val ≠ 0 := fun h => hne (Fin.ext h)
              simp [cap, ht0]
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hsum_t.le
        omega
      have hge : s ≤ ∑ w ∈ C, b w := hsym C hC_cov
      omega
    · intro hnsym
      simp only [IsSymbolicMonomial] at hnsym
      push Not at hnsym
      obtain ⟨C, hC_cov, hC_lt⟩ := hnsym
      change ∑ w ∈ C, b w < s at hC_lt
      -- Restrict C to each edge {eu t, ev t} and to H!
      have hE_ge : ∀ t : Fin m, min (b (eu t)) (b (ev t)) ≤
          (if eu t ∈ C then b (eu t) else 0) + (if ev t ∈ C then b (ev t) else 0) := by
        intro t
        rcases hC_cov (eu t) (ev t) (he_adj t) with hu | hv
        · by_cases hv : ev t ∈ C <;> simp [hu, hv]
        · by_cases hu : eu t ∈ C <;> simp [hu, hv]
      -- Since all edges {eu t, ev t} and H are pairwise disjoint, sum over C is >= sum of mins + sum over C ∩ H!
      let Dset : Finset (Fin n) := Finset.univ.biUnion fun t : Fin m => {eu t, ev t}
      have hD_disj_H : Disjoint Dset H := by
        rw [Finset.disjoint_left]
        intro w hwD hwH
        simp only [Dset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hwD
        obtain ⟨t, rfl | rfl⟩ := hwD
        · exact (he_disj_H t _ hwH).2.2.1 rfl
        · exact (he_disj_H t _ hwH).2.2.2 rfl
      have hD_sum : ∑ w ∈ C ∩ Dset, b w =
          ∑ t : Fin m, ((if eu t ∈ C then b (eu t) else 0) + (if ev t ∈ C then b (ev t) else 0)) := by
        have hrew : C ∩ Dset = Finset.univ.biUnion fun t : Fin m => C ∩ {eu t, ev t} := by
          ext w; simp [Dset]
        rw [hrew, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun t _ => ?_
          have huv : eu t ≠ ev t := G.ne_of_adj (he_adj t)
          by_cases hu : eu t ∈ C <;> by_cases hv : ev t ∈ C
          · have : C ∩ {eu t, ev t} = {eu t, ev t} := by
              ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
            rw [this, Finset.sum_pair huv]; simp [hu, hv]
          · have : C ∩ {eu t, ev t} = {eu t} := by
              ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hw, h⟩ => h.resolve_right (fun heq => hv (heq ▸ hw)), fun heq => ⟨heq ▸ hu, Or.inl heq⟩⟩
            rw [this]; simp [hu, hv]
          · have : C ∩ {eu t, ev t} = {ev t} := by
              ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hw, h⟩ => h.resolve_left (fun heq => hu (heq ▸ hw)), fun heq => ⟨heq ▸ hv, Or.inr heq⟩⟩
            rw [this]; simp [hu, hv]
          · have : C ∩ {eu t, ev t} = ∅ := by
              ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and, not_or]
              intro hw; exact ⟨fun h => hu (h ▸ hw), fun h => hv (h ▸ hw)⟩
            rw [this]; simp [hu, hv]
        · intro t₁ _ t₂ _ h12
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w h1 h2
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1.2 with rfl | rfl <;> rcases h2.2 with h | h
          · exact (he_ind t₁ t₂ h12).1 h
          · exact (he_ind t₁ t₂ h12).2.1 h
          · exact (he_ind t₁ t₂ h12).2.2.1 h
          · exact (he_ind t₁ t₂ h12).2.2.2.1 h
      have hC_ge : (∑ t : Fin m, min (b (eu t)) (b (ev t))) + (∑ w ∈ C ∩ H, b w) ≤ ∑ w ∈ C, b w := by
        have hsub : (C ∩ Dset) ∪ (C ∩ H) ⊆ C := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hdisj : Disjoint (C ∩ Dset) (C ∩ H) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hD_disj_H
        calc (∑ t : Fin m, min (b (eu t)) (b (ev t))) + (∑ w ∈ C ∩ H, b w)
            ≤ (∑ w ∈ C ∩ Dset, b w) + (∑ w ∈ C ∩ H, b w) := by
              rw [hD_sum]; exact Nat.add_le_add_right (Finset.sum_le_sum fun t _ => hE_ge t) _
          _ = ∑ w ∈ (C ∩ Dset) ∪ (C ∩ H), b w := (Finset.sum_union hdisj).symm
          _ ≤ ∑ w ∈ C, b w := Finset.sum_le_sum_of_subset hsub
      -- Note min(b(eu 0), b(ev 0)) ≥ s - 1 always!
      let t0 : Fin m := ⟨0, hm⟩
      have hmin0 : s - 1 ≤ min (b (eu t0)) (b (ev t0)) := by
        have ⟨hu, hv⟩ := hb_edge t0
        have htu : b (eu t0) = s ∨ b (eu t0) = s - 1 := by simpa [cap, t0] using hu
        have htv : b (ev t0) = s ∨ b (ev t0) = s - 1 := by simpa [cap, t0] using hv
        omega
      have hsum_mins : min (b (eu t0)) (b (ev t0)) ≤ ∑ t : Fin m, min (b (eu t)) (b (ev t)) :=
        Finset.single_le_sum (f := fun t : Fin m => min (b (eu t)) (b (ev t))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t0)
      refine ⟨fun t _ => ?_, ?_⟩
      · change b (eu t) < cap t ∨ b (ev t) < cap t
        by_contra hge
        push Not at hge
        by_cases ht0 : t = t0
        · subst ht0
          have hcap0 : cap t0 = s := by simp [cap, t0]
          rw [hcap0] at hge
          have : s ≤ min (b (eu t0)) (b (ev t0)) := by omega
          omega
        · have hcap1 : cap t = 1 := by simp [cap, show t.val ≠ 0 from fun h => ht0 (Fin.ext h)]
          have h1 : 1 ≤ min (b (eu t)) (b (ev t)) := by rw [hcap1] at hge; omega
          have h2 : min (b (eu t0)) (b (ev t0)) + min (b (eu t)) (b (ev t)) ≤
              ∑ t' : Fin m, min (b (eu t')) (b (ev t')) := by
            have hsub : ({t0, t} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
            calc min (b (eu t0)) (b (ev t0)) + min (b (eu t)) (b (ev t))
                = ∑ t' ∈ ({t0, t} : Finset (Fin m)), min (b (eu t')) (b (ev t')) :=
                  (Finset.sum_pair (f := fun t' : Fin m => min (b (eu t')) (b (ev t'))) (Ne.symm ht0)).symm
              _ ≤ ∑ t' : Fin m, min (b (eu t')) (b (ev t')) := Finset.sum_le_sum_of_subset hsub
          omega
      · intro hsymH
        have hCH_cov : ∀ u v, (indGraph G H).Adj u v → u ∈ C ∩ H ∨ v ∈ C ∩ H := by
          intro u v huv
          rcases hC_cov u v huv.2.2 with hu | hv
          · left; exact Finset.mem_inter.mpr ⟨hu, huv.1⟩
          · right; exact Finset.mem_inter.mpr ⟨hv, huv.2.1⟩
        have h1 : 1 ≤ ∑ w ∈ C ∩ H, b w := hsymH (C ∩ H) hCH_cov
        omega
  -- Transport HasNonzeroQHom from MK m to ¬ IsSymbolicMonomial G s at aK m!
  have hG_hom : HasNonzeroQHom K (fun b => ¬ IsSymbolicMonomial G s b) (aK m) (i + m) := by
    obtain ⟨z, hz, hcyc, hnb⟩ := hMm
    refine ⟨z, fun S hne => ?_, fun S hS => hcyc S ((hiff_G S).mpr hS), ?_⟩
    · have ⟨h1, h2, h3⟩ := hz S hne
      exact ⟨h1, h2, (hiff_G S).mp h3⟩
    · rintro ⟨w, hw, hbw⟩
      refine hnb ⟨w, fun S hne => ?_, fun S hS => hbw S ((hiff_G S).mp hS)⟩
      have ⟨h1, h2, h3⟩ := hw S hne
      exact ⟨h1, h2, (hiff_G S).mpr h3⟩
  have hle := hregG (aK m) (i + m) hG_hom
  -- Compute ∑ w, aK m w = (∑ w, aH w) + 2 * s + 2 * (m - 1)!
  let Dset : Finset (Fin n) := Finset.univ.biUnion fun t : Fin m => {eu t, ev t}
  have hD_disj_H : Disjoint Dset H := by
    rw [Finset.disjoint_left]
    intro w hwD hwH
    simp only [Dset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hwD
    obtain ⟨t, rfl | rfl⟩ := hwD
    · exact (he_disj_H t _ hwH).2.2.1 rfl
    · exact (he_disj_H t _ hwH).2.2.2 rfl
  have hsum_aK : ∑ w : Fin n, aK m w = (∑ w : Fin n, aH w) + (2 * s + 2 * (m - 1)) := by
    have h1 : ∑ w : Fin n, aK m w = ∑ w ∈ Dset ∪ H, aK m w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnot => ?_
      simp only [Finset.mem_union, Dset, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or, not_exists] at hnot
      exact haK_out m le_rfl w hnot.2 (fun t _ => hnot.1 t)
    have h2 : ∑ w ∈ H, aK m w = ∑ w : Fin n, aH w := by
      calc ∑ w ∈ H, aK m w = ∑ w ∈ H, aH w := Finset.sum_congr rfl fun w hw => haK_H m le_rfl w hw
        _ = ∑ w : Fin n, aH w := Finset.sum_subset (Finset.subset_univ _) fun w _ hw => haH_zero w hw
    have h3 : ∑ w ∈ Dset, aK m w = 2 * s + 2 * (m - 1) := by
      rw [Finset.sum_biUnion]
      · have hpair : ∀ t : Fin m, ∑ w ∈ ({eu t, ev t} : Finset (Fin n)), aK m w = 2 * cap t := by
          intro t
          rw [Finset.sum_pair (G.ne_of_adj (he_adj t)),
            (haK_edge m le_rfl t t.isLt).1, (haK_edge m le_rfl t t.isLt).2]
          omega
        simp_rw [hpair]
        let t0 : Fin m := ⟨0, hm⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
        have ht0_val : 2 * cap t0 = 2 * s := by simp [cap, t0]
        have hrest : ∑ t ∈ Finset.univ.erase t0, 2 * cap t = 2 * (m - 1) := by
          have heq : ∀ t ∈ Finset.univ.erase t0, 2 * cap t = 2 := by
            intro t ht
            have hne : t.val ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
            simp [cap, hne]
          rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t0),
            Finset.card_univ, Fintype.card_fin]
          simp [mul_comm]
        rw [ht0_val, hrest]
      · intro t₁ _ t₂ _ h12
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact (he_ind t₁ t₂ h12).1 h
        · exact (he_ind t₁ t₂ h12).2.1 h
        · exact (he_ind t₁ t₂ h12).2.2.1 h
        · exact (he_ind t₁ t₂ h12).2.2.2.1 h
    rw [h1, Finset.sum_union hD_disj_H, h2, h3, add_comm]
  rw [hsum_aK] at hle
  omega

/-! ### Part 3: Seyed Fakhari colon bound (Lemma 2.9) -/

private def edgeInd {n : ℕ} (u v : Fin n) : Exponent n :=
  fun w => (if w = u then 1 else 0) + (if w = v then 1 else 0)

private lemma isSymbolicOne_iff_edge {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) :
    IsSymbolicMonomial G 1 a ↔ ∃ u v, G.Adj u v ∧ 0 < a u ∧ 0 < a v := by
  classical
  constructor
  · intro h
    by_contra hno
    push Not at hno
    let C : Finset (Fin n) := Finset.univ.filter (fun u => a u = 0)
    have hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := by
      intro u v huv
      by_cases hau : a u = 0
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩
      · right
        have := hno u v huv (Nat.pos_of_ne_zero hau)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.eq_zero_of_le_zero this⟩
    have hle := h C hC
    have h0 : ∑ u ∈ C, a u = 0 := Finset.sum_eq_zero fun u hu => (Finset.mem_filter.mp hu).2
    omega
  · rintro ⟨u, v, huv, hau, hav⟩ C hC
    rcases hC u v huv with hu | hv
    · exact le_trans hau (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu)
    · exact le_trans hav (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv)

private lemma qreg_indGraph_addVars_inv {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) {r : ℤ}
    (hreg : QRegLe K (fun a => ¬ (IsSymbolicMonomial (indGraph G (Finset.univ \ A)) 1 a ∨
        ∃ w ∈ A, 0 < a w)) r) :
    QRegLe K (fun a => ¬ IsSymbolicMonomial (indGraph G (Finset.univ \ A)) 1 a) r := by
  classical
  let H := Finset.univ \ A
  intro a i hhom
  have haA : ∀ w ∈ A, a w = 0 := by
    intro w hw
    refine qhom_eq_zero_of_indep_coord K w (fun b c => ?_) hhom
    apply not_iff_not.mpr
    simp only [isSymbolicOne_iff_edge, indGraph]
    constructor <;> rintro ⟨u, v, ⟨huH, hvH, huv⟩, hu, hv⟩
    · have huw : u ≠ w := fun h => (Finset.mem_sdiff.mp huH).2 (h ▸ hw)
      have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hvH).2 (h ▸ hw)
      exact ⟨u, v, ⟨huH, hvH, huv⟩, by simpa [huw] using hu, by simpa [hvw] using hv⟩
    · have huw : u ≠ w := fun h => (Finset.mem_sdiff.mp huH).2 (h ▸ hw)
      have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hvH).2 (h ▸ hw)
      exact ⟨u, v, ⟨huH, hvH, huv⟩, by simpa [huw] using hu, by simpa [hvw] using hv⟩
  have hiff : ∀ S, (¬ IsSymbolicMonomial (indGraph G H) 1 (subVec a S)) ↔
      ¬ (IsSymbolicMonomial (indGraph G H) 1 (subVec a S) ∨ ∃ w ∈ A, 0 < (subVec a S) w) := by
    intro S
    have hno : ¬ ∃ w ∈ A, 0 < (subVec a S) w := by
      rintro ⟨w, hw, hpos⟩
      have := haA w hw
      simp [subVec, this] at hpos
    simp [hno]
  obtain ⟨z, hz, hcyc, hnb⟩ := hhom
  refine hreg a i ⟨z, fun S hne => ?_, fun S hS => hcyc S ((hiff S).mpr hS), ?_⟩
  · have ⟨h1, h2, h3⟩ := hz S hne
    exact ⟨h1, h2, (hiff S).mp h3⟩
  · rintro ⟨w, hw, hbw⟩
    refine hnb ⟨w, fun S hne => ?_, fun S hS => hbw S ((hiff S).mp hS)⟩
    have ⟨h1, h2, h3⟩ := hw S hne
    exact ⟨h1, h2, (hiff S).mpr h3⟩

private lemma seyed_fakhari_one {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : G.Adj u v) {r : ℤ}
    (hreg : QRegLe K (fun a => ¬ IsSymbolicMonomial G 1 a) r) :
    QRegLe K (fun a => ¬ colonMonIdeal (IsSymbolicMonomial G 2) (edgeInd u v) a) r := by
  classical
  let I₁ := colonVarIdeal (IsSymbolicMonomial G 1) u
  let I₂ := colonVarIdeal (IsSymbolicMonomial G 1) v
  have hne : u ≠ v := G.ne_of_adj huv
  -- 1. Show colonMonIdeal (I(G)^(2)) (uv) = I₁ ∧ I₂
  have hcolon_eq : ∀ a, colonMonIdeal (IsSymbolicMonomial G 2) (edgeInd u v) a ↔ I₁ a ∧ I₂ a := by
    intro a
    constructor
    · intro h
      constructor
      · intro C hC
        by_cases huC : u ∈ C
        · have : 1 ≤ addVec a (eVec u) u := by simp [addVec, eVec]
          exact le_trans this (Finset.single_le_sum (fun _ _ => Nat.zero_le _) huC)
        · have hvC : v ∈ C := (hC u v huv).resolve_left huC
          have h2 := h C hC
          have hsum_e : ∑ w ∈ C, edgeInd u v w = 1 := by
            simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, hvC,
              ↓reduceIte, zero_add]
          have hsum_a : ∑ w ∈ C, addVec a (edgeInd u v) w = (∑ w ∈ C, a w) + ∑ w ∈ C, edgeInd u v w :=
            Finset.sum_add_distrib
          have hsum_eu : ∑ w ∈ C, addVec a (eVec u) w = ∑ w ∈ C, a w :=
            Finset.sum_congr rfl fun w hw => by
              have hwu : w ≠ u := fun h => huC (h ▸ hw)
              simp [addVec, eVec, hwu]
          rw [hsum_eu]; rw [hsum_a, hsum_e] at h2; omega
      · intro C hC
        by_cases hvC : v ∈ C
        · have : 1 ≤ addVec a (eVec v) v := by simp [addVec, eVec]
          exact le_trans this (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvC)
        · have huC : u ∈ C := (hC u v huv).resolve_right hvC
          have h2 := h C hC
          have hsum_e : ∑ w ∈ C, edgeInd u v w = 1 := by
            simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, hvC,
              ↓reduceIte, add_zero]
          have hsum_a : ∑ w ∈ C, addVec a (edgeInd u v) w = (∑ w ∈ C, a w) + ∑ w ∈ C, edgeInd u v w :=
            Finset.sum_add_distrib
          have hsum_ev : ∑ w ∈ C, addVec a (eVec v) w = ∑ w ∈ C, a w :=
            Finset.sum_congr rfl fun w hw => by
              have hwv : w ≠ v := fun h => hvC (h ▸ hw)
              simp [addVec, eVec, hwv]
          rw [hsum_ev]; rw [hsum_a, hsum_e] at h2; omega
    · rintro ⟨h1, h2⟩ C hC
      have hsum_a : ∑ w ∈ C, addVec a (edgeInd u v) w = (∑ w ∈ C, a w) + ∑ w ∈ C, edgeInd u v w :=
        Finset.sum_add_distrib
      rw [hsum_a]
      by_cases huC : u ∈ C
      · by_cases hvC : v ∈ C
        · have hsum_e : ∑ w ∈ C, edgeInd u v w = 2 := by
            simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, hvC, ↓reduceIte]
          omega
        · have hsum_e : ∑ w ∈ C, edgeInd u v w = 1 := by
            simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, hvC, ↓reduceIte, add_zero]
          have hge := h2 C hC
          have hsum_ev : ∑ w ∈ C, addVec a (eVec v) w = ∑ w ∈ C, a w :=
            Finset.sum_congr rfl fun w hw => by
              have hwv : w ≠ v := fun h => hvC (h ▸ hw)
              simp [addVec, eVec, hwv]
          rw [hsum_ev] at hge; omega
      · have hvC : v ∈ C := (hC u v huv).resolve_left huC
        have hsum_e : ∑ w ∈ C, edgeInd u v w = 1 := by
          simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, hvC, ↓reduceIte, zero_add]
        have hge := h1 C hC
        have hsum_eu : ∑ w ∈ C, addVec a (eVec u) w = ∑ w ∈ C, a w :=
          Finset.sum_congr rfl fun w hw => by
            have hwu : w ≠ u := fun h => huC (h ▸ hw)
            simp [addVec, eVec, hwu]
        rw [hsum_eu] at hge; omega
  -- 2. Characterize I₁ ∨ I₂ = I(G[H]) + (L) where L = N_G(u) ∪ N_G(v), H = univ \ L
  let L : Finset (Fin n) := Finset.univ.filter (fun w => G.Adj u w ∨ G.Adj v w)
  let H : Finset (Fin n) := Finset.univ \ L
  have hsum_eq : ∀ a, (I₁ a ∨ I₂ a) ↔ IsSymbolicMonomial (indGraph G H) 1 a ∨ ∃ w ∈ L, 0 < a w := by
    intro a
    simp only [I₁, I₂, colonVarIdeal, isSymbolicOne_iff_edge, indGraph]
    constructor
    · rintro (⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩)
      · by_cases hxu : x = u
        · subst x
          have hyu : y ≠ u := G.ne_of_adj hxy |>.symm
          have hypos : 0 < a y := by simpa [addVec, eVec, hyu] using hy
          exact Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hxy⟩, hypos⟩
        · by_cases hyu : y = u
          · subst y
            have hxpos : 0 < a x := by simpa [addVec, eVec, hxu] using hx
            exact Or.inr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hxy.symm⟩, hxpos⟩
          · have hxpos : 0 < a x := by simpa [addVec, eVec, hxu] using hx
            have hypos : 0 < a y := by simpa [addVec, eVec, hyu] using hy
            by_cases hxL : x ∈ L
            · exact Or.inr ⟨x, hxL, hxpos⟩
            · by_cases hyL : y ∈ L
              · exact Or.inr ⟨y, hyL, hypos⟩
              · exact Or.inl ⟨x, y, ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxL⟩,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyL⟩, hxy⟩, hxpos, hypos⟩
      · by_cases hxv : x = v
        · subst x
          have hyv : y ≠ v := G.ne_of_adj hxy |>.symm
          have hypos : 0 < a y := by simpa [addVec, eVec, hyv] using hy
          exact Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hxy⟩, hypos⟩
        · by_cases hyv : y = v
          · subst y
            have hxpos : 0 < a x := by simpa [addVec, eVec, hxv] using hx
            exact Or.inr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hxy.symm⟩, hxpos⟩
          · have hxpos : 0 < a x := by simpa [addVec, eVec, hxv] using hx
            have hypos : 0 < a y := by simpa [addVec, eVec, hyv] using hy
            by_cases hxL : x ∈ L
            · exact Or.inr ⟨x, hxL, hxpos⟩
            · by_cases hyL : y ∈ L
              · exact Or.inr ⟨y, hyL, hypos⟩
              · exact Or.inl ⟨x, y, ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxL⟩,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyL⟩, hxy⟩, hxpos, hypos⟩
    · rintro (⟨x, y, ⟨_, _, hxy⟩, hx, hy⟩ | ⟨w, hwL, hwpos⟩)
      · left; exact ⟨x, y, hxy, by simp [addVec]; omega, by simp [addVec]; omega⟩
      · rcases (Finset.mem_filter.mp hwL).2 with huw | hvw
        · left; exact ⟨u, w, huw, by simp [addVec, eVec], by simp [addVec]; omega⟩
        · right; exact ⟨v, w, hvw, by simp [addVec, eVec], by simp [addVec]; omega⟩
  -- 3. Bound reg(R / I(G[H])) ≤ r - 1 using matching_plus_residual_lower_bound (m = 1, s = 1)
  have hregH : QRegLe K (fun a => ¬ IsSymbolicMonomial (indGraph G H) 1 a) (r - 1) := by
    have hdisjH : ∀ (_ : Fin 1), ∀ w ∈ H, ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ u ≠ w ∧ v ≠ w := by
      intro _ w hwH
      have hwL := (Finset.mem_sdiff.mp hwH).2
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hwL
      refine ⟨hwL.1, hwL.2, ?_, ?_⟩
      · intro h; subst h; exact hwL.2 huv.symm
      · intro h; subst h; exact hwL.1 huv
    have hind : ∀ t₁ t₂ : Fin 1, t₁ ≠ t₂ →
        u ≠ u ∧ u ≠ v ∧ v ≠ u ∧ v ≠ v ∧ ¬ G.Adj u u ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u ∧ ¬ G.Adj v v := by
      intro t₁ t₂ h; exact absurd (Subsingleton.elim t₁ t₂) h
    have hres := matching_plus_residual_lower_bound K G 1 (by omega) H 1 (by omega)
      (fun _ => u) (fun _ => v) (fun _ => huv) hdisjH hind hreg
    exact qreg_mono_r K hres (by omega)
  have hreg12 : QRegLe K (fun a => ¬ (I₁ a ∨ I₂ a)) (r - 1) := by
    have h1 := qreg_add_vars K (isMonomialIdeal_symbolic (indGraph G H) 1) L hregH
    exact (qreg_iff_eq K (fun a => not_iff_not.mpr (hsum_eq a).symm) (r - 1)).mp h1
  have hreg1 : QRegLe K (fun a => ¬ I₁ a) r := qreg_colon_var K (isMonomialIdeal_symbolic G 1) u hreg
  have hreg2 : QRegLe K (fun a => ¬ I₂ a) r := qreg_colon_var K (isMonomialIdeal_symbolic G 1) v hreg
  have hmv := qreg_mayer_vietoris K (isMonomialIdeal_colonMon (isMonomialIdeal_symbolic G 1) (eVec u))
    (isMonomialIdeal_colonMon (isMonomialIdeal_symbolic G 1) (eVec v)) hreg1 hreg2 hreg12
  exact (qreg_iff_eq K (fun a => not_iff_not.mpr (hcolon_eq a).symm) r).mp hmv

private def sfGraph {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ((G.Adj u x ∧ G.Adj v y) ∨ (G.Adj v x ∧ G.Adj u y)))
  symm := ⟨fun x y h => by
    rcases h with h1 | ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl h1.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨h2, h1⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h1 | ⟨hne, _⟩
    · exact G.loopless.irrefl x h1
    · exact hne rfl⟩

private lemma sum_fin_succ {m : ℕ} (f : Fin (m + 1) → ℕ) :
    ∑ t : Fin (m + 1), f t = f ⟨0, Nat.succ_pos m⟩ + ∑ t : Fin m, f t.succ := by
  classical
  let z0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  congr 1
  refine Finset.sum_bij (fun t _ => t.succ) ?_ ?_ ?_ ?_ |>.symm
  · intro t _; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero t, Finset.mem_univ _⟩
  · intro t₁ _ t₂ _ h; exact Fin.succ_injective _ h
  · intro t ht
    have hne : t.val ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
    exact ⟨⟨t.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [Fin.succ]; omega)⟩
  · intro _ _; rfl

open Classical in
private lemma seyed_fakhari_lemma32 {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : G.Adj u v)
    (a : Exponent n) :
    let A : Finset (Fin n) := Finset.univ.filter (fun t => G.Adj u t ∧ G.Adj v t)
    colonMonIdeal (IsSymbolicMonomial G 2) (edgeInd u v) a ↔
      IsSymbolicMonomial (indGraph (sfGraph G u v) (Finset.univ \ A)) 1 a ∨ ∃ t ∈ A, 0 < a t := by
  classical
  intro A
  let G' := sfGraph G u v
  let H' := Finset.univ \ A
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨hns, hA0⟩ := hnot
    rw [isSymbolicOne_iff_edge] at hns
    push Not at hns
    -- Show S_pos = {w : 0 < a w} is independent in G, disjoint from A, and cannot meet both N(u) and N(v)
    have hA_zero : ∀ t, G.Adj u t → G.Adj v t → a t = 0 := fun t h1 h2 =>
      Nat.eq_zero_of_le_zero (hA0 t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
    have hindG : ∀ x y, G.Adj x y → a x = 0 ∨ a y = 0 := by
      intro x y hxy
      by_cases hx0 : a x = 0
      · exact Or.inl hx0
      · by_cases hy0 : a y = 0
        · exact Or.inr hy0
        · exfalso
          have hxA : x ∉ A := by intro hxA; have := hA0 x hxA; omega
          have hyA : y ∉ A := by intro hyA; have := hA0 y hyA; omega
          have hle := hns x y ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyA⟩, Or.inl hxy⟩ (Nat.pos_of_ne_zero hx0)
          omega
    -- Either no positive vertex is adjacent to u, or none is adjacent to v!
    have hmiss : (∀ x, G.Adj u x → a x = 0) ∨ (∀ y, G.Adj v y → a y = 0) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨x, hux, hxne⟩, ⟨y, hvy, hyne⟩⟩ := hboth
      have hxy : x ≠ y := by intro heq; subst heq; exact hxne (hA_zero x hux hvy)
      have hxA : x ∉ A := by intro hxA; have := hA0 x hxA; omega
      have hyA : y ∉ A := by intro hyA; have := hA0 y hyA; omega
      have hle := hns x y ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyA⟩, Or.inr ⟨hxy, Or.inl ⟨hux, hvy⟩⟩⟩
        (Nat.pos_of_ne_zero hxne)
      omega
    rcases hmiss with hmiss_u | hmiss_v
    · let C : Finset (Fin n) := Finset.univ.filter (fun w => a w = 0 ∧ w ≠ u)
      have hC_cov : ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C := by
        intro x y hxy
        by_cases hxu : x = u
        · subst hxu; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss_u y hxy, (G.ne_of_adj hxy).symm⟩
        · by_cases hyu : y = u
          · subst hyu; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss_u x hxy.symm, hxu⟩
          · rcases hindG x y hxy with hx0 | hy0
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hxu⟩
            · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, hyu⟩
      have hge := h C hC_cov
      have hsum_a : ∑ w ∈ C, addVec a (edgeInd u v) w = (∑ w ∈ C, a w) + ∑ w ∈ C, edgeInd u v w :=
        Finset.sum_add_distrib
      have ha0 : ∑ w ∈ C, a w = 0 := Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp hw).2.1
      have huC : u ∉ C := by simp [C]
      have hsum_e : ∑ w ∈ C, edgeInd u v w ≤ 1 := by
        simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, ↓reduceIte, zero_add]
        split_ifs <;> omega
      rw [hsum_a, ha0] at hge; omega
    · let C : Finset (Fin n) := Finset.univ.filter (fun w => a w = 0 ∧ w ≠ v)
      have hC_cov : ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C := by
        intro x y hxy
        by_cases hxv : x = v
        · subst hxv; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss_v y hxy, (G.ne_of_adj hxy).symm⟩
        · by_cases hyv : y = v
          · subst hyv; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss_v x hxy.symm, hxv⟩
          · rcases hindG x y hxy with hx0 | hy0
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hxv⟩
            · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, hyv⟩
      have hge := h C hC_cov
      have hsum_a : ∑ w ∈ C, addVec a (edgeInd u v) w = (∑ w ∈ C, a w) + ∑ w ∈ C, edgeInd u v w :=
        Finset.sum_add_distrib
      have ha0 : ∑ w ∈ C, a w = 0 := Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp hw).2.1
      have hvC : v ∉ C := by simp [C]
      have hsum_e : ∑ w ∈ C, edgeInd u v w ≤ 1 := by
        simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', hvC, ↓reduceIte, add_zero]
        split_ifs <;> omega
      rw [hsum_a, ha0] at hge; omega
  · rintro (hsym | ⟨t, htA, htpos⟩) C hC
    · rw [isSymbolicOne_iff_edge] at hsym
      obtain ⟨x, y, ⟨_, _, hxy⟩, hxpos, hypos⟩ := hsym
      have hsum_a : ∑ w ∈ C, addVec a (edgeInd u v) w = (∑ w ∈ C, a w) + ∑ w ∈ C, edgeInd u v w :=
        Finset.sum_add_distrib
      rw [hsum_a]
      have he_ge : 1 ≤ ∑ w ∈ C, edgeInd u v w := by
        rcases hC u v huv with huC | hvC
        · simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, ↓reduceIte]; omega
        · simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', hvC, ↓reduceIte]; omega
      rcases hxy with hG | ⟨_, ⟨hux, hvy⟩ | ⟨hvx, huy⟩⟩
      · rcases hC x y hG with hxC | hyC
        · have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hxC; omega
        · have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hyC; omega
      · by_cases huC : u ∈ C
        · by_cases hvC : v ∈ C
          · simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, hvC, ↓reduceIte]; omega
          · have hyC : y ∈ C := (hC v y hvy).resolve_left hvC
            have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hyC; omega
        · have hxC : x ∈ C := (hC u x hux).resolve_left huC
          have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hxC; omega
      · by_cases huC : u ∈ C
        · by_cases hvC : v ∈ C
          · simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, hvC, ↓reduceIte]; omega
          · have hxC : x ∈ C := (hC v x hvx).resolve_left hvC
            have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hxC; omega
        · have hyC : y ∈ C := (hC u y huy).resolve_left huC
          have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hyC; omega
    · obtain ⟨hut, hvt⟩ := (Finset.mem_filter.mp htA).2
      have hsum_a : ∑ w ∈ C, addVec a (edgeInd u v) w = (∑ w ∈ C, a w) + ∑ w ∈ C, edgeInd u v w :=
        Finset.sum_add_distrib
      rw [hsum_a]
      by_cases huC : u ∈ C
      · by_cases hvC : v ∈ C
        · simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, hvC, ↓reduceIte]; omega
        · have htC : t ∈ C := (hC v t hvt).resolve_left hvC
          have ha_ge := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) htC
          have he_ge : 1 ≤ ∑ w ∈ C, edgeInd u v w := by
            simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', huC, ↓reduceIte]; omega
          omega
      · have hvC : v ∈ C := (hC u v huv).resolve_left huC
        have htC : t ∈ C := (hC u t hut).resolve_left huC
        have ha_ge := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) htC
        have he_ge : 1 ≤ ∑ w ∈ C, edgeInd u v w := by
          simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', hvC, ↓reduceIte]; omega
        omega

private lemma seyed_fakhari_colon_bound {n : ℕ} (K : Type) [Field K] :
    ∀ (j : ℕ) (G : SimpleGraph (Fin n)) (edges : Fin j → Fin n × Fin n),
      (∀ t : Fin j, G.Adj (edges t).1 (edges t).2) →
      ∀ {r : ℤ}, QRegLe K (fun a => ¬ IsSymbolicMonomial G 1 a) r →
        QRegLe K (fun a => ¬ colonMonIdeal (IsSymbolicMonomial G (j + 1))
          (fun w => ∑ t : Fin j, edgeInd (edges t).1 (edges t).2 w) a) r := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro G edges hadj r hregG
    rcases j with _ | j
    · refine (qreg_iff_eq K ?_ r).mp hregG
      intro a
      have h0 : addVec a (fun _ => 0) = a := by funext w; simp [addVec]
      simp [colonMonIdeal, h0]
    · -- Edge e0 = edges 0 = (u, v)
      let e0 := edges ⟨0, Nat.succ_pos j⟩
      let u := e0.1
      let v := e0.2
      have huv : G.Adj u v := hadj ⟨0, Nat.succ_pos j⟩
      let A : Finset (Fin n) := Finset.univ.filter (fun t => G.Adj u t ∧ G.Adj v t)
      let H' : Finset (Fin n) := Finset.univ \ A
      let G' := indGraph (sfGraph G u v) H'
      -- Step 1: reg(R / I(G')) ≤ r from seyed_fakhari_one + lemma32 + qreg_indGraph_addVars_inv
      have hregG' : QRegLe K (fun a => ¬ IsSymbolicMonomial G' 1 a) r := by
        have h1 := seyed_fakhari_one K G u v huv hregG
        have h2 : QRegLe K (fun a => ¬ (IsSymbolicMonomial G' 1 a ∨ ∃ t ∈ A, 0 < a t)) r :=
          (qreg_iff_eq K (fun a => not_iff_not.mpr (seyed_fakhari_lemma32 G u v huv a)) r).mp h1
        exact qreg_indGraph_addVars_inv K (sfGraph G u v) A h2
      -- Step 2: Split remaining j edges (indices t.succ for t : Fin j) into SA (touching A) and SB (disjoint from A)
      let rest : Fin j → Fin n × Fin n := fun t => edges t.succ
      have hrest_adj : ∀ t : Fin j, G.Adj (rest t).1 (rest t).2 := fun t => hadj t.succ
      let SA : Finset (Fin j) := Finset.univ.filter (fun t => (rest t).1 ∈ A ∨ (rest t).2 ∈ A)
      let SB : Finset (Fin j) := Finset.univ \ SA
      let j' := SB.card
      have hj'_lt : j' < j + 1 := lt_of_le_of_lt (by
        calc SB.card ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = j := Fintype.card_fin j) (Nat.lt_succ_self j)
      have hcard_sum : SA.card + j' = j := by
        have hdisj : Disjoint SA SB := Finset.disjoint_sdiff
        have hun : SA ∪ SB = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin] at this
        omega
      -- For t ∈ SA, pick x_t ∈ A and y_t the other endpoint
      let xA : Fin j → Fin n := fun t => if (rest t).1 ∈ A then (rest t).1 else (rest t).2
      let yA : Fin j → Fin n := fun t => if (rest t).1 ∈ A then (rest t).2 else (rest t).1
      have hxA_mem : ∀ t ∈ SA, xA t ∈ A := by
        intro t ht
        rcases (Finset.mem_filter.mp ht).2 with h1 | h2
        · simp [xA, h1]
        · by_cases h1 : (rest t).1 ∈ A <;> simp [xA, h1, h2]
      have hedge_SA : ∀ t : Fin j, edgeInd (rest t).1 (rest t).2 = addVec (eVec (xA t)) (eVec (yA t)) := by
        intro t; funext w
        by_cases h1 : (rest t).1 ∈ A <;> simp [edgeInd, addVec, eVec, xA, yA, h1, add_comm]
      -- Index SB by Fin j' via equivFin
      let eB_equiv : Fin j' ≃ {t : Fin j // t ∈ SB} := (Fintype.equivFinOfCardEq (Fintype.card_coe SB)).symm
      let edgesB : Fin j' → Fin n × Fin n := fun s => rest (eB_equiv s).1
      have hedgesB_adj : ∀ s : Fin j', G'.Adj (edgesB s).1 (edgesB s).2 := by
        intro s
        have htSB := (eB_equiv s).2
        have htnot : (eB_equiv s).1 ∉ SA := (Finset.mem_sdiff.mp htSB).2
        simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at htnot
        exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htnot.1⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htnot.2⟩,
               Or.inl (hrest_adj (eB_equiv s).1)⟩
      let uB : Exponent n := fun w => ∑ s : Fin j', edgeInd (edgesB s).1 (edgesB s).2 w
      let pY : Exponent n := fun w => ∑ t ∈ SA, eVec (yA t) w
      let uAll : Exponent n := fun w => ∑ t : Fin (j + 1), edgeInd (edges t).1 (edges t).2 w
      have huAll_eq : ∀ w, uAll w = edgeInd u v w + (∑ t ∈ SA, eVec (xA t) w) + pY w + uB w := by
        intro w
        have hsplit0 : ∑ t : Fin (j + 1), edgeInd (edges t).1 (edges t).2 w =
            edgeInd u v w + ∑ t : Fin j, edgeInd (rest t).1 (rest t).2 w := by
          rw [sum_fin_succ]
        have hdisj : Disjoint SA SB := Finset.disjoint_sdiff
        have hun : SA ∪ SB = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have hsplit1 : ∑ t : Fin j, edgeInd (rest t).1 (rest t).2 w =
            (∑ t ∈ SA, edgeInd (rest t).1 (rest t).2 w) + ∑ t ∈ SB, edgeInd (rest t).1 (rest t).2 w := by
          rw [← hun, Finset.sum_union hdisj]
        have hSA_sum : ∑ t ∈ SA, edgeInd (rest t).1 (rest t).2 w =
            (∑ t ∈ SA, eVec (xA t) w) + pY w := by
          simp only [pY, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          exact congrFun (hedge_SA t) w
        have hSB_sum : ∑ t ∈ SB, edgeInd (rest t).1 (rest t).2 w = uB w := by
          simp only [uB, edgesB]
          rw [← Finset.sum_coe_sort SB (fun t => edgeInd (rest t).1 (rest t).2 w)]
          exact (Equiv.sum_comp eB_equiv (fun t : {t : Fin j // t ∈ SB} => edgeInd (rest t.1).1 (rest t.1).2 w)).symm
        simp only [uAll, hsplit0, hsplit1, hSA_sum, hSB_sum]
        omega
      -- Step 3: Exact membership equivalence:
      -- colonMonIdeal (I(G)^(j+2)) uAll a ↔ colonMonIdeal (fun b => colonMonIdeal (I(G')^(j'+1)) uB b ∨ ∃ t ∈ A, 0 < b t) pY a
      have heq_mem : ∀ a : Exponent n,
          colonMonIdeal (IsSymbolicMonomial G (j + 1 + 1)) uAll a ↔
          colonMonIdeal (fun b => colonMonIdeal (IsSymbolicMonomial G' (j' + 1)) uB b ∨ ∃ t ∈ A, 0 < b t) pY a := by
        intro a
        constructor
        · intro h
          simp only [colonMonIdeal]
          by_cases hApos : ∃ t ∈ A, 0 < addVec a pY t
          · exact Or.inr hApos
          · left
            push Not at hApos
            have hA0 : ∀ t ∈ A, addVec a pY t = 0 := fun t ht => Nat.eq_zero_of_le_zero (hApos t ht)
            intro C hC
            -- Restrict C to H' = univ \ A
            let CH := C ∩ H'
            have hCH_cov : ∀ x y, G'.Adj x y → x ∈ CH ∨ y ∈ CH := by
              intro x y hxy
              rcases hC x y hxy with hx | hy
              · left; exact Finset.mem_inter.mpr ⟨hx, hxy.1⟩
              · right; exact Finset.mem_inter.mpr ⟨hy, hxy.2.1⟩
            -- Notice N_G(u)\A and N_G(v)\A have complete bipartite edges in G', so CH contains all of one of them!
            have hNu_or_Nv : (∀ x, G.Adj u x → x ∈ H' → x ∈ CH) ∨ (∀ y, G.Adj v y → y ∈ H' → y ∈ CH) := by
              by_contra hboth; push Not at hboth
              obtain ⟨⟨x, hux, hxH, hxnot⟩, ⟨y, hvy, hyH, hynot⟩⟩ := hboth
              have hxy : x ≠ y := by
                intro heq; subst heq
                exact (Finset.mem_sdiff.mp hxH).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hvy⟩)
              rcases hCH_cov x y ⟨hxH, hyH, Or.inr ⟨hxy, Or.inl ⟨hux, hvy⟩⟩⟩ with hx | hy
              · exact hxnot hx
              · exact hynot hy
            -- Construct a vertex cover CG ⊆ CH ∪ A of G with A ⊆ CG and |CG ∩ {u, v}| = 1
            have hex_CG : ∃ CG : Finset (Fin n), (∀ x y, G.Adj x y → x ∈ CG ∨ y ∈ CG) ∧
                CG ⊆ CH ∪ A ∧ A ⊆ CG ∧ ((u ∈ CG ∧ v ∉ CG) ∨ (v ∈ CG ∧ u ∉ CG)) := by
              have huH : u ∈ H' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [A]⟩
              have hvH : v ∈ H' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [A]⟩
              have huv_CH : u ∈ CH ∨ v ∈ CH := hCH_cov u v ⟨huH, hvH, Or.inl huv⟩
              by_cases hboth : u ∈ CH ∧ v ∈ CH
              · rcases hNu_or_Nv with hNu | hNv
                · refine ⟨(CH.erase u) ∪ A, ?_, ?_, Finset.subset_union_right, Or.inr ⟨?_, ?_⟩⟩
                  · intro x y hxy
                    by_cases hxA : x ∈ A
                    · left; exact Finset.mem_union_right _ hxA
                    · by_cases hyA : y ∈ A
                      · right; exact Finset.mem_union_right _ hyA
                      · have hxH : x ∈ H' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩
                        have hyH : y ∈ H' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyA⟩
                        by_cases hxu : x = u
                        · subst hxu; right; exact Finset.mem_union_left _
                            (Finset.mem_erase.mpr ⟨(G.ne_of_adj hxy).symm, hNu y hxy hyH⟩)
                        · by_cases hyu : y = u
                          · subst hyu; left; exact Finset.mem_union_left _
                              (Finset.mem_erase.mpr ⟨hxu, hNu x hxy.symm hxH⟩)
                          · rcases hCH_cov x y ⟨hxH, hyH, Or.inl hxy⟩ with hx | hy
                            · left; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxu, hx⟩)
                            · right; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyu, hy⟩)
                  · exact Finset.union_subset_union_left (Finset.erase_subset u CH)
                  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hboth.2⟩)
                  · simp [A]
                · refine ⟨(CH.erase v) ∪ A, ?_, ?_, Finset.subset_union_right, Or.inl ⟨?_, ?_⟩⟩
                  · intro x y hxy
                    by_cases hxA : x ∈ A
                    · left; exact Finset.mem_union_right _ hxA
                    · by_cases hyA : y ∈ A
                      · right; exact Finset.mem_union_right _ hyA
                      · have hxH : x ∈ H' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩
                        have hyH : y ∈ H' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyA⟩
                        by_cases hxv : x = v
                        · subst hxv; right; exact Finset.mem_union_left _
                            (Finset.mem_erase.mpr ⟨(G.ne_of_adj hxy).symm, hNv y hxy hyH⟩)
                        · by_cases hyv : y = v
                          · subst hyv; left; exact Finset.mem_union_left _
                              (Finset.mem_erase.mpr ⟨hxv, hNv x hxy.symm hxH⟩)
                          · rcases hCH_cov x y ⟨hxH, hyH, Or.inl hxy⟩ with hx | hy
                            · left; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxv, hx⟩)
                            · right; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyv, hy⟩)
                  · exact Finset.union_subset_union_left (Finset.erase_subset v CH)
                  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨G.ne_of_adj huv, hboth.1⟩)
                  · simp [A]
              · refine ⟨CH ∪ A, ?_, Finset.Subset.refl _, Finset.subset_union_right, ?_⟩
                · intro x y hxy
                  by_cases hxA : x ∈ A
                  · left; exact Finset.mem_union_right _ hxA
                  · by_cases hyA : y ∈ A
                    · right; exact Finset.mem_union_right _ hyA
                    · rcases hCH_cov x y ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩,
                        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyA⟩, Or.inl hxy⟩ with hx | hy
                      · left; exact Finset.mem_union_left _ hx
                      · right; exact Finset.mem_union_left _ hy
                · rcases huv_CH with huC | hvC
                  · have hvnot : v ∉ CH := fun hvC => hboth ⟨huC, hvC⟩
                    left; exact ⟨Finset.mem_union_left _ huC, by simp [hvnot, A]⟩
                  · have hunot : u ∉ CH := fun huC => hboth ⟨huC, hvC⟩
                    right; exact ⟨Finset.mem_union_left _ hvC, by simp [hunot, A]⟩
            obtain ⟨CG, hCG_cov, hCG_sub, hA_sub, hCG_uv⟩ := hex_CG
            have hge := h CG hCG_cov
            -- Decompose ∑ w ∈ CG, (a w + uAll w)
            have hCG_eq : ∑ w ∈ CG, addVec a uAll w =
                (∑ w ∈ CG, edgeInd u v w) + (∑ w ∈ CG, ∑ t ∈ SA, eVec (xA t) w) +
                (∑ w ∈ CG, addVec (addVec a pY) uB w) := by
              simp only [addVec, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [huAll_eq w]; omega
            have he0_eq : ∑ w ∈ CG, edgeInd u v w = 1 := by
              rcases hCG_uv with ⟨hu, hv⟩ | ⟨hv, hu⟩
              · simp [edgeInd, Finset.sum_add_distrib, hu, hv]
              · simp [edgeInd, Finset.sum_add_distrib, hu, hv]
            have hxA_eq : ∑ w ∈ CG, ∑ t ∈ SA, eVec (xA t) w = SA.card := by
              rw [Finset.sum_comm]
              have : ∀ t ∈ SA, ∑ w ∈ CG, eVec (xA t) w = 1 := fun t ht => by
                simp [eVec, hA_sub (hxA_mem t ht)]
              rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
            -- Also ∑ w ∈ CG, (a + pY + uB) w ≤ ∑ w ∈ CH ∪ A, ... = ∑ w ∈ CH, ... ≤ ∑ w ∈ C, ...
            have hle_C : ∑ w ∈ CG, addVec (addVec a pY) uB w ≤ ∑ w ∈ C, addVec (addVec a pY) uB w := by
              have hdisj : Disjoint CH A :=
                Disjoint.mono_left Finset.inter_subset_right Finset.sdiff_disjoint
              have hA_zero2 : ∑ w ∈ A, addVec (addVec a pY) uB w = 0 := by
                refine Finset.sum_eq_zero fun w hwA => ?_
                have h1 := hA0 w hwA
                have h2 : uB w = 0 := by
                  refine Finset.sum_eq_zero fun s _ => ?_
                  have h1' := (Finset.mem_sdiff.mp (hedgesB_adj s).1).2
                  have h2' := (Finset.mem_sdiff.mp (hedgesB_adj s).2.1).2
                  have hw1 : w ≠ (edgesB s).1 := fun h => h1' (h ▸ hwA)
                  have hw2 : w ≠ (edgesB s).2 := fun h => h2' (h ▸ hwA)
                  simp [edgeInd, hw1, hw2]
                change addVec a pY w + uB w = 0
                rw [h1, h2]
              calc ∑ w ∈ CG, addVec (addVec a pY) uB w
                  ≤ ∑ w ∈ CH ∪ A, addVec (addVec a pY) uB w := Finset.sum_le_sum_of_subset hCG_sub
                _ = ∑ w ∈ CH, addVec (addVec a pY) uB w := by rw [Finset.sum_union hdisj, hA_zero2, add_zero]
                _ ≤ ∑ w ∈ C, addVec (addVec a pY) uB w := Finset.sum_le_sum_of_subset Finset.inter_subset_left
            rw [hCG_eq, he0_eq, hxA_eq] at hge
            omega
        · intro h C hC
          -- Any vertex cover C of G:
          have hC_eq : ∑ w ∈ C, addVec a uAll w =
              (∑ w ∈ C, edgeInd u v w) + (∑ w ∈ C, ∑ t ∈ SA, eVec (xA t) w) +
              (∑ w ∈ C, addVec (addVec a pY) uB w) := by
            simp only [addVec, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [huAll_eq w]; omega
          by_cases hboth : u ∈ C ∧ v ∈ C
          · -- e0 contributes 2, each of the other j edges contributes ≥ 1 -> total ≥ j + 2!
            have hsum_all : ∑ w ∈ C, addVec a uAll w = (∑ w ∈ C, a w) +
                ∑ t : Fin (j + 1), ∑ w ∈ C, edgeInd (edges t).1 (edges t).2 w := by
              simp only [addVec, uAll, Finset.sum_add_distrib, Finset.sum_comm (s := C)]
            rw [hsum_all]
            have h0 : ∑ w ∈ C, edgeInd (edges ⟨0, Nat.succ_pos j⟩).1 (edges ⟨0, Nat.succ_pos j⟩).2 w = 2 := by
              change ∑ w ∈ C, edgeInd u v w = 2
              simp [edgeInd, Finset.sum_add_distrib, hboth.1, hboth.2]
            have hrest_ge : ∀ t : Fin j, 1 ≤ ∑ w ∈ C, edgeInd (rest t).1 (rest t).2 w := by
              intro t
              rcases hC (rest t).1 (rest t).2 (hrest_adj t) with h1 | h2
              · simp [edgeInd, Finset.sum_add_distrib, h1]
              · simp [edgeInd, Finset.sum_add_distrib, h2]
            have htot : j + 2 ≤ ∑ t : Fin (j + 1), ∑ w ∈ C, edgeInd (edges t).1 (edges t).2 w := by
              rw [sum_fin_succ, h0]
              have hle := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hrest_ge t)
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
              change j ≤ ∑ t : Fin j, ∑ w ∈ C, edgeInd (edges t.succ).1 (edges t.succ).2 w at hle
              omega
            omega
          · -- Exactly one of u, v is in C -> A ⊆ C, and C \ A covers G'!
            have hA_sub : A ⊆ C := by
              intro t htA
              obtain ⟨hut, hvt⟩ := (Finset.mem_filter.mp htA).2
              by_cases huC : u ∈ C
              · have hvnot : v ∉ C := fun hv => hboth ⟨huC, hv⟩
                exact (hC v t hvt).resolve_left hvnot
              · exact (hC u t hut).resolve_left huC
            have he0_ge : 1 ≤ ∑ w ∈ C, edgeInd u v w := by
              rcases hC u v huv with hu | hv
              · simp [edgeInd, Finset.sum_add_distrib, hu]
              · simp [edgeInd, Finset.sum_add_distrib, hv]
            have hxA_eq : ∑ w ∈ C, ∑ t ∈ SA, eVec (xA t) w = SA.card := by
              rw [Finset.sum_comm]
              have : ∀ t ∈ SA, ∑ w ∈ C, eVec (xA t) w = 1 := fun t ht => by
                simp [eVec, hA_sub (hxA_mem t ht)]
              rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
            simp only [colonMonIdeal] at h
            rcases h with hsym' | ⟨t, htA, htpos⟩
            · -- C itself is a vertex cover of G'
              have hC_G' : ∀ x y, G'.Adj x y → x ∈ C ∨ y ∈ C := by
                intro x y ⟨_, _, hxy⟩
                rcases hxy with hG | ⟨_, ⟨hux, hvy⟩ | ⟨hvx, huy⟩⟩
                · exact hC x y hG
                · by_cases huC : u ∈ C
                  · have hvnot : v ∉ C := fun hv => hboth ⟨huC, hv⟩
                    exact Or.inr ((hC v y hvy).resolve_left hvnot)
                  · exact Or.inl ((hC u x hux).resolve_left huC)
                · by_cases huC : u ∈ C
                  · have hvnot : v ∉ C := fun hv => hboth ⟨huC, hv⟩
                    exact Or.inl ((hC v x hvx).resolve_left hvnot)
                  · exact Or.inr ((hC u y huy).resolve_left huC)
              have hge' := hsym' C hC_G'
              rw [hC_eq, hxA_eq]
              omega
            · -- uB already contributes ≥ j', and t ∈ A ⊆ C contributes ≥ 1!
              have huB_ge : j' ≤ ∑ w ∈ C, uB w := by
                simp only [uB]
                rw [Finset.sum_comm]
                have h1 : ∀ s : Fin j', 1 ≤ ∑ w ∈ C, edgeInd (edgesB s).1 (edgesB s).2 w := by
                  intro s
                  have hadj_s : G.Adj (edgesB s).1 (edgesB s).2 := hrest_adj (eB_equiv s).1
                  rcases hC (edgesB s).1 (edgesB s).2 hadj_s with h1 | h2
                  · simp [edgeInd, Finset.sum_add_distrib, h1]
                  · simp [edgeInd, Finset.sum_add_distrib, h2]
                have hle := Finset.sum_le_sum (s := Finset.univ) (fun s _ => h1 s)
                simpa using hle
              have ht_ge : 1 ≤ ∑ w ∈ C, addVec a pY w :=
                le_trans htpos (Finset.single_le_sum (f := addVec a pY) (fun _ _ => Nat.zero_le _) (hA_sub htA))
              have hsum_split : ∑ w ∈ C, addVec (addVec a pY) uB w =
                  (∑ w ∈ C, addVec a pY w) + ∑ w ∈ C, uB w := Finset.sum_add_distrib
              rw [hC_eq, hxA_eq, hsum_split]
              omega
      -- Step 4: Apply IH on (j', G', edgesB), then qreg_add_vars A, then qreg_colon_monomial pY!
      have hIH : QRegLe K (fun b => ¬ colonMonIdeal (IsSymbolicMonomial G' (j' + 1)) uB b) r :=
        ih j' hj'_lt G' edgesB hedgesB_adj hregG'
      have hIdeal_uB : IsMonomialIdeal (colonMonIdeal (IsSymbolicMonomial G' (j' + 1)) uB) :=
        isMonomialIdeal_colonMon (isMonomialIdeal_symbolic G' (j' + 1)) uB
      have hAddA : QRegLe K (fun b => ¬ (colonMonIdeal (IsSymbolicMonomial G' (j' + 1)) uB b ∨
          ∃ t ∈ A, 0 < b t)) r := qreg_add_vars K hIdeal_uB A hIH
      have hIdeal_A : IsMonomialIdeal (fun b => colonMonIdeal (IsSymbolicMonomial G' (j' + 1)) uB b ∨
          ∃ t ∈ A, 0 < b t) := by
        intro x y hxy hx
        rcases hx with h1 | ⟨t, ht, hpos⟩
        · exact Or.inl (hIdeal_uB x y hxy h1)
        · exact Or.inr ⟨t, ht, lt_of_lt_of_le hpos (hxy t)⟩
      have hColY := qreg_colon_monomial K hIdeal_A pY hAddA
      exact (qreg_iff_eq K (fun a => not_iff_not.mpr (heq_mem a).symm) r).mp hColY

/-! ### Part 4: Banerjee generator ordering (Lemma 2.8) and Chen-Hu Theorem 3.6 -/

private abbrev PEdge {N : ℕ} (P : SimpleGraph (Fin N)) :=
  { e : Fin N × Fin N // e.1 < e.2 ∧ P.Adj e.1 e.2 }

private def edgeCode {N : ℕ} (e : Fin N × Fin N) : ℕ :=
  e.1.val * N + e.2.val

private lemma edgeCode_inj {N : ℕ} {e₁ e₂ : Fin N × Fin N} (h : edgeCode e₁ = edgeCode e₂) :
    e₁ = e₂ := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) e₁.2.isLt
  have hdiv : (e₁.2.val + e₁.1.val * N) / N = (e₂.2.val + e₂.1.val * N) / N := by
    have : e₁.2.val + e₁.1.val * N = e₂.2.val + e₂.1.val * N := by simp only [edgeCode] at h; omega
    exact congrArg (· / N) this
  rw [Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN,
      Nat.div_eq_of_lt e₁.2.isLt, Nat.div_eq_of_lt e₂.2.isLt] at hdiv
  have h1 : e₁.1.val = e₂.1.val := by omega
  have h2 : e₁.2.val = e₂.2.val := by simp only [edgeCode] at h; rw [h1] at h; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private lemma pedge_eq_of_code {N : ℕ} {P : SimpleGraph (Fin N)} {e₁ e₂ : PEdge P}
    (h : edgeCode e₁.1 = edgeCode e₂.1) : e₁ = e₂ :=
  Subtype.ext (edgeCode_inj h)

private def mkPEdge {N : ℕ} {P : SimpleGraph (Fin N)} (u v : Fin N) (huv : P.Adj u v) : PEdge P :=
  if h : u < v then ⟨(u, v), h, huv⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp h) (P.ne_of_adj huv).symm, huv.symm⟩

private lemma edgeInd_mkPEdge {N : ℕ} {P : SimpleGraph (Fin N)} (u v : Fin N) (huv : P.Adj u v) :
    edgeInd (mkPEdge u v huv).1.1 (mkPEdge u v huv).1.2 = edgeInd u v := by
  funext w
  simp only [mkPEdge]
  split_ifs
  · rfl
  · simp [edgeInd, add_comm]

private lemma edgeInd_comm {N : ℕ} (u v : Fin N) : edgeInd u v = edgeInd v u := by
  funext w; simp [edgeInd, add_comm]

private lemma edgeInd_eq_add_eVec {N : ℕ} (u v w : Fin N) :
    edgeInd u v w = eVec u w + eVec v w := rfl

private lemma sum_edgeInd_of_ne {N : ℕ} {u v : Fin N} :
    ∑ w : Fin N, edgeInd u v w = 2 := by
  simp [edgeInd, Finset.sum_add_distrib]

open Classical in
private def IsEdgeRep {N : ℕ} (P : SimpleGraph (Fin N)) (ℓ : ℕ) (m : Exponent N)
    (α : PEdge P → ℕ) : Prop :=
  (∑ e : PEdge P, α e) = ℓ ∧ m = fun w => ∑ e : PEdge P, α e * edgeInd e.1.1 e.1.2 w

private def IsExactEdgeProd {N : ℕ} (P : SimpleGraph (Fin N)) (ℓ : ℕ) (m : Exponent N) : Prop :=
  ∃ α : PEdge P → ℕ, IsEdgeRep P ℓ m α

private lemma sum_of_isEdgeRep {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    {α : PEdge P → ℕ} (h : IsEdgeRep P ℓ m α) :
    ∑ w : Fin N, m w = 2 * ℓ := by
  classical
  rw [h.2, Finset.sum_comm]
  have h1 : ∀ e : PEdge P, ∑ w : Fin N, α e * edgeInd e.1.1 e.1.2 w = 2 * α e := fun e => by
    rw [← Finset.mul_sum, sum_edgeInd_of_ne, mul_comm]
  rw [Finset.sum_congr rfl (fun e _ => h1 e), ← Finset.mul_sum, h.1]

private lemma isEdgeRep_add_edge {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    {α : PEdge P → ℕ} (h : IsEdgeRep P ℓ m α) (e : PEdge P) :
    IsEdgeRep P (ℓ + 1) (addVec m (edgeInd e.1.1 e.1.2))
      (fun f => α f + if f = e then 1 else 0) := by
  classical
  constructor
  · rw [Finset.sum_add_distrib, h.1]; simp
  · funext w
    simp only [addVec, h.2, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hfe; simp [hfe]
    · intro he; exact absurd (Finset.mem_univ e) he

private lemma isEdgeRep_sub_edge {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    {α : PEdge P → ℕ} (h : IsEdgeRep P (ℓ + 1) m α) {e : PEdge P} (he : 0 < α e) :
    IsEdgeRep P ℓ (fun w => m w - edgeInd e.1.1 e.1.2 w)
      (fun f => α f - if f = e then 1 else 0) ∧
    m = addVec (fun w => m w - edgeInd e.1.1 e.1.2 w) (edgeInd e.1.1 e.1.2) := by
  classical
  let α' : PEdge P → ℕ := fun f => α f - if f = e then 1 else 0
  have hα_eq : ∀ f, α f = α' f + if f = e then 1 else 0 := by
    intro f; by_cases hfe : f = e
    · subst hfe; simp [α']; omega
    · simp [α', hfe]
  have hsum : ∑ f : PEdge P, α' f = ℓ := by
    have h1 : ∑ f : PEdge P, α f = (∑ f : PEdge P, α' f) + ∑ f : PEdge P, (if f = e then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun f _ => hα_eq f
    have h2 : ∑ f : PEdge P, (if f = e then 1 else 0) = 1 := by simp
    rw [h.1, h2] at h1; omega
  have hm_eq : ∀ w, m w = (∑ f : PEdge P, α' f * edgeInd f.1.1 f.1.2 w) + edgeInd e.1.1 e.1.2 w := by
    intro w
    rw [h.2]
    dsimp only
    have h1 : ∑ f : PEdge P, α f * edgeInd f.1.1 f.1.2 w =
        (∑ f : PEdge P, α' f * edgeInd f.1.1 f.1.2 w) +
        ∑ f : PEdge P, (if f = e then 1 else 0) * edgeInd f.1.1 f.1.2 w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hα_eq f, add_mul]
    rw [h1]
    congr 1
    rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hfe; simp [hfe]
    · intro hne; exact absurd (Finset.mem_univ e) hne
  have hm_sub : (fun w => m w - edgeInd e.1.1 e.1.2 w) = fun w => ∑ f : PEdge P, α' f * edgeInd f.1.1 f.1.2 w := by
    funext w; rw [hm_eq w]; omega
  refine ⟨⟨hsum, hm_sub⟩, ?_⟩
  funext w; simp only [addVec]; rw [hm_eq w]; omega

private lemma exists_incident_in_rep {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    {α : PEdge P → ℕ} (h : IsEdgeRep P ℓ m α) {u : Fin N} (hu : 0 < m u) :
    ∃ v : Fin N, ∃ huv : P.Adj u v, 0 < α (mkPEdge u v huv) := by
  classical
  by_contra hno
  push Not at hno
  have hm0 : m u = 0 := by
    rw [h.2]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h1 : u = e.1.1
    · subst h1
      have heq : mkPEdge e.1.1 e.1.2 e.2.2 = e := by
        apply Subtype.ext; simp [mkPEdge, e.2.1]
      have h0 := hno e.1.2 e.2.2
      rw [heq] at h0
      simp [Nat.eq_zero_of_le_zero h0]
    · by_cases h2 : u = e.1.2
      · subst h2
        have heq : mkPEdge e.1.2 e.1.1 e.2.2.symm = e := by
          apply Subtype.ext; simp [mkPEdge, not_lt.mpr e.2.1.le]
        have h0 := hno e.1.1 e.2.2.symm
        rw [heq] at h0
        simp [Nat.eq_zero_of_le_zero h0]
      · simp [edgeInd, h1, h2]
  omega

private lemma isEdgeRep_of_edges {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ}
    (edges : Fin ℓ → Fin N × Fin N) (hadj : ∀ t, P.Adj (edges t).1 (edges t).2) :
    IsExactEdgeProd P ℓ (fun w => ∑ t : Fin ℓ, edgeInd (edges t).1 (edges t).2 w) := by
  classical
  let φ : Fin ℓ → PEdge P := fun t => mkPEdge (edges t).1 (edges t).2 (hadj t)
  let α : PEdge P → ℕ := fun e => (Finset.univ.filter (fun t : Fin ℓ => φ t = e)).card
  refine ⟨α, ?_, ?_⟩
  · have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin ℓ)))
      (t := (Finset.univ : Finset (PEdge P))) (g := φ)
    simpa [α] using hsum
  · funext w
    have h1 : ∀ t : Fin ℓ, edgeInd (edges t).1 (edges t).2 w = edgeInd (φ t).1.1 (φ t).1.2 w := fun t => by
      exact (congrFun (edgeInd_mkPEdge (edges t).1 (edges t).2 (hadj t)) w).symm
    simp_rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin ℓ)))
      (t := (Finset.univ : Finset (PEdge P))) (g := φ) (fun _ _ => Finset.mem_univ _)
      (fun t => edgeInd (φ t).1.1 (φ t).1.2 w)
    rw [← hfib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hcongr : ∑ t ∈ Finset.univ.filter (fun t => φ t = e), edgeInd (φ t).1.1 (φ t).1.2 w =
        ∑ _t ∈ Finset.univ.filter (fun t => φ t = e), edgeInd e.1.1 e.1.2 w :=
      Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul]

private lemma edges_of_isExactEdgeProd {N : ℕ} {P : SimpleGraph (Fin N)} :
    ∀ {ℓ : ℕ} {m : Exponent N}, IsExactEdgeProd P ℓ m →
      ∃ edges : Fin ℓ → Fin N × Fin N,
        (∀ t, P.Adj (edges t).1 (edges t).2) ∧
        m = fun w => ∑ t : Fin ℓ, edgeInd (edges t).1 (edges t).2 w := by
  classical
  intro ℓ
  induction ℓ with
  | zero =>
    intro m ⟨α, hsum, hm⟩
    have hα0 : ∀ e, α e = 0 := fun e =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans hsum.le)
    refine ⟨Fin.elim0, fun t => t.elim0, ?_⟩
    funext w; rw [hm]; simp [hα0]
  | succ ℓ ih =>
    intro m ⟨α, hsum, hm⟩
    have hne : ∃ e : PEdge P, 0 < α e := by
      by_contra hall; push Not at hall
      have h0 : ∑ e : PEdge P, α e = 0 := Finset.sum_eq_zero fun e _ => Nat.eq_zero_of_le_zero (hall e)
      omega
    obtain ⟨e, he⟩ := hne
    have ⟨hsub, hadd⟩ := isEdgeRep_sub_edge ⟨hsum, hm⟩ he
    obtain ⟨edges', hadj', hm'⟩ := ih ⟨_, hsub⟩
    let edges : Fin (ℓ + 1) → Fin N × Fin N := fun t =>
      if h : t.val = 0 then e.1 else edges' ⟨t.val - 1, by omega⟩
    refine ⟨edges, fun t => ?_, ?_⟩
    · simp only [edges]
      split_ifs
      · exact e.2.2
      · exact hadj' _
    · funext w
      rw [sum_fin_succ]
      have h0 : edges ⟨0, Nat.succ_pos ℓ⟩ = e.1 := by simp [edges]
      have hsucc : ∀ t : Fin ℓ, edges t.succ = edges' t := fun t => by
        simp [edges, Fin.succ]
      rw [h0]
      simp_rw [hsucc]
      have hadd_w := congrFun hadd w
      have hm'_w := congrFun hm' w
      simp only [addVec] at hadd_w
      omega

private lemma isOrdinary_of_isExactEdgeProd {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    (h : IsExactEdgeProd P ℓ m) : IsOrdinaryMonomial P ℓ m := by
  obtain ⟨edges, hadj, hm⟩ := edges_of_isExactEdgeProd h
  exact ⟨edges, hadj, fun u => by
    rw [hm]
    refine Finset.sum_le_sum fun t _ => ?_
    simp only [edgeInd, eq_comm]; omega⟩

private lemma isOrdinary_add_edge {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {a : Exponent N}
    (ha : IsOrdinaryMonomial P ℓ a) {u v : Fin N} (huv : P.Adj u v) :
    IsOrdinaryMonomial P (ℓ + 1) (addVec a (edgeInd u v)) := by
  obtain ⟨edges, hadj, hcap⟩ := ha
  let edges' : Fin (ℓ + 1) → Fin N × Fin N := fun t =>
    if h : t.val = 0 then (u, v) else edges ⟨t.val - 1, by omega⟩
  refine ⟨edges', fun t => ?_, fun w => ?_⟩
  · simp only [edges']; split_ifs; exact huv; exact hadj _
  · rw [sum_fin_succ]
    have h0 : edges' ⟨0, Nat.succ_pos ℓ⟩ = (u, v) := by simp [edges']
    have hs : ∀ t : Fin ℓ, edges' t.succ = edges t := fun t => by
      simp [edges', Fin.succ]
    rw [h0]
    simp_rw [hs]
    have hw := hcap w
    simp only [addVec, edgeInd]
    have h1 : (if u = w then 1 else 0) = (if w = u then 1 else 0) := by simp [eq_comm]
    have h2 : (if v = w then 1 else 0) = (if w = v then 1 else 0) := by simp [eq_comm]
    omega

private def lexGt {N : ℕ} {P : SimpleGraph (Fin N)} (α β : PEdge P → ℕ) : Prop :=
  ∃ e : PEdge P, β e < α e ∧ ∀ e' : PEdge P, edgeCode e'.1 < edgeCode e.1 → α e' = β e'

private lemma lexGt_irrefl {N : ℕ} {P : SimpleGraph (Fin N)} (α : PEdge P → ℕ) : ¬ lexGt α α := by
  rintro ⟨e, hlt, _⟩; omega

private lemma lexGt_asymm {N : ℕ} {P : SimpleGraph (Fin N)} {α β : PEdge P → ℕ}
    (h1 : lexGt α β) (h2 : lexGt β α) : False := by
  obtain ⟨e₁, hlt1, heq1⟩ := h1
  obtain ⟨e₂, hlt2, heq2⟩ := h2
  rcases lt_trichotomy (edgeCode e₁.1) (edgeCode e₂.1) with hlt | heq | hgt
  · have := heq2 e₁ hlt; omega
  · have := pedge_eq_of_code heq; subst this; omega
  · have := heq1 e₂ hgt; omega

private lemma lexGt_trans {N : ℕ} {P : SimpleGraph (Fin N)} {α β γ : PEdge P → ℕ}
    (h1 : lexGt α β) (h2 : lexGt β γ) : lexGt α γ := by
  obtain ⟨e₁, hlt1, heq1⟩ := h1
  obtain ⟨e₂, hlt2, heq2⟩ := h2
  rcases lt_trichotomy (edgeCode e₁.1) (edgeCode e₂.1) with hlt | heq | hgt
  · refine ⟨e₁, ?_, fun e' he' => by rw [heq1 e' he', heq2 e' (lt_trans he' hlt)]⟩
    rw [← heq2 e₁ hlt]; exact hlt1
  · have := pedge_eq_of_code heq; subst this
    exact ⟨e₁, lt_trans hlt2 hlt1, fun e' he' => by rw [heq1 e' he', heq2 e' he']⟩
  · refine ⟨e₂, ?_, fun e' he' => by rw [heq1 e' (lt_trans he' hgt), heq2 e' he']⟩
    rw [heq1 e₂ hgt]; exact hlt2

private lemma lexGt_trichotomy {N : ℕ} {P : SimpleGraph (Fin N)} (α β : PEdge P → ℕ) :
    α = β ∨ lexGt α β ∨ lexGt β α := by
  classical
  by_cases h : α = β
  · exact Or.inl h
  · right
    let D : Finset (PEdge P) := Finset.univ.filter (fun e => α e ≠ β e)
    have hD : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply h; funext e
      by_contra hne
      have : e ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    obtain ⟨e, heD, hmin⟩ := Finset.exists_min_image D (fun e => edgeCode e.1) hD
    have hne : α e ≠ β e := (Finset.mem_filter.mp heD).2
    have hpre : ∀ e' : PEdge P, edgeCode e'.1 < edgeCode e.1 → α e' = β e' := by
      intro e' hlt
      by_contra hne'
      have := hmin e' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨e, hlt, fun e' h' => (hpre e' h').symm⟩
    · exact Or.inl ⟨e, hgt, hpre⟩

private lemma lexGt_add_right {N : ℕ} {P : SimpleGraph (Fin N)} (α β γ : PEdge P → ℕ) :
    lexGt (fun e => α e + γ e) (fun e => β e + γ e) ↔ lexGt α β := by
  constructor <;> rintro ⟨e, hlt, heq⟩
  · exact ⟨e, by dsimp only at hlt; omega, fun e' h' => by have := heq e' h'; dsimp only at this; omega⟩
  · exact ⟨e, by dsimp only; omega, fun e' h' => by have := heq e' h'; dsimp only; omega⟩

private def IsMaxRep {N : ℕ} (P : SimpleGraph (Fin N)) (ℓ : ℕ) (m : Exponent N)
    (α : PEdge P → ℕ) : Prop :=
  IsEdgeRep P ℓ m α ∧ ∀ β, IsEdgeRep P ℓ m β → α = β ∨ lexGt α β

private lemma isMaxRep_unique {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    {α β : PEdge P → ℕ} (h1 : IsMaxRep P ℓ m α) (h2 : IsMaxRep P ℓ m β) : α = β := by
  rcases h1.2 β h2.1 with rfl | hlt1
  · rfl
  · rcases h2.2 α h1.1 with rfl | hlt2
    · rfl
    · exact absurd hlt2 (fun h => lexGt_asymm hlt1 h)

private lemma exists_isMaxRep {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    (hm : IsExactEdgeProd P ℓ m) : ∃ α, IsMaxRep P ℓ m α := by
  classical
  let Reps : Finset (PEdge P → Fin (ℓ + 1)) :=
    Finset.univ.filter (fun f => IsEdgeRep P ℓ m (fun e => (f e).val))
  have hne : Reps.Nonempty := by
    obtain ⟨α, hα⟩ := hm
    have hle : ∀ e, α e < ℓ + 1 := fun e => by
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      have := hα.1; omega
    refine ⟨fun e => ⟨α e, hle e⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
  -- Every nonempty finite set of vectors has a lexGt-maximum
  have hmax : ∀ (S : Finset (PEdge P → Fin (ℓ + 1))), S.Nonempty →
      ∃ f ∈ S, ∀ g ∈ S, (fun e => (f e).val) = (fun e => (g e).val) ∨
        lexGt (fun e => (f e).val) (fun e => (g e).val) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a S ha ih =>
      intro _
      by_cases hS : S.Nonempty
      · obtain ⟨f, hfS, hfmax⟩ := ih hS
        rcases lexGt_trichotomy (fun e => (a e).val) (fun e => (f e).val) with heq | hgt | hlt
        · refine ⟨a, Finset.mem_insert_self a S, fun g hg => ?_⟩
          rcases Finset.mem_insert.mp hg with rfl | hgS
          · exact Or.inl rfl
          · rw [heq]; exact hfmax g hgS
        · refine ⟨a, Finset.mem_insert_self a S, fun g hg => ?_⟩
          rcases Finset.mem_insert.mp hg with rfl | hgS
          · exact Or.inl rfl
          · rcases hfmax g hgS with heq | hgt2
            · rw [← heq]; exact Or.inr hgt
            · exact Or.inr (lexGt_trans hgt hgt2)
        · refine ⟨f, Finset.mem_insert_of_mem hfS, fun g hg => ?_⟩
          rcases Finset.mem_insert.mp hg with rfl | hgS
          · exact Or.inr hlt
          · exact hfmax g hgS
      · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
        exact ⟨a, Finset.mem_singleton_self a, fun g hg => Or.inl (by rw [Finset.mem_singleton.mp hg])⟩
  obtain ⟨f, hfR, hfmax⟩ := hmax Reps hne
  refine ⟨fun e => (f e).val, (Finset.mem_filter.mp hfR).2, fun β hβ => ?_⟩
  have hle : ∀ e, β e < ℓ + 1 := fun e => by
    have := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    have := hβ.1; omega
  let g : PEdge P → Fin (ℓ + 1) := fun e => ⟨β e, hle e⟩
  exact hfmax g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩)

private lemma isMaxRep_sub_edge {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    {α : PEdge P → ℕ} (h : IsMaxRep P (ℓ + 1) m α) {e : PEdge P} (he : 0 < α e) :
    IsMaxRep P ℓ (fun w => m w - edgeInd e.1.1 e.1.2 w)
      (fun f => α f - if f = e then 1 else 0) := by
  have ⟨hrep, hadd⟩ := isEdgeRep_sub_edge h.1 he
  refine ⟨hrep, fun β hβ => ?_⟩
  let α' : PEdge P → ℕ := fun f => α f - if f = e then 1 else 0
  let β' : PEdge P → ℕ := fun f => β f + if f = e then 1 else 0
  have hβ' : IsEdgeRep P (ℓ + 1) m β' := by
    have h1 := isEdgeRep_add_edge hβ e
    rwa [← hadd] at h1
  have hα_eq : α = fun f => α' f + if f = e then 1 else 0 := by
    funext f; by_cases hfe : f = e
    · subst hfe; simp [α']; omega
    · simp [α', hfe]
  rcases h.2 β' hβ' with heq | hgt
  · left; funext f
    have h1 := congrFun hα_eq f
    have h2 := congrFun heq f
    dsimp only [β'] at h2
    omega
  · right
    rw [hα_eq] at hgt
    exact (lexGt_add_right α' β (fun f => if f = e then 1 else 0)).mp hgt

private lemma banerjee_obs_4_10 {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ}
    {m₂ m₁' : Exponent N} {α₂ α₁' α₁ : PEdge P → ℕ} {e : PEdge P}
    (_ : IsMaxRep P (ℓ + 1) m₂ α₂) (he : 0 < α₂ e)
    (h1' : IsEdgeRep P ℓ m₁' α₁')
    (hgt : lexGt α₁' (fun f => α₂ f - if f = e then 1 else 0))
    (h1 : IsMaxRep P (ℓ + 1) (addVec m₁' (edgeInd e.1.1 e.1.2)) α₁) :
    lexGt α₁ α₂ := by
  let α₂' : PEdge P → ℕ := fun f => α₂ f - if f = e then 1 else 0
  let β : PEdge P → ℕ := fun f => α₁' f + if f = e then 1 else 0
  have hβ : IsEdgeRep P (ℓ + 1) (addVec m₁' (edgeInd e.1.1 e.1.2)) β := isEdgeRep_add_edge h1' e
  have hα₂_eq : α₂ = fun f => α₂' f + if f = e then 1 else 0 := by
    funext f; by_cases hfe : f = e
    · subst hfe; simp [α₂']; omega
    · simp [α₂', hfe]
  have hβ_gt : lexGt β α₂ := by
    rw [hα₂_eq]
    exact (lexGt_add_right α₁' α₂' (fun f => if f = e then 1 else 0)).mpr hgt
  rcases h1.2 β hβ with rfl | h1_gt
  · exact hβ_gt
  · exact lexGt_trans h1_gt hβ_gt

private def BelongsTo {N : ℕ} (P : SimpleGraph (Fin N)) (ℓ : ℕ) (m : Exponent N)
    (e : PEdge P) : Prop :=
  ∃ α, IsMaxRep P ℓ m α ∧ 0 < α e ∧ ∀ e' : PEdge P, edgeCode e'.1 < edgeCode e.1 → α e' = 0

private lemma exists_belongsTo {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    (hℓ : 0 < ℓ) (hm : IsExactEdgeProd P ℓ m) : ∃ e : PEdge P, BelongsTo P ℓ m e := by
  classical
  obtain ⟨α, hα⟩ := exists_isMaxRep hm
  let S : Finset (PEdge P) := Finset.univ.filter (fun e => 0 < α e)
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ e : PEdge P, α e = 0 := Finset.sum_eq_zero fun e _ => by
      by_contra hne
      have : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have := hα.1.1; omega
  obtain ⟨e, heS, hmin⟩ := Finset.exists_min_image S (fun e => edgeCode e.1) hS
  refine ⟨e, α, hα, (Finset.mem_filter.mp heS).2, fun e' hlt => ?_⟩
  by_contra hne
  have := hmin e' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
  omega

private lemma belongsTo_le_of_rep {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ} {m : Exponent N}
    {e₀ e : PEdge P} {β : PEdge P → ℕ}
    (hb : BelongsTo P ℓ m e₀) (hβ : IsEdgeRep P ℓ m β) (he : 0 < β e) :
    edgeCode e₀.1 ≤ edgeCode e.1 := by
  obtain ⟨α, hα, _, hpre⟩ := hb
  by_contra hgt; push Not at hgt
  have hαe : α e = 0 := hpre e hgt
  rcases hα.2 β hβ with heq | ⟨e', hlt', hpre'⟩
  · rw [heq] at hαe; omega
  · rcases lt_trichotomy (edgeCode e'.1) (edgeCode e.1) with hlt | heq | hgt'
    · have := hpre e' (lt_trans hlt hgt); omega
    · have := pedge_eq_of_code heq; subst this; omega
    · have := hpre' e hgt'; omega

private lemma banerjee_obs_4_8 {N : ℕ} {P : SimpleGraph (Fin N)} {ℓ : ℕ}
    {m₁ m₂ : Exponent N} {α₁ α₂ : PEdge P → ℕ} {e₁ e₂ : PEdge P}
    (h1 : IsMaxRep P ℓ m₁ α₁) (h2 : IsMaxRep P ℓ m₂ α₂)
    (hb1 : BelongsTo P ℓ m₁ e₁) (hb2 : BelongsTo P ℓ m₂ e₂)
    (hlt : edgeCode e₁.1 < edgeCode e₂.1) : lexGt α₁ α₂ := by
  obtain ⟨α₁', h1', hpos1, hpre1⟩ := hb1
  obtain ⟨α₂', h2', _, hpre2⟩ := hb2
  have := isMaxRep_unique h1 h1'; subst this
  have := isMaxRep_unique h2 h2'; subst this
  refine ⟨e₁, ?_, fun e' he' => by rw [hpre1 e' he', hpre2 e' (lt_trans he' hlt)]⟩
  rw [hpre2 e₁ hlt]; exact hpos1

private lemma banerjee_lemma_4_11 {N : ℕ} (P : SimpleGraph (Fin N)) :
    ∀ (k : ℕ) (m₁ m₂ : Exponent N) (e₁ e₂ : PEdge P),
      BelongsTo P (k + 1) m₁ e₁ → BelongsTo P (k + 1) m₂ e₂ →
      edgeCode e₁.1 < edgeCode e₂.1 →
      ¬ IsOrdinaryMonomial P (k + 2) (fun w => max (m₁ w) (m₂ w)) →
      ∃ (m₃ : Exponent N) (v : Fin N),
        (∃ e₃ : PEdge P, BelongsTo P (k + 1) m₃ e₃ ∧ edgeCode e₃.1 ≤ edgeCode e₁.1) ∧
        leVec m₃ (addVec m₂ (eVec v)) ∧ m₃ ≠ m₂ ∧ m₂ v < m₁ v := by
  classical
  intro k
  induction k with
  | zero =>
    intro m₁ m₂ e₁ e₂ hb1 hb2 hlt hnotOrd
    obtain ⟨α₁, hα1, hpos1, _⟩ := hb1
    obtain ⟨α₂, hα2, hpos2, _⟩ := hb2
    have hα1_eq : ∀ e, α₁ e = if e = e₁ then 1 else 0 := by
      have h1 : α₁ e₁ ≤ 1 := by
        have := Finset.single_le_sum (f := α₁) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₁)
        have := hα1.1.1; omega
      have hα1e1 : α₁ e₁ = 1 := by omega
      intro e
      by_cases he : e = e₁
      · subst he; simp [hα1e1]
      · simp only [if_neg he]
        have hpair : α₁ e₁ + α₁ e ≤ ∑ f : PEdge P, α₁ f := by
          calc α₁ e₁ + α₁ e = ∑ f ∈ ({e₁, e} : Finset (PEdge P)), α₁ f := (Finset.sum_pair (Ne.symm he)).symm
            _ ≤ ∑ f : PEdge P, α₁ f := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have := hα1.1.1; omega
    have hα2_eq : ∀ e, α₂ e = if e = e₂ then 1 else 0 := by
      have h1 : α₂ e₂ ≤ 1 := by
        have := Finset.single_le_sum (f := α₂) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₂)
        have := hα2.1.1; omega
      have hα2e2 : α₂ e₂ = 1 := by omega
      intro e
      by_cases he : e = e₂
      · subst he; simp [hα2e2]
      · simp only [if_neg he]
        have hpair : α₂ e₂ + α₂ e ≤ ∑ f : PEdge P, α₂ f := by
          calc α₂ e₂ + α₂ e = ∑ f ∈ ({e₂, e} : Finset (PEdge P)), α₂ f := (Finset.sum_pair (Ne.symm he)).symm
            _ ≤ ∑ f : PEdge P, α₂ f := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have := hα2.1.1; omega
    have hm1 : m₁ = edgeInd e₁.1.1 e₁.1.2 := by
      funext w; rw [hα1.1.2]; simp [hα1_eq]
    have hm2 : m₂ = edgeInd e₂.1.1 e₂.1.2 := by
      funext w; rw [hα2.1.2]; simp [hα2_eq]
    have hene : e₁ ≠ e₂ := fun h => by subst h; omega
    -- e₁ and e₂ must share a vertex, else max(m₁, m₂) = m₁ + m₂ ∈ P^2
    have hne1 : e₁.1.1 ≠ e₁.1.2 := ne_of_lt e₁.2.1
    have hne2 : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2.1
    have hshare : m₂ e₁.1.1 ≠ 0 ∨ m₂ e₁.1.2 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hnotOrd
      have hle : leVec (addVec m₂ (edgeInd e₁.1.1 e₁.1.2)) (fun w => max (m₁ w) (m₂ w)) := by
        intro w; simp only [addVec, hm1, edgeInd]
        by_cases h1 : w = e₁.1.1
        · subst h1; simp [hne1, h0.1]
        · by_cases h2 : w = e₁.1.2
          · subst h2; simp [hne1.symm, h0.2]
          · simp [h1, h2]
      exact isMonomialIdeal_ordinary P 2 _ _ hle
        (isOrdinary_add_edge (isOrdinary_of_isExactEdgeProd ⟨α₂, hα2.1⟩) e₁.2.2)
    have hm12 : m₁ ≠ m₂ := by
      intro heq
      have h12 : e₁.1 = e₂.1 := by
        have h1a : m₂ e₁.1.1 = 1 := by rw [← heq, hm1]; simp [edgeInd, hne1]
        have h1b : m₂ e₁.1.2 = 1 := by rw [← heq, hm1]; simp [edgeInd, hne1.symm]
        rw [hm2] at h1a h1b
        have ha : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 := by
          by_contra hno; push Not at hno; simp [edgeInd, hno.1, hno.2] at h1a
        have hb : e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2 := by
          by_contra hno; push Not at hno; simp [edgeInd, hno.1, hno.2] at h1b
        have hlt1 := e₁.2.1; have hlt2 := e₂.2.1
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2
        · exfalso; exact hne1 (h1.trans h2.symm)
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at hlt1; exact lt_asymm hlt1 hlt2
        · exfalso; exact hne1 (h1.trans h2.symm)
      exact hene (Subtype.ext h12)
    rcases hshare with h1 | h2
    · -- e₁.1.1 is in e₂, so e₁.1.2 is NOT in e₂ (else m₁ = m₂)
      have hm2_2 : m₂ e₁.1.2 = 0 := by
        by_contra hne0
        apply hm12
        funext w
        have h1a : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 := by
          rw [hm2] at h1; by_contra hno; push Not at hno; simp [edgeInd, hno.1, hno.2] at h1
        have h2a : e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2 := by
          rw [hm2] at hne0; by_contra hno; push Not at hno; simp [edgeInd, hno.1, hno.2] at hne0
        rw [hm1, hm2]
        rcases h1a with ha | ha <;> rcases h2a with hb | hb
        · exfalso; exact hne1 (ha.trans hb.symm)
        · rw [ha, hb]
        · rw [ha, hb, edgeInd_comm]
        · exfalso; exact hne1 (ha.trans hb.symm)
      refine ⟨m₁, e₁.1.2, ⟨e₁, ⟨α₁, hα1, hpos1, fun e' he' => by
        have : e' ≠ e₁ := fun h => by subst h; omega
        simp [hα1_eq, this]⟩, le_rfl⟩, ?_, hm12, ?_⟩
      · intro w; simp only [addVec, eVec, hm1, edgeInd]
        by_cases hw1 : w = e₁.1.1
        · subst hw1; simp [hne1]; omega
        · by_cases hw2 : w = e₁.1.2
          · subst hw2; simp [hne1.symm]
          · simp [hw1, hw2]
      · rw [hm1, hm2_2]; simp [edgeInd, hne1.symm]
    · have hm2_1 : m₂ e₁.1.1 = 0 := by
        by_contra hne0
        apply hm12
        funext w
        have h1a : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 := by
          rw [hm2] at hne0; by_contra hno; push Not at hno; simp [edgeInd, hno.1, hno.2] at hne0
        have h2a : e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2 := by
          rw [hm2] at h2; by_contra hno; push Not at hno; simp [edgeInd, hno.1, hno.2] at h2
        rw [hm1, hm2]
        rcases h1a with ha | ha <;> rcases h2a with hb | hb
        · exfalso; exact hne1 (ha.trans hb.symm)
        · rw [ha, hb]
        · rw [ha, hb, edgeInd_comm]
        · exfalso; exact hne1 (ha.trans hb.symm)
      refine ⟨m₁, e₁.1.1, ⟨e₁, ⟨α₁, hα1, hpos1, fun e' he' => by
        have : e' ≠ e₁ := fun h => by subst h; omega
        simp [hα1_eq, this]⟩, le_rfl⟩, ?_, hm12, ?_⟩
      · intro w; simp only [addVec, eVec, hm1, edgeInd]
        by_cases hw1 : w = e₁.1.1
        · subst hw1; simp [hne1]
        · by_cases hw2 : w = e₁.1.2
          · subst hw2; simp [hne1.symm]; omega
          · simp [hw1, hw2]
      · rw [hm1, hm2_1]; simp [edgeInd, hne1]
  | succ k ih =>
    intro m₁ m₂ e₁ e₂ hb1 hb2 hlt hnotOrd
    have ⟨α₁, hα1, hpos1, _⟩ := hb1
    have ⟨α₂, hα2, hpos2, _⟩ := hb2
    -- Split m₁ = e₁ + M₁
    have ⟨hM1_rep, hm1_add⟩ := isEdgeRep_sub_edge hα1.1 hpos1
    let M₁ : Exponent N := fun w => m₁ w - edgeInd e₁.1.1 e₁.1.2 w
    -- At least one endpoint of e₁ divides m₂
    have htouch : 0 < m₂ e₁.1.1 ∨ 0 < m₂ e₁.1.2 := by
      by_contra h0; push Not at h0
      apply hnotOrd
      have hm1_1 : 0 < m₁ e₁.1.1 := by rw [hm1_add]; simp [addVec, edgeInd]
      have hm1_2 : 0 < m₁ e₁.1.2 := by rw [hm1_add]; simp [addVec, edgeInd]
      have hle : leVec (addVec m₂ (edgeInd e₁.1.1 e₁.1.2)) (fun w => max (m₁ w) (m₂ w)) := by
        intro w; simp only [addVec, edgeInd]
        by_cases hw1 : w = e₁.1.1
        · subst hw1; have hne := ne_of_lt e₁.2.1; simp [hne]; omega
        · by_cases hw2 : w = e₁.1.2
          · subst hw2; have hne := (ne_of_lt e₁.2.1).symm; simp [hne]; omega
          · simp [hw1, hw2]
      exact isMonomialIdeal_ordinary P (k + 3) _ _ hle
        (isOrdinary_add_edge (isOrdinary_of_isExactEdgeProd ⟨α₂, hα2.1⟩) e₁.2.2)
    -- Symmetric helper once we fix a, b with {a, b} = e₁ and 0 < m₂ a
    have hmain : ∀ (a b : Fin N) (hab : P.Adj a b),
        mkPEdge a b hab = e₁ → 0 < m₂ a →
        ∃ (m₃ : Exponent N) (v : Fin N),
          (∃ e₃ : PEdge P, BelongsTo P (k + 2) m₃ e₃ ∧ edgeCode e₃.1 ≤ edgeCode e₁.1) ∧
          leVec m₃ (addVec m₂ (eVec v)) ∧ m₃ ≠ m₂ ∧ m₂ v < m₁ v := by
      intro a b hab hmk ha2
      have hab_ne : a ≠ b := P.ne_of_adj hab
      have hind_ab : edgeInd a b = edgeInd e₁.1.1 e₁.1.2 := by
        rw [← hmk, edgeInd_mkPEdge]
      -- Find an edge (a, c) in α₂
      obtain ⟨c, hac, hα2_ac⟩ := exists_incident_in_rep hα2.1 ha2
      have hac_ne : a ≠ c := P.ne_of_adj hac
      let e_ac := mkPEdge a c hac
      have hind_ac : edgeInd e_ac.1.1 e_ac.1.2 = edgeInd a c := edgeInd_mkPEdge a c hac
      have ⟨hM2_rep, hm2_add⟩ := isEdgeRep_sub_edge hα2.1 hα2_ac
      let M₂ : Exponent N := fun w => m₂ w - edgeInd e_ac.1.1 e_ac.1.2 w
      -- Note b ≠ c, else e_ac = e₁ in α₂, contradicting e₁ < e₂
      have hbc : b ≠ c := by
        intro heq; subst heq
        have hpos_e1 : 0 < α₂ e₁ := by rw [← hmk]; exact hα2_ac
        have := belongsTo_le_of_rep hb2 hα2.1 hpos_e1
        omega
      -- Helper: any exact edge prod m₃ with a rep using some edge ≤ e₁ satisfies BelongsTo ≤ e₁ and ≠ m₂
      have hbelong_ok : ∀ {m₃ : Exponent N} {β : PEdge P → ℕ} {e₀ : PEdge P},
          IsEdgeRep P (k + 2) m₃ β → 0 < β e₀ → edgeCode e₀.1 ≤ edgeCode e₁.1 →
          (∃ e₃, BelongsTo P (k + 2) m₃ e₃ ∧ edgeCode e₃.1 ≤ edgeCode e₁.1) ∧ m₃ ≠ m₂ := by
        intro m₃ β e₀ hβ hβ0 hle0
        obtain ⟨e₃, hb3⟩ := exists_belongsTo (Nat.succ_pos (k + 1)) ⟨β, hβ⟩
        have hle3 : edgeCode e₃.1 ≤ edgeCode e₁.1 := le_trans (belongsTo_le_of_rep hb3 hβ hβ0) hle0
        refine ⟨⟨e₃, hb3, hle3⟩, ?_⟩
        intro heq; subst heq
        have := belongsTo_le_of_rep hb2 hβ hβ0
        omega
      -- Case 1: m₂ b < m₁ b -> take m₃ = M₂ + ab, v = b!
      by_cases hb_lt : m₂ b < m₁ b
      · let m₃ := addVec M₂ (edgeInd e₁.1.1 e₁.1.2)
        have hrep3 := isEdgeRep_add_edge hM2_rep e₁
        have ⟨hbel3, hne3⟩ := hbelong_ok hrep3 (by simp) le_rfl
        refine ⟨m₃, b, hbel3, ?_, hne3, hb_lt⟩
        intro w
        have h2w := congrFun hm2_add w
        change m₂ w = M₂ w + edgeInd e_ac.1.1 e_ac.1.2 w at h2w
        change M₂ w + edgeInd e₁.1.1 e₁.1.2 w ≤ m₂ w + eVec b w
        rw [hind_ac, edgeInd_eq_add_eVec] at h2w
        rw [← hind_ab, edgeInd_eq_add_eVec]
        omega
      · -- Case 2: m₁ b ≤ m₂ b
        push Not at hb_lt
        have hm1_b : 0 < m₁ b := by
          have h1b := congrFun hm1_add b
          change m₁ b = M₁ b + edgeInd e₁.1.1 e₁.1.2 b at h1b
          rw [← hind_ab, edgeInd_eq_add_eVec] at h1b
          have : eVec b b = 1 := by simp [eVec]
          omega
        have hM2_b : 0 < M₂ b := by
          have h2b := congrFun hm2_add b
          change m₂ b = M₂ b + edgeInd e_ac.1.1 e_ac.1.2 b at h2b
          rw [hind_ac, edgeInd_eq_add_eVec] at h2b
          have hba : eVec a b = 0 := by simp [eVec, hab_ne.symm]
          have hbc0 : eVec c b = 0 := by simp [eVec, hbc]
          omega
        -- Find edge (b, d) in M₂
        obtain ⟨d, hbd, hM2_bd⟩ := exists_incident_in_rep hM2_rep hM2_b
        let e_bd := mkPEdge b d hbd
        have hind_bd : edgeInd e_bd.1.1 e_bd.1.2 = edgeInd b d := edgeInd_mkPEdge b d hbd
        have ⟨hR2_rep, hM2_add⟩ := isEdgeRep_sub_edge hM2_rep hM2_bd
        let R₂ : Exponent N := fun w => M₂ w - edgeInd e_bd.1.1 e_bd.1.2 w
        -- Since m₁ ≠ m₂ and ∑ m₁ = ∑ m₂, there exists f with m₂ f < m₁ f
        have hm12_ne : m₁ ≠ m₂ := by
          intro heq; subst heq
          have := belongsTo_le_of_rep hb2 hα1.1 hpos1; omega
        have hex_f : ∃ f : Fin N, m₂ f < m₁ f := by
          by_contra hall; push Not at hall
          apply hm12_ne; funext w
          have hsum1 := sum_of_isEdgeRep hα1.1
          have hsum2 := sum_of_isEdgeRep hα2.1
          by_contra hne
          have hltw : m₁ w < m₂ w := lt_of_le_of_ne (hall w) hne
          have hlt_sum := Finset.sum_lt_sum (fun x _ => hall x) ⟨w, Finset.mem_univ _, hltw⟩
          omega
        obtain ⟨f, hf_lt⟩ := hex_f
        have hfb : f ≠ b := fun h => by subst h; omega
        -- Show 0 < M₁ f (whether f = a or f ≠ a!)
        have hM1_f : 0 < M₁ f := by
          have h1f := congrFun hm1_add f
          have h2f := congrFun hm2_add f
          change m₁ f = M₁ f + edgeInd e₁.1.1 e₁.1.2 f at h1f
          change m₂ f = M₂ f + edgeInd e_ac.1.1 e_ac.1.2 f at h2f
          rw [← hind_ab, edgeInd_eq_add_eVec] at h1f
          rw [hind_ac, edgeInd_eq_add_eVec] at h2f
          have hfb0 : eVec b f = 0 := by simp [eVec, hfb]
          omega
        -- Find edge (f, g) in M₁
        obtain ⟨g, hfg, hM1_fg⟩ := exists_incident_in_rep hM1_rep hM1_f
        have hfg_ne : f ≠ g := P.ne_of_adj hfg
        let e_fg := mkPEdge f g hfg
        have hind_fg : edgeInd e_fg.1.1 e_fg.1.2 = edgeInd f g := edgeInd_mkPEdge f g hfg
        have ⟨hN1_rep, hM1_add⟩ := isEdgeRep_sub_edge hM1_rep hM1_fg
        let N₁ : Exponent N := fun w => M₁ w - edgeInd e_fg.1.1 e_fg.1.2 w
        -- Must have m₁ g ≤ m₂ g (else max(m₁, m₂) ≥ m₂ + fg ∈ P^{k+3})
        have hg_le : m₁ g ≤ m₂ g := by
          by_contra hgt; push Not at hgt
          apply hnotOrd
          have hle : leVec (addVec m₂ (edgeInd f g)) (fun w => max (m₁ w) (m₂ w)) := by
            intro w; simp only [addVec, edgeInd]
            by_cases hwf : w = f
            · subst hwf; simp [hfg_ne]; omega
            · by_cases hwg : w = g
              · subst hwg; simp [hfg_ne.symm]; omega
              · simp [hwf, hwg]
          exact isMonomialIdeal_ordinary P (k + 3) _ _ hle
            (isOrdinary_add_edge (isOrdinary_of_isExactEdgeProd ⟨α₂, hα2.1⟩) hfg)
        -- Split on g = c vs g ≠ c!
        by_cases hgc : g = c
        · -- Subcase g = c: take m₃ = R₂ + fc + ab, v = f!
          subst hgc
          let m₃ := addVec (addVec R₂ (edgeInd e_fg.1.1 e_fg.1.2)) (edgeInd e₁.1.1 e₁.1.2)
          have hrep3 := isEdgeRep_add_edge (isEdgeRep_add_edge hR2_rep e_fg) e₁
          have ⟨hbel3, hne3⟩ := hbelong_ok hrep3 (by simp) le_rfl
          refine ⟨m₃, f, hbel3, ?_, hne3, hf_lt⟩
          intro w
          have h2w := congrFun hm2_add w
          have hM2w := congrFun hM2_add w
          change m₂ w = M₂ w + edgeInd e_ac.1.1 e_ac.1.2 w at h2w
          change M₂ w = R₂ w + edgeInd e_bd.1.1 e_bd.1.2 w at hM2w
          change R₂ w + edgeInd e_fg.1.1 e_fg.1.2 w + edgeInd e₁.1.1 e₁.1.2 w ≤ m₂ w + eVec f w
          rw [hind_ac, edgeInd_eq_add_eVec] at h2w
          rw [hind_bd, edgeInd_eq_add_eVec] at hM2w
          rw [hind_fg, ← hind_ab, edgeInd_eq_add_eVec, edgeInd_eq_add_eVec]
          omega
        · -- Subcase g ≠ c: show 0 < M₂ g, extract edge (g, h) from M₂!
          have hM2_g : 0 < M₂ g := by
            have h1g := congrFun hm1_add g
            have hM1g := congrFun hM1_add g
            have h2g := congrFun hm2_add g
            change m₁ g = M₁ g + edgeInd e₁.1.1 e₁.1.2 g at h1g
            change M₁ g = N₁ g + edgeInd e_fg.1.1 e_fg.1.2 g at hM1g
            change m₂ g = M₂ g + edgeInd e_ac.1.1 e_ac.1.2 g at h2g
            rw [← hind_ab, edgeInd_eq_add_eVec] at h1g
            rw [hind_fg, edgeInd_eq_add_eVec] at hM1g
            rw [hind_ac, edgeInd_eq_add_eVec] at h2g
            have hgg : eVec g g = 1 := by simp [eVec]
            have hgc0 : eVec c g = 0 := by simp [eVec, hgc]
            omega
          obtain ⟨h, hgh, hM2_gh⟩ := exists_incident_in_rep hM2_rep hM2_g
          have hgh_ne : g ≠ h := P.ne_of_adj hgh
          let e_gh := mkPEdge g h hgh
          have hind_gh : edgeInd e_gh.1.1 e_gh.1.2 = edgeInd g h := edgeInd_mkPEdge g h hgh
          have ⟨hN2_rep, hM2_add'⟩ := isEdgeRep_sub_edge hM2_rep hM2_gh
          let N₂ : Exponent N := fun w => M₂ w - edgeInd e_gh.1.1 e_gh.1.2 w
          -- Form m₁' = N₁ + ab and m₂' = N₂ + ac in P^{k+1}
          let m₁' := addVec N₁ (edgeInd e₁.1.1 e₁.1.2)
          let m₂' := addVec N₂ (edgeInd e_ac.1.1 e_ac.1.2)
          have hrep1' := isEdgeRep_add_edge hN1_rep e₁
          have hrep2' := isEdgeRep_add_edge hN2_rep e_ac
          have hm1_split : m₁ = addVec m₁' (edgeInd f g) := by
            funext w
            have h1 := congrFun hm1_add w
            have h2 := congrFun hM1_add w
            change m₁ w = M₁ w + edgeInd e₁.1.1 e₁.1.2 w at h1
            change M₁ w = N₁ w + edgeInd e_fg.1.1 e_fg.1.2 w at h2
            change m₁ w = (N₁ w + edgeInd e₁.1.1 e₁.1.2 w) + edgeInd f g w
            rw [hind_fg] at h2; omega
          have hm2_split : m₂ = addVec m₂' (edgeInd g h) := by
            funext w
            have h1 := congrFun hm2_add w
            have h2 := congrFun hM2_add' w
            change m₂ w = M₂ w + edgeInd e_ac.1.1 e_ac.1.2 w at h1
            change M₂ w = N₂ w + edgeInd e_gh.1.1 e_gh.1.2 w at h2
            change m₂ w = (N₂ w + edgeInd e_ac.1.1 e_ac.1.2 w) + edgeInd g h w
            rw [hind_gh] at h2; omega
          obtain ⟨e₁', hb1'⟩ := exists_belongsTo (Nat.succ_pos k) ⟨_, hrep1'⟩
          obtain ⟨e₂', hb2'⟩ := exists_belongsTo (Nat.succ_pos k) ⟨_, hrep2'⟩
          have he1'_le : edgeCode e₁'.1 ≤ edgeCode e₁.1 :=
            belongsTo_le_of_rep hb1' hrep1' (by simp)
          have he2'_gt : edgeCode e₁.1 < edgeCode e₂'.1 := by
            by_contra hle; push Not at hle
            have ⟨β₂', hβ₂', hpos₂', _⟩ := hb2'
            have hrep2_full := isEdgeRep_add_edge hβ₂'.1 e_gh
            have hm2_eq' : addVec m₂' (edgeInd e_gh.1.1 e_gh.1.2) = m₂ := by
              rw [hm2_split, hind_gh]
            rw [hm2_eq'] at hrep2_full
            have hpos_full : 0 < (fun e => β₂' e + if e = e_gh then 1 else 0) e₂' := by dsimp only; omega
            have := belongsTo_le_of_rep hb2 hrep2_full hpos_full
            omega
          -- Coordinatewise max(m₁', m₂') + fg ≤ max(m₁, m₂) -> max(m₁', m₂') ∉ P^{k+2}!
          have hnotOrd' : ¬ IsOrdinaryMonomial P (k + 2) (fun w => max (m₁' w) (m₂' w)) := by
            intro hord'
            apply hnotOrd
            have hle : leVec (addVec (fun w => max (m₁' w) (m₂' w)) (edgeInd f g))
                (fun w => max (m₁ w) (m₂ w)) := by
              intro w
              have h1 := congrFun hm1_split w
              have h2 := congrFun hm2_split w
              simp only [addVec] at h1 h2 ⊢
              by_cases hwf : w = f
              · subst hwf
                simp only [edgeInd, ↓reduceIte, hfg_ne, add_zero] at h1 ⊢
                omega
              · by_cases hwg : w = g
                · subst hwg
                  simp only [edgeInd, hfg_ne.symm, ↓reduceIte, zero_add, hgh_ne, add_zero] at h1 h2 ⊢
                  omega
                · simp only [edgeInd, hwf, hwg, ↓reduceIte, add_zero] at h1 ⊢
                  omega
            exact isMonomialIdeal_ordinary P (k + 3) _ _ hle (isOrdinary_add_edge hord' hfg)
          -- Apply IH to (m₁', m₂')
          obtain ⟨M₀, w₀, ⟨e₀, hb0, he0_le⟩, hM0_le, hM0_ne, hw0_lt⟩ :=
            ih m₁' m₂' e₁' e₂' hb1' hb2' (lt_of_le_of_lt he1'_le he2'_gt) hnotOrd'
          have ⟨β₀, hβ₀, hpos0, _⟩ := hb0
          have he0_le1 : edgeCode e₀.1 ≤ edgeCode e₁.1 := le_trans he0_le he1'_le
          by_cases hwh : w₀ = h
          · -- Take m₃ = M₀ + fg, v = f!
            subst hwh
            let m₃ := addVec M₀ (edgeInd e_fg.1.1 e_fg.1.2)
            have hrep3 := isEdgeRep_add_edge hβ₀.1 e_fg
            have ⟨hbel3, hne3⟩ := hbelong_ok hrep3 (by omega) he0_le1
            refine ⟨m₃, f, hbel3, ?_, hne3, hf_lt⟩
            intro x
            have hle_x := hM0_le x
            have h2x := congrFun hm2_split x
            change M₀ x ≤ m₂' x + eVec w₀ x at hle_x
            change m₂ x = m₂' x + edgeInd g w₀ x at h2x
            change M₀ x + edgeInd e_fg.1.1 e_fg.1.2 x ≤ m₂ x + eVec f x
            rw [edgeInd_eq_add_eVec] at h2x
            rw [hind_fg, edgeInd_eq_add_eVec]
            omega
          · -- Take m₃ = M₀ + gh, v = w₀!
            let m₃ := addVec M₀ (edgeInd e_gh.1.1 e_gh.1.2)
            have hrep3 := isEdgeRep_add_edge hβ₀.1 e_gh
            have ⟨hbel3, hne3⟩ := hbelong_ok hrep3 (by omega) he0_le1
            refine ⟨m₃, w₀, hbel3, ?_, hne3, ?_⟩
            · intro x
              have hle_x := hM0_le x
              have h2x := congrFun hm2_split x
              change M₀ x ≤ m₂' x + eVec w₀ x at hle_x
              change m₂ x = m₂' x + edgeInd g h x at h2x
              change M₀ x + edgeInd e_gh.1.1 e_gh.1.2 x ≤ m₂ x + eVec w₀ x
              rw [hind_gh]; omega
            · have h1w := congrFun hm1_split w₀
              have h2w := congrFun hm2_split w₀
              change m₁ w₀ = m₁' w₀ + edgeInd f g w₀ at h1w
              change m₂ w₀ = m₂' w₀ + edgeInd g h w₀ at h2w
              rw [edgeInd_eq_add_eVec] at h1w h2w
              have hwh0 : eVec h w₀ = 0 := by simp [eVec, hwh]
              omega
    rcases htouch with h1 | h2
    · exact hmain e₁.1.1 e₁.1.2 e₁.2.2 (by apply Subtype.ext; simp [mkPEdge, e₁.2.1]) h1
    · exact hmain e₁.1.2 e₁.1.1 e₁.2.2.symm (by apply Subtype.ext; simp [mkPEdge, not_lt.mpr e₁.2.1.le]) h2

private lemma banerjee_theorem_4_12 {N : ℕ} (P : SimpleGraph (Fin N)) :
    ∀ (k : ℕ) (m₁ m₂ : Exponent N) (α₁ α₂ : PEdge P → ℕ),
      IsMaxRep P (k + 1) m₁ α₁ → IsMaxRep P (k + 1) m₂ α₂ →
      lexGt α₁ α₂ →
      ¬ IsOrdinaryMonomial P (k + 2) (fun w => max (m₁ w) (m₂ w)) →
      ∃ (m₃ : Exponent N) (α₃ : PEdge P → ℕ) (v : Fin N),
        IsMaxRep P (k + 1) m₃ α₃ ∧ lexGt α₃ α₂ ∧
        leVec m₃ (addVec m₂ (eVec v)) ∧ m₃ ≠ m₂ ∧ m₂ v < m₁ v := by
  classical
  intro k
  induction k with
  | zero =>
    intro m₁ m₂ α₁ α₂ h1 h2 hgt hnotOrd
    obtain ⟨e₁, hb1⟩ := exists_belongsTo (Nat.succ_pos 0) ⟨α₁, h1.1⟩
    obtain ⟨e₂, hb2⟩ := exists_belongsTo (Nat.succ_pos 0) ⟨α₂, h2.1⟩
    have hlt : edgeCode e₁.1 < edgeCode e₂.1 := by
      rcases lt_trichotomy (edgeCode e₁.1) (edgeCode e₂.1) with hlt | heq | hgt'
      · exact hlt
      · exfalso
        have he12 := pedge_eq_of_code heq; subst he12
        obtain ⟨α₁', h1', hpos1, _⟩ := hb1
        obtain ⟨α₂', h2', hpos2, _⟩ := hb2
        have := isMaxRep_unique h1 h1'; subst this
        have := isMaxRep_unique h2 h2'; subst this
        have heq12 : α₁ = α₂ := by
          funext e
          have hle1 : α₁ e₁ ≤ 1 := by
            have := Finset.single_le_sum (f := α₁) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₁)
            have := h1.1.1; omega
          have hle2 : α₂ e₁ ≤ 1 := by
            have := Finset.single_le_sum (f := α₂) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₁)
            have := h2.1.1; omega
          by_cases he : e = e₁
          · subst he; omega
          · have h1p : α₁ e₁ + α₁ e ≤ 1 := by
              calc α₁ e₁ + α₁ e = ∑ f ∈ ({e₁, e} : Finset (PEdge P)), α₁ f := (Finset.sum_pair (Ne.symm he)).symm
                _ ≤ ∑ f : PEdge P, α₁ f := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                _ = 1 := h1.1.1
            have h2p : α₂ e₁ + α₂ e ≤ 1 := by
              calc α₂ e₁ + α₂ e = ∑ f ∈ ({e₁, e} : Finset (PEdge P)), α₂ f := (Finset.sum_pair (Ne.symm he)).symm
                _ ≤ ∑ f : PEdge P, α₂ f := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                _ = 1 := h2.1.1
            omega
        subst heq12; exact lexGt_irrefl _ hgt
      · exact absurd (banerjee_obs_4_8 h2 h1 hb2 hb1 hgt') (fun h => lexGt_asymm hgt h)
    obtain ⟨m₃, v, ⟨e₃, hb3, hle3⟩, hle, hne, hv⟩ :=
      banerjee_lemma_4_11 P 0 m₁ m₂ e₁ e₂ hb1 hb2 hlt hnotOrd
    have ⟨α₃, h3, _, _⟩ := hb3
    exact ⟨m₃, α₃, v, h3, banerjee_obs_4_8 h3 h2 hb3 hb2 (lt_of_le_of_lt hle3 hlt), hle, hne, hv⟩
  | succ k ih =>
    intro m₁ m₂ α₁ α₂ h1 h2 hgt hnotOrd
    obtain ⟨e₁, hb1⟩ := exists_belongsTo (Nat.succ_pos (k + 1)) ⟨α₁, h1.1⟩
    obtain ⟨e₂, hb2⟩ := exists_belongsTo (Nat.succ_pos (k + 1)) ⟨α₂, h2.1⟩
    rcases lt_trichotomy (edgeCode e₁.1) (edgeCode e₂.1) with hlt | heq | hgt'
    · obtain ⟨m₃, v, ⟨e₃, hb3, hle3⟩, hle, hne, hv⟩ :=
        banerjee_lemma_4_11 P (k + 1) m₁ m₂ e₁ e₂ hb1 hb2 hlt hnotOrd
      have ⟨α₃, h3, _, _⟩ := hb3
      exact ⟨m₃, α₃, v, h3, banerjee_obs_4_8 h3 h2 hb3 hb2 (lt_of_le_of_lt hle3 hlt), hle, hne, hv⟩
    · have he12 := pedge_eq_of_code heq; subst he12
      obtain ⟨α₁', h1', hpos1, _⟩ := hb1
      obtain ⟨α₂', h2', hpos2, _⟩ := hb2
      have := isMaxRep_unique h1 h1'; subst this
      have := isMaxRep_unique h2 h2'; subst this
      let m₁' : Exponent N := fun w => m₁ w - edgeInd e₁.1.1 e₁.1.2 w
      let m₂' : Exponent N := fun w => m₂ w - edgeInd e₁.1.1 e₁.1.2 w
      let α₁s : PEdge P → ℕ := fun f => α₁ f - if f = e₁ then 1 else 0
      let α₂s : PEdge P → ℕ := fun f => α₂ f - if f = e₁ then 1 else 0
      have h1s : IsMaxRep P (k + 1) m₁' α₁s := isMaxRep_sub_edge h1 hpos1
      have h2s : IsMaxRep P (k + 1) m₂' α₂s := isMaxRep_sub_edge h2 hpos2
      have hm1_add := (isEdgeRep_sub_edge h1.1 hpos1).2
      have hm2_add := (isEdgeRep_sub_edge h2.1 hpos2).2
      have hgt_s : lexGt α₁s α₂s := by
        have hα1_eq : α₁ = fun f => α₁s f + if f = e₁ then 1 else 0 := by
          funext f; by_cases hfe : f = e₁
          · subst hfe; simp [α₁s]; omega
          · simp [α₁s, hfe]
        have hα2_eq : α₂ = fun f => α₂s f + if f = e₁ then 1 else 0 := by
          funext f; by_cases hfe : f = e₁
          · subst hfe; simp [α₂s]; omega
          · simp [α₂s, hfe]
        rw [hα1_eq, hα2_eq] at hgt
        exact (lexGt_add_right α₁s α₂s (fun f => if f = e₁ then 1 else 0)).mp hgt
      have hnotOrd' : ¬ IsOrdinaryMonomial P (k + 2) (fun w => max (m₁' w) (m₂' w)) := by
        intro hord'
        apply hnotOrd
        have heq_max : addVec (fun w => max (m₁' w) (m₂' w)) (edgeInd e₁.1.1 e₁.1.2) =
            fun w => max (m₁ w) (m₂ w) := by
          funext w
          have h1w := congrFun hm1_add w
          have h2w := congrFun hm2_add w
          change m₁ w = m₁' w + edgeInd e₁.1.1 e₁.1.2 w at h1w
          change m₂ w = m₂' w + edgeInd e₁.1.1 e₁.1.2 w at h2w
          change max (m₁' w) (m₂' w) + edgeInd e₁.1.1 e₁.1.2 w = max (m₁ w) (m₂ w)
          omega
        rw [← heq_max]
        exact isOrdinary_add_edge hord' e₁.2.2
      obtain ⟨m₃', α₃', v, h3', hgt3', hle3', hne3', hv'⟩ := ih m₁' m₂' α₁s α₂s h1s h2s hgt_s hnotOrd'
      let m₃ := addVec m₃' (edgeInd e₁.1.1 e₁.1.2)
      obtain ⟨α₃, h3⟩ := exists_isMaxRep ⟨_, isEdgeRep_add_edge h3'.1 e₁⟩
      have hgt3 : lexGt α₃ α₂ := banerjee_obs_4_10 h2 hpos2 h3'.1 hgt3' h3
      refine ⟨m₃, α₃, v, h3, hgt3, ?_, ?_, ?_⟩
      · intro w
        have h2w := congrFun hm2_add w
        have h3w := hle3' w
        change m₂ w = m₂' w + edgeInd e₁.1.1 e₁.1.2 w at h2w
        change m₃' w ≤ m₂' w + eVec v w at h3w
        change m₃' w + edgeInd e₁.1.1 e₁.1.2 w ≤ m₂ w + eVec v w
        omega
      · intro heq
        apply hne3'; funext w
        have h1w := congrFun heq w
        have h2w := congrFun hm2_add w
        change m₃' w + edgeInd e₁.1.1 e₁.1.2 w = m₂ w at h1w
        change m₂ w = m₂' w + edgeInd e₁.1.1 e₁.1.2 w at h2w
        omega
      · have h1v := congrFun hm1_add v
        have h2v := congrFun hm2_add v
        change m₁ v = m₁' v + edgeInd e₁.1.1 e₁.1.2 v at h1v
        change m₂ v = m₂' v + edgeInd e₁.1.1 e₁.1.2 v at h2v
        omega
    · exact absurd (banerjee_obs_4_8 h2 h1 hb2 hb1 hgt') (fun h => lexGt_asymm hgt h)

/-! Chen-Hu Theorem 3.6: regularity of W_{j,d}(H; U_1, ..., U_d) -/

private def InW {n : ℕ} (H : SimpleGraph (Fin n)) (j d : ℕ) (U : Fin d → Finset (Fin n))
    (c : Exponent n) : Prop :=
  (∃ (edges : Fin j → Fin n × Fin n) (pts : Fin d → Fin n),
    (∀ t, H.Adj (edges t).1 (edges t).2) ∧
    (∀ i, pts i ∈ U i) ∧
    ∀ w : Fin n,
      (∑ t : Fin j, edgeInd (edges t).1 (edges t).2 w) + (∑ i : Fin d, eVec (pts i) w) ≤ c w) ∧
  ¬ IsSymbolicMonomial H (j + 1) c

private def extGraph {n d : ℕ} (H : SimpleGraph (Fin n)) (U : Fin d → Finset (Fin n)) :
    SimpleGraph (Fin (n + d)) where
  Adj x y :=
    if hx : x.val < n then
      if hy : y.val < n then H.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else ⟨x.val, hx⟩ ∈ U ⟨y.val - n, by omega⟩
    else
      if hy : y.val < n then ⟨y.val, hy⟩ ∈ U ⟨x.val - n, by omega⟩
      else False
  symm := ⟨fun x y h => by
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp only [hx, hy, ↓reduceDIte] at h ⊢; exact h.symm
    · simp only [hx, hy, ↓reduceDIte] at h ⊢; exact h
    · simp only [hx, hy, ↓reduceDIte] at h ⊢; exact h
    · simp only [hx, hy, ↓reduceDIte] at h ⊢⟩
  loopless := ⟨fun x h => by
    by_cases hx : x.val < n
    · simp only [hx, ↓reduceDIte] at h; exact H.loopless.irrefl _ h
    · simp only [hx, ↓reduceDIte] at h⟩

private lemma isSymbolic_of_ordinary {n : ℕ} {H : SimpleGraph (Fin n)} {k : ℕ} {c : Exponent n}
    (h : IsOrdinaryMonomial H k c) : IsSymbolicMonomial H k c := by
  obtain ⟨edges, hadj, hcap⟩ := h
  intro C hC
  have h1 : ∀ t : Fin k, 1 ≤ ∑ w ∈ C,
      ((if (edges t).1 = w then 1 else 0) + (if (edges t).2 = w then 1 else 0) : ℕ) := by
    intro t
    rcases hC (edges t).1 (edges t).2 (hadj t) with h1 | h2
    · rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq, h1]
    · rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq, h2]
  calc k = ∑ _t : Fin k, 1 := by simp
    _ ≤ ∑ t : Fin k, ∑ w ∈ C,
          ((if (edges t).1 = w then 1 else 0) + (if (edges t).2 = w then 1 else 0) : ℕ) :=
        Finset.sum_le_sum fun t _ => h1 t
    _ = ∑ w ∈ C, ∑ t : Fin k,
          ((if (edges t).1 = w then 1 else 0) + (if (edges t).2 = w then 1 else 0) : ℕ) :=
        Finset.sum_comm
    _ ≤ ∑ w ∈ C, c w := Finset.sum_le_sum fun w _ => hcap w

private lemma qreg_of_empty {n : ℕ} (K : Type) [Field K] {M : Exponent n → Prop}
    (hempty : ∀ c, ¬ M c) (r : ℤ) : QRegLe K M r :=
  (qreg_iff_eq K (fun c => (iff_false_intro (hempty c)).symm) r).mp (qreg_empty K r)

private def extOne {n d : ℕ} (c : Exponent n) : Exponent (n + d) :=
  fun x => if hx : x.val < n then c ⟨x.val, hx⟩ else 1

private def inOld {n d : ℕ} (w : Fin n) : Fin (n + d) := ⟨w.val, by omega⟩

private def inNew {n d : ℕ} (i : Fin d) : Fin (n + d) := ⟨n + i.val, by omega⟩

private lemma extGraph_pack_split {n j d M : ℕ} (H : SimpleGraph (Fin n)) (U : Fin d → Finset (Fin n))
    (edges : Fin M → Fin (n + d) × Fin (n + d))
    (hadj : ∀ t, (extGraph H U).Adj (edges t).1 (edges t).2)
    (c : Exponent n)
    (hcap : ∀ x : Fin (n + d), (∑ t : Fin M, edgeInd (edges t).1 (edges t).2 x) ≤ extOne c x) :
    let newUsed : Finset (Fin M) :=
      Finset.univ.filter (fun t => ¬ ((edges t).1.val < n ∧ (edges t).2.val < n))
    (newUsed.card ≤ d) ∧
    (M - newUsed.card ≥ j + 1 → IsSymbolicMonomial H (j + 1) c) ∧
    (M = j + d → newUsed.card = d →
      ∃ (hEdges : Fin j → Fin n × Fin n) (pts : Fin d → Fin n),
        (∀ t, H.Adj (hEdges t).1 (hEdges t).2) ∧ (∀ i, pts i ∈ U i) ∧
        ∀ w : Fin n,
          (∑ t : Fin j, edgeInd (hEdges t).1 (hEdges t).2 w) + (∑ i : Fin d, eVec (pts i) w) =
            ∑ t : Fin M, edgeInd (edges t).1 (edges t).2 (inOld w)) := by
  classical
  intro newUsed
  have hnot_both_new : ∀ t : Fin M, (edges t).1.val < n ∨ (edges t).2.val < n := by
    intro t
    have h := hadj t
    by_contra hno; push Not at hno
    have h1 : ¬ (edges t).1.val < n := by omega
    have h2 : ¬ (edges t).2.val < n := by omega
    simp only [extGraph, h1, h2, ↓reduceDIte] at h
  let newEnd : ∀ t : Fin M, t ∈ newUsed → Fin d := fun t ht =>
    if h1 : (edges t).1.val < n then
      ⟨(edges t).2.val - n, by
        have ht' := (Finset.mem_filter.mp ht).2
        have h2 : ¬ (edges t).2.val < n := fun h2 => ht' ⟨h1, h2⟩
        have := (edges t).2.isLt; omega⟩
    else ⟨(edges t).1.val - n, by have := (edges t).1.isLt; omega⟩
  let oldEnd : ∀ t : Fin M, t ∈ newUsed → Fin n := fun t _ =>
    if h1 : (edges t).1.val < n then ⟨(edges t).1.val, h1⟩
    else ⟨(edges t).2.val, (hnot_both_new t).resolve_left h1⟩
  have hold_mem : ∀ t (ht : t ∈ newUsed), oldEnd t ht ∈ U (newEnd t ht) := by
    intro t ht
    have h := hadj t
    have ht' := (Finset.mem_filter.mp ht).2
    by_cases h1 : (edges t).1.val < n
    · have h2 : ¬ (edges t).2.val < n := fun h2 => ht' ⟨h1, h2⟩
      simp only [oldEnd, newEnd, h1, ↓reduceDIte]
      simp only [extGraph, h1, h2, ↓reduceDIte] at h
      exact h
    · have h2 : (edges t).2.val < n := (hnot_both_new t).resolve_left h1
      simp only [oldEnd, newEnd, h1, ↓reduceDIte]
      simp only [extGraph, h1, h2, ↓reduceDIte] at h
      exact h
  have hnew_inj : ∀ t₁ (ht1 : t₁ ∈ newUsed) t₂ (ht2 : t₂ ∈ newUsed),
      newEnd t₁ ht1 = newEnd t₂ ht2 → t₁ = t₂ := by
    intro t₁ ht1 t₂ ht2 heq
    by_contra hne
    let i := newEnd t₁ ht1
    have hcap_i := hcap (inNew i)
    have hext_i : extOne c (inNew i) = 1 := by
      have hge : ¬ (inNew (n := n) i).val < n := by simp [inNew]
      simp [extOne, hge]
    have hterm : ∀ t (ht : t ∈ newUsed), newEnd t ht = i →
        1 ≤ edgeInd (edges t).1 (edges t).2 (inNew i) := by
      intro t ht hti
      have ht' := (Finset.mem_filter.mp ht).2
      by_cases h1 : (edges t).1.val < n
      · have h2 : ¬ (edges t).2.val < n := fun h2 => ht' ⟨h1, h2⟩
        have hval : (edges t).2.val - n = i.val := by
          have := congrArg Fin.val hti; simpa [newEnd, h1] using this
        have he2 : inNew i = (edges t).2 := Fin.ext (by simp [inNew]; omega)
        simp [edgeInd, he2]
      · have hval : (edges t).1.val - n = i.val := by
          have := congrArg Fin.val hti; simpa [newEnd, h1] using this
        have he1 : inNew i = (edges t).1 := Fin.ext (by simp [inNew]; omega)
        simp [edgeInd, he1]
    have hpair : edgeInd (edges t₁).1 (edges t₁).2 (inNew i) +
        edgeInd (edges t₂).1 (edges t₂).2 (inNew i) ≤
        ∑ t : Fin M, edgeInd (edges t).1 (edges t).2 (inNew i) := by
      calc edgeInd (edges t₁).1 (edges t₁).2 (inNew i) + edgeInd (edges t₂).1 (edges t₂).2 (inNew i)
          = ∑ t ∈ ({t₁, t₂} : Finset (Fin M)), edgeInd (edges t).1 (edges t).2 (inNew i) :=
            (Finset.sum_pair (f := fun t => edgeInd (edges t).1 (edges t).2 (inNew i)) hne).symm
        _ ≤ ∑ t : Fin M, edgeInd (edges t).1 (edges t).2 (inNew i) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h1 := hterm t₁ ht1 rfl
    have h2 := hterm t₂ ht2 heq.symm
    omega
  have hcard_le : newUsed.card ≤ d := by
    have hinj : Function.Injective (fun t : {t : Fin M // t ∈ newUsed} => newEnd t.1 t.2) :=
      fun a b h => Subtype.ext (hnew_inj a.1 a.2 b.1 b.2 h)
    have hle := Fintype.card_le_of_injective _ hinj
    simpa using hle
  let oldSet : Finset (Fin M) := Finset.univ \ newUsed
  have hold_card : oldSet.card = M - newUsed.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ newUsed)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    change oldSet.card + newUsed.card = M at h1
    omega
  refine ⟨hcard_le, ?_, ?_⟩
  · intro hge
    have hold_ge : j + 1 ≤ oldSet.card := by omega
    let eqOld : Fin oldSet.card ≃ {t : Fin M // t ∈ oldSet} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe oldSet)).symm
    let hEdges : Fin (j + 1) → Fin n × Fin n := fun s =>
      let t := (eqOld ⟨s.val, by omega⟩).1
      have ht : (edges t).1.val < n ∧ (edges t).2.val < n := by
        have := (Finset.mem_sdiff.mp (eqOld ⟨s.val, by omega⟩).2).2
        simpa [newUsed] using this
      (⟨(edges t).1.val, ht.1⟩, ⟨(edges t).2.val, ht.2⟩)
    refine isSymbolic_of_ordinary ⟨hEdges, fun s => ?_, fun w => ?_⟩
    · have ht : (edges (eqOld ⟨s.val, by omega⟩).1).1.val < n ∧
          (edges (eqOld ⟨s.val, by omega⟩).1).2.val < n := by
        have := (Finset.mem_sdiff.mp (eqOld ⟨s.val, by omega⟩).2).2
        simpa [newUsed] using this
      have h := hadj (eqOld ⟨s.val, by omega⟩).1
      simpa [extGraph, ht.1, ht.2, hEdges] using h
    · let emb : Fin (j + 1) ↪ Fin M :=
        ⟨fun s => (eqOld ⟨s.val, by omega⟩).1, fun s₁ s₂ h => by
          have h1 := eqOld.injective (Subtype.ext h)
          exact Fin.ext (by simpa using congrArg Fin.val h1)⟩
      have hterm : ∀ s : Fin (j + 1),
          ((if (hEdges s).1 = w then 1 else 0) + (if (hEdges s).2 = w then 1 else 0) : ℕ) =
          edgeInd (edges (emb s)).1 (edges (emb s)).2 (inOld w) := by
        intro s
        change ((if (hEdges s).1 = w then 1 else 0) + (if (hEdges s).2 = w then 1 else 0) : ℕ) =
          edgeInd (edges (eqOld ⟨s.val, by omega⟩).1).1 (edges (eqOld ⟨s.val, by omega⟩).1).2 (inOld w)
        simp only [hEdges, edgeInd, inOld, Fin.ext_iff]
        have h1 : (if (edges (eqOld ⟨s.val, by omega⟩).1).1.val = w.val then 1 else 0) =
            (if w.val = (edges (eqOld ⟨s.val, by omega⟩).1).1.val then 1 else 0) := by
          split_ifs <;> omega
        have h2 : (if (edges (eqOld ⟨s.val, by omega⟩).1).2.val = w.val then 1 else 0) =
            (if w.val = (edges (eqOld ⟨s.val, by omega⟩).1).2.val then 1 else 0) := by
          split_ifs <;> omega
        omega
      simp_rw [hterm]
      have hle1 : ∑ s : Fin (j + 1), edgeInd (edges (emb s)).1 (edges (emb s)).2 (inOld w) ≤
          ∑ t : Fin M, edgeInd (edges t).1 (edges t).2 (inOld w) := by
        have hmap := Finset.sum_map (s := (Finset.univ : Finset (Fin (j + 1)))) emb
          (fun t => edgeInd (edges t).1 (edges t).2 (inOld w))
        rw [← hmap]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hcap_w := hcap (inOld w)
      have hext_w : extOne (d := d) c (inOld (d := d) w) = c w := by simp [extOne, inOld, w.isLt]
      omega
  · intro hM hd_eq
    have hold_eq : oldSet.card = j := by omega
    let fNew : {t : Fin M // t ∈ newUsed} → Fin d := fun t => newEnd t.1 t.2
    have hfNew_inj : Function.Injective fNew := fun a b h => Subtype.ext (hnew_inj a.1 a.2 b.1 b.2 h)
    have hfNew_bij : Function.Bijective fNew :=
      (Fintype.bijective_iff_injective_and_card fNew).mpr ⟨hfNew_inj, by simp [hd_eq]⟩
    let eNew : Fin d ≃ {t : Fin M // t ∈ newUsed} := (Equiv.ofBijective fNew hfNew_bij).symm
    let eqOld : Fin j ≃ {t : Fin M // t ∈ oldSet} :=
      (Fintype.equivFinOfCardEq (by simp [hold_eq])).symm
    let hEdges : Fin j → Fin n × Fin n := fun s =>
      let t := (eqOld s).1
      have ht : (edges t).1.val < n ∧ (edges t).2.val < n := by
        have := (Finset.mem_sdiff.mp (eqOld s).2).2
        simpa [newUsed] using this
      (⟨(edges t).1.val, ht.1⟩, ⟨(edges t).2.val, ht.2⟩)
    let pts : Fin d → Fin n := fun i => oldEnd (eNew i).1 (eNew i).2
    refine ⟨hEdges, pts, fun s => ?_, fun i => ?_, fun w => ?_⟩
    · have ht : (edges (eqOld s).1).1.val < n ∧ (edges (eqOld s).1).2.val < n := by
        have := (Finset.mem_sdiff.mp (eqOld s).2).2
        simpa [newUsed] using this
      have h := hadj (eqOld s).1
      simpa [extGraph, ht.1, ht.2, hEdges] using h
    · have h1 := hold_mem (eNew i).1 (eNew i).2
      have h2 : newEnd (eNew i).1 (eNew i).2 = i := (Equiv.ofBijective fNew hfNew_bij).apply_symm_apply i
      rwa [h2] at h1
    · have hdisj : Disjoint oldSet newUsed := Finset.sdiff_disjoint
      have hun : oldSet ∪ newUsed = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
      rw [← hun, Finset.sum_union hdisj]
      congr 1
      · rw [← Finset.sum_coe_sort oldSet, ← Equiv.sum_comp eqOld]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hEdges, edgeInd, inOld, Fin.ext_iff]
      · rw [← Finset.sum_coe_sort newUsed, ← Equiv.sum_comp eNew]
        refine Finset.sum_congr rfl fun i _ => ?_
        let t := (eNew i).1
        have ht' := (Finset.mem_filter.mp (eNew i).2).2
        change eVec (oldEnd t (eNew i).2) w = edgeInd (edges t).1 (edges t).2 (inOld w)
        simp only [oldEnd, eVec, edgeInd, inOld]
        by_cases h1 : (edges t).1.val < n
        · have h2 : ¬ (edges t).2.val < n := fun h2 => ht' ⟨h1, h2⟩
          have hne2 : w.val ≠ (edges t).2.val := by omega
          simp only [h1, ↓reduceDIte, Fin.ext_iff]
          rw [if_neg hne2, add_zero]
        · have hne1 : w.val ≠ (edges t).1.val := by omega
          simp only [h1, ↓reduceDIte, Fin.ext_iff]
          rw [if_neg hne1, zero_add]

private lemma extGraph_non_good_sym {n j d : ℕ} (H : SimpleGraph (Fin n)) (U : Fin d → Finset (Fin n))
    {mg : Exponent (n + d)} {c : Exponent n}
    (hprod : IsExactEdgeProd (extGraph H U) (j + d) mg)
    (hle : leVec mg (extOne c))
    (hng : ¬ ∀ i : Fin d, mg (inNew i) = 1) :
    IsSymbolicMonomial H (j + 1) c := by
  classical
  push Not at hng
  obtain ⟨i₀, hi₀⟩ := hng
  have hle_i0 : mg (inNew i₀) ≤ 1 := by
    have := hle (inNew i₀)
    have hge : ¬ (inNew (n := n) i₀).val < n := by simp [inNew]
    simpa [extOne, hge] using this
  have hzero_i0 : mg (inNew i₀) = 0 := by omega
  obtain ⟨edges, hadj, hmeq⟩ := edges_of_isExactEdgeProd hprod
  have hcap : ∀ x, (∑ t : Fin (j + d), edgeInd (edges t).1 (edges t).2 x) ≤ extOne c x := fun x => by
    have := hle x; rw [congrFun hmeq x] at this; exact this
  have ⟨_, hsym_imp, _⟩ := extGraph_pack_split (j := j) H U edges hadj c hcap
  let newUsed := Finset.univ.filter (fun t : Fin (j + d) => ¬ ((edges t).1.val < n ∧ (edges t).2.val < n))
  have hcard_lt : newUsed.card < d := by
    let fN : {t : Fin (j + d) // t ∈ newUsed} → Fin d := fun t =>
      if h1 : (edges t.1).1.val < n then
        ⟨(edges t.1).2.val - n, by
          have ht' := (Finset.mem_filter.mp t.2).2
          have h2 : ¬ (edges t.1).2.val < n := fun h2 => ht' ⟨h1, h2⟩
          have := (edges t.1).2.isLt; omega⟩
      else ⟨(edges t.1).1.val - n, by have := (edges t.1).1.isLt; omega⟩
    have hfN_ne : ∀ t, fN t ≠ i₀ := by
      intro t heq
      have hsum0 : ∑ s : Fin (j + d), edgeInd (edges s).1 (edges s).2 (inNew i₀) = 0 := by
        rw [← congrFun hmeq (inNew i₀)]; exact hzero_i0
      have ht0 : edgeInd (edges t.1).1 (edges t.1).2 (inNew i₀) = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1)).trans hsum0.le)
      have ht' := (Finset.mem_filter.mp t.2).2
      by_cases h1 : (edges t.1).1.val < n
      · have h2 : ¬ (edges t.1).2.val < n := fun h2 => ht' ⟨h1, h2⟩
        have hv : (edges t.1).2.val - n = i₀.val := by
          have := congrArg Fin.val heq; simpa [fN, h1] using this
        have he2 : inNew i₀ = (edges t.1).2 := Fin.ext (by simp [inNew]; omega)
        simp [edgeInd, he2] at ht0
      · have hv : (edges t.1).1.val - n = i₀.val := by
          have := congrArg Fin.val heq; simpa [fN, h1] using this
        have he1 : inNew i₀ = (edges t.1).1 := Fin.ext (by simp [inNew]; omega)
        simp [edgeInd, he1] at ht0
    have hfN_inj : Function.Injective fN := by
      intro a b hab
      by_contra hne
      have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      let i := fN a
      have hcap_i := hcap (inNew i)
      have hext_i : extOne c (inNew i) = 1 := by
        have hge : ¬ (inNew (n := n) i).val < n := by simp [inNew]
        simp [extOne, hge]
      have hterm : ∀ t : {t : Fin (j + d) // t ∈ newUsed}, fN t = i →
          1 ≤ edgeInd (edges t.1).1 (edges t.1).2 (inNew i) := by
        intro t hti
        have ht' := (Finset.mem_filter.mp t.2).2
        by_cases h1 : (edges t.1).1.val < n
        · have h2 : ¬ (edges t.1).2.val < n := fun h2 => ht' ⟨h1, h2⟩
          have hv : (edges t.1).2.val - n = i.val := by
            have := congrArg Fin.val hti; simpa [fN, h1] using this
          have he2 : inNew i = (edges t.1).2 := Fin.ext (by simp [inNew]; omega)
          simp [edgeInd, he2]
        · have hv : (edges t.1).1.val - n = i.val := by
            have := congrArg Fin.val hti; simpa [fN, h1] using this
          have he1 : inNew i = (edges t.1).1 := Fin.ext (by simp [inNew]; omega)
          simp [edgeInd, he1]
      have hpair : edgeInd (edges a.1).1 (edges a.1).2 (inNew i) +
          edgeInd (edges b.1).1 (edges b.1).2 (inNew i) ≤
          ∑ t : Fin (j + d), edgeInd (edges t).1 (edges t).2 (inNew i) := by
        calc edgeInd (edges a.1).1 (edges a.1).2 (inNew i) + edgeInd (edges b.1).1 (edges b.1).2 (inNew i)
            = ∑ t ∈ ({a.1, b.1} : Finset (Fin (j + d))), edgeInd (edges t).1 (edges t).2 (inNew i) :=
              (Finset.sum_pair (f := fun t => edgeInd (edges t).1 (edges t).2 (inNew i)) hne').symm
          _ ≤ ∑ t : Fin (j + d), edgeInd (edges t).1 (edges t).2 (inNew i) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h1 := hterm a rfl; have h2 := hterm b hab.symm; omega
    have hsub_er : Finset.univ.image fN ⊆ Finset.univ.erase i₀ := by
      intro i hi
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_erase.mpr ⟨hfN_ne t, Finset.mem_univ _⟩
    have hc1 := Finset.card_le_card hsub_er
    rw [Finset.card_image_of_injective _ hfN_inj, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hc1
    have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
    omega
  dsimp only [newUsed] at hcard_lt
  exact hsym_imp (by omega)

private theorem chen_hu_theorem_3_6 {n : ℕ} (K : Type) [Field K]
    (H : SimpleGraph (Fin n)) (j d : ℕ) (U : Fin d → Finset (Fin n))
    {r : ℤ} (hregH : QRegLe K (fun c => ¬ IsSymbolicMonomial H 1 c) r) :
    QRegLe K (InW H j d U) (r + ((2 * j + d : ℕ) : ℤ)) := by
  classical
  by_cases hℓ0 : j + d = 0
  · have hj0 : j = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hj0; subst hd0
    refine (qreg_iff_eq K ?_ _).mp (by simpa using hregH)
    intro c
    simp only [InW, zero_add]
    constructor
    · intro hnot
      exact ⟨⟨Fin.elim0, Fin.elim0, fun t => t.elim0, fun i => i.elim0, fun w => by simp⟩, hnot⟩
    · exact fun h => h.2
  · let ℓ := j + d
    have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
    let k := ℓ - 1
    have hℓ_eq : k + 1 = ℓ := by omega
    let P := extGraph H U
    let oldPart : Exponent (n + d) → Exponent n := fun m w => m (inOld w)
    -- Finite set of all minimal generators of P^ℓ, encoded as Fin (n + d) → Fin (ℓ + 1)
    let toExp : (Fin (n + d) → Fin (ℓ + 1)) → Exponent (n + d) := fun f x => (f x).val
    let GenFin : Finset (Fin (n + d) → Fin (ℓ + 1)) :=
      Finset.univ.filter (fun f => IsExactEdgeProd P ℓ (toExp f))
    have hmem_Gen : ∀ m : Exponent (n + d), IsExactEdgeProd P ℓ m →
        ∃ f ∈ GenFin, toExp f = m := by
      intro m hm
      have hlt : ∀ x, m x < ℓ + 1 := fun x => by
        obtain ⟨edges, hadj, hmeq⟩ := edges_of_isExactEdgeProd hm
        have h1 : m x ≤ ℓ := by
          rw [hmeq]
          calc ∑ t : Fin ℓ, edgeInd (edges t).1 (edges t).2 x
              ≤ ∑ _t : Fin ℓ, 1 := Finset.sum_le_sum fun t _ => by
                have hne := P.ne_of_adj (hadj t)
                simp only [edgeInd]
                by_cases h1 : x = (edges t).1
                · subst h1; simp [hne]
                · rw [if_neg h1, zero_add]; split_ifs <;> omega
            _ = ℓ := by simp
        omega
      refine ⟨fun x => ⟨m x, hlt x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    let repOf : (Fin (n + d) → Fin (ℓ + 1)) → (PEdge P → ℕ) := fun f =>
      if h : IsExactEdgeProd P ℓ (toExp f) then Classical.choose (exists_isMaxRep h) else fun _ => 0
    have hrepOf : ∀ f ∈ GenFin, IsMaxRep P ℓ (toExp f) (repOf f) := fun f hf => by
      have hm := (Finset.mem_filter.mp hf).2
      simp only [repOf, dif_pos hm]
      exact Classical.choose_spec (exists_isMaxRep hm)
    let FiltIdeal : Finset (Fin (n + d) → Fin (ℓ + 1)) → Exponent n → Prop := fun S c =>
      IsSymbolicMonomial H (j + 1) c ∨ ∃ f ∈ S, leVec (toExp f) (extOne c)
    have hFilt_ideal : ∀ S, IsMonomialIdeal (FiltIdeal S) := by
      intro S a b hab ha
      rcases ha with h1 | ⟨f, hf, hle⟩
      · exact Or.inl (isMonomialIdeal_symbolic H (j + 1) a b hab h1)
      · refine Or.inr ⟨f, hf, fun x => le_trans (hle x) ?_⟩
        by_cases hx : x.val < n
        · simp [extOne, hx, hab ⟨x.val, hx⟩]
        · simp [extOne, hx]
    have htop_iff : ∀ c, (FiltIdeal GenFin c ∧ ¬ IsSymbolicMonomial H (j + 1) c) ↔ InW H j d U c := by
      intro c
      constructor
      · rintro ⟨hF, hns⟩
        refine ⟨?_, hns⟩
        rcases hF with hs | ⟨f, hf, hle⟩
        · exact absurd hs hns
        · obtain ⟨edges, hadj, hmeq⟩ := edges_of_isExactEdgeProd (Finset.mem_filter.mp hf).2
          have hcap : ∀ x, (∑ t : Fin ℓ, edgeInd (edges t).1 (edges t).2 x) ≤ extOne c x := fun x => by
            have := hle x; rw [congrFun hmeq x] at this; exact this
          have ⟨hcard_le, hsym_imp, hgood⟩ := extGraph_pack_split (j := j) H U edges hadj c hcap
          have hd_eq : (Finset.univ.filter (fun t : Fin ℓ =>
              ¬ ((edges t).1.val < n ∧ (edges t).2.val < n))).card = d := by
            by_contra hne
            exact hns (hsym_imp (by omega))
          obtain ⟨hEdges, pts, hHadj, hpts, hsum_eq⟩ := hgood rfl hd_eq
          refine ⟨hEdges, pts, hHadj, hpts, fun w => ?_⟩
          rw [hsum_eq]
          have := hcap (inOld w)
          simpa [extOne, inOld, w.isLt] using this
      · rintro ⟨⟨hEdges, pts, hHadj, hpts, hle_c⟩, hns⟩
        refine ⟨Or.inr ?_, hns⟩
        let edges : Fin ℓ → Fin (n + d) × Fin (n + d) := fun t =>
          if h : t.val < j then (inOld (hEdges ⟨t.val, h⟩).1, inOld (hEdges ⟨t.val, h⟩).2)
          else (inOld (pts ⟨t.val - j, by omega⟩), inNew ⟨t.val - j, by omega⟩)
        have hadj : ∀ t : Fin ℓ, P.Adj (edges t).1 (edges t).2 := fun t => by
          simp only [edges]
          split_ifs with h
          · simp [P, extGraph, inOld, hHadj ⟨t.val, h⟩]
          · have hge : ¬ (n + (t.val - j)) < n := by omega
            simp only [P, extGraph, inOld, inNew, Fin.is_lt, ↓reduceDIte, hge]
            have heq_idx : (⟨n + (t.val - j) - n, by omega⟩ : Fin d) = ⟨t.val - j, by omega⟩ :=
              Fin.ext (by simp)
            rw [heq_idx]
            exact hpts ⟨t.val - j, by omega⟩
        let m : Exponent (n + d) := fun x => ∑ t : Fin ℓ, edgeInd (edges t).1 (edges t).2 x
        obtain ⟨f, hf, hfm⟩ := hmem_Gen m (isEdgeRep_of_edges edges hadj)
        refine ⟨f, hf, fun x => ?_⟩
        rw [hfm]
        let SJ : Finset (Fin ℓ) := Finset.univ.filter (fun t => t.val < j)
        let SD : Finset (Fin ℓ) := Finset.univ \ SJ
        have hun : SJ ∪ SD = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have hdisj : Disjoint SJ SD := Finset.disjoint_sdiff
        have hmx : m x = (∑ t ∈ SJ, edgeInd (edges t).1 (edges t).2 x) +
            ∑ t ∈ SD, edgeInd (edges t).1 (edges t).2 x := by
          simp only [m]; rw [← hun, Finset.sum_union hdisj]
        rw [hmx]
        by_cases hx : x.val < n
        · let w : Fin n := ⟨x.val, hx⟩
          have hxw : x = inOld w := Fin.ext rfl
          have hext_w : extOne (d := d) c (inOld (d := d) w) = c w := by simp [extOne, inOld, w.isLt]
          rw [hxw, hext_w]
          have h1 : ∑ t ∈ SJ, edgeInd (edges t).1 (edges t).2 (inOld w) =
              ∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 w := by
            refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro s _; exact ⟨⟨s.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, Fin.ext rfl⟩
            · intro t ht
              have hlt := (Finset.mem_filter.mp ht).2
              simp only [edges, dif_pos hlt, edgeInd, inOld, Fin.ext_iff]
          have h2 : ∑ t ∈ SD, edgeInd (edges t).1 (edges t).2 (inOld w) =
              ∑ i : Fin d, eVec (pts i) w := by
            refine Finset.sum_bij (fun t ht => ⟨t.val - j, by
              have := (Finset.mem_sdiff.mp ht).2; simp only [SJ, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro t₁ ht1 t₂ ht2 h
              have h1 := (Finset.mem_sdiff.mp ht1).2; simp only [SJ, Finset.mem_filter, Finset.mem_univ, true_and] at h1
              have h2 := (Finset.mem_sdiff.mp ht2).2; simp only [SJ, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            · intro i _
              refine ⟨⟨j + i.val, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [SJ]⟩, Fin.ext (by simp)⟩
            · intro t ht
              have hnot : ¬ t.val < j := by
                have := (Finset.mem_sdiff.mp ht).2
                simpa [SJ] using this
              simp only [edges, dif_neg hnot, edgeInd, eVec, inOld, inNew, Fin.ext_iff]
              have hne2 : w.val ≠ n + (t.val - j) := by omega
              simp only [if_neg hne2, add_zero]
          rw [h1, h2]; exact hle_c w
        · simp only [extOne, hx, ↓reduceDIte]
          have h1 : ∑ t ∈ SJ, edgeInd (edges t).1 (edges t).2 x = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have hlt := (Finset.mem_filter.mp ht).2
            simp only [edges, dif_pos hlt, edgeInd, inOld]
            have hne1 : x ≠ ⟨(hEdges ⟨t.val, hlt⟩).1.val, by omega⟩ := fun h => hx (by rw [h]; exact (hEdges _).1.isLt)
            have hne2 : x ≠ ⟨(hEdges ⟨t.val, hlt⟩).2.val, by omega⟩ := fun h => hx (by rw [h]; exact (hEdges _).2.isLt)
            simp [hne1, hne2]
          have h2 : ∑ t ∈ SD, edgeInd (edges t).1 (edges t).2 x ≤ 1 := by
            let t₀ : Fin ℓ := ⟨j + (x.val - n), by omega⟩
            have ht0 : t₀ ∈ SD := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [SJ, t₀]⟩
            rw [Finset.sum_eq_single t₀]
            · have hnot : ¬ t₀.val < j := by simp [t₀]
              simp only [edges, dif_neg hnot, edgeInd, inOld, inNew]
              have hne1 : x ≠ ⟨(pts ⟨t₀.val - j, by omega⟩).val, by omega⟩ := fun h =>
                hx (by rw [h]; exact (pts _).isLt)
              rw [if_neg hne1, zero_add]
              split_ifs <;> omega
            · intro t ht hne
              have hnot : ¬ t.val < j := by have := (Finset.mem_sdiff.mp ht).2; simpa [SJ] using this
              simp only [edges, dif_neg hnot, edgeInd, inOld, inNew]
              have hne1 : x ≠ ⟨(pts ⟨t.val - j, by omega⟩).val, by omega⟩ := fun h =>
                hx (by rw [h]; exact (pts _).isLt)
              have hne2 : x ≠ ⟨n + (t.val - j), by omega⟩ := fun h => hne (Fin.ext (by
                have := congrArg Fin.val h; dsimp [t₀] at this ⊢; omega))
              simp [hne1, hne2]
            · intro h; exact absurd ht0 h
          omega
    -- Induction on prefix-closed S ⊆ GenFin by S.card!
    have hfilt_bound : ∀ (m : ℕ) (S : Finset (Fin (n + d) → Fin (ℓ + 1))),
        S.card = m → S ⊆ GenFin →
        (∀ f ∈ GenFin, ∀ g ∈ S, lexGt (repOf f) (repOf g) → f ∈ S) →
        QRegLe K (fun c => FiltIdeal S c ∧ ¬ IsSymbolicMonomial H (j + 1) c)
          (r + ((2 * j + d : ℕ) : ℤ)) := by
      intro m
      induction m with
      | zero =>
        intro S hcard _ _
        have hS : S = ∅ := Finset.card_eq_zero.mp hcard
        subst hS
        exact qreg_of_empty K (fun c ⟨hF, hns⟩ => by rcases hF with hs | ⟨_, hf, _⟩; exact hns hs; exact Finset.notMem_empty _ hf) _
      | succ m ih =>
        intro S hcard hsub hclosed
        have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
        have hex_min : ∀ (T : Finset (Fin (n + d) → Fin (ℓ + 1))), T.Nonempty → T ⊆ GenFin →
            ∃ g ∈ T, ∀ f ∈ T, f ≠ g → lexGt (repOf f) (repOf g) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro h; exact absurd h Finset.not_nonempty_empty
          | @insert a T ha ihT =>
            intro _ hTsub
            by_cases hT : T.Nonempty
            · obtain ⟨g, hgT, hgmin⟩ := ihT hT (Finset.Subset.trans (Finset.subset_insert a T) hTsub)
              have haG := hTsub (Finset.mem_insert_self a T)
              have hgG := hTsub (Finset.mem_insert_of_mem hgT)
              have hag_ne : repOf a ≠ repOf g := by
                intro heq
                have hma : toExp a = toExp g := by rw [(hrepOf a haG).1.2, (hrepOf g hgG).1.2, heq]
                have hag : a = g := by funext x; exact Fin.ext (congrFun hma x)
                exact ha (hag ▸ hgT)
              rcases lexGt_trichotomy (repOf a) (repOf g) with heq | hgt | hlt
              · exact absurd heq hag_ne
              · refine ⟨g, Finset.mem_insert_of_mem hgT, fun f hf hfg => ?_⟩
                rcases Finset.mem_insert.mp hf with rfl | hfT
                · exact hgt
                · exact hgmin f hfT hfg
              · refine ⟨a, Finset.mem_insert_self a T, fun f hf hfa => ?_⟩
                rcases Finset.mem_insert.mp hf with rfl | hfT
                · exact absurd rfl hfa
                · by_cases hfg : f = g
                  · subst hfg; exact hlt
                  · exact lexGt_trans (hgmin f hfT hfg) hlt
            · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
              exact ⟨a, Finset.mem_singleton_self a, fun f hf hfa => absurd (Finset.mem_singleton.mp hf) hfa⟩
        obtain ⟨g, hgS, hgmin⟩ := hex_min S hneS hsub
        let S' := S.erase g
        have hS'_card : S'.card = m := by
          have := Finset.card_erase_add_one hgS; dsimp only [S']; omega
        have hS'_sub : S' ⊆ GenFin := Finset.Subset.trans (Finset.erase_subset g S) hsub
        have hS'_closed : ∀ f ∈ GenFin, ∀ h ∈ S', lexGt (repOf f) (repOf h) → f ∈ S' := by
          intro f hfG h hhS' hgt
          have hhS := Finset.mem_of_mem_erase hhS'
          have hhg := (Finset.mem_erase.mp hhS').1
          have hfS := hclosed f hfG h hhS hgt
          refine Finset.mem_erase.mpr ⟨fun hfg => ?_, hfS⟩
          subst hfg
          exact lexGt_asymm hgt (hgmin h hhS hhg)
        have hregS' := ih S' hS'_card hS'_sub hS'_closed
        let Layer : Exponent n → Prop := fun c => FiltIdeal S c ∧ ¬ FiltIdeal S' c
        have hLayer_reg : QRegLe K Layer (r + ((2 * j + d : ℕ) : ℤ)) := by
          let mg := toExp g
          by_cases hgood_g : ∀ i : Fin d, mg (inNew i) = 1
          · obtain ⟨edges, hadj, hmeq⟩ := edges_of_isExactEdgeProd (Finset.mem_filter.mp (hsub hgS)).2
            have hcap_g : ∀ x, (∑ t : Fin ℓ, edgeInd (edges t).1 (edges t).2 x) ≤ extOne (oldPart mg) x := by
              intro x
              rw [← congrFun hmeq x]
              change mg x ≤ extOne (oldPart mg) x
              by_cases hx : x.val < n
              · simp only [extOne, hx, ↓reduceDIte, oldPart, inOld]; exact le_rfl
              · have h1 : mg x = 1 := by
                  have := hgood_g ⟨x.val - n, by omega⟩
                  have heq : inNew (n := n) ⟨x.val - n, by omega⟩ = x := Fin.ext (by simp [inNew]; omega)
                  rwa [heq] at this
                simp [extOne, hx, h1]
            have ⟨hcard_le, _, hsplit⟩ := extGraph_pack_split (j := j) H U edges hadj (oldPart mg) hcap_g
            have hnew_card : (Finset.univ.filter (fun t : Fin ℓ =>
                ¬ ((edges t).1.val < n ∧ (edges t).2.val < n))).card = d := by
              have hge : d ≤ (Finset.univ.filter (fun t : Fin ℓ =>
                  ¬ ((edges t).1.val < n ∧ (edges t).2.val < n))).card := by
                have hsum_new : ∑ i : Fin d, mg (inNew i) = d := by simp [hgood_g]
                have hle_sum : ∑ i : Fin d, mg (inNew i) ≤
                    ∑ t ∈ Finset.univ.filter (fun t : Fin ℓ => ¬ ((edges t).1.val < n ∧ (edges t).2.val < n)), 1 := by
                  have hrew : ∀ i : Fin d, mg (inNew i) = ∑ t : Fin ℓ, edgeInd (edges t).1 (edges t).2 (inNew i) :=
                    fun i => congrFun hmeq (inNew i)
                  simp_rw [hrew]
                  rw [Finset.sum_comm]
                  have hsub1 : ∑ t : Fin ℓ, ∑ i : Fin d, edgeInd (edges t).1 (edges t).2 (inNew i) =
                      ∑ t ∈ Finset.univ.filter (fun t : Fin ℓ => ¬ ((edges t).1.val < n ∧ (edges t).2.val < n)),
                        ∑ i : Fin d, edgeInd (edges t).1 (edges t).2 (inNew i) := by
                    symm
                    refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
                    refine Finset.sum_eq_zero fun i _ => ?_
                    have h1 : inNew i ≠ (edges t).1 := fun h => by
                      have := congrArg Fin.val h; simp [inNew] at this; omega
                    have h2 : inNew i ≠ (edges t).2 := fun h => by
                      have := congrArg Fin.val h; simp [inNew] at this; omega
                    simp [edgeInd, h1, h2]
                  rw [hsub1]
                  refine Finset.sum_le_sum fun t _ => ?_
                  have hnot_both : (edges t).1.val < n ∨ (edges t).2.val < n := by
                    have h := hadj t; by_contra hno; push Not at hno
                    have h1 : ¬ (edges t).1.val < n := by omega
                    have h2 : ¬ (edges t).2.val < n := by omega
                    simp [P, extGraph, h1, h2] at h
                  rcases hnot_both with h1 | h2
                  · have hzero1 : ∀ i : Fin d, inNew i ≠ (edges t).1 := fun i h => by
                      have := congrArg Fin.val h; simp [inNew] at this; omega
                    have h1eq : ∑ i : Fin d, edgeInd (edges t).1 (edges t).2 (inNew i) =
                        ∑ i : Fin d, if inNew i = (edges t).2 then 1 else 0 :=
                      Finset.sum_congr rfl fun i _ => by simp [edgeInd, hzero1 i]
                    rw [h1eq]
                    by_cases h2n : (edges t).2.val < n
                    · have : ∀ i : Fin d, inNew i ≠ (edges t).2 := fun i h => by
                        have := congrArg Fin.val h; simp [inNew] at this; omega
                      simp [this]
                    · let i0 : Fin d := ⟨(edges t).2.val - n, by omega⟩
                      rw [Finset.sum_eq_single i0]
                      · split_ifs <;> omega
                      · intro i _ hne
                        have : inNew i ≠ (edges t).2 := fun h => hne (Fin.ext (by
                          have := congrArg Fin.val h; simp [inNew, i0] at this ⊢; omega))
                        simp [this]
                      · intro h; exact absurd (Finset.mem_univ _) h
                  · have hzero2 : ∀ i : Fin d, inNew i ≠ (edges t).2 := fun i h => by
                      have := congrArg Fin.val h; simp [inNew] at this; omega
                    have h2eq : ∑ i : Fin d, edgeInd (edges t).1 (edges t).2 (inNew i) =
                        ∑ i : Fin d, if inNew i = (edges t).1 then 1 else 0 :=
                      Finset.sum_congr rfl fun i _ => by simp [edgeInd, hzero2 i]
                    rw [h2eq]
                    by_cases h1n : (edges t).1.val < n
                    · have : ∀ i : Fin d, inNew i ≠ (edges t).1 := fun i h => by
                        have := congrArg Fin.val h; simp [inNew] at this; omega
                      simp [this]
                    · let i0 : Fin d := ⟨(edges t).1.val - n, by omega⟩
                      rw [Finset.sum_eq_single i0]
                      · split_ifs <;> omega
                      · intro i _ hne
                        have : inNew i ≠ (edges t).1 := fun h => hne (Fin.ext (by
                          have := congrArg Fin.val h; simp [inNew, i0] at this ⊢; omega))
                        simp [this]
                      · intro h; exact absurd (Finset.mem_univ _) h
                simpa [hsum_new] using hle_sum
              omega
            obtain ⟨hEdges, pts, hHadj, hpts, hold_eq⟩ := hsplit rfl hnew_card
            let uH : Exponent n := fun w => ∑ t : Fin j, edgeInd (hEdges t).1 (hEdges t).2 w
            let pH : Exponent n := fun w => ∑ i : Fin d, eVec (pts i) w
            have hold_add : oldPart mg = addVec uH pH := by
              funext w; simp only [oldPart, mg, hmeq, addVec, uH, pH]; exact (hold_eq w).symm
            have hsum_old : ∑ w : Fin n, oldPart mg w = 2 * j + d := by
              rw [hold_add]
              simp only [addVec, uH, pH, Finset.sum_add_distrib]
              have h1 : ∑ w : Fin n, ∑ t : Fin j, edgeInd (hEdges t).1 (hEdges t).2 w = 2 * j := by
                rw [Finset.sum_comm]; simp_rw [sum_edgeInd_of_ne]; simp [mul_comm]
              have h2 : ∑ w : Fin n, ∑ i : Fin d, eVec (pts i) w = d := by
                rw [Finset.sum_comm]; simp [eVec]
              rw [h1, h2]
            let Dg : Exponent n → Prop := fun a => FiltIdeal S' (addVec a (oldPart mg))
            have hDg_ideal : IsMonomialIdeal Dg := isMonomialIdeal_colonMon (hFilt_ideal S') (oldPart mg)
            have hle_mg_iff : ∀ c, leVec mg (extOne c) ↔ leVec (oldPart mg) c := by
              intro c
              constructor
              · intro h w; have := h (inOld w); simpa [extOne, oldPart, inOld, w.isLt] using this
              · intro h x
                by_cases hx : x.val < n
                · simp only [extOne, hx, ↓reduceDIte]
                  have := h ⟨x.val, hx⟩
                  simpa [oldPart, inOld] using this
                · simp only [extOne, hx, ↓reduceDIte]
                  have h1 := hgood_g ⟨x.val - n, by omega⟩
                  have heq : inNew (n := n) ⟨x.val - n, by omega⟩ = x := Fin.ext (by simp [inNew]; omega)
                  rw [heq] at h1; omega
            have hLayer_shift : ∀ c, Layer c ↔ leVec (oldPart mg) c ∧ ¬ Dg (fun w => c w - oldPart mg w) := by
              intro c
              constructor
              · rintro ⟨hFS, hnFS'⟩
                have hle_mg : leVec mg (extOne c) := by
                  rcases hFS with hs | ⟨f, hfS, hlef⟩
                  · exact absurd (Or.inl hs) hnFS'
                  · by_cases hfg : f = g
                    · subst hfg; exact hlef
                    · exact absurd (Or.inr ⟨f, Finset.mem_erase.mpr ⟨hfg, hfS⟩, hlef⟩) hnFS'
                have hle_old := (hle_mg_iff c).mp hle_mg
                refine ⟨hle_old, ?_⟩
                simp only [Dg]
                have hadd : addVec (fun w => c w - oldPart mg w) (oldPart mg) = c := by
                  funext w; have := hle_old w; simp [addVec]; omega
                rwa [hadd]
              · rintro ⟨hle_old, hnDg⟩
                have hadd : addVec (fun w => c w - oldPart mg w) (oldPart mg) = c := by
                  funext w; have := hle_old w; simp [addVec]; omega
                simp only [Dg, hadd] at hnDg
                exact ⟨Or.inr ⟨g, hgS, (hle_mg_iff c).mpr hle_old⟩, hnDg⟩
            let Lg : Finset (Fin n) := Finset.univ.filter (fun v => Dg (eVec v))
            have hDg_eq : ∀ a, Dg a ↔
                colonMonIdeal (IsSymbolicMonomial H (j + 1)) (oldPart mg) a ∨ ∃ v ∈ Lg, 0 < a v := by
              intro a
              constructor
              · intro hDa
                by_cases hsym : IsSymbolicMonomial H (j + 1) (addVec a (oldPart mg))
                · exact Or.inl hsym
                · right
                  rcases hDa with hs | ⟨f, hfS', hlef⟩
                  · exact absurd hs hsym
                  · have hfG := hS'_sub hfS'
                    have hfg : f ≠ g := (Finset.mem_erase.mp hfS').1
                    have hgt : lexGt (repOf f) (repOf g) := hgmin f (Finset.mem_of_mem_erase hfS') hfg
                    let extZeroA : Exponent (n + d) := fun x =>
                      if hx : x.val < n then a ⟨x.val, hx⟩ else 0
                    have hext_eq : extOne (addVec a (oldPart mg)) = addVec extZeroA mg := by
                      funext x
                      by_cases hx : x.val < n
                      · simp [extOne, extZeroA, addVec, oldPart, inOld, hx]
                      · have h1 := hgood_g ⟨x.val - n, by omega⟩
                        have heq : inNew (n := n) ⟨x.val - n, by omega⟩ = x := Fin.ext (by simp [inNew]; omega)
                        rw [heq] at h1
                        simp [extOne, extZeroA, addVec, hx, h1]
                    have hnotOrd : ¬ IsOrdinaryMonomial P (k + 2) (fun x => max (toExp f x) (mg x)) := by
                      intro hord
                      have hle_max : leVec (fun x => max (toExp f x) (mg x)) (extOne (addVec a (oldPart mg))) := by
                        intro x
                        have h1 := hlef x
                        have h2 : mg x ≤ extOne (addVec a (oldPart mg)) x := by
                          rw [hext_eq]; simp [addVec]
                        dsimp only; omega
                      have hord_c := isMonomialIdeal_ordinary P (k + 2) _ _ hle_max hord
                      obtain ⟨eAll, hadjAll, hcapAll⟩ := hord_c
                      have hcapAll' : ∀ x, (∑ t : Fin (k + 2), edgeInd (eAll t).1 (eAll t).2 x) ≤
                          extOne (addVec a (oldPart mg)) x := fun x => by
                        have := hcapAll x
                        refine le_trans ?_ this
                        refine Finset.sum_le_sum fun t _ => ?_
                        simp only [edgeInd, eq_comm]; omega
                      have ⟨hcard_le', hsym_imp', _⟩ := extGraph_pack_split (j := j) H U eAll hadjAll (addVec a (oldPart mg)) hcapAll'
                      exact hsym (hsym_imp' (by omega))
                    have hrep_f : IsMaxRep P (k + 1) (toExp f) (repOf f) := by rw [hℓ_eq]; exact hrepOf f hfG
                    have hrep_g : IsMaxRep P (k + 1) mg (repOf g) := by rw [hℓ_eq]; exact hrepOf g (hsub hgS)
                    obtain ⟨m₃, α₃, x, h3, hgt3, hle3, _, hx_lt⟩ :=
                      banerjee_theorem_4_12 P k (toExp f) mg (repOf f) (repOf g) hrep_f hrep_g hgt hnotOrd
                    have hx_old : x.val < n := by
                      by_contra hx_new
                      have h1 := hlef x
                      simp only [extOne, hx_new, ↓reduceDIte] at h1
                      have h2 := hgood_g ⟨x.val - n, by omega⟩
                      have heq : inNew (n := n) ⟨x.val - n, by omega⟩ = x := Fin.ext (by simp [inNew]; omega)
                      rw [heq] at h2
                      omega
                    let v : Fin n := ⟨x.val, hx_old⟩
                    have hav : 0 < a v := by
                      have h1 := hlef x
                      rw [hext_eq] at h1
                      simp only [addVec, extZeroA, hx_old, ↓reduceDIte] at h1
                      change 0 < a ⟨x.val, hx_old⟩
                      omega
                    have hm3_prod : IsExactEdgeProd P ℓ m₃ := by rw [← hℓ_eq]; exact ⟨α₃, h3.1⟩
                    obtain ⟨f₃, hf₃G, hf₃m⟩ := hmem_Gen m₃ hm3_prod
                    have hrep3_eq : repOf f₃ = α₃ := by
                      have h1 : IsMaxRep P (k + 1) m₃ (repOf f₃) := by
                        rw [hℓ_eq, ← hf₃m]; exact hrepOf f₃ hf₃G
                      exact isMaxRep_unique h1 h3
                    have hf₃S : f₃ ∈ S := hclosed f₃ hf₃G g hgS (hrep3_eq ▸ hgt3)
                    have hf₃ne : f₃ ≠ g := fun h => by
                      subst h; exact lexGt_irrefl _ (hrep3_eq ▸ hgt3)
                    have hf₃S' : f₃ ∈ S' := Finset.mem_erase.mpr ⟨hf₃ne, hf₃S⟩
                    have hv_Lg : v ∈ Lg := by
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨f₃, hf₃S', ?_⟩⟩
                      rw [hf₃m]
                      intro y
                      refine le_trans (hle3 y) ?_
                      by_cases hy : y.val < n
                      · simp only [addVec, eVec, extOne, oldPart, inOld, hy, ↓reduceDIte]
                        have hmg_y : mg y = mg ⟨y.val, by omega⟩ := rfl
                        rw [← hmg_y]
                        by_cases hyx : y = x
                        · have hyv : (⟨y.val, hy⟩ : Fin n) = v := Fin.ext (by simp [v, hyx])
                          rw [if_pos hyx, if_pos hyv]; omega
                        · have hyv : (⟨y.val, hy⟩ : Fin n) ≠ v := fun h =>
                            hyx (Fin.ext (by simpa [v] using congrArg Fin.val h))
                          rw [if_neg hyx, if_neg hyv]; omega
                      · have hny : y ≠ x := fun h => hy (h ▸ hx_old)
                        have h1 := hgood_g ⟨y.val - n, by omega⟩
                        have heq : inNew (n := n) ⟨y.val - n, by omega⟩ = y := Fin.ext (by simp [inNew]; omega)
                        rw [heq] at h1
                        simp [addVec, eVec, hny, extOne, hy, h1]
                    exact ⟨v, hv_Lg, hav⟩
              · rintro (hcol | ⟨v, hvLg, hav⟩)
                · exact Or.inl hcol
                · have hDv : Dg (eVec v) := (Finset.mem_filter.mp hvLg).2
                  exact hDg_ideal (eVec v) a (fun w => by by_cases h : w = v <;> simp [eVec, h]; omega) hDv
            have hSF : QRegLe K (fun a => ¬ colonMonIdeal (IsSymbolicMonomial H (j + 1)) uH a) r :=
              seyed_fakhari_colon_bound K j H hEdges hHadj hregH
            have hColP : QRegLe K (fun a => ¬ colonMonIdeal (IsSymbolicMonomial H (j + 1)) (oldPart mg) a) r := by
              have h1 := qreg_colon_monomial K (isMonomialIdeal_colonMon (isMonomialIdeal_symbolic H (j + 1)) uH) pH hSF
              refine (qreg_iff_eq K ?_ r).mp h1
              intro a; apply not_iff_not.mpr
              simp only [colonMonIdeal, hold_add]
              have hadd_assoc : addVec (addVec a pH) uH = addVec a (addVec uH pH) := by
                funext w; simp [addVec]; omega
              rw [hadd_assoc]
            have hAddL : QRegLe K (fun a => ¬ Dg a) r := by
              have h1 := qreg_add_vars K (isMonomialIdeal_colonMon (isMonomialIdeal_symbolic H (j + 1)) (oldPart mg)) Lg hColP
              exact (qreg_iff_eq K (fun a => not_iff_not.mpr (hDg_eq a).symm) r).mp h1
            have hSh := qreg_shift_monomial K (oldPart mg) hLayer_shift hAddL
            rwa [hsum_old] at hSh
          · refine qreg_of_empty K (fun c ⟨hFS, hnFS'⟩ => ?_) _
            have hle_mg : leVec mg (extOne c) := by
              rcases hFS with hs | ⟨f, hfS, hlef⟩
              · exact absurd (Or.inl hs) hnFS'
              · by_cases hfg : f = g
                · subst hfg; exact hlef
                · exact absurd (Or.inr ⟨f, Finset.mem_erase.mpr ⟨hfg, hfS⟩, hlef⟩) hnFS'
            exact hnFS' (Or.inl (extGraph_non_good_sym H U (Finset.mem_filter.mp (hsub hgS)).2 hle_mg hgood_g))
        have hM : IsMonomialQuot (fun c => FiltIdeal S c ∧ ¬ IsSymbolicMonomial H (j + 1) c) :=
          isMonomialQuot_diff (hFilt_ideal S) (isMonomialIdeal_symbolic H (j + 1))
        have hcov : ∀ c, (FiltIdeal S c ∧ ¬ IsSymbolicMonomial H (j + 1) c) ↔
            (FiltIdeal S' c ∧ ¬ IsSymbolicMonomial H (j + 1) c) ∨ Layer c := by
          intro c
          constructor
          · rintro ⟨hFS, hns⟩
            by_cases hFS' : FiltIdeal S' c
            · exact Or.inl ⟨hFS', hns⟩
            · exact Or.inr ⟨hFS, hFS'⟩
          · rintro (⟨hFS', hns⟩ | ⟨hFS, hnFS'⟩)
            · refine ⟨?_, hns⟩
              rcases hFS' with hs | ⟨f, hf, hle⟩
              · exact Or.inl hs
              · exact Or.inr ⟨f, Finset.mem_of_mem_erase hf, hle⟩
            · exact ⟨hFS, fun hs => hnFS' (Or.inl hs)⟩
        have hdisj : ∀ c, ¬ ((FiltIdeal S' c ∧ ¬ IsSymbolicMonomial H (j + 1) c) ∧ Layer c) :=
          fun _ ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ => h2 h1
        have hU_up : ∀ x y, leVec x y → (FiltIdeal S' x ∧ ¬ IsSymbolicMonomial H (j + 1) x) →
            (FiltIdeal S y ∧ ¬ IsSymbolicMonomial H (j + 1) y) →
            FiltIdeal S' y ∧ ¬ IsSymbolicMonomial H (j + 1) y :=
          fun x y hxy hx hy => ⟨hFilt_ideal S' x y hxy hx.1, hy.2⟩
        exact qreg_extension K hM hcov hdisj hU_up hregS' hLayer_reg
    have htop := hfilt_bound GenFin.card GenFin rfl (Finset.Subset.refl _) (fun f hf _ _ _ => hf)
    exact (qreg_iff_eq K htop_iff _).mp htop

/-! ### Part 5A: Pure-ℕ bipartite double-cover flow, half-integral covers, and Chen-Hu 3.1-3.5 -/

private def IsHalfCover {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n → ℕ) : Prop :=
  (∀ v, y v ≤ 2) ∧ ∀ u v, G.Adj u v → 2 ≤ y u + y v

private def hcCost {n : ℕ} (a : Exponent n) (y : Fin n → ℕ) : ℕ :=
  ∑ v : Fin n, a v * y v

open Classical in
private noncomputable def qVal {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) : ℕ :=
  let S : Finset (Fin n → Fin 3) := Finset.univ.filter (fun f => IsHalfCover G (fun v => (f v).val))
  have hne : S.Nonempty := ⟨fun _ => ⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => le_rfl, fun _ _ _ => by dsimp only; omega⟩⟩
  S.inf' hne (fun f => hcCost a (fun v => (f v).val))

private lemma qVal_le {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) {y : Fin n → ℕ}
    (hy : IsHalfCover G y) : qVal G a ≤ hcCost a y := by
  classical
  let f : Fin n → Fin 3 := fun v => ⟨y v, by have := hy.1 v; omega⟩
  have hf : f ∈ Finset.univ.filter (fun g : Fin n → Fin 3 => IsHalfCover G (fun v => (g v).val)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  exact Finset.inf'_le (f := fun g : Fin n → Fin 3 => hcCost a (fun v => (g v).val)) hf

private lemma exists_opt_halfCover {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) :
    ∃ y : Fin n → ℕ, IsHalfCover G y ∧ hcCost a y = qVal G a := by
  classical
  let S : Finset (Fin n → Fin 3) := Finset.univ.filter (fun f => IsHalfCover G (fun v => (f v).val))
  have hne : S.Nonempty := ⟨fun _ => ⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => le_rfl, fun _ _ _ => by dsimp only; omega⟩⟩
  obtain ⟨f, hfS, hfeq⟩ := Finset.exists_mem_eq_inf' hne (fun g => hcCost a (fun v => (g v).val))
  exact ⟨fun v => (f v).val, (Finset.mem_filter.mp hfS).2, hfeq.symm⟩

private def IsDoubleFlow {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) (μ : Fin n → Fin n → ℕ) : Prop :=
  (∀ u v, 0 < μ u v → G.Adj u v) ∧
  (∀ u, ∑ v : Fin n, μ u v ≤ a u) ∧
  (∀ v, ∑ u : Fin n, μ u v ≤ a v)

private def flowVal {n : ℕ} (μ : Fin n → Fin n → ℕ) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, μ u v

private lemma flowVal_le_hcCost {n : ℕ} {G : SimpleGraph (Fin n)} {a : Exponent n}
    {μ : Fin n → Fin n → ℕ} {y : Fin n → ℕ}
    (hμ : IsDoubleFlow G a μ) (hy : IsHalfCover G y) :
    flowVal μ ≤ hcCost a y := by
  have h1 : 2 * flowVal μ ≤ ∑ u : Fin n, ∑ v : Fin n, (y u + y v) * μ u v := by
    simp only [flowVal, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases h0 : μ u v = 0
    · simp [h0]
    · have hadj := hμ.1 u v (Nat.pos_of_ne_zero h0)
      have hge := hy.2 u v hadj
      exact Nat.mul_le_mul_right (μ u v) hge
  have h2 : ∑ u : Fin n, ∑ v : Fin n, (y u + y v) * μ u v =
      (∑ u : Fin n, y u * ∑ v : Fin n, μ u v) + (∑ v : Fin n, y v * ∑ u : Fin n, μ u v) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  have h3 : (∑ u : Fin n, y u * ∑ v : Fin n, μ u v) + (∑ v : Fin n, y v * ∑ u : Fin n, μ u v) ≤
      2 * hcCost a y := by
    have hL : ∑ u : Fin n, y u * ∑ v : Fin n, μ u v ≤ hcCost a y := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [mul_comm (a u) (y u)]
      exact Nat.mul_le_mul_left (y u) (hμ.2.1 u)
    have hR : ∑ v : Fin n, y v * ∑ u : Fin n, μ u v ≤ hcCost a y := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [mul_comm (a v) (y v)]
      exact Nat.mul_le_mul_left (y v) (hμ.2.2 v)
    omega
  omega

private lemma complementary_slackness {n : ℕ} {G : SimpleGraph (Fin n)} {a : Exponent n}
    {μ : Fin n → Fin n → ℕ} {y : Fin n → ℕ}
    (hμ : IsDoubleFlow G a μ) (hy : IsHalfCover G y) (heq : flowVal μ = hcCost a y) :
    (∀ u v, 0 < μ u v → y u + y v = 2) ∧
    (∀ u, 0 < y u → (∑ v : Fin n, μ u v) = a u ∧ (∑ v : Fin n, μ v u) = a u) := by
  have h2 : ∑ u : Fin n, ∑ v : Fin n, (y u + y v) * μ u v =
      (∑ u : Fin n, y u * ∑ v : Fin n, μ u v) + (∑ v : Fin n, y v * ∑ u : Fin n, μ u v) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  have hL : ∑ u : Fin n, y u * ∑ v : Fin n, μ u v ≤ hcCost a y :=
    Finset.sum_le_sum fun u _ => by rw [mul_comm (a u) (y u)]; exact Nat.mul_le_mul_left (y u) (hμ.2.1 u)
  have hR : ∑ v : Fin n, y v * ∑ u : Fin n, μ u v ≤ hcCost a y :=
    Finset.sum_le_sum fun v _ => by rw [mul_comm (a v) (y v)]; exact Nat.mul_le_mul_left (y v) (hμ.2.2 v)
  have h1 : 2 * flowVal μ ≤ ∑ u : Fin n, ∑ v : Fin n, (y u + y v) * μ u v := by
    simp only [flowVal, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases h0 : μ u v = 0
    · simp [h0]
    · exact Nat.mul_le_mul_right _ (hy.2 u v (hμ.1 u v (Nat.pos_of_ne_zero h0)))
  have hL_eq : ∑ u : Fin n, y u * ∑ v : Fin n, μ u v = hcCost a y := by omega
  have hR_eq : ∑ v : Fin n, y v * ∑ u : Fin n, μ u v = hcCost a y := by omega
  have hM_eq : ∑ u : Fin n, ∑ v : Fin n, 2 * μ u v = ∑ u : Fin n, ∑ v : Fin n, (y u + y v) * μ u v := by
    have : 2 * flowVal μ = ∑ u : Fin n, ∑ v : Fin n, 2 * μ u v := by simp [flowVal, Finset.mul_sum]
    omega
  refine ⟨fun u₀ v₀ hpos => ?_, fun u₀ hy0 => ⟨?_, ?_⟩⟩
  · have hge := hy.2 u₀ v₀ (hμ.1 u₀ v₀ hpos)
    by_contra hne
    have hgt : 2 * μ u₀ v₀ < (y u₀ + y v₀) * μ u₀ v₀ := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have hinner : ∑ v : Fin n, 2 * μ u₀ v < ∑ v : Fin n, (y u₀ + y v) * μ u₀ v :=
      Finset.sum_lt_sum (fun v _ => by
        by_cases h0 : μ u₀ v = 0
        · simp [h0]
        · exact Nat.mul_le_mul_right _ (hy.2 u₀ v (hμ.1 u₀ v (Nat.pos_of_ne_zero h0))))
        ⟨v₀, Finset.mem_univ _, hgt⟩
    have houter : ∑ u : Fin n, ∑ v : Fin n, 2 * μ u v < ∑ u : Fin n, ∑ v : Fin n, (y u + y v) * μ u v :=
      Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum fun v _ => by
        by_cases h0 : μ u v = 0
        · simp [h0]
        · exact Nat.mul_le_mul_right _ (hy.2 u v (hμ.1 u v (Nat.pos_of_ne_zero h0))))
        ⟨u₀, Finset.mem_univ _, hinner⟩
    omega
  · by_contra hne
    have hlt : ∑ v : Fin n, μ u₀ v < a u₀ := lt_of_le_of_ne (hμ.2.1 u₀) hne
    have hsum_lt : ∑ u : Fin n, y u * ∑ v : Fin n, μ u v < hcCost a y :=
      Finset.sum_lt_sum (fun u _ => by rw [mul_comm (a u) (y u)]; exact Nat.mul_le_mul_left (y u) (hμ.2.1 u))
        ⟨u₀, Finset.mem_univ _, by rw [mul_comm (a u₀) (y u₀)]; exact Nat.mul_lt_mul_of_pos_left hlt hy0⟩
    omega
  · by_contra hne
    have hlt : ∑ v : Fin n, μ v u₀ < a u₀ := lt_of_le_of_ne (hμ.2.2 u₀) hne
    have hsum_lt : ∑ v : Fin n, y v * ∑ u : Fin n, μ u v < hcCost a y :=
      Finset.sum_lt_sum (fun v _ => by rw [mul_comm (a v) (y v)]; exact Nat.mul_le_mul_left (y v) (hμ.2.2 v))
        ⟨u₀, Finset.mem_univ _, by rw [mul_comm (a u₀) (y u₀)]; exact Nat.mul_lt_mul_of_pos_left hlt hy0⟩
    omega

private def AltPath {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) (μ : Fin n → Fin n → ℕ)
    (k : ℕ) (us vs : Fin (k + 1) → Fin n) : Prop :=
  (∑ v : Fin n, μ (us ⟨0, Nat.succ_pos k⟩) v < a (us ⟨0, Nat.succ_pos k⟩)) ∧
  (∀ i : Fin (k + 1), G.Adj (us i) (vs i)) ∧
  (∀ i : Fin k, 0 < μ (us i.succ) (vs ⟨i.val, by omega⟩))

private lemma augment_of_altPath {n : ℕ} {G : SimpleGraph (Fin n)} {a : Exponent n}
    {μ : Fin n → Fin n → ℕ} (hμ : IsDoubleFlow G a μ)
    (hex : ∃ k us vs, AltPath G a μ k us vs ∧
      ∑ u : Fin n, μ u (vs ⟨k, Nat.lt_succ_self k⟩) < a (vs ⟨k, Nat.lt_succ_self k⟩)) :
    ∃ μ' : Fin n → Fin n → ℕ, IsDoubleFlow G a μ' ∧ flowVal μ' = flowVal μ + 1 := by
  classical
  let P : ℕ → Prop := fun k => ∃ us vs, AltPath G a μ k us vs ∧
    ∑ u : Fin n, μ u (vs ⟨k, Nat.lt_succ_self k⟩) < a (vs ⟨k, Nat.lt_succ_self k⟩)
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hmin : ∀ k' < k, ¬ P k' := fun k' hk' => Nat.find_min hex hk'
  obtain ⟨us, vs, ⟨hstart, hadj, hbwd⟩, hend⟩ := hk
  -- Minimum k implies us and vs are both injective!
  have hus_inj : Function.Injective us := by
    intro i j hij
    by_contra hne
    have hlt_case : ∀ (p q : Fin (k + 1)), p.val < q.val → us p = us q → False := by
      intro p q hpq hupq
      let d := q.val - p.val
      have hd : 0 < d := by omega
      let k' := k - d
      have hk'_lt : k' < k := by omega
      let us' : Fin (k' + 1) → Fin n := fun t =>
        if t.val < p.val then us ⟨t.val, by omega⟩ else us ⟨t.val + d, by omega⟩
      let vs' : Fin (k' + 1) → Fin n := fun t =>
        if t.val < p.val then vs ⟨t.val, by omega⟩ else vs ⟨t.val + d, by omega⟩
      refine hmin k' hk'_lt ⟨us', vs', ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [us']
        by_cases hp0 : 0 < p.val
        · rw [if_pos hp0]; exact hstart
        · have hpz : p = ⟨0, Nat.succ_pos k⟩ := Fin.ext (by change p.val = 0; omega)
          have hqd : (⟨0 + d, by omega⟩ : Fin (k + 1)) = q := Fin.ext (by change 0 + d = q.val; dsimp only [d]; omega)
          rw [if_neg hp0, hqd, ← hupq, hpz]
          exact hstart
      · intro t; simp only [us', vs']; split_ifs <;> exact hadj _
      · intro t
        simp only [us', vs', Fin.val_succ]
        by_cases htp : t.val + 1 < p.val
        · have ht1 : t.val < p.val := by omega
          rw [if_pos htp, if_pos ht1]
          exact hbwd ⟨t.val, by omega⟩
        · by_cases ht1 : t.val < p.val
          · rw [if_neg htp, if_pos ht1]
            have hq_eq : (⟨t.val + 1 + d, by omega⟩ : Fin (k + 1)) = q := Fin.ext (by change t.val + 1 + d = q.val; dsimp only [d]; omega)
            have hp_eq : (⟨t.val, by omega⟩ : Fin k).succ = p := Fin.ext (by simp; omega)
            rw [hq_eq, ← hupq]
            have hstep := hbwd ⟨t.val, by omega⟩
            rw [hp_eq] at hstep
            exact hstep
          · rw [if_neg htp, if_neg ht1]
            have h1 : (⟨t.val + 1 + d, by omega⟩ : Fin (k + 1)) = (⟨t.val + d, by omega⟩ : Fin k).succ :=
              Fin.ext (by simp; omega)
            rw [h1]; exact hbwd ⟨t.val + d, by omega⟩
      · have hnot : ¬ k' < p.val := by dsimp only [k', d]; have := q.isLt; omega
        have heq : (⟨k' + d, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by change k' + d = k; dsimp only [k', d]; have := q.isLt; omega)
        simp only [vs']; rw [if_neg hnot, heq]; exact hend
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hlt_case i j h hij
    · exact hlt_case j i h hij.symm
  have hvs_inj : Function.Injective vs := by
    intro i j hij
    by_contra hne
    have hlt_case : ∀ (p q : Fin (k + 1)), p.val < q.val → vs p = vs q → False := by
      intro p q hpq hvpq
      let d := q.val - p.val
      let k' := k - d
      have hk'_lt : k' < k := by omega
      let us' : Fin (k' + 1) → Fin n := fun t =>
        if t.val ≤ p.val then us ⟨t.val, by omega⟩ else us ⟨t.val + d, by omega⟩
      let vs' : Fin (k' + 1) → Fin n := fun t =>
        if t.val ≤ p.val then vs ⟨t.val, by omega⟩ else vs ⟨t.val + d, by omega⟩
      refine hmin k' hk'_lt ⟨us', vs', ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [us', Nat.zero_le, ↓reduceIte]; exact hstart
      · intro t; simp only [us', vs']; split_ifs <;> exact hadj _
      · intro t
        simp only [us', vs', Fin.val_succ]
        by_cases htp : t.val + 1 ≤ p.val
        · have ht1 : t.val ≤ p.val := by omega
          rw [if_pos htp, if_pos ht1]
          exact hbwd ⟨t.val, by omega⟩
        · by_cases ht1 : t.val ≤ p.val
          · rw [if_neg htp, if_pos ht1]
            have hteq : t.val = p.val := by omega
            have hp_eq : (⟨t.val, by omega⟩ : Fin (k + 1)) = p := Fin.ext hteq
            have hq_eq : (⟨t.val + d, by omega⟩ : Fin (k + 1)) = q := Fin.ext (by change t.val + d = q.val; dsimp only [d]; omega)
            have hsucc : (⟨t.val + 1 + d, by omega⟩ : Fin (k + 1)) = (⟨t.val + d, by omega⟩ : Fin k).succ :=
              Fin.ext (by simp; omega)
            rw [hp_eq, hvpq, hsucc]
            have hstep := hbwd ⟨t.val + d, by omega⟩
            rw [hq_eq] at hstep
            exact hstep
          · rw [if_neg htp, if_neg ht1]
            have hsucc : (⟨t.val + 1 + d, by omega⟩ : Fin (k + 1)) = (⟨t.val + d, by omega⟩ : Fin k).succ :=
              Fin.ext (by simp; omega)
            rw [hsucc]; exact hbwd ⟨t.val + d, by omega⟩
      · simp only [vs']
        by_cases hk'p : k' ≤ p.val
        · have hqk : q = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by change q.val = k; dsimp only [k', d] at hk'p; have := q.isLt; omega)
          have hpk : (⟨k', by omega⟩ : Fin (k + 1)) = p := Fin.ext (by change k' = p.val; dsimp only [k', d] at hk'p ⊢; have := q.isLt; omega)
          rw [if_pos hk'p, hpk, hvpq, hqk]; exact hend
        · have heq : (⟨k' + d, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by change k' + d = k; dsimp only [k', d]; have := q.isLt; omega)
          rw [if_neg hk'p, heq]; exact hend
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hlt_case i j h hij
    · exact hlt_case j i h hij.symm
  -- Augment along (us, vs): +1 on (us i, vs i), -1 on (us (i+1), vs i)!
  let inc : Fin n → Fin n → ℕ := fun u v => if ∃ i : Fin (k + 1), u = us i ∧ v = vs i then 1 else 0
  let dec : Fin n → Fin n → ℕ := fun u v => if ∃ i : Fin k, u = us i.succ ∧ v = vs ⟨i.val, by omega⟩ then 1 else 0
  let μ' : Fin n → Fin n → ℕ := fun u v => μ u v + inc u v - dec u v
  have hdec_le : ∀ u v, dec u v ≤ μ u v := by
    intro u v; simp only [dec]; split_ifs with h
    · obtain ⟨i, rfl, rfl⟩ := h; exact hbwd i
    · exact Nat.zero_le _
  have hrow_inc : ∀ u, ∑ v : Fin n, inc u v = if ∃ i : Fin (k + 1), u = us i then 1 else 0 := by
    intro u
    by_cases h : ∃ i : Fin (k + 1), u = us i
    · obtain ⟨i, rfl⟩ := h
      rw [if_pos ⟨i, rfl⟩, Finset.sum_eq_single (vs i)]
      · simp only [inc]; exact if_pos ⟨i, rfl, rfl⟩
      · intro v _ hne
        simp only [inc, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
        intro j hj hv; exact hne (by rw [hv, hus_inj hj])
      · intro hv; exact absurd (Finset.mem_univ _) hv
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun v _ => ?_
      simp only [inc, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
      intro i hi _; exact h ⟨i, hi⟩
  have hrow_dec : ∀ u, ∑ v : Fin n, dec u v = if ∃ i : Fin k, u = us i.succ then 1 else 0 := by
    intro u
    by_cases h : ∃ i : Fin k, u = us i.succ
    · obtain ⟨i, rfl⟩ := h
      rw [if_pos ⟨i, rfl⟩, Finset.sum_eq_single (vs ⟨i.val, by omega⟩)]
      · simp only [dec]; exact if_pos ⟨i, rfl, rfl⟩
      · intro v _ hne
        simp only [dec, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
        intro j hj hv
        have hij : i = j := Fin.succ_injective _ (hus_inj hj)
        subst hij; exact hne hv
      · intro hv; exact absurd (Finset.mem_univ _) hv
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun v _ => ?_
      simp only [dec, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
      intro i hi _; exact h ⟨i, hi⟩
  have hcol_inc : ∀ v, ∑ u : Fin n, inc u v = if ∃ i : Fin (k + 1), v = vs i then 1 else 0 := by
    intro v
    by_cases h : ∃ i : Fin (k + 1), v = vs i
    · obtain ⟨i, rfl⟩ := h
      rw [if_pos ⟨i, rfl⟩, Finset.sum_eq_single (us i)]
      · simp only [inc]; exact if_pos ⟨i, rfl, rfl⟩
      · intro u _ hne
        simp only [inc, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
        intro j hu hv; exact hne (by rw [hu, hvs_inj hv])
      · intro hu; exact absurd (Finset.mem_univ _) hu
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp only [inc, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
      intro i _ hv; exact h ⟨i, hv⟩
  have hcol_dec : ∀ v, ∑ u : Fin n, dec u v = if ∃ i : Fin k, v = vs ⟨i.val, by omega⟩ then 1 else 0 := by
    intro v
    by_cases h : ∃ i : Fin k, v = vs ⟨i.val, by omega⟩
    · obtain ⟨i, rfl⟩ := h
      rw [if_pos ⟨i, rfl⟩, Finset.sum_eq_single (us i.succ)]
      · simp only [dec]; exact if_pos ⟨i, rfl, rfl⟩
      · intro u _ hne
        simp only [dec, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
        intro j hu hv
        have hij : i = j := Fin.ext (by have := congrArg Fin.val (hvs_inj hv); simpa using this)
        subst hij; exact hne hu
      · intro hu; exact absurd (Finset.mem_univ _) hu
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp only [dec, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
      intro i _ hv; exact h ⟨i, hv⟩
  have hrow_eq : ∀ u, (∑ v : Fin n, μ' u v) + (∑ v : Fin n, dec u v) =
      (∑ v : Fin n, μ u v) + (∑ v : Fin n, inc u v) := fun u => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := hdec_le u v; simp only [μ']; omega
  have hcol_eq : ∀ v, (∑ u : Fin n, μ' u v) + (∑ u : Fin n, dec u v) =
      (∑ u : Fin n, μ u v) + (∑ u : Fin n, inc u v) := fun v => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := hdec_le u v; simp only [μ']; omega
  refine ⟨μ', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v hpos
    by_cases h0 : 0 < μ u v
    · exact hμ.1 u v h0
    · have hinc : inc u v = 1 := by simp only [μ', inc] at hpos ⊢; split_ifs at hpos ⊢ <;> omega
      have h : ∃ i : Fin (k + 1), u = us i ∧ v = vs i := by
        by_contra hno; simp [inc, hno] at hinc
      obtain ⟨i, rfl, rfl⟩ := h; exact hadj i
  · intro u
    have h1 := hrow_eq u
    rw [hrow_inc u, hrow_dec u] at h1
    by_cases hu0 : u = us ⟨0, Nat.succ_pos k⟩
    · subst hu0
      have hi : ∃ i : Fin (k + 1), us ⟨0, Nat.succ_pos k⟩ = us i := ⟨⟨0, Nat.succ_pos k⟩, rfl⟩
      rw [if_pos hi] at h1; split_ifs at h1 <;> omega
    · by_cases hi : ∃ i : Fin (k + 1), u = us i
      · obtain ⟨i, rfl⟩ := hi
        have hne0 : i.val ≠ 0 := fun h => hu0 (by congr 1; exact Fin.ext h)
        have hd : ∃ j : Fin k, us i = us j.succ := ⟨⟨i.val - 1, by omega⟩, by congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        have hi' : ∃ j : Fin (k + 1), us i = us j := ⟨i, rfl⟩
        rw [if_pos hi', if_pos hd] at h1
        have := hμ.2.1 (us i); omega
      · rw [if_neg hi] at h1
        have := hμ.2.1 u; split_ifs at h1 <;> omega
  · intro v
    have h1 := hcol_eq v
    rw [hcol_inc v, hcol_dec v] at h1
    by_cases hvk : v = vs ⟨k, Nat.lt_succ_self k⟩
    · subst hvk
      have hi : ∃ i : Fin (k + 1), vs ⟨k, Nat.lt_succ_self k⟩ = vs i := ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
      rw [if_pos hi] at h1; split_ifs at h1 <;> omega
    · by_cases hi : ∃ i : Fin (k + 1), v = vs i
      · obtain ⟨i, rfl⟩ := hi
        have hnek : i.val ≠ k := fun h => hvk (by congr 1; exact Fin.ext h)
        have hd : ∃ j : Fin k, vs i = vs ⟨j.val, by omega⟩ := ⟨⟨i.val, by omega⟩, rfl⟩
        have hi' : ∃ j : Fin (k + 1), vs i = vs j := ⟨i, rfl⟩
        rw [if_pos hi', if_pos hd] at h1
        have := hμ.2.2 (vs i); omega
      · rw [if_neg hi] at h1
        have := hμ.2.2 v; split_ifs at h1 <;> omega
  · have htot : flowVal μ' + (∑ u : Fin n, ∑ v : Fin n, dec u v) =
        flowVal μ + (∑ u : Fin n, ∑ v : Fin n, inc u v) := by
      simp only [flowVal]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => hrow_eq u
    have hsum_inc : ∑ u : Fin n, ∑ v : Fin n, inc u v = k + 1 := by
      simp_rw [hrow_inc]
      have heq : ∑ u : Fin n, (if ∃ i : Fin (k + 1), u = us i then 1 else 0) =
          (Finset.univ.image us).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ hus_inj, Finset.card_univ, Fintype.card_fin]
    have hsum_dec : ∑ u : Fin n, ∑ v : Fin n, dec u v = k := by
      simp_rw [hrow_dec]
      have hinj : Function.Injective (fun i : Fin k => us i.succ) := fun i j h => Fin.succ_injective _ (hus_inj h)
      have heq : ∑ u : Fin n, (if ∃ i : Fin k, u = us i.succ then 1 else 0) =
          (Finset.univ.image (fun i : Fin k => us i.succ)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega

private inductive AltReach {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) (μ : Fin n → Fin n → ℕ) :
    Bool → Fin n → Prop
  | start (u : Fin n) : (∑ v : Fin n, μ u v) < a u → AltReach G a μ false u
  | fwd (u v : Fin n) : AltReach G a μ false u → G.Adj u v → AltReach G a μ true v
  | bwd (u v : Fin n) : AltReach G a μ true v → 0 < μ u v → AltReach G a μ false u

private lemma altReach_to_altPath {n : ℕ} {G : SimpleGraph (Fin n)} {a : Exponent n}
    {μ : Fin n → Fin n → ℕ} :
    ∀ {b : Bool} {w : Fin n}, AltReach G a μ b w →
      match b with
      | true => ∃ k us vs, AltPath G a μ k us vs ∧ vs ⟨k, Nat.lt_succ_self k⟩ = w
      | false => (∑ v : Fin n, μ w v < a w) ∨
          ∃ k us vs, AltPath G a μ k us vs ∧ 0 < μ w (vs ⟨k, Nat.lt_succ_self k⟩) := by
  intro b w hr
  induction hr with
  | start u hu => exact Or.inl hu
  | fwd u v _ huv ih =>
    rcases ih with hu | ⟨k, us, vs, ⟨hstart, hadj, hbwd⟩, hpos⟩
    · exact ⟨0, fun _ => u, fun _ => v, ⟨hu, fun _ => huv, fun i => i.elim0⟩, rfl⟩
    · let us' : Fin (k + 2) → Fin n := fun t => if h : t.val < k + 1 then us ⟨t.val, h⟩ else u
      let vs' : Fin (k + 2) → Fin n := fun t => if h : t.val < k + 1 then vs ⟨t.val, h⟩ else v
      refine ⟨k + 1, us', vs', ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [us', Nat.succ_pos, ↓reduceDIte]; exact hstart
      · intro t; simp only [us', vs']; split_ifs; exact hadj _; exact huv
      · intro t
        simp only [us', vs', Fin.succ]
        by_cases htk : t.val < k
        · have h1 : t.val + 1 < k + 1 := by omega
          have h2 : t.val < k + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact hbwd ⟨t.val, htk⟩
        · have hteq : t.val = k := by omega
          have h1 : ¬ t.val + 1 < k + 1 := by omega
          have h2 : t.val < k + 1 := by omega
          have heq : (⟨t.val, h2⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hteq
          simp only [h1, h2, ↓reduceDIte, heq]
          exact hpos
      · simp [vs']
  | bwd u v _ huv ih =>
    obtain ⟨k, us, vs, hp, heq⟩ := ih
    exact Or.inr ⟨k, us, vs, hp, heq ▸ huv⟩

private lemma exists_opt_doubleFlow {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) :
    ∃ μ : Fin n → Fin n → ℕ, IsDoubleFlow G a μ ∧ flowVal μ = qVal G a := by
  classical
  let bound := ∑ u : Fin n, a u
  let P : ℕ → Prop := fun m => ∃ μ : Fin n → Fin n → ℕ, IsDoubleFlow G a μ ∧ flowVal μ = m
  have hP0 : P 0 := ⟨fun _ _ => 0, ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0), fun _ => by simp, fun _ => by simp⟩, by simp [flowVal]⟩
  let M := Nat.findGreatest P bound
  have hPM : P M := Nat.findGreatest_spec (Nat.zero_le bound) hP0
  obtain ⟨μ, hμ, hval⟩ := hPM
  have hno_aug : ∀ μ' : Fin n → Fin n → ℕ, IsDoubleFlow G a μ' → flowVal μ' ≤ M := by
    intro μ' hμ'
    have hle_b : flowVal μ' ≤ bound := Finset.sum_le_sum fun u _ => hμ'.2.1 u
    exact Nat.le_findGreatest hle_b ⟨μ', hμ', rfl⟩
  -- Every reachable right vertex v is saturated (else augment!)
  have hR_sat : ∀ v, AltReach G a μ true v → ∑ u : Fin n, μ u v = a v := by
    intro v hv
    by_contra hne
    have hlt : ∑ u : Fin n, μ u v < a v := lt_of_le_of_ne (hμ.2.2 v) hne
    obtain ⟨k, us, vs, hp, heq⟩ := altReach_to_altPath hv
    obtain ⟨μ', hμ', hval'⟩ := augment_of_altPath hμ ⟨k, us, vs, hp, heq ▸ hlt⟩
    have := hno_aug μ' hμ'; omega
  let L : Finset (Fin n) := Finset.univ.filter (fun u => ¬ AltReach G a μ false u)
  let R : Finset (Fin n) := Finset.univ.filter (fun v => AltReach G a μ true v)
  let y : Fin n → ℕ := fun w => (if w ∈ L then 1 else 0) + (if w ∈ R then 1 else 0)
  have hy_cov : IsHalfCover G y := by
    refine ⟨fun w => by simp only [y]; split_ifs <;> omega, fun u v huv => ?_⟩
    have h1 : (if u ∈ L then 1 else 0) + (if v ∈ R then 1 else 0) ≥ 1 := by
      by_cases huL : u ∈ L
      · simp [huL]
      · have huR : AltReach G a μ false u := by
          by_contra hnot; exact huL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, AltReach.fwd u v huR huv⟩
        simp [hvR]
    have h2 : (if v ∈ L then 1 else 0) + (if u ∈ R then 1 else 0) ≥ 1 := by
      by_cases hvL : v ∈ L
      · simp [hvL]
      · have hvR : AltReach G a μ false v := by
          by_contra hnot; exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, AltReach.fwd v u hvR huv.symm⟩
        simp [huR]
    simp only [y]; omega
  -- Show flowVal μ = hcCost a y!
  have htight : ∀ u v, 0 < μ u v → (if u ∈ L then 1 else 0) + (if v ∈ R then 1 else 0) = 1 := by
    intro u v hpos
    have huv := hμ.1 u v hpos
    by_cases hvR : v ∈ R
    · have hu_reach : AltReach G a μ false u := AltReach.bwd u v (Finset.mem_filter.mp hvR).2 hpos
      have huL : u ∉ L := by simp [L, hu_reach]
      simp [huL, hvR]
    · have huL : u ∈ L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hr => ?_⟩
        exact hvR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, AltReach.fwd u v hr huv⟩)
      simp [huL, hvR]
  have hL_sat : ∀ u ∈ L, ∑ v : Fin n, μ u v = a u := by
    intro u huL
    have hnot := (Finset.mem_filter.mp huL).2
    by_contra hne
    exact hnot (AltReach.start u (lt_of_le_of_ne (hμ.2.1 u) hne))
  have hflow_eq : flowVal μ = hcCost a y := by
    have h1 : flowVal μ = ∑ u : Fin n, ∑ v : Fin n,
        ((if u ∈ L then 1 else 0) + (if v ∈ R then 1 else 0)) * μ u v := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h0 : μ u v = 0
      · simp [h0]
      · rw [htight u v (Nat.pos_of_ne_zero h0), one_mul]
    rw [h1]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : ∑ u : Fin n, (if u ∈ L then 1 else 0) * ∑ v : Fin n, μ u v =
        ∑ u : Fin n, a u * (if u ∈ L then 1 else 0) :=
      Finset.sum_congr rfl fun u _ => by
        by_cases hu : u ∈ L
        · simp [hu, hL_sat u hu]
        · simp [hu]
    have hB : ∑ u : Fin n, ∑ v : Fin n, (if v ∈ R then 1 else 0) * μ u v =
        ∑ v : Fin n, a v * (if v ∈ R then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum]
      by_cases hv : v ∈ R
      · simp [hv, hR_sat v (Finset.mem_filter.mp hv).2]
      · simp [hv]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [y, mul_add]
  have hle1 : flowVal μ ≤ qVal G a := by
    obtain ⟨yopt, hyopt, hcost⟩ := exists_opt_halfCover G a
    rw [← hcost]; exact flowVal_le_hcCost hμ hyopt
  have hle2 : qVal G a ≤ flowVal μ := by
    rw [hflow_eq]; exact qVal_le G a hy_cov
  exact ⟨μ, hμ, le_antisymm hle1 hle2⟩

private lemma combine_opt_halfCover {n : ℕ} {G : SimpleGraph (Fin n)} {a : Exponent n}
    {y₁ y₂ : Fin n → ℕ}
    (hy1 : IsHalfCover G y₁) (hc1 : hcCost a y₁ = qVal G a)
    (hy2 : IsHalfCover G y₂) (hc2 : hcCost a y₂ = qVal G a) :
    let z : Fin n → ℕ := fun v => if y₁ v = 1 then y₂ v else y₁ v
    IsHalfCover G z ∧ hcCost a z = qVal G a := by
  intro z
  obtain ⟨μ, hμ, hflow⟩ := exists_opt_doubleFlow G a
  have ⟨hcs1_e, hcs1_v⟩ := complementary_slackness hμ hy1 (hflow.trans hc1.symm)
  have ⟨hcs2_e, _⟩ := complementary_slackness hμ hy2 (hflow.trans hc2.symm)
  have hz_cov : IsHalfCover G z := by
    refine ⟨fun v => by simp only [z]; split_ifs; exact hy2.1 v; exact hy1.1 v, fun u v huv => ?_⟩
    have h1 := hy1.2 u v huv; have h1u := hy1.1 u; have h1v := hy1.1 v
    have h2 := hy2.2 u v huv
    simp only [z]
    by_cases hu1 : y₁ u = 1 <;> by_cases hv1 : y₁ v = 1 <;> simp [hu1, hv1] <;> omega
  have hz_cost : hcCost a z = qVal G a := by
    have h2cost : 2 * hcCost a z = 2 * flowVal μ := by
      have hL : hcCost a z = ∑ u : Fin n, z u * ∑ v : Fin n, μ u v :=
        Finset.sum_congr rfl fun u _ => by
          by_cases hzu : z u = 0
          · simp [hzu]
          · have hy1_pos : 0 < y₁ u := by
              by_contra h0; have : y₁ u = 0 := by omega
              simp [z, this] at hzu
            rw [(hcs1_v u hy1_pos).1, mul_comm]
      have hR : hcCost a z = ∑ v : Fin n, z v * ∑ u : Fin n, μ u v :=
        Finset.sum_congr rfl fun v _ => by
          by_cases hzv : z v = 0
          · simp [hzv]
          · have hy1_pos : 0 < y₁ v := by
              by_contra h0; have : y₁ v = 0 := by omega
              simp [z, this] at hzv
            rw [(hcs1_v v hy1_pos).2, mul_comm]
      have hsum : (∑ u : Fin n, z u * ∑ v : Fin n, μ u v) + (∑ v : Fin n, z v * ∑ u : Fin n, μ u v) =
          ∑ u : Fin n, ∑ v : Fin n, (z u + z v) * μ u v := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
      have heq_f : ∑ u : Fin n, ∑ v : Fin n, (z u + z v) * μ u v = 2 * flowVal μ := by
        simp only [flowVal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases h0 : μ u v = 0
        · simp [h0]
        · have h1e := hcs1_e u v (Nat.pos_of_ne_zero h0)
          have h2e := hcs2_e u v (Nat.pos_of_ne_zero h0)
          have h1u := hy1.1 u; have h1v := hy1.1 v
          have hze : z u + z v = 2 := by
            simp only [z]
            by_cases hu1 : y₁ u = 1 <;> by_cases hv1 : y₁ v = 1 <;> simp [hu1, hv1] <;> omega
          rw [hze]
      omega
    omega
  exact ⟨hz_cov, hz_cost⟩

open Classical in
private noncomputable def Bset {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => 0 < a v ∧ ∀ y : Fin n → ℕ, IsHalfCover G y → hcCost a y = qVal G a → y v = 1)

private lemma exists_canonical_halfCover {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) :
    ∃ y : Fin n → ℕ, IsHalfCover G y ∧ hcCost a y = qVal G a ∧
      (∀ v, a v = 0 → y v = 2) ∧ (∀ v, y v = 1 ↔ v ∈ Bset G a) := by
  classical
  let Opt : Finset (Fin n → Fin 3) := Finset.univ.filter (fun f =>
    IsHalfCover G (fun v => (f v).val) ∧ hcCost a (fun v => (f v).val) = qVal G a)
  have hne : Opt.Nonempty := by
    obtain ⟨y, hy, hc⟩ := exists_opt_halfCover G a
    exact ⟨fun v => ⟨y v, by have := hy.1 v; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hc⟩⟩
  let ones : (Fin n → Fin 3) → ℕ := fun f =>
    (Finset.univ.filter (fun v : Fin n => 0 < a v ∧ (f v).val = 1)).card
  obtain ⟨f, hfOpt, hfmin⟩ := Finset.exists_min_image Opt ones hne
  obtain ⟨hf_cov, hf_cost⟩ := (Finset.mem_filter.mp hfOpt).2
  let y : Fin n → ℕ := fun v => if a v = 0 then 2 else (f v).val
  have hy_cov : IsHalfCover G y := by
    refine ⟨fun v => by simp only [y]; split_ifs; exact le_rfl; exact hf_cov.1 v, fun u v huv => ?_⟩
    have h1 := hf_cov.2 u v huv
    simp only [y]; split_ifs <;> omega
  have hy_cost : hcCost a y = qVal G a := by
    rw [← hf_cost]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [y]; split_ifs with h0
    · simp [h0]
    · rfl
  refine ⟨y, hy_cov, hy_cost, fun v hv => by simp [y, hv], fun v => ?_⟩
  constructor
  · intro hyv
    have hav : 0 < a v := by
      by_contra h0; have : a v = 0 := by omega
      simp [y, this] at hyv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, fun y₂ hy2 hc2 => ?_⟩
    by_contra hne1
    let z : Fin n → ℕ := fun w => if (f w).val = 1 then y₂ w else (f w).val
    have ⟨hz_cov, hz_cost⟩ := combine_opt_halfCover hf_cov hf_cost hy2 hc2
    let fz : Fin n → Fin 3 := fun w => ⟨z w, by have : z w ≤ 2 := hz_cov.1 w; omega⟩
    have hfzOpt : fz ∈ Opt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_cov, hz_cost⟩
    have hle := hfmin fz hfzOpt
    have hssub : Finset.univ.filter (fun w : Fin n => 0 < a w ∧ (fz w).val = 1) ⊂
        Finset.univ.filter (fun w : Fin n => 0 < a w ∧ (f w).val = 1) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, fun heq => ?_⟩
      · have ⟨haw, hzw⟩ := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw, ?_⟩
        by_contra hfw
        have : z w = (f w).val := by simp [z, hfw]
        change z w = 1 at hzw; omega
      · have hv_in : v ∈ Finset.univ.filter (fun w : Fin n => 0 < a w ∧ (f w).val = 1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, ?_⟩
          have : a v ≠ 0 := by omega
          simpa [y, this] using hyv
        rw [← heq] at hv_in
        have hzv := (Finset.mem_filter.mp hv_in).2.2
        have hfv : (f v).val = 1 := by
          have hav0 : a v ≠ 0 := by omega
          simp only [y, hav0, ↓reduceIte] at hyv; exact hyv
        change z v = 1 at hzv
        simp [z, hfv] at hzv
        exact hne1 hzv
    have hlt := Finset.card_lt_card hssub
    dsimp only [ones] at hle; omega
  · intro hvB
    exact (Finset.mem_filter.mp hvB).2.2 y hy_cov hy_cost

/-! Graph neighborhood sets, packing/cover numbers, Proposition 3.2, and Lemma 3.3 -/

open Classical in
private noncomputable def NClosed {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ∈ B ∨ ∃ u ∈ B, G.Adj u w)

open Classical in
private noncomputable def Tset {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Finset (Fin n) :=
  NClosed G B \ B

open Classical in
private noncomputable def Hset {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ NClosed G B

open Classical in
private noncomputable def nuVal {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) : ℕ :=
  Nat.findGreatest (fun k => IsOrdinaryMonomial G k a) (∑ u : Fin n, a u)

open Classical in
private noncomputable def tauVal {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) : ℕ :=
  let Covers : Finset (Finset (Fin n)) := Finset.univ.filter (fun C => ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C)
  have hne : Covers.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => Or.inl (Finset.mem_univ _)⟩⟩
  Covers.inf' hne (fun C => ∑ u ∈ C, a u)

private lemma isOrdinary_card_le {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} {a : Exponent n}
    (h : IsOrdinaryMonomial G k a) : 2 * k ≤ ∑ u : Fin n, a u := by
  obtain ⟨edges, _, hcap⟩ := h
  calc 2 * k = ∑ _t : Fin k, 2 := by simp [mul_comm]
    _ = ∑ t : Fin k, ∑ u : Fin n,
          ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) :=
        Finset.sum_congr rfl fun t _ => by simp [Finset.sum_add_distrib]
    _ = ∑ u : Fin n, ∑ t : Fin k,
          ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) :=
        Finset.sum_comm
    _ ≤ ∑ u : Fin n, a u := Finset.sum_le_sum fun u _ => hcap u

private lemma isOrdinary_iff_le_nuVal {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (a : Exponent n) :
    IsOrdinaryMonomial G k a ↔ k ≤ nuVal G a := by
  classical
  constructor
  · intro h
    have hle : k ≤ ∑ u : Fin n, a u := by have := isOrdinary_card_le h; omega
    exact Nat.le_findGreatest hle h
  · intro hle
    have h0 : IsOrdinaryMonomial G 0 a := ⟨Fin.elim0, fun t => t.elim0, fun _ => by simp⟩
    have hnu : IsOrdinaryMonomial G (nuVal G a) a :=
      Nat.findGreatest_spec (P := fun k => IsOrdinaryMonomial G k a) (Nat.zero_le _) h0
    obtain ⟨edges, hadj, hcap⟩ := hnu
    refine ⟨fun t : Fin k => edges ⟨t.val, by omega⟩, fun t => hadj _, fun u => ?_⟩
    let emb : Fin k ↪ Fin (nuVal G a) :=
      ⟨fun t => ⟨t.val, by omega⟩, fun t₁ t₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap := Finset.sum_map (s := (Finset.univ : Finset (Fin k))) emb
      (fun t => ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ))
    have hle1 : ∑ t : Fin k, ((if (edges (emb t)).1 = u then 1 else 0) + (if (edges (emb t)).2 = u then 1 else 0) : ℕ) ≤
        ∑ t : Fin (nuVal G a), ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) := by
      rw [← hmap]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact le_trans hle1 (hcap u)

private lemma isSymbolic_iff_le_tauVal {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (a : Exponent n) :
    IsSymbolicMonomial G k a ↔ k ≤ tauVal G a := by
  classical
  let Covers : Finset (Finset (Fin n)) := Finset.univ.filter (fun C => ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C)
  have hne : Covers.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => Or.inl (Finset.mem_univ _)⟩⟩
  constructor
  · intro h
    obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_inf' hne (fun C => ∑ u ∈ C, a u)
    change k ≤ Covers.inf' hne (fun C => ∑ u ∈ C, a u)
    rw [hCeq]
    exact h C (Finset.mem_filter.mp hC).2
  · intro hle C hC
    have hCmem : C ∈ Covers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩
    exact le_trans hle (Finset.inf'_le (f := fun C => ∑ u ∈ C, a u) hCmem)

private lemma tauVal_le_two_mul_nuVal {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) :
    tauVal G a ≤ 2 * nuVal G a := by
  classical
  have hnu : IsOrdinaryMonomial G (nuVal G a) a := (isOrdinary_iff_le_nuVal G (nuVal G a) a).mpr le_rfl
  obtain ⟨edges, hadj, hcap⟩ := hnu
  let used : Fin n → ℕ := fun u =>
    ∑ t : Fin (nuVal G a), ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ)
  let C : Finset (Fin n) := Finset.univ.filter (fun u => used u = a u)
  have hC_cov : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := by
    intro u v huv
    by_contra hno; push Not at hno
    have hu : used u < a u := lt_of_le_of_ne (hcap u) (by simpa [C] using hno.1)
    have hv : used v < a v := lt_of_le_of_ne (hcap v) (by simpa [C] using hno.2)
    have hord1 : IsOrdinaryMonomial G (nuVal G a + 1) a := by
      let edges' : Fin (nuVal G a + 1) → Fin n × Fin n := fun t =>
        if h : t.val = 0 then (u, v) else edges ⟨t.val - 1, by omega⟩
      refine ⟨edges', fun t => by simp only [edges']; split_ifs; exact huv; exact hadj _, fun w => ?_⟩
      rw [sum_fin_succ]
      have h0 : edges' ⟨0, Nat.succ_pos _⟩ = (u, v) := by simp [edges']
      have hs : ∀ t : Fin (nuVal G a), edges' t.succ = edges t := fun t => by simp [edges', Fin.succ]
      rw [h0]; simp_rw [hs]
      have huv_ne : u ≠ v := G.ne_of_adj huv
      have hcap_w := hcap w
      by_cases hwu : u = w
      · subst hwu; simp only [↓reduceIte, huv_ne.symm, add_zero]; change 1 + used u ≤ a u; omega
      · by_cases hwv : v = w
        · subst hwv; simp only [hwu, ↓reduceIte, zero_add]; change 1 + used v ≤ a v; omega
        · simp only [hwu, hwv, ↓reduceIte, add_zero, zero_add]; exact hcap_w
    have := (isOrdinary_iff_le_nuVal G (nuVal G a + 1) a).mp hord1
    omega
  have hle_C : tauVal G a ≤ ∑ u ∈ C, a u :=
    Finset.inf'_le (f := fun C => ∑ u ∈ C, a u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_cov⟩)
  have hsum_C : ∑ u ∈ C, a u ≤ 2 * nuVal G a := by
    calc ∑ u ∈ C, a u = ∑ u ∈ C, used u := Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2.symm
      _ ≤ ∑ u : Fin n, used u := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ t : Fin (nuVal G a), ∑ u : Fin n,
            ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) := Finset.sum_comm
      _ = 2 * nuVal G a := by simp [Finset.sum_add_distrib, mul_comm]
  omega

private lemma qVal_le_two_mul_tauVal {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) :
    qVal G a ≤ 2 * tauVal G a := by
  classical
  let Covers : Finset (Finset (Fin n)) := Finset.univ.filter (fun C => ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C)
  have hne : Covers.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => Or.inl (Finset.mem_univ _)⟩⟩
  obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_inf' hne (fun C => ∑ u ∈ C, a u)
  let y : Fin n → ℕ := fun v => if v ∈ C then 2 else 0
  have hy : IsHalfCover G y := by
    refine ⟨fun v => by simp only [y]; split_ifs <;> omega, fun u v huv => ?_⟩
    rcases (Finset.mem_filter.mp hC).2 u v huv with hu | hv
    · simp [y, hu]
    · simp [y, hv]
  have hcost : hcCost a y = 2 * ∑ u ∈ C, a u := by
    rw [hcCost, Finset.mul_sum]
    calc ∑ u : Fin n, a u * y u = ∑ u ∈ C, a u * y u :=
          (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [y, hu]).symm
      _ = ∑ u ∈ C, 2 * a u := Finset.sum_congr rfl fun u hu => by simp [y, hu, mul_comm]
  have hle := qVal_le G a hy
  change qVal G a ≤ 2 * Covers.inf' hne (fun C => ∑ u ∈ C, a u)
  rw [hCeq]; omega

private lemma bVal_le_qVal {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) :
    (∑ v ∈ Bset G a, a v) ≤ qVal G a := by
  obtain ⟨y, _, hcost, _, hy1⟩ := exists_canonical_halfCover G a
  rw [← hcost]
  calc ∑ v ∈ Bset G a, a v = ∑ v ∈ Bset G a, a v * y v :=
        Finset.sum_congr rfl fun v hv => by rw [(hy1 v).mpr hv, mul_one]
    _ ≤ ∑ v : Fin n, a v * y v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma edges_of_bipartite_flow {n : ℕ} (G : SimpleGraph (Fin n)) (O Z : Finset (Fin n))
    (f : Fin n → Fin n → ℕ)
    (hf_adj : ∀ u v, 0 < f u v → u ∈ O ∧ v ∈ Z ∧ G.Adj u v) :
    ∃ edges : Fin (∑ u ∈ O, ∑ v ∈ Z, f u v) → Fin n × Fin n,
      (∀ t, (edges t).1 ∈ O ∧ (edges t).2 ∈ Z ∧ G.Adj (edges t).1 (edges t).2) ∧
      (∀ u ∈ O, (Finset.univ.filter (fun t => (edges t).1 = u)).card = ∑ v ∈ Z, f u v) ∧
      (∀ v ∈ Z, (Finset.univ.filter (fun t => (edges t).2 = v)).card = ∑ u ∈ O, f u v) := by
  classical
  -- Induct on M = ∑ u ∈ O, ∑ v ∈ Z, f u v!
  suffices h : ∀ (M : ℕ) (f : Fin n → Fin n → ℕ),
      (∀ u v, 0 < f u v → u ∈ O ∧ v ∈ Z ∧ G.Adj u v) →
      (∑ u ∈ O, ∑ v ∈ Z, f u v) = M →
      ∃ edges : Fin M → Fin n × Fin n,
        (∀ t, (edges t).1 ∈ O ∧ (edges t).2 ∈ Z ∧ G.Adj (edges t).1 (edges t).2) ∧
        (∀ u ∈ O, (Finset.univ.filter (fun t => (edges t).1 = u)).card = ∑ v ∈ Z, f u v) ∧
        (∀ v ∈ Z, (Finset.univ.filter (fun t => (edges t).2 = v)).card = ∑ u ∈ O, f u v) from
    h _ f hf_adj rfl
  intro M
  induction M with
  | zero =>
    intro f _ hsum
    have h0 : ∀ u ∈ O, ∀ v ∈ Z, f u v = 0 := fun u hu v hv => by
      have h1 := Finset.single_le_sum (f := fun v => f u v) (fun _ _ => Nat.zero_le _) hv
      have h2 := Finset.single_le_sum (f := fun u => ∑ v ∈ Z, f u v) (fun _ _ => Nat.zero_le _) hu
      omega
    refine ⟨Fin.elim0, fun t => t.elim0, fun u hu => ?_, fun v hv => ?_⟩
    · simp [Finset.sum_eq_zero fun v hv => h0 u hu v hv]
    · simp [Finset.sum_eq_zero fun u hu => h0 u hu v hv]
  | succ M ih =>
    intro f hf hsum
    have hex : ∃ u ∈ O, ∃ v ∈ Z, 0 < f u v := by
      by_contra hno; push Not at hno
      have : ∑ u ∈ O, ∑ v ∈ Z, f u v = 0 := Finset.sum_eq_zero fun u hu =>
        Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hno u hu v hv)
      omega
    obtain ⟨u₀, hu0, v₀, hv0, hpos⟩ := hex
    let f' : Fin n → Fin n → ℕ := fun u v => if u = u₀ ∧ v = v₀ then f u v - 1 else f u v
    have hf' : ∀ u v, 0 < f' u v → u ∈ O ∧ v ∈ Z ∧ G.Adj u v := fun u v h => by
      simp only [f'] at h; split_ifs at h
      · exact hf u v (by omega)
      · exact hf u v h
    have hrow_f' : ∀ u ∈ O, ∑ v ∈ Z, f' u v = (∑ v ∈ Z, f u v) - (if u = u₀ then 1 else 0) := by
      intro u _
      by_cases hu : u = u₀
      · subst hu; simp only [↓reduceIte]
        rw [← Finset.add_sum_erase Z (fun v => f' u v) hv0, ← Finset.add_sum_erase Z (fun v => f u v) hv0]
        have hrest : ∑ v ∈ Z.erase v₀, f' u v = ∑ v ∈ Z.erase v₀, f u v :=
          Finset.sum_congr rfl fun v hv => by simp [f', (Finset.mem_erase.mp hv).1]
        rw [hrest]; simp only [f', ↓reduceIte, and_self]; omega
      · simp only [hu, ↓reduceIte, Nat.sub_zero]
        exact Finset.sum_congr rfl fun v _ => by simp [f', hu]
    have hcol_f' : ∀ v ∈ Z, ∑ u ∈ O, f' u v = (∑ u ∈ O, f u v) - (if v = v₀ then 1 else 0) := by
      intro v _
      by_cases hv : v = v₀
      · subst hv; simp only [↓reduceIte]
        rw [← Finset.add_sum_erase O (fun u => f' u v) hu0, ← Finset.add_sum_erase O (fun u => f u v) hu0]
        have hrest : ∑ u ∈ O.erase u₀, f' u v = ∑ u ∈ O.erase u₀, f u v :=
          Finset.sum_congr rfl fun u hu => by simp [f', (Finset.mem_erase.mp hu).1]
        rw [hrest]; simp only [f', ↓reduceIte, and_self]; omega
      · simp only [hv, ↓reduceIte, Nat.sub_zero]
        exact Finset.sum_congr rfl fun u _ => by simp [f', hv]
    have hsum' : ∑ u ∈ O, ∑ v ∈ Z, f' u v = M := by
      rw [← Finset.add_sum_erase _ _ hu0, hrow_f' u₀ hu0, if_pos rfl]
      have hrest : ∑ u ∈ O.erase u₀, ∑ v ∈ Z, f' u v = ∑ u ∈ O.erase u₀, ∑ v ∈ Z, f u v :=
        Finset.sum_congr rfl fun u hu => by
          rw [hrow_f' u (Finset.mem_of_mem_erase hu), if_neg (Finset.mem_erase.mp hu).1, Nat.sub_zero]
      rw [hrest]
      have h1 : ∑ u ∈ O, ∑ v ∈ Z, f u v = (∑ v ∈ Z, f u₀ v) + ∑ u ∈ O.erase u₀, ∑ v ∈ Z, f u v :=
        (Finset.add_sum_erase _ _ hu0).symm
      have hge1 : 1 ≤ ∑ v ∈ Z, f u₀ v := le_trans hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv0)
      omega
    obtain ⟨edges', hadj', hcard1', hcard2'⟩ := ih f' hf' hsum'
    let edges : Fin (M + 1) → Fin n × Fin n := fun t =>
      if h : t.val = 0 then (u₀, v₀) else edges' ⟨t.val - 1, by omega⟩
    refine ⟨edges, fun t => ?_, fun u hu => ?_, fun v hv => ?_⟩
    · simp only [edges]; split_ifs
      · exact hf u₀ v₀ hpos
      · exact hadj' _
    · have hsum_ind : (Finset.univ.filter (fun t : Fin (M + 1) => (edges t).1 = u)).card =
          ∑ t : Fin (M + 1), if (edges t).1 = u then 1 else 0 := by simp [Finset.sum_boole]
      rw [hsum_ind, sum_fin_succ]
      have h0 : edges ⟨0, Nat.succ_pos M⟩ = (u₀, v₀) := by simp [edges]
      have hs : ∀ t : Fin M, edges t.succ = edges' t := fun t => by simp [edges, Fin.succ]
      rw [h0]; simp_rw [hs]
      have hrec : ∑ t : Fin M, (if (edges' t).1 = u then 1 else 0) = ∑ v ∈ Z, f' u v := by
        rw [← hcard1' u hu]; simp [Finset.sum_boole]
      rw [hrec, hrow_f' u hu]
      by_cases hu' : u = u₀
      · subst hu'
        have hge1 : 1 ≤ ∑ v ∈ Z, f u v := le_trans hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv0)
        simp only [↓reduceIte]; omega
      · simp [hu', Ne.symm hu']
    · have hsum_ind : (Finset.univ.filter (fun t : Fin (M + 1) => (edges t).2 = v)).card =
          ∑ t : Fin (M + 1), if (edges t).2 = v then 1 else 0 := by simp [Finset.sum_boole]
      rw [hsum_ind, sum_fin_succ]
      have h0 : edges ⟨0, Nat.succ_pos M⟩ = (u₀, v₀) := by simp [edges]
      have hs : ∀ t : Fin M, edges t.succ = edges' t := fun t => by simp [edges, Fin.succ]
      rw [h0]; simp_rw [hs]
      have hrec : ∑ t : Fin M, (if (edges' t).2 = v then 1 else 0) = ∑ u ∈ O, f' u v := by
        rw [← hcard2' v hv]; simp [Finset.sum_boole]
      rw [hrec, hcol_f' v hv]
      by_cases hv' : v = v₀
      · subst hv'
        have hge1 : 1 ≤ ∑ u ∈ O, f u v := le_trans hpos (Finset.single_le_sum (f := fun u => f u v) (fun _ _ => Nat.zero_le _) hu0)
        simp only [↓reduceIte]; omega
      · simp [hv', Ne.symm hv']

/-! Proposition 3.2 and Lemma 3.1 combined structural decomposition -/

private lemma canonical_decomp {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) :
    let B := Bset G a
    let T := Tset G B
    let H := Hset G B
    let b := ∑ v ∈ B, a v
    let d := ∑ v ∈ T, a v
    let j := tauVal (indGraph G H) a
    (qVal G a = b + 2 * (d + j)) ∧
    (nuVal G a = nuVal (indGraph G B) a + d + j) ∧
    (tauVal G a = tauVal (indGraph G B) a + d + j) ∧
    (∃ μB : Fin n → Fin n → ℕ,
      (∀ u v, 0 < μB u v → u ∈ B ∧ v ∈ B ∧ G.Adj u v) ∧
      (∀ u ∈ B, ∑ v ∈ B, μB u v = a u) ∧
      (∀ v ∈ B, ∑ u ∈ B, μB u v = a v)) ∧
    (∀ yB : Fin n → ℕ, IsHalfCover (indGraph G B) yB → (∑ v ∈ B, a v * yB v) ≤ b → ∀ v ∈ B, yB v = 1) ∧
    (∀ (tList : Fin d → Fin n),
      (∀ i, tList i ∈ T) →
      (∀ t ∈ T, (Finset.univ.filter (fun i => tList i = t)).card = a t) →
      ∃ (hEdges : Fin j → Fin n × Fin n) (pts : Fin d → Fin n),
        (∀ s, (indGraph G H).Adj (hEdges s).1 (hEdges s).2) ∧
        (∀ i, pts i ∈ H ∧ G.Adj (tList i) (pts i)) ∧
        ∀ w ∈ H, (∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 w) + (∑ i : Fin d, eVec (pts i) w) ≤ a w) := by
  classical
  intro B T H b d j
  obtain ⟨y, hy_cov, hy_cost, hy0, hy1⟩ := exists_canonical_halfCover G a
  obtain ⟨μ, hμ, hflow⟩ := exists_opt_doubleFlow G a
  have ⟨hcs_e, hcs_v⟩ := complementary_slackness hμ hy_cov (hflow.trans hy_cost.symm)
  let O : Finset (Fin n) := Finset.univ.filter (fun v => 0 < a v ∧ y v = 2)
  let Z : Finset (Fin n) := Finset.univ.filter (fun v => 0 < a v ∧ y v = 0)
  -- Key structural inclusions:
  -- 1. Every v ∈ T with 0 < a v lies in O (so y v = 2), and every v ∈ Z lies in H!
  have hT_pos_O : ∀ v ∈ T, 0 < a v → v ∈ O := by
    intro v hvT hav
    have hvNB := (Finset.mem_sdiff.mp hvT).1
    have hvnotB := (Finset.mem_sdiff.mp hvT).2
    rcases (Finset.mem_filter.mp hvNB).2 with hvB | ⟨u, huB, huv⟩
    · exact absurd hvB hvnotB
    · have hyu : y u = 1 := (hy1 u).mpr huB
      have hge := hy_cov.2 u v huv
      have hyv_le := hy_cov.1 v
      have hyv_ne1 : y v ≠ 1 := fun h => hvnotB ((hy1 v).mp h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, by omega⟩
  have hZ_sub_H : Z ⊆ H := by
    intro v hvZ
    have ⟨_, hyv0⟩ := (Finset.mem_filter.mp hvZ).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvNB => ?_⟩
    rcases (Finset.mem_filter.mp hvNB).2 with hvB | ⟨u, huB, huv⟩
    · have := (hy1 v).mpr hvB; omega
    · have hyu := (hy1 u).mpr huB
      have := hy_cov.2 u v huv; omega
  have hO_sub_TH : O ⊆ T ∪ H := by
    intro v hvO
    have hvnotB : v ∉ B := fun hvB => by
      have := (hy1 v).mpr hvB; have := (Finset.mem_filter.mp hvO).2.2; omega
    by_cases hvNB : v ∈ NClosed G B
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvNB, hvnotB⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvNB⟩)
  have hT_disj_H : Disjoint T H :=
    Disjoint.mono_left Finset.sdiff_subset Finset.disjoint_sdiff
  have hO_inter_T : ∑ v ∈ O ∩ T, a v = d := by
    have hsub : O ∩ T ⊆ T := Finset.inter_subset_right
    refine Finset.sum_subset hsub fun v hvT hnot => ?_
    by_contra hav
    exact hnot (Finset.mem_inter.mpr ⟨hT_pos_O v hvT (Nat.pos_of_ne_zero hav), hvT⟩)
  have hO_split : ∑ v ∈ O, a v = d + ∑ v ∈ O ∩ H, a v := by
    have hun : (O ∩ T) ∪ (O ∩ H) = O := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hvO; rcases Finset.mem_union.mp (hO_sub_TH hvO) with hT | hH
        · exact Or.inl ⟨hvO, hT⟩
        · exact Or.inr ⟨hvO, hH⟩
    have hdisj : Disjoint (O ∩ T) (O ∩ H) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hT_disj_H
    conv_lhs => rw [← hun]
    rw [Finset.sum_union hdisj, hO_inter_T]
  -- Extract μB (on B × B) and fOZ (on O × Z) from μ!
  have hμ_BB : ∀ u ∈ B, ∀ v, 0 < μ u v → v ∈ B := by
    intro u huB v hpos
    have hyu := (hy1 u).mpr huB
    have hsum2 := hcs_e u v hpos
    have hyv1 : y v = 1 := by omega
    exact (hy1 v).mp hyv1
  have hμ_BB' : ∀ v ∈ B, ∀ u, 0 < μ u v → u ∈ B := by
    intro v hvB u hpos
    have hyv := (hy1 v).mpr hvB
    have hsum2 := hcs_e u v hpos
    have hyu1 : y u = 1 := by omega
    exact (hy1 u).mp hyu1
  have hμ_OZ : ∀ u ∈ O, ∀ v, 0 < μ u v → v ∈ Z := by
    intro u huO v hpos
    have hyu := (Finset.mem_filter.mp huO).2.2
    have hsum2 := hcs_e u v hpos
    have hyv0 : y v = 0 := by omega
    have hav : 0 < a v := by
      have h1 := Finset.single_le_sum (f := fun x => μ x v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have h2 := hμ.2.2 v; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, hyv0⟩
  let fOZ : Fin n → Fin n → ℕ := fun u v => if u ∈ O ∧ v ∈ Z then μ u v else 0
  have hfOZ_adj : ∀ u v, 0 < fOZ u v → u ∈ O ∧ v ∈ Z ∧ G.Adj u v := fun u v h => by
    simp only [fOZ] at h; split_ifs at h with hcond
    · exact ⟨hcond.1, hcond.2, hμ.1 u v h⟩
    · omega
  have hfOZ_row : ∀ u ∈ O, ∑ v ∈ Z, fOZ u v = a u := by
    intro u huO
    have hyu : 0 < y u := by have := (Finset.mem_filter.mp huO).2.2; omega
    have hsat := (hcs_v u hyu).1
    rw [← hsat]
    calc ∑ v ∈ Z, fOZ u v = ∑ v ∈ Z, μ u v := Finset.sum_congr rfl fun v hv => by simp [fOZ, huO, hv]
      _ = ∑ v : Fin n, μ u v := Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot => by
            by_contra hne; exact hvnot (hμ_OZ u huO v (Nat.pos_of_ne_zero hne))
  have hfOZ_col : ∀ v ∈ Z, ∑ u ∈ O, fOZ u v ≤ a v := by
    intro v hvZ
    calc ∑ u ∈ O, fOZ u v = ∑ u ∈ O, μ u v := Finset.sum_congr rfl fun u hu => by simp [fOZ, hu, hvZ]
      _ ≤ ∑ u : Fin n, μ u v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ a v := hμ.2.2 v
  have hfOZ_tot : ∑ u ∈ O, ∑ v ∈ Z, fOZ u v = ∑ u ∈ O, a u :=
    Finset.sum_congr rfl fun u hu => hfOZ_row u hu
  -- Prove j = ∑ v ∈ O ∩ H, a v!
  have hj_eq : j = ∑ v ∈ O ∩ H, a v := by
    -- Upper bound: C_H = (O ∩ H) ∪ {w ∈ H | a w = 0} covers indGraph G H with cost ∑_{O ∩ H} a!
    let CH : Finset (Fin n) := (O ∩ H) ∪ H.filter (fun w => a w = 0)
    have hCH_cov : ∀ u v, (indGraph G H).Adj u v → u ∈ CH ∨ v ∈ CH := by
      intro u v ⟨huH, hvH, huv⟩
      by_cases hau : a u = 0
      · left; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huH, hau⟩)
      · by_cases hav : a v = 0
        · right; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvH, hav⟩)
        · have hu_notB : u ∉ B := fun huB => (Finset.mem_sdiff.mp huH).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl huB⟩)
          have hv_notB : v ∉ B := fun hvB => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hvB⟩)
          have hyu_ne1 : y u ≠ 1 := fun h => hu_notB ((hy1 u).mp h)
          have hyv_ne1 : y v ≠ 1 := fun h => hv_notB ((hy1 v).mp h)
          have hge := hy_cov.2 u v huv; have h1u := hy_cov.1 u; have h1v := hy_cov.1 v
          by_cases hyu2 : y u = 2
          · left; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hau, hyu2⟩, huH⟩)
          · have hyv2 : y v = 2 := by omega
            right; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hav, hyv2⟩, hvH⟩)
    have hj_le : j ≤ ∑ v ∈ O ∩ H, a v := by
      have h1 : j ≤ ∑ v ∈ CH, a v :=
        Finset.inf'_le (f := fun C => ∑ v ∈ C, a v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCH_cov⟩)
      have h2 : ∑ v ∈ CH, a v ≤ (∑ v ∈ O ∩ H, a v) + ∑ v ∈ H.filter (fun w => a w = 0), a v := by
        dsimp only [CH]
        have := Finset.sum_union_inter (s₁ := O ∩ H) (s₂ := H.filter (fun w => a w = 0)) (f := a); omega
      have h3 : ∑ v ∈ H.filter (fun w => a w = 0), a v = 0 :=
        Finset.sum_eq_zero fun v hv => (Finset.mem_filter.mp hv).2
      omega
    -- Lower bound: fOZ restricted to (O ∩ H) × Z gives an integral edge packing of size ∑_{O ∩ H} a in G[H]!
    let fH : Fin n → Fin n → ℕ := fun u v => if u ∈ O ∩ H ∧ v ∈ Z then μ u v else 0
    have hfH_adj : ∀ u v, 0 < fH u v → u ∈ O ∩ H ∧ v ∈ Z ∧ G.Adj u v := fun u v h => by
      simp only [fH] at h; split_ifs at h with hc; exact ⟨hc.1, hc.2, hμ.1 u v h⟩; omega
    have hfH_tot : ∑ u ∈ O ∩ H, ∑ v ∈ Z, fH u v = ∑ u ∈ O ∩ H, a u :=
      Finset.sum_congr rfl fun u hu => by
        rw [← hfOZ_row u (Finset.mem_inter.mp hu).1]
        exact Finset.sum_congr rfl fun v hv => by simp [fH, fOZ, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2, hv]
    have hj_ge : ∑ v ∈ O ∩ H, a v ≤ j := by
      rw [← isSymbolic_iff_le_tauVal]
      obtain ⟨eH, heH_adj, heH_c1, heH_c2⟩ := edges_of_bipartite_flow G (O ∩ H) Z fH hfH_adj
      generalize htotH : (∑ u ∈ O ∩ H, ∑ v ∈ Z, fH u v) = M at eH heH_adj heH_c1 heH_c2
      have hMeq : M = ∑ u ∈ O ∩ H, a u := htotH.symm.trans hfH_tot
      subst hMeq
      refine isSymbolic_of_ordinary ⟨eH, fun s => ⟨(Finset.mem_inter.mp (heH_adj s).1).2, hZ_sub_H (heH_adj s).2.1, (heH_adj s).2.2⟩, fun w => ?_⟩
      have hsum1 : ∑ s : Fin (∑ v ∈ O ∩ H, a v), (if (eH s).1 = w then 1 else 0) =
          (Finset.univ.filter (fun s => (eH s).1 = w)).card := by simp [Finset.sum_boole]
      have hsum2 : ∑ s : Fin (∑ v ∈ O ∩ H, a v), (if (eH s).2 = w then 1 else 0) =
          (Finset.univ.filter (fun s => (eH s).2 = w)).card := by simp [Finset.sum_boole]
      rw [Finset.sum_add_distrib, hsum1, hsum2]
      by_cases hwO : w ∈ O ∩ H
      · have hwnZ : w ∉ Z := fun hwZ => by
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp hwO).1).2.2
          have := (Finset.mem_filter.mp hwZ).2.2; omega
        have h2 : (Finset.univ.filter (fun s => (eH s).2 = w)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s _ heq; exact hwnZ (heq ▸ (heH_adj s).2.1)
        rw [h2, add_zero, heH_c1 w hwO]
        exact le_of_eq (calc ∑ v ∈ Z, fH w v = ∑ v ∈ Z, fOZ w v :=
              Finset.sum_congr rfl fun v hv => by simp [fH, fOZ, (Finset.mem_inter.mp hwO).1, (Finset.mem_inter.mp hwO).2, hv]
          _ = a w := hfOZ_row w (Finset.mem_inter.mp hwO).1)
      · have h1 : (Finset.univ.filter (fun s => (eH s).1 = w)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s _ heq; exact hwO (heq ▸ (heH_adj s).1)
        rw [h1, zero_add]
        by_cases hwZ : w ∈ Z
        · rw [heH_c2 w hwZ]
          calc ∑ u ∈ O ∩ H, fH u w ≤ ∑ u ∈ O, fOZ u w := by
                calc ∑ u ∈ O ∩ H, fH u w = ∑ u ∈ O ∩ H, fOZ u w :=
                      Finset.sum_congr rfl fun u hu => by simp [fH, fOZ, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2, hwZ]
                  _ ≤ ∑ u ∈ O, fOZ u w := Finset.sum_le_sum_of_subset Finset.inter_subset_left
            _ ≤ a w := hfOZ_col w hwZ
        · have h2 : (Finset.univ.filter (fun s => (eH s).2 = w)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro s _ heq; exact hwZ (heq ▸ (heH_adj s).2.1)
          rw [h2]; exact Nat.zero_le _
    omega
  -- 1. qVal G a = b + 2 * (d + j)
  have hq_eq : qVal G a = b + 2 * (d + j) := by
    rw [← hy_cost, hj_eq, ← hO_split]
    have hdisj_BO : Disjoint B O := by
      rw [Finset.disjoint_left]; intro v hvB hvO
      have := (hy1 v).mpr hvB; have := (Finset.mem_filter.mp hvO).2.2; omega
    have hcost_BO : hcCost a y = ∑ v ∈ B ∪ O, a v * y v := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot => ?_
      by_cases hav : a v = 0
      · simp [hav]
      · have hyne1 : y v ≠ 1 := fun h => hvnot (Finset.mem_union_left _ ((hy1 v).mp h))
        have hyne2 : y v ≠ 2 := fun h => hvnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hav, h⟩))
        have hle2 := hy_cov.1 v
        have hy0v : y v = 0 := by omega
        simp [hy0v]
    rw [hcost_BO, Finset.sum_union hdisj_BO]
    have h1 : ∑ v ∈ B, a v * y v = b := Finset.sum_congr rfl fun v hv => by rw [(hy1 v).mpr hv, mul_one]
    have h2 : ∑ v ∈ O, a v * y v = 2 * ∑ v ∈ O, a v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2.2, mul_comm]
    rw [h1, h2]
  -- 2. nuVal G a = nuVal (indGraph G B) a + d + j
  have hnu_eq : nuVal G a = nuVal (indGraph G B) a + d + j := by
    have hle1 : nuVal G a ≤ nuVal (indGraph G B) a + d + j := by
      have hord := (isOrdinary_iff_le_nuVal G (nuVal G a) a).mpr le_rfl
      obtain ⟨edges, hadj, hcap⟩ := hord
      let E_B : Finset (Fin (nuVal G a)) := Finset.univ.filter (fun t => (edges t).1 ∈ B ∧ (edges t).2 ∈ B)
      let E_out : Finset (Fin (nuVal G a)) := Finset.univ \ E_B
      -- Every edge in E_out touches O (since both endpoints have a > 0 and can't both be in B, so at least one has y = 2 -> in O)!
      have htouch_O : ∀ t ∈ E_out, (edges t).1 ∈ O ∨ (edges t).2 ∈ O := by
        intro t ht
        have hnotB := (Finset.mem_sdiff.mp ht).2
        simp only [E_B, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotB
        have ha1 : 0 < a (edges t).1 := by
          have h1 := hcap (edges t).1
          have h2 := Finset.single_le_sum (f := fun s : Fin (nuVal G a) =>
            ((if (edges s).1 = (edges t).1 then 1 else 0) + (if (edges s).2 = (edges t).1 then 1 else 0) : ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
          simp at h2; omega
        have ha2 : 0 < a (edges t).2 := by
          have h1 := hcap (edges t).2
          have h2 := Finset.single_le_sum (f := fun s : Fin (nuVal G a) =>
            ((if (edges s).1 = (edges t).2 then 1 else 0) + (if (edges s).2 = (edges t).2 then 1 else 0) : ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
          simp at h2; omega
        have hge := hy_cov.2 (edges t).1 (edges t).2 (hadj t)
        have hl1 := hy_cov.1 (edges t).1; have hl2 := hy_cov.1 (edges t).2
        by_cases hy1' : y (edges t).1 = 2
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, hy1'⟩
        · by_cases hy2' : y (edges t).2 = 2
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, hy2'⟩
          · exfalso
            have h1 : y (edges t).1 = 1 := by omega
            have h2 : y (edges t).2 = 1 := by omega
            exact hnotB ((hy1 _).mp h1) ((hy1 _).mp h2)
      have hEB_le : E_B.card ≤ nuVal (indGraph G B) a := by
        rw [← isOrdinary_iff_le_nuVal]
        let eqB : Fin E_B.card ≃ {t : Fin (nuVal G a) // t ∈ E_B} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe E_B)).symm
        refine ⟨fun s => edges (eqB s).1, fun s => ?_, fun u => ?_⟩
        · have hmem := (Finset.mem_filter.mp (eqB s).2).2
          exact ⟨hmem.1, hmem.2, hadj _⟩
        · let emb : Fin E_B.card ↪ Fin (nuVal G a) :=
            ⟨fun s => (eqB s).1, fun s₁ s₂ h => eqB.injective (Subtype.ext h)⟩
          have hmap := Finset.sum_map (s := (Finset.univ : Finset (Fin E_B.card))) emb
            (fun t => ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ))
          calc ∑ s : Fin E_B.card, ((if (edges (eqB s).1).1 = u then 1 else 0) + (if (edges (eqB s).1).2 = u then 1 else 0) : ℕ)
              = ∑ t ∈ Finset.univ.map emb, ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) := hmap.symm
            _ ≤ ∑ t : Fin (nuVal G a), ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ ≤ a u := hcap u
      have hEout_le : E_out.card ≤ d + j := by
        rw [hj_eq, ← hO_split]
        calc E_out.card = ∑ _t ∈ E_out, 1 := by simp
          _ ≤ ∑ t ∈ E_out, ∑ u ∈ O,
                ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) :=
              Finset.sum_le_sum fun t ht => by
                rcases htouch_O t ht with h1 | h2
                · rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq, h1]
                · rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq, h2]
          _ = ∑ u ∈ O, ∑ t ∈ E_out,
                ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) := Finset.sum_comm
          _ ≤ ∑ u ∈ O, ∑ t : Fin (nuVal G a),
                ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ ≤ ∑ u ∈ O, a u := Finset.sum_le_sum fun u _ => hcap u
      have hcard_tot : E_B.card + E_out.card = nuVal G a := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E_B)
        rw [Finset.card_univ, Fintype.card_fin] at this
        change E_out.card + E_B.card = nuVal G a at this; omega
      omega
    have hge1 : nuVal (indGraph G B) a + d + j ≤ nuVal G a := by
      rw [← isOrdinary_iff_le_nuVal]
      have hnuB := (isOrdinary_iff_le_nuVal (indGraph G B) (nuVal (indGraph G B) a) a).mpr le_rfl
      obtain ⟨eB, heB_adj, heB_cap⟩ := hnuB
      obtain ⟨eOZ, heOZ_adj, heOZ_c1, heOZ_c2⟩ := edges_of_bipartite_flow G O Z fOZ hfOZ_adj
      have htot_OZ : ∑ u ∈ O, ∑ v ∈ Z, fOZ u v = d + j := by rw [hfOZ_tot, hO_split, hj_eq]
      let kB := nuVal (indGraph G B) a
      let edges : Fin (kB + (d + j)) → Fin n × Fin n := fun t =>
        if h : t.val < kB then eB ⟨t.val, h⟩ else eOZ ⟨t.val - kB, by omega⟩
      have hres : IsOrdinaryMonomial G (kB + (d + j)) a := by
        refine ⟨edges, fun t => ?_, fun w => ?_⟩
        · simp only [edges]; split_ifs with h
          · exact (heB_adj _).2.2
          · exact (heOZ_adj _).2.2
        · let S1 : Finset (Fin (kB + (d + j))) := Finset.univ.filter (fun t => t.val < kB)
          let S2 : Finset (Fin (kB + (d + j))) := Finset.univ \ S1
          have hun : S1 ∪ S2 = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
          have hdisj : Disjoint S1 S2 := Finset.disjoint_sdiff
          rw [← hun, Finset.sum_union hdisj]
          have hsumB : ∑ t ∈ S1, ((if (edges t).1 = w then 1 else 0) + (if (edges t).2 = w then 1 else 0) : ℕ) =
              ∑ s : Fin kB, ((if (eB s).1 = w then 1 else 0) + (if (eB s).2 = w then 1 else 0) : ℕ) := by
            refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro s _; exact ⟨⟨s.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, Fin.ext rfl⟩
            · intro t ht; simp [edges, dif_pos (Finset.mem_filter.mp ht).2]
          have hsumOZ : ∑ t ∈ S2, ((if (edges t).1 = w then 1 else 0) + (if (edges t).2 = w then 1 else 0) : ℕ) =
              ∑ s : Fin (∑ u ∈ O, ∑ v ∈ Z, fOZ u v),
                ((if (eOZ s).1 = w then 1 else 0) + (if (eOZ s).2 = w then 1 else 0) : ℕ) := by
            refine Finset.sum_bij (fun t ht => ⟨t.val - kB, by
              have := (Finset.mem_sdiff.mp ht).2; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro t₁ ht1 t₂ ht2 h
              have h1 := (Finset.mem_sdiff.mp ht1).2; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at h1
              have h2 := (Finset.mem_sdiff.mp ht2).2; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            · intro s _
              exact ⟨⟨kB + s.val, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S1]⟩, Fin.ext (by simp)⟩
            · intro t ht
              have hnot : ¬ t.val < kB := by have := (Finset.mem_sdiff.mp ht).2; simpa [S1] using this
              simp [edges, dif_neg hnot]
          rw [hsumB, hsumOZ]
          by_cases hwB : w ∈ B
          · have hwnO : w ∉ O := fun h => by have := (hy1 w).mpr hwB; have := (Finset.mem_filter.mp h).2.2; omega
            have hwnZ : w ∉ Z := fun h => by have := (hy1 w).mpr hwB; have := (Finset.mem_filter.mp h).2.2; omega
            have hOZ0 : ∑ s : Fin (∑ u ∈ O, ∑ v ∈ Z, fOZ u v),
                ((if (eOZ s).1 = w then 1 else 0) + (if (eOZ s).2 = w then 1 else 0) : ℕ) = 0 :=
              Finset.sum_eq_zero fun s _ => by
                have h1 : (eOZ s).1 ≠ w := fun h => hwnO (h ▸ (heOZ_adj s).1)
                have h2 : (eOZ s).2 ≠ w := fun h => hwnZ (h ▸ (heOZ_adj s).2.1)
                simp [h1, h2]
            rw [hOZ0, add_zero]; exact heB_cap w
          · have hB0 : ∑ s : Fin kB, ((if (eB s).1 = w then 1 else 0) + (if (eB s).2 = w then 1 else 0) : ℕ) = 0 :=
              Finset.sum_eq_zero fun s _ => by
                have h1 : (eB s).1 ≠ w := fun h => hwB (h ▸ (heB_adj s).1)
                have h2 : (eB s).2 ≠ w := fun h => hwB (h ▸ (heB_adj s).2.1)
                simp [h1, h2]
            rw [hB0, zero_add, Finset.sum_add_distrib]
            have hc1 : ∑ s : Fin (∑ u ∈ O, ∑ v ∈ Z, fOZ u v), (if (eOZ s).1 = w then 1 else 0) =
                (Finset.univ.filter (fun s => (eOZ s).1 = w)).card := by simp [Finset.sum_boole]
            have hc2 : ∑ s : Fin (∑ u ∈ O, ∑ v ∈ Z, fOZ u v), (if (eOZ s).2 = w then 1 else 0) =
                (Finset.univ.filter (fun s => (eOZ s).2 = w)).card := by simp [Finset.sum_boole]
            rw [hc1, hc2]
            by_cases hwO : w ∈ O
            · have hwnZ : w ∉ Z := fun h => by
                have := (Finset.mem_filter.mp hwO).2.2; have := (Finset.mem_filter.mp h).2.2; omega
              have hz2 : (Finset.univ.filter (fun s => (eOZ s).2 = w)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro s _ h; exact hwnZ (h ▸ (heOZ_adj s).2.1)
              rw [hz2, add_zero, heOZ_c1 w hwO, hfOZ_row w hwO]
            · have hz1 : (Finset.univ.filter (fun s => (eOZ s).1 = w)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro s _ h; exact hwO (h ▸ (heOZ_adj s).1)
              rw [hz1, zero_add]
              by_cases hwZ : w ∈ Z
              · rw [heOZ_c2 w hwZ]; exact hfOZ_col w hwZ
              · have hz2 : (Finset.univ.filter (fun s => (eOZ s).2 = w)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro s _ h; exact hwZ (h ▸ (heOZ_adj s).2.1)
                rw [hz2]; exact Nat.zero_le _
      simpa [kB, add_assoc] using hres
    omega
  -- 3. tauVal G a = tauVal (indGraph G B) a + d + j
  have htau_eq : tauVal G a = tauVal (indGraph G B) a + d + j := by
    have hle1 : tauVal G a ≤ tauVal (indGraph G B) a + d + j := by
      let CoversB := Finset.univ.filter (fun C : Finset (Fin n) => ∀ u v, (indGraph G B).Adj u v → u ∈ C ∨ v ∈ C)
      have hneB : CoversB.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => Or.inl (Finset.mem_univ _)⟩⟩
      obtain ⟨CB, hCB, hCBeq⟩ := Finset.exists_mem_eq_inf' hneB (fun C => ∑ u ∈ C, a u)
      let C : Finset (Fin n) := (CB ∩ B) ∪ O ∪ Finset.univ.filter (fun w => a w = 0)
      have hC_cov : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := by
        intro u v huv
        by_cases hau : a u = 0
        · left; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩)
        · by_cases hav : a v = 0
          · right; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩)
          · by_cases hyu2 : y u = 2
            · left; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hau, hyu2⟩))
            · by_cases hyv2 : y v = 2
              · right; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hav, hyv2⟩))
              · have hge := hy_cov.2 u v huv; have h1u := hy_cov.1 u; have h1v := hy_cov.1 v
                have huB : u ∈ B := (hy1 u).mp (by omega)
                have hvB : v ∈ B := (hy1 v).mp (by omega)
                rcases (Finset.mem_filter.mp hCB).2 u v ⟨huB, hvB, huv⟩ with hu | hv
                · left; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huB⟩))
                · right; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvB⟩))
      have h1 : tauVal G a ≤ ∑ w ∈ C, a w :=
        Finset.inf'_le (f := fun C => ∑ w ∈ C, a w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_cov⟩)
      have hsum_un : ∀ A₁ A₂ : Finset (Fin n), ∑ w ∈ A₁ ∪ A₂, a w ≤ ∑ w ∈ A₁, a w + ∑ w ∈ A₂, a w := fun A₁ A₂ => by
        have := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := a); omega
      have h0 : ∑ w ∈ Finset.univ.filter (fun w => a w = 0), a w = 0 :=
        Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp hw).2
      have h2 : ∑ w ∈ CB ∩ B, a w ≤ tauVal (indGraph G B) a := by
        change ∑ w ∈ CB ∩ B, a w ≤ CoversB.inf' hneB (fun C => ∑ u ∈ C, a u)
        rw [hCBeq]; exact Finset.sum_le_sum_of_subset Finset.inter_subset_left
      have h3 : ∑ w ∈ C, a w ≤ (∑ w ∈ CB ∩ B, a w) + (∑ w ∈ O, a w) + ∑ w ∈ Finset.univ.filter (fun w => a w = 0), a w :=
        le_trans (hsum_un _ _) (Nat.add_le_add_right (hsum_un _ _) _)
      omega
    have hge1 : tauVal (indGraph G B) a + d + j ≤ tauVal G a := by
      rw [← isSymbolic_iff_le_tauVal]
      intro C hC
      have hCB : tauVal (indGraph G B) a ≤ ∑ w ∈ C ∩ B, a w := by
        have hcov : ∀ u v, (indGraph G B).Adj u v → u ∈ C ∩ B ∨ v ∈ C ∩ B := fun u v huv => by
          rcases hC u v huv.2.2 with hu | hv
          · left; exact Finset.mem_inter.mpr ⟨hu, huv.1⟩
          · right; exact Finset.mem_inter.mpr ⟨hv, huv.2.1⟩
        exact Finset.inf'_le (f := fun C => ∑ w ∈ C, a w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩)
      -- Every edge of fOZ has both endpoints in O ∪ Z ⊆ univ \ B, so C \ B pays ≥ d + j!
      have hCOZ : d + j ≤ ∑ w ∈ C \ B, a w := by
        rw [hj_eq, ← hO_split, ← hfOZ_tot]
        have hdisj_OZ : Disjoint O Z := by
          rw [Finset.disjoint_left]; intro w hwO hwZ
          have := (Finset.mem_filter.mp hwO).2.2; have := (Finset.mem_filter.mp hwZ).2.2; omega
        have hOZ_notB : ∀ w ∈ O ∪ Z, w ∉ B := fun w hw hwB => by
          have hyw := (hy1 w).mpr hwB
          rcases Finset.mem_union.mp hw with hO | hZ
          · have := (Finset.mem_filter.mp hO).2.2; omega
          · have := (Finset.mem_filter.mp hZ).2.2; omega
        have h1 : ∑ u ∈ O, ∑ v ∈ Z, fOZ u v ≤
            ∑ u ∈ O, ∑ v ∈ Z, ((if u ∈ C then 1 else 0) + (if v ∈ C then 1 else 0)) * fOZ u v :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
            by_cases h0 : fOZ u v = 0
            · simp [h0]
            · rcases hC u v (hfOZ_adj u v (Nat.pos_of_ne_zero h0)).2.2 with hu | hv
              · simp [hu]; exact Nat.le_mul_of_pos_left _ (by omega)
              · simp [hv]; exact Nat.le_mul_of_pos_left _ (by omega)
        have h2 : ∑ u ∈ O, ∑ v ∈ Z, ((if u ∈ C then 1 else 0) + (if v ∈ C then 1 else 0)) * fOZ u v ≤
            (∑ u ∈ C ∩ O, a u) + (∑ v ∈ C ∩ Z, a v) := by
          simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          refine Nat.add_le_add ?_ ?_
          · exact le_of_eq (calc ∑ u ∈ O, (if u ∈ C then 1 else 0) * ∑ v ∈ Z, fOZ u v
                = ∑ u ∈ O, (if u ∈ C then a u else 0) :=
                  Finset.sum_congr rfl fun u hu => by rw [hfOZ_row u hu]; split_ifs <;> simp
              _ = ∑ u ∈ C ∩ O, a u := by
                  rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext u; simp [and_comm])
          · rw [Finset.sum_comm]
            calc ∑ v ∈ Z, ∑ u ∈ O, (if v ∈ C then 1 else 0) * fOZ u v
                = ∑ v ∈ Z, (if v ∈ C then 1 else 0) * ∑ u ∈ O, fOZ u v :=
                  Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
              _ ≤ ∑ v ∈ Z, (if v ∈ C then a v else 0) :=
                  Finset.sum_le_sum fun v hv => by split_ifs; simpa using hfOZ_col v hv; simp
              _ = ∑ v ∈ C ∩ Z, a v := by
                  rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp [and_comm]
        have hdisj_COZ : Disjoint (C ∩ O) (C ∩ Z) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_OZ
        have hsub_sdiff : (C ∩ O) ∪ (C ∩ Z) ⊆ C \ B := by
          intro w hw
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h1).1, hOZ_notB w (Finset.mem_union_left _ (Finset.mem_inter.mp h1).2)⟩
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h2).1, hOZ_notB w (Finset.mem_union_right _ (Finset.mem_inter.mp h2).2)⟩
        have h3 : (∑ u ∈ C ∩ O, a u) + (∑ v ∈ C ∩ Z, a v) ≤ ∑ w ∈ C \ B, a w := by
          rw [← Finset.sum_union hdisj_COZ]; exact Finset.sum_le_sum_of_subset hsub_sdiff
        omega
      have hsplitC : (∑ w ∈ C ∩ B, a w) + (∑ w ∈ C \ B, a w) = ∑ w ∈ C, a w := by
        have hdisjC : Disjoint (C ∩ B) (C \ B) := Finset.disjoint_left.mpr fun w h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        rw [← Finset.sum_union hdisjC]
        congr 1; ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      omega
    omega
  -- 4. μB on B × B saturating B
  have hμB_ex : ∃ μB : Fin n → Fin n → ℕ,
      (∀ u v, 0 < μB u v → u ∈ B ∧ v ∈ B ∧ G.Adj u v) ∧
      (∀ u ∈ B, ∑ v ∈ B, μB u v = a u) ∧
      (∀ v ∈ B, ∑ u ∈ B, μB u v = a v) := by
    let μB : Fin n → Fin n → ℕ := fun u v => if u ∈ B ∧ v ∈ B then μ u v else 0
    refine ⟨μB, fun u v h => by simp only [μB] at h; split_ifs at h with hc; exact ⟨hc.1, hc.2, hμ.1 u v h⟩; omega, ?_, ?_⟩
    · intro u huB
      have hyu : 0 < y u := by rw [(hy1 u).mpr huB]; omega
      rw [← (hcs_v u hyu).1]
      calc ∑ v ∈ B, μB u v = ∑ v ∈ B, μ u v := Finset.sum_congr rfl fun v hv => by simp [μB, huB, hv]
        _ = ∑ v : Fin n, μ u v := Finset.sum_subset (Finset.subset_univ _) fun v _ hnot => by
              by_contra hne; exact hnot (hμ_BB u huB v (Nat.pos_of_ne_zero hne))
    · intro v hvB
      have hyv : 0 < y v := by rw [(hy1 v).mpr hvB]; omega
      rw [← (hcs_v v hyv).2]
      calc ∑ u ∈ B, μB u v = ∑ u ∈ B, μ u v := Finset.sum_congr rfl fun u hu => by simp [μB, hu, hvB]
        _ = ∑ u : Fin n, μ u v := Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => by
              by_contra hne; exact hnot (hμ_BB' v hvB u (Nat.pos_of_ne_zero hne))
  -- 5. Uniqueness of all-1 half-cover on G[B]
  have hB_uniq : ∀ yB : Fin n → ℕ, IsHalfCover (indGraph G B) yB →
      (∑ v ∈ B, a v * yB v) ≤ b → ∀ v ∈ B, yB v = 1 := by
    intro yB hyB hcostB v hvB
    let yext : Fin n → ℕ := fun w => if w ∈ B then yB w else y w
    have hyext_cov : IsHalfCover G yext := by
      refine ⟨fun w => by simp only [yext]; split_ifs; exact hyB.1 w; exact hy_cov.1 w, fun u w huw => ?_⟩
      simp only [yext]
      by_cases huB : u ∈ B
      · by_cases hwB : w ∈ B
        · simp only [huB, hwB, ↓reduceIte]; exact hyB.2 u w ⟨huB, hwB, huw⟩
        · have hyu : y u = 1 := (hy1 u).mpr huB
          have hyw_ne1 : y w ≠ 1 := fun h => hwB ((hy1 w).mp h)
          have hge := hy_cov.2 u w huw; have hlw := hy_cov.1 w
          simp only [huB, hwB, ↓reduceIte]; omega
      · by_cases hwB : w ∈ B
        · have hyw : y w = 1 := (hy1 w).mpr hwB
          have hyu_ne1 : y u ≠ 1 := fun h => huB ((hy1 u).mp h)
          have hge := hy_cov.2 u w huw; have hlu := hy_cov.1 u
          simp only [huB, hwB, ↓reduceIte]; omega
        · simp only [huB, hwB, ↓reduceIte]; exact hy_cov.2 u w huw
    have hyext_cost : hcCost a yext ≤ qVal G a := by
      rw [← hy_cost]
      have hsplit : ∀ f : Fin n → ℕ, hcCost a f = (∑ w ∈ B, a w * f w) + ∑ w ∈ Finset.univ \ B, a w * f w := fun f => by
        rw [hcCost, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
      rw [hsplit yext, hsplit y]
      have h1 : ∑ w ∈ B, a w * yext w = ∑ w ∈ B, a w * yB w :=
        Finset.sum_congr rfl fun w hw => by simp [yext, hw]
      have h2 : ∑ w ∈ Finset.univ \ B, a w * yext w = ∑ w ∈ Finset.univ \ B, a w * y w :=
        Finset.sum_congr rfl fun w hw => by simp [yext, (Finset.mem_sdiff.mp hw).2]
      have h3 : ∑ w ∈ B, a w * y w = b := Finset.sum_congr rfl fun w hw => by rw [(hy1 w).mpr hw, mul_one]
      rw [h1, h2, h3]; omega
    have hopt : hcCost a yext = qVal G a := le_antisymm hyext_cost (qVal_le G a hyext_cov)
    have hv1 := (Finset.mem_filter.mp hvB).2.2 yext hyext_cov hopt
    simpa [yext, hvB] using hv1
  -- 6. Extracting j edges in G[H] and d edges from tList i ∈ T to H from fOZ!
  have hpack_TH : ∀ (tList : Fin d → Fin n),
      (∀ i, tList i ∈ T) →
      (∀ t ∈ T, (Finset.univ.filter (fun i => tList i = t)).card = a t) →
      ∃ (hEdges : Fin j → Fin n × Fin n) (pts : Fin d → Fin n),
        (∀ s, (indGraph G H).Adj (hEdges s).1 (hEdges s).2) ∧
        (∀ i, pts i ∈ H ∧ G.Adj (tList i) (pts i)) ∧
        ∀ w ∈ H, (∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 w) + (∑ i : Fin d, eVec (pts i) w) ≤ a w := by
    intro tList htList hcard_t
    obtain ⟨eOZ, heOZ_adj, heOZ_c1, heOZ_c2⟩ := edges_of_bipartite_flow G O Z fOZ hfOZ_adj
    let tot := ∑ u ∈ O, ∑ v ∈ Z, fOZ u v
    have htot_eq : tot = d + j := by dsimp only [tot]; rw [hfOZ_tot, hO_split, hj_eq]
    let ST : Finset (Fin tot) := Finset.univ.filter (fun s => (eOZ s).1 ∈ T)
    let SH : Finset (Fin tot) := Finset.univ \ ST
    have hSH_inH : ∀ s ∈ SH, (eOZ s).1 ∈ H := by
      intro s hs
      have hnotT : (eOZ s).1 ∉ T := by have := (Finset.mem_sdiff.mp hs).2; simpa [ST] using this
      exact (Finset.mem_union.mp (hO_sub_TH (heOZ_adj s).1)).resolve_left hnotT
    have hST_card : ST.card = d := by
      have hpart : ST.card = ∑ t ∈ O ∩ T, (Finset.univ.filter (fun s : Fin tot => (eOZ s).1 = t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext s
          simp only [ST, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_inter]
          exact ⟨fun hT => ⟨(eOZ s).1, ⟨(heOZ_adj s).1, hT⟩, rfl⟩, fun ⟨_, ⟨_, hT⟩, heq⟩ => heq ▸ hT⟩
        · intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro s h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      calc ∑ t ∈ O ∩ T, (Finset.univ.filter (fun s : Fin tot => (eOZ s).1 = t)).card
          = ∑ t ∈ O ∩ T, a t := Finset.sum_congr rfl fun t ht => by
              rw [heOZ_c1 t (Finset.mem_inter.mp ht).1, hfOZ_row t (Finset.mem_inter.mp ht).1]
        _ = d := hO_inter_T
    have hSH_card : SH.card = j := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ST)
      rw [Finset.card_univ, Fintype.card_fin] at this
      change SH.card + ST.card = tot at this; omega
    -- Build fiberwise bijection φ : Fin d ≃ {s : Fin tot // s ∈ ST} preserving (eOZ (φ i)).1 = tList i!
    have hfiber_card : ∀ t ∈ T,
        (Finset.univ.filter (fun i : Fin d => tList i = t)).card =
        (Finset.univ.filter (fun s : Fin tot => (eOZ s).1 = t)).card := by
      intro t ht
      rw [hcard_t t ht]
      by_cases hat : a t = 0
      · rw [hat]; symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ heq
        have := (Finset.mem_filter.mp (heq ▸ (heOZ_adj s).1)).2.1; omega
      · have htO : t ∈ O := hT_pos_O t ht (Nat.pos_of_ne_zero hat)
        rw [heOZ_c1 t htO, hfOZ_row t htO]
    have hbij_fiber : ∀ t ∈ T,
        Nonempty ({i : Fin d // tList i = t} ≃ {s : Fin tot // (eOZ s).1 = t}) := by
      intro t ht
      refine ⟨Fintype.equivOfCardEq ?_⟩
      simp only [Fintype.card_subtype]
      exact hfiber_card t ht
    let fibEq : ∀ t ∈ T, {i : Fin d // tList i = t} ≃ {s : Fin tot // (eOZ s).1 = t} :=
      fun t ht => Classical.choice (hbij_fiber t ht)
    let φ : Fin d → Fin tot := fun i => (fibEq (tList i) (htList i) ⟨i, rfl⟩).1
    have hφ_fst : ∀ i : Fin d, (eOZ (φ i)).1 = tList i := fun i => (fibEq (tList i) (htList i) ⟨i, rfl⟩).2
    have hφ_mem : ∀ i : Fin d, φ i ∈ ST := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ_fst i).symm ▸ htList i⟩
    have hφ_inj : Function.Injective φ := by
      intro i₁ i₂ heq
      have ht_eq : tList i₁ = tList i₂ := by rw [← hφ_fst i₁, ← hφ_fst i₂, heq]
      have hsub : (⟨i₁, rfl⟩ : {i : Fin d // tList i = tList i₁}) = ⟨i₂, ht_eq.symm⟩ := by
        apply (fibEq (tList i₁) (htList i₁)).injective
        apply Subtype.ext
        have h2 : ∀ (t : Fin n) (ht : t ∈ T) (h : tList i₂ = t),
            (fibEq t ht ⟨i₂, h⟩).1 = φ i₂ := by
          intro t ht h; subst h; rfl
        rw [h2 (tList i₁) (htList i₁) ht_eq.symm]; exact heq
      exact congrArg Subtype.val hsub
    let eqH : Fin j ≃ {s : Fin tot // s ∈ SH} := (Fintype.equivFinOfCardEq (by simp [hSH_card])).symm
    let hEdges : Fin j → Fin n × Fin n := fun s => eOZ (eqH s).1
    let pts : Fin d → Fin n := fun i => (eOZ (φ i)).2
    refine ⟨hEdges, pts, fun s => ⟨hSH_inH _ (eqH s).2, hZ_sub_H (heOZ_adj _).2.1, (heOZ_adj _).2.2⟩,
      fun i => ⟨hZ_sub_H (heOZ_adj _).2.1, (hφ_fst i) ▸ (heOZ_adj (φ i)).2.2⟩, fun w hwH => ?_⟩
    -- Check capacity at w ∈ H: every edge of eOZ has 1st endpoint in O and 2nd in Z (disjoint!),
    -- and {eqH s} ⊆ SH and {φ i} ⊆ ST are disjoint subsets of Fin tot!
    have hsum_eH : ∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 w ≤
        ∑ s ∈ SH, ((if (eOZ s).1 = w then 1 else 0) + (if (eOZ s).2 = w then 1 else 0) : ℕ) := by
      rw [← Finset.sum_coe_sort SH, ← Equiv.sum_comp eqH]
      refine Finset.sum_le_sum fun s _ => ?_
      simp only [hEdges, edgeInd]
      have h1 : (if w = (eOZ (eqH s).1).1 then 1 else 0) = (if (eOZ (eqH s).1).1 = w then 1 else 0) := by split_ifs <;> omega
      have h2 : (if w = (eOZ (eqH s).1).2 then 1 else 0) = (if (eOZ (eqH s).1).2 = w then 1 else 0) := by split_ifs <;> omega
      omega
    have hsum_pts : ∑ i : Fin d, eVec (pts i) w ≤
        ∑ s ∈ ST, ((if (eOZ s).1 = w then 1 else 0) + (if (eOZ s).2 = w then 1 else 0) : ℕ) := by
      let emb : Fin d ↪ Fin tot := ⟨φ, hφ_inj⟩
      have hsub : Finset.univ.map emb ⊆ ST := by
        intro s hs; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hs; exact hφ_mem i
      calc ∑ i : Fin d, eVec (pts i) w
          ≤ ∑ i : Fin d, ((if (eOZ (emb i)).1 = w then 1 else 0) + (if (eOZ (emb i)).2 = w then 1 else 0) : ℕ) :=
            Finset.sum_le_sum fun i _ => by simp only [pts, eVec, emb, Function.Embedding.coeFn_mk]; split_ifs <;> omega
        _ = ∑ s ∈ Finset.univ.map emb, ((if (eOZ s).1 = w then 1 else 0) + (if (eOZ s).2 = w then 1 else 0) : ℕ) :=
            (Finset.sum_map Finset.univ emb (fun s => ((if (eOZ s).1 = w then 1 else 0) + (if (eOZ s).2 = w then 1 else 0) : ℕ))).symm
        _ ≤ ∑ s ∈ ST, ((if (eOZ s).1 = w then 1 else 0) + (if (eOZ s).2 = w then 1 else 0) : ℕ) :=
            Finset.sum_le_sum_of_subset hsub
    have htot_w : (∑ s ∈ SH, ((if (eOZ s).1 = w then 1 else 0) + (if (eOZ s).2 = w then 1 else 0) : ℕ)) +
        (∑ s ∈ ST, ((if (eOZ s).1 = w then 1 else 0) + (if (eOZ s).2 = w then 1 else 0) : ℕ)) ≤ a w := by
      have hun : SH ∪ ST = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
      rw [← Finset.sum_union Finset.sdiff_disjoint, hun, Finset.sum_add_distrib]
      have hc1 : ∑ s : Fin tot, (if (eOZ s).1 = w then 1 else 0) = (Finset.univ.filter (fun s => (eOZ s).1 = w)).card := by
        rw [Finset.sum_boole, Nat.cast_id]
      have hc2 : ∑ s : Fin tot, (if (eOZ s).2 = w then 1 else 0) = (Finset.univ.filter (fun s => (eOZ s).2 = w)).card := by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hc1, hc2]
      by_cases hwO : w ∈ O
      · have hwnZ : w ∉ Z := fun h => by have := (Finset.mem_filter.mp hwO).2.2; have := (Finset.mem_filter.mp h).2.2; omega
        have hz2 : (Finset.univ.filter (fun s => (eOZ s).2 = w)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _ h; exact hwnZ (h ▸ (heOZ_adj s).2.1)
        rw [hz2, add_zero, heOZ_c1 w hwO, hfOZ_row w hwO]
      · have hz1 : (Finset.univ.filter (fun s => (eOZ s).1 = w)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _ h; exact hwO (h ▸ (heOZ_adj s).1)
        rw [hz1, zero_add]
        by_cases hwZ : w ∈ Z
        · rw [heOZ_c2 w hwZ]; exact hfOZ_col w hwZ
        · have hz2 : (Finset.univ.filter (fun s => (eOZ s).2 = w)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _ h; exact hwZ (h ▸ (heOZ_adj s).2.1)
          rw [hz2]; exact Nat.zero_le _
    omega
  exact ⟨hq_eq, hnu_eq, htau_eq, hμB_ex, hB_uniq, hpack_TH⟩

/-! Lemma 3.3: Monotonicity of (q(a), b(a)) and stability of (B(a), a|_{N[B]}) -/

private lemma lemma_3_3_step {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n) (v : Fin n) :
    let a' := addVec a (eVec v)
    (qVal G a ≤ qVal G a') ∧
    (qVal G a' = qVal G a →
      Bset G a ⊆ Bset G a' ∧ v ∉ NClosed G (Bset G a) ∧
      (∑ u ∈ Bset G a, a u) ≤ ∑ u ∈ Bset G a', a' u) ∧
    (qVal G a' = qVal G a → (∑ u ∈ Bset G a', a' u) = (∑ u ∈ Bset G a, a u) →
      Bset G a' = Bset G a ∧ ∀ w ∈ NClosed G (Bset G a), a' w = a w) := by
  classical
  intro a'
  have hcost_step : ∀ y : Fin n → ℕ, hcCost a' y = hcCost a y + y v := fun y => by
    have h1 : ∑ w : Fin n, a' w * y w = ∑ w : Fin n, (a w * y w + eVec v w * y w) :=
      Finset.sum_congr rfl fun w _ => by simp only [a', addVec, add_mul]
    rw [hcCost, hcCost, h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single v]
    · simp [eVec]
    · intro w _ hne; simp [eVec, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq_le : qVal G a ≤ qVal G a' := by
    obtain ⟨y', hy', hcy'⟩ := exists_opt_halfCover G a'
    have hle := qVal_le G a hy'
    rw [hcost_step] at hcy'; omega
  have hsame_q : qVal G a' = qVal G a →
      Bset G a ⊆ Bset G a' ∧ v ∉ NClosed G (Bset G a) ∧
      (∑ u ∈ Bset G a, a u) ≤ ∑ u ∈ Bset G a', a' u := by
    intro hqeq
    have hopt_imp : ∀ y : Fin n → ℕ, IsHalfCover G y → hcCost a' y = qVal G a' →
        hcCost a y = qVal G a ∧ y v = 0 := by
      intro y hy hcy
      have hle := qVal_le G a hy
      rw [hcost_step] at hcy; omega
    have hB_sub : Bset G a ⊆ Bset G a' := by
      intro u huB
      have ⟨hau, hall⟩ := (Finset.mem_filter.mp huB).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a', addVec]; omega, fun y hy hcy => ?_⟩
      exact hall y hy (hopt_imp y hy hcy).1
    have hv_notNB : v ∉ NClosed G (Bset G a) := by
      obtain ⟨y', hy', hcy'⟩ := exists_opt_halfCover G a'
      have ⟨hc_a, hyv0⟩ := hopt_imp y' hy' hcy'
      intro hvNB
      rcases (Finset.mem_filter.mp hvNB).2 with hvB | ⟨u, huB, huv⟩
      · have := (Finset.mem_filter.mp hvB).2.2 y' hy' hc_a; omega
      · have hyu := (Finset.mem_filter.mp huB).2.2 y' hy' hc_a
        have := hy'.2 u v huv; omega
    have hb_le : (∑ u ∈ Bset G a, a u) ≤ ∑ u ∈ Bset G a', a' u := by
      calc ∑ u ∈ Bset G a, a u ≤ ∑ u ∈ Bset G a, a' u :=
            Finset.sum_le_sum fun u _ => by simp [a', addVec]
        _ ≤ ∑ u ∈ Bset G a', a' u := Finset.sum_le_sum_of_subset hB_sub
    exact ⟨hB_sub, hv_notNB, hb_le⟩
  refine ⟨hq_le, hsame_q, fun hqeq hbeq => ?_⟩
  have ⟨hB_sub, hv_notNB, _⟩ := hsame_q hqeq
  have hB_eq : Bset G a' = Bset G a := by
    by_contra hne
    have hssub : Bset G a ⊂ Bset G a' := Finset.ssubset_iff_subset_ne.mpr ⟨hB_sub, Ne.symm hne⟩
    obtain ⟨w, hw', hwn⟩ := Finset.exists_of_ssubset hssub
    have haw' : 0 < a' w := (Finset.mem_filter.mp hw').2.1
    have hsum_lt : ∑ u ∈ Bset G a, a' u < ∑ u ∈ Bset G a', a' u := by
      have h1 : (∑ u ∈ Bset G a, a' u) + (∑ u ∈ Bset G a' \ Bset G a, a' u) = ∑ u ∈ Bset G a', a' u := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB_sub]
      have h2 := Finset.single_le_sum (f := a') (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hw', hwn⟩)
      omega
    have hle1 : ∑ u ∈ Bset G a, a u ≤ ∑ u ∈ Bset G a, a' u :=
      Finset.sum_le_sum fun u _ => by simp [a', addVec]
    omega
  refine ⟨hB_eq, fun w hwNB => ?_⟩
  have hwv : w ≠ v := fun h => hv_notNB (h ▸ hwNB)
  simp [a', addVec, eVec, hwv]

private lemma lemma_3_3_leVec {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (δ : ℕ) (a b : Exponent n), leVec a b → (∑ w : Fin n, b w) - (∑ w : Fin n, a w) = δ →
      (qVal G a ≤ qVal G b) ∧
      (qVal G b = qVal G a → (∑ u ∈ Bset G a, a u) ≤ ∑ u ∈ Bset G b, b u) ∧
      (qVal G b = qVal G a → (∑ u ∈ Bset G b, b u) = (∑ u ∈ Bset G a, a u) →
        Bset G b = Bset G a ∧ ∀ w ∈ NClosed G (Bset G a), b w = a w) := by
  intro δ
  induction δ with
  | zero =>
    intro a b hab hdiff
    have heq : a = b := by
      funext w; by_contra hne
      have hlt : a w < b w := lt_of_le_of_ne (hab w) hne
      have hsum := Finset.sum_lt_sum (fun x _ => hab x) ⟨w, Finset.mem_univ _, hlt⟩
      omega
    subst heq; exact ⟨le_rfl, fun _ => le_rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩
  | succ δ ih =>
    intro a b hab hdiff
    have hne : ∃ v : Fin n, a v < b v := by
      by_contra hall; push Not at hall
      have hsum : ∑ w : Fin n, b w ≤ ∑ w : Fin n, a w := Finset.sum_le_sum fun w _ => hall w
      omega
    obtain ⟨v, hv⟩ := hne
    let a' := addVec a (eVec v)
    have ha'b : leVec a' b := fun w => by by_cases h : w = v <;> simp [a', addVec, eVec, h]; omega; exact hab w
    have hsum_a' : ∑ w : Fin n, a' w = (∑ w : Fin n, a w) + 1 := by
      simp only [a', addVec, Finset.sum_add_distrib, eVec, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdiff' : (∑ w : Fin n, b w) - (∑ w : Fin n, a' w) = δ := by omega
    have ⟨hq1, hb1, hst1⟩ := lemma_3_3_step G a v
    have ⟨hq2, hb2, hst2⟩ := ih a' b ha'b hdiff'
    dsimp only [a'] at hq2 hb2 hst2
    refine ⟨le_trans hq1 hq2, fun hq => ?_, fun hq hb => ?_⟩
    · have hq1' : qVal G (addVec a (eVec v)) = qVal G a := by omega
      have hq2' : qVal G b = qVal G (addVec a (eVec v)) := by omega
      exact le_trans (hb1 hq1').2.2 (hb2 hq2')
    · have hq1' : qVal G (addVec a (eVec v)) = qVal G a := by omega
      have hq2' : qVal G b = qVal G (addVec a (eVec v)) := by omega
      have hle1 := (hb1 hq1').2.2
      have hle2 := hb2 hq2'
      have hb1' : ∑ u ∈ Bset G (addVec a (eVec v)), addVec a (eVec v) u = ∑ u ∈ Bset G a, a u := by omega
      have hb2' : ∑ u ∈ Bset G b, b u = ∑ u ∈ Bset G (addVec a (eVec v)), addVec a (eVec v) u := by omega
      have ⟨hB1, hN1⟩ := hst1 hq1' hb1'
      have ⟨hB2, hN2⟩ := hst2 hq2' hb2'
      refine ⟨hB2.trans hB1, fun w hw => ?_⟩
      rw [hN2 w (hB1.symm ▸ hw), hN1 w hw]

/-! Lemma 3.4: Exact slice identification with InW -/

private lemma exists_tList {n : ℕ} (T : Finset (Fin n)) (a : Exponent n) :
    ∃ tList : Fin (∑ t ∈ T, a t) → Fin n,
      (∀ i, tList i ∈ T) ∧
      (∀ t ∈ T, (Finset.univ.filter (fun i => tList i = t)).card = a t) := by
  classical
  suffices h : ∀ (S : Finset (Fin n)) (M : ℕ), (∑ t ∈ S, a t) = M →
      ∃ tList : Fin M → Fin n,
        (∀ i, tList i ∈ S) ∧
        (∀ t ∈ S, (Finset.univ.filter (fun i => tList i = t)).card = a t) from h T _ rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro M hM; simp at hM; subst hM
    exact ⟨Fin.elim0, fun i => i.elim0, fun t ht => absurd ht (Finset.notMem_empty _)⟩
  | @insert v S hv ih =>
    intro M hM
    rw [Finset.sum_insert hv] at hM
    obtain ⟨tList', ht', hcard'⟩ := ih (∑ t ∈ S, a t) rfl
    let tList : Fin M → Fin n := fun i =>
      if h : i.val < a v then v else tList' ⟨i.val - a v, by omega⟩
    refine ⟨tList, fun i => ?_, fun t ht => ?_⟩
    · simp only [tList]; split_ifs
      · exact Finset.mem_insert_self v S
      · exact Finset.mem_insert_of_mem (ht' _)
    · rcases Finset.mem_insert.mp ht with rfl | htS
      · have hfilt : Finset.univ.filter (fun i : Fin M => tList i = t) =
            Finset.univ.filter (fun i : Fin M => i.val < a t) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tList]
          split_ifs with h
          · simp [h]
          · constructor
            · intro heq; exact absurd (heq ▸ ht' _) hv
            · intro h'; exact absurd h' h
        rw [hfilt]
        have hbij : (Finset.univ.filter (fun i : Fin M => i.val < a t)).card = a t := by
          conv_rhs => rw [← Fintype.card_fin (a t), ← Finset.card_univ]
          refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
        exact hbij
      · have htv : t ≠ v := fun h => hv (h ▸ htS)
        rw [← hcard' t htS]
        refine Finset.card_bij (fun i hi => ⟨i.val - a v, by
          have := (Finset.mem_filter.mp hi).2
          have hnot : ¬ i.val < a v := by
            intro hlt; simp only [tList, dif_pos hlt] at this; exact htv this.symm
          omega⟩) ?_ ?_ ?_
        · intro i hi
          have heq := (Finset.mem_filter.mp hi).2
          have hnot : ¬ i.val < a v := by
            intro hlt; simp only [tList, dif_pos hlt] at heq; exact htv heq.symm
          simp only [tList, dif_neg hnot] at heq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        · intro i₁ hi1 i₂ hi2 heq
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          have hn1 : ¬ i₁.val < a v := fun h => by simp only [tList, dif_pos h] at h1; exact htv h1.symm
          have hn2 : ¬ i₂.val < a v := fun h => by simp only [tList, dif_pos h] at h2; exact htv h2.symm
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · intro j hj
          refine ⟨⟨a v + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp)⟩
          have hnot : ¬ (a v + j.val) < a v := by omega
          simp only [tList, dif_neg hnot]
          convert (Finset.mem_filter.mp hj).2 using 2
          exact Fin.ext (by simp)

open Classical in
private lemma lemma_3_4_slice {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (a₀ : Exponent n)
    (hdisc₀ : IsSymbolicMonomial G s a₀ ∧ ¬ IsOrdinaryMonomial G s a₀) :
    let B := Bset G a₀
    let NB := NClosed G B
    let T := Tset G B
    let H := Hset G B
    let d := ∑ t ∈ T, a₀ t
    let j := tauVal (indGraph G H) a₀
    ∀ (tList : Fin d → Fin n),
      (∀ i, tList i ∈ T) →
      (∀ t ∈ T, (Finset.univ.filter (fun i => tList i = t)).card = a₀ t) →
      let U : Fin d → Finset (Fin n) := fun i => Finset.univ.filter (fun w => w ∈ H ∧ G.Adj (tList i) w)
      ∀ a : Exponent n,
        (Bset G a = B ∧ (∀ w ∈ NB, a w = a₀ w) ∧ tauVal (indGraph G H) a = j ∧
          IsSymbolicMonomial G s a ∧ ¬ IsOrdinaryMonomial G s a) ↔
        ((∀ w ∈ NB, a w = a₀ w) ∧ InW (indGraph G H) j d U (fun w => if w ∈ NB then 0 else a w)) := by
  classical
  intro B NB T H d j tList htList hcard_t U a
  have ⟨hq0, hnu0, htau0, ⟨μB, hμB_adj, hμB_row, hμB_col⟩, hB_uniq, _⟩ := canonical_decomp G a₀
  let b := ∑ v ∈ B, a₀ v
  have hB_sub_NB : B ⊆ NB := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩
  have hT_sub_NB : T ⊆ NB := Finset.sdiff_subset
  let c : Exponent n := fun w => if w ∈ NB then 0 else a w
  have hc_H : ∀ w ∈ H, c w = a w := fun w hw => by
    dsimp only [c, NB]
    exact if_neg (Finset.mem_sdiff.mp hw).2
  have htauH_eq : tauVal (indGraph G H) c = tauVal (indGraph G H) a := by
    have hcov_eq : ∀ C : Finset (Fin n),
        (∀ u v, (indGraph G H).Adj u v → u ∈ C ∨ v ∈ C) →
        ∃ C', (∀ u v, (indGraph G H).Adj u v → u ∈ C' ∨ v ∈ C') ∧ C' ⊆ C ∧ C' ⊆ H := fun C hC =>
      ⟨C ∩ H, fun u v huv => by
        rcases hC u v huv with hu | hv
        · exact Or.inl (Finset.mem_inter.mpr ⟨hu, huv.1⟩)
        · exact Or.inr (Finset.mem_inter.mpr ⟨hv, huv.2.1⟩), Finset.inter_subset_left, Finset.inter_subset_right⟩
    apply le_antisymm
    · rw [← isSymbolic_iff_le_tauVal]
      intro C hC
      obtain ⟨C', hC', hsubC, hsubH⟩ := hcov_eq C hC
      have hge : tauVal (indGraph G H) c ≤ ∑ w ∈ C', c w :=
        (isSymbolic_iff_le_tauVal (indGraph G H) _ c).mpr le_rfl C' hC'
      calc tauVal (indGraph G H) c ≤ ∑ w ∈ C', c w := hge
        _ = ∑ w ∈ C', a w := Finset.sum_congr rfl fun w hw => hc_H w (hsubH hw)
        _ ≤ ∑ w ∈ C, a w := Finset.sum_le_sum_of_subset hsubC
    · rw [← isSymbolic_iff_le_tauVal]
      intro C hC
      obtain ⟨C', hC', hsubC, hsubH⟩ := hcov_eq C hC
      have hge : tauVal (indGraph G H) a ≤ ∑ w ∈ C', a w :=
        (isSymbolic_iff_le_tauVal (indGraph G H) _ a).mpr le_rfl C' hC'
      calc tauVal (indGraph G H) a ≤ ∑ w ∈ C', a w := hge
        _ = ∑ w ∈ C', c w := Finset.sum_congr rfl fun w hw => (hc_H w (hsubH hw)).symm
        _ ≤ ∑ w ∈ C, c w := Finset.sum_le_sum_of_subset hsubC
  constructor
  · rintro ⟨hBa, hNB, hja, _⟩
    refine ⟨hNB, ?_, ?_⟩
    · have ⟨_, _, _, _, _, hpack⟩ := canonical_decomp G a
      have hd_a : ∑ t ∈ Tset G (Bset G a), a t = d := by
        rw [hBa]; exact Finset.sum_congr rfl fun t ht => hNB t (hT_sub_NB ht)
      have hj_a : tauVal (indGraph G (Hset G (Bset G a))) a = j := by rw [hBa]; exact hja
      have hcard_a : ∀ t ∈ Tset G (Bset G a), (Finset.univ.filter (fun i => tList i = t)).card = a t := fun t ht => by
        rw [hBa] at ht; rw [hcard_t t ht, hNB t (hT_sub_NB ht)]
      have ht_a : ∀ i : Fin d, tList i ∈ Tset G (Bset G a) := fun i => hBa.symm ▸ htList i
      -- Transport hpack across hd_a and hj_a!
      have hpack' := hpack (fun i => tList ⟨i.val, by omega⟩) (fun i => ht_a _) (fun t ht => by
        rw [← hcard_a t ht]
        refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩)
      obtain ⟨hEdges, pts, hHadj, hpts, hcap⟩ := hpack'
      refine ⟨fun s => hEdges ⟨s.val, by omega⟩, fun i => pts ⟨i.val, by omega⟩,
        fun s => by
          let e := hEdges ⟨s.val, by omega⟩
          have hadj : (indGraph G (Hset G (Bset G a))).Adj e.1 e.2 := hHadj ⟨s.val, by omega⟩
          rwa [hBa] at hadj,
        fun i => by
          let p := pts ⟨i.val, by omega⟩
          have hp : p ∈ Hset G (Bset G a) ∧ G.Adj (tList i) p := hpts ⟨i.val, by omega⟩
          have h1 : p ∈ H := by dsimp only [H]; rw [← hBa]; exact hp.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hp.2⟩,
        fun w => ?_⟩
      by_cases hwH : w ∈ H
      · change _ ≤ c w; rw [hc_H w hwH]
        have hwHa : w ∈ Hset G (Bset G a) := hBa.symm ▸ hwH
        have hcw := hcap w hwHa
        have h1 : ∑ s : Fin j, edgeInd (hEdges ⟨s.val, by omega⟩).1 (hEdges ⟨s.val, by omega⟩).2 w =
            ∑ s : Fin (tauVal (indGraph G (Hset G (Bset G a))) a), edgeInd (hEdges s).1 (hEdges s).2 w :=
          Finset.sum_bij (fun s _ => ⟨s.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun s _ => ⟨⟨s.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        have h2 : ∑ i : Fin d, eVec (pts ⟨i.val, by omega⟩) w =
            ∑ i : Fin (∑ t ∈ Tset G (Bset G a), a t), eVec (pts i) w :=
          Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [h1, h2]; exact hcw
      · have h1 : ∑ s : Fin j, edgeInd (hEdges ⟨s.val, by omega⟩).1 (hEdges ⟨s.val, by omega⟩).2 w = 0 :=
          Finset.sum_eq_zero fun s _ => by
            let e := hEdges ⟨s.val, by omega⟩
            have hadj : (indGraph G (Hset G (Bset G a))).Adj e.1 e.2 := hHadj ⟨s.val, by omega⟩
            rw [hBa] at hadj
            have hn1 : w ≠ e.1 := fun h => hwH (h ▸ hadj.1)
            have hn2 : w ≠ e.2 := fun h => hwH (h ▸ hadj.2.1)
            simp [e, edgeInd, hn1, hn2]
        have h2 : ∑ i : Fin d, eVec (pts ⟨i.val, by omega⟩) w = 0 :=
          Finset.sum_eq_zero fun i _ => by
            let p := pts ⟨i.val, by omega⟩
            have hmem : p ∈ Hset G (Bset G a) := (hpts ⟨i.val, by omega⟩).1
            rw [hBa] at hmem
            have hn : w ≠ p := fun h => hwH (h ▸ hmem)
            simp [p, eVec, hn]
        rw [h1, h2]; exact Nat.zero_le _
    · rw [isSymbolic_iff_le_tauVal, htauH_eq, hja]; omega
  · rintro ⟨hNB, ⟨hEdges, pts, hHadj, hpts, hle_c⟩, hnsym_c⟩
    -- 1. Show tauVal (indGraph G H) a = j
    have hj_ge : j ≤ tauVal (indGraph G H) a := by
      rw [← htauH_eq, ← isSymbolic_iff_le_tauVal]
      refine isSymbolic_of_ordinary ⟨hEdges, hHadj, fun w => ?_⟩
      have h1 : (∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 w) + (∑ i : Fin d, eVec (pts i) w) ≤ c w := hle_c w
      have h2 : ∑ s : Fin j, ((if (hEdges s).1 = w then 1 else 0) + (if (hEdges s).2 = w then 1 else 0) : ℕ) =
          ∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 w :=
        Finset.sum_congr rfl fun s _ => by simp only [edgeInd]; split_ifs <;> omega
      omega
    have hj_lt : tauVal (indGraph G H) a < j + 1 := by
      rw [isSymbolic_iff_le_tauVal, htauH_eq] at hnsym_c; omega
    have hja : tauVal (indGraph G H) a = j := by omega
    -- 2. Construct an integral half-cover yext of G with cost b + 2 * (d + j), integral outside B!
    let CoversH := Finset.univ.filter (fun C : Finset (Fin n) => ∀ u v, (indGraph G H).Adj u v → u ∈ C ∨ v ∈ C)
    have hneH : CoversH.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => Or.inl (Finset.mem_univ _)⟩⟩
    obtain ⟨CH, hCH, hCHeq⟩ := Finset.exists_mem_eq_inf' hneH (fun C => ∑ w ∈ C, a w)
    let yext : Fin n → ℕ := fun w =>
      if w ∈ B then 1 else if w ∈ T then 2 else if w ∈ CH then 2 else 0
    have hyext_cov : IsHalfCover G yext := by
      refine ⟨fun w => by simp only [yext]; split_ifs <;> omega, fun u v huv => ?_⟩
      by_cases huB : u ∈ B
      · have hvNB : v ∈ NB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, huB, huv⟩⟩
        by_cases hvB : v ∈ B
        · simp [yext, huB, hvB]
        · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨hvNB, hvB⟩
          simp [yext, huB, hvB, hvT]
      · by_cases hvB : v ∈ B
        · have huNB : u ∈ NB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨v, hvB, huv.symm⟩⟩
          have huT : u ∈ T := Finset.mem_sdiff.mpr ⟨huNB, huB⟩
          simp [yext, huB, hvB, huT]
        · by_cases huT : u ∈ T
          · simp [yext, huB, huT]
          · by_cases hvT : v ∈ T
            · simp [yext, hvB, hvT]
            · have huH : u ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => huT (Finset.mem_sdiff.mpr ⟨h, huB⟩)⟩
              have hvH : v ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hvT (Finset.mem_sdiff.mpr ⟨h, hvB⟩)⟩
              rcases (Finset.mem_filter.mp hCH).2 u v ⟨huH, hvH, huv⟩ with huC | hvC
              · simp [yext, huB, huT, huC]
              · simp [yext, hvB, hvT, hvC]
    have hcost_ext : hcCost a yext ≤ b + 2 * (d + j) := by
      have hun1 : NB ∪ H = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hun2 : B ∪ T = NB := Finset.union_sdiff_of_subset hB_sub_NB
      have hdisj1 : Disjoint NB H := Finset.disjoint_sdiff
      have hdisj2 : Disjoint B T := Finset.disjoint_sdiff
      rw [hcCost, ← hun1, Finset.sum_union hdisj1, ← hun2, Finset.sum_union hdisj2]
      have h1 : ∑ w ∈ B, a w * yext w = b := Finset.sum_congr rfl fun w hw => by
        simp [yext, hw, hNB w (hB_sub_NB hw)]
      have h2 : ∑ w ∈ T, a w * yext w = 2 * d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwnB : w ∉ B := (Finset.mem_sdiff.mp hw).2
        simp [yext, hwnB, hw, hNB w (hT_sub_NB hw), mul_comm]
      have h3 : ∑ w ∈ H, a w * yext w ≤ 2 * j := by
        calc ∑ w ∈ H, a w * yext w
            = ∑ w ∈ H, if w ∈ CH then 2 * a w else 0 := Finset.sum_congr rfl fun w hw => by
                have hwnNB := (Finset.mem_sdiff.mp hw).2
                have hwnB : w ∉ B := fun h => hwnNB (hB_sub_NB h)
                have hwnT : w ∉ T := fun h => hwnNB (hT_sub_NB h)
                simp [yext, hwnB, hwnT]; split_ifs <;> ring
          _ = ∑ w ∈ H ∩ CH, 2 * a w := by
                rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext w; simp
          _ ≤ ∑ w ∈ CH, 2 * a w := Finset.sum_le_sum_of_subset Finset.inter_subset_right
          _ = 2 * j := by rw [← Finset.mul_sum, ← hCHeq]; exact congrArg (2 * ·) hja
      omega
    -- 3. Construct double flow μext on G with flowVal = b + 2 * (d + j)!
    let μext : Fin n → Fin n → ℕ := fun u v =>
      μB u v +
      (∑ s : Fin j, ((if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) +
                     (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0))) +
      (∑ i : Fin d, ((if tList i = u ∧ pts i = v then 1 else 0) +
                     (if pts i = u ∧ tList i = v then 1 else 0)))
    have hμext_flow : IsDoubleFlow G a μext := by
      have hsym_μ : ∀ u v, μext u v = μext v u → True := fun _ _ _ => trivial
      have hrow_H : ∀ u, ∑ v : Fin n,
          (∑ s : Fin j, ((if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) +
                         (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0))) =
          ∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 u := fun u => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_add_distrib]
        have h1 : ∑ v : Fin n, (if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) = if u = (hEdges s).1 then 1 else 0 := by
          rw [Finset.sum_eq_single (hEdges s).2]
          · simp [eq_comm]
          · intro v _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ v : Fin n, (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0) = if u = (hEdges s).2 then 1 else 0 := by
          rw [Finset.sum_eq_single (hEdges s).1]
          · simp [eq_comm]
          · intro v _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]; rfl
      have hrow_T : ∀ u, ∑ v : Fin n,
          (∑ i : Fin d, ((if tList i = u ∧ pts i = v then 1 else 0) +
                         (if pts i = u ∧ tList i = v then 1 else 0))) =
          (∑ i : Fin d, eVec (tList i) u) + (∑ i : Fin d, eVec (pts i) u) := fun u => by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_add_distrib]
        have h1 : ∑ v : Fin n, (if tList i = u ∧ pts i = v then 1 else 0) = eVec (tList i) u := by
          rw [Finset.sum_eq_single (pts i)]; simp [eVec, eq_comm]; intro v _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ v : Fin n, (if pts i = u ∧ tList i = v then 1 else 0) = eVec (pts i) u := by
          rw [Finset.sum_eq_single (tList i)]; simp [eVec, eq_comm]; intro v _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]
      have hcol_H : ∀ v, ∑ u : Fin n,
          (∑ s : Fin j, ((if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) +
                         (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0))) =
          ∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 v := fun v => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_add_distrib]
        have h1 : ∑ u : Fin n, (if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) = if v = (hEdges s).2 then 1 else 0 := by
          rw [Finset.sum_eq_single (hEdges s).1]; simp [eq_comm]; intro u _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ u : Fin n, (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0) = if v = (hEdges s).1 then 1 else 0 := by
          rw [Finset.sum_eq_single (hEdges s).2]; simp [eq_comm]; intro u _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]; simp [edgeInd, add_comm]
      have hcol_T : ∀ v, ∑ u : Fin n,
          (∑ i : Fin d, ((if tList i = u ∧ pts i = v then 1 else 0) +
                         (if pts i = u ∧ tList i = v then 1 else 0))) =
          (∑ i : Fin d, eVec (pts i) v) + (∑ i : Fin d, eVec (tList i) v) := fun v => by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_add_distrib]
        have h1 : ∑ u : Fin n, (if tList i = u ∧ pts i = v then 1 else 0) = eVec (pts i) v := by
          rw [Finset.sum_eq_single (tList i)]; simp [eVec, eq_comm]; intro u _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ u : Fin n, (if pts i = u ∧ tList i = v then 1 else 0) = eVec (tList i) v := by
          rw [Finset.sum_eq_single (pts i)]; simp [eVec, eq_comm]; intro u _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]
      have hcap_row : ∀ u, (∑ v : Fin n, μB u v) + (∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 u) +
          ((∑ i : Fin d, eVec (tList i) u) + (∑ i : Fin d, eVec (pts i) u)) ≤ a u := by
        intro u
        by_cases huB : u ∈ B
        · have h1 : ∑ v : Fin n, μB u v = a u := by
            rw [hNB u (hB_sub_NB huB), ← hμB_row u huB]
            exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
              by_contra hne; exact hv (hμB_adj u v (Nat.pos_of_ne_zero hne)).2.1).symm
          have h2 : ∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 u = 0 :=
            Finset.sum_eq_zero fun s _ => by
              have hne1 : u ≠ (hEdges s).1 := fun h => (Finset.mem_sdiff.mp (hHadj s).1).2 (h ▸ hB_sub_NB huB)
              have hne2 : u ≠ (hEdges s).2 := fun h => (Finset.mem_sdiff.mp (hHadj s).2.1).2 (h ▸ hB_sub_NB huB)
              simp [edgeInd, hne1, hne2]
          have h3 : ∑ i : Fin d, eVec (tList i) u = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hne : u ≠ tList i := fun h => (Finset.mem_sdiff.mp (htList i)).2 (h ▸ huB)
              simp [eVec, hne]
          have h4 : ∑ i : Fin d, eVec (pts i) u = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hne : u ≠ pts i := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hpts i)).2.1).2 (h ▸ hB_sub_NB huB)
              simp [eVec, hne]
          omega
        · have h1 : ∑ v : Fin n, μB u v = 0 := Finset.sum_eq_zero fun v _ => by
            by_contra hne; exact huB (hμB_adj u v (Nat.pos_of_ne_zero hne)).1
          by_cases huT : u ∈ T
          · have h2 : ∑ s : Fin j, edgeInd (hEdges s).1 (hEdges s).2 u = 0 :=
              Finset.sum_eq_zero fun s _ => by
                have hne1 : u ≠ (hEdges s).1 := fun h => (Finset.mem_sdiff.mp (hHadj s).1).2 (h ▸ hT_sub_NB huT)
                have hne2 : u ≠ (hEdges s).2 := fun h => (Finset.mem_sdiff.mp (hHadj s).2.1).2 (h ▸ hT_sub_NB huT)
                simp [edgeInd, hne1, hne2]
            have h3 : ∑ i : Fin d, eVec (tList i) u = a u := by
              rw [hNB u (hT_sub_NB huT), ← hcard_t u huT]
              simp [eVec, Finset.sum_boole, eq_comm]
            have h4 : ∑ i : Fin d, eVec (pts i) u = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have hne : u ≠ pts i := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hpts i)).2.1).2 (h ▸ hT_sub_NB huT)
                simp [eVec, hne]
            omega
          · have huH : u ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => huT (Finset.mem_sdiff.mpr ⟨h, huB⟩)⟩
            have h3 : ∑ i : Fin d, eVec (tList i) u = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have hne : u ≠ tList i := fun h => (Finset.mem_sdiff.mp huH).2 (h ▸ hT_sub_NB (htList i))
                simp [eVec, hne]
            have hle : (∑ t : Fin j, edgeInd (hEdges t).1 (hEdges t).2 u) + (∑ i : Fin d, eVec (pts i) u) ≤ c u := hle_c u
            rw [hc_H u huH] at hle
            omega
      refine ⟨fun u v hpos => ?_, fun u => ?_, fun v => ?_⟩
      · simp only [μext] at hpos
        by_cases h1 : 0 < μB u v
        · exact (hμB_adj u v h1).2.2
        · by_cases h2 : 0 < ∑ s : Fin j, ((if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) +
              (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0))
          · obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h2)
            by_cases ha1 : (hEdges s).1 = u ∧ (hEdges s).2 = v
            · exact ha1.1 ▸ ha1.2 ▸ (hHadj s).2.2
            · have ha2 : (hEdges s).2 = u ∧ (hEdges s).1 = v := by by_contra h; simp [ha1, h] at hs
              exact ha2.1 ▸ ha2.2 ▸ (hHadj s).2.2.symm
          · have h3 : 0 < ∑ i : Fin d, ((if tList i = u ∧ pts i = v then 1 else 0) +
                (if pts i = u ∧ tList i = v then 1 else 0)) := by omega
            obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h3)
            by_cases ha1 : tList i = u ∧ pts i = v
            · exact ha1.1 ▸ ha1.2 ▸ (Finset.mem_filter.mp (hpts i)).2.2
            · have ha2 : pts i = u ∧ tList i = v := by by_contra h; simp [ha1, h] at hi
              exact ha2.1 ▸ ha2.2 ▸ (Finset.mem_filter.mp (hpts i)).2.2.symm
      · simp only [μext]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrow_H, hrow_T]
        exact hcap_row u
      · simp only [μext]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcol_H, hcol_T]
        have hB_col : ∑ u : Fin n, μB u v = ∑ u : Fin n, μB v u := by
          by_cases hvB : v ∈ B
          · have h1 : ∑ u : Fin n, μB u v = a₀ v := by
              rw [← hμB_col v hvB]
              exact (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
                by_contra hne; exact hu (hμB_adj u v (Nat.pos_of_ne_zero hne)).1).symm
            have h2 : ∑ u : Fin n, μB v u = a₀ v := by
              rw [← hμB_row v hvB]
              exact (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
                by_contra hne; exact hu (hμB_adj v u (Nat.pos_of_ne_zero hne)).2.1).symm
            omega
          · have h1 : ∑ u : Fin n, μB u v = 0 := Finset.sum_eq_zero fun u _ => by
              by_contra hne; exact hvB (hμB_adj u v (Nat.pos_of_ne_zero hne)).2.1
            have h2 : ∑ u : Fin n, μB v u = 0 := Finset.sum_eq_zero fun u _ => by
              by_contra hne; exact hvB (hμB_adj v u (Nat.pos_of_ne_zero hne)).1
            omega
        rw [hB_col]; have := hcap_row v; omega
    have hflow_ext : flowVal μext = b + 2 * (d + j) := by
      have hadd1 : ∀ u : Fin n, ∑ v : Fin n, μext u v =
          (∑ v : Fin n, μB u v) +
          (∑ v : Fin n, ∑ s : Fin j, ((if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) +
                                       (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0))) +
          (∑ v : Fin n, ∑ i : Fin d, ((if tList i = u ∧ pts i = v then 1 else 0) +
                                       (if pts i = u ∧ tList i = v then 1 else 0))) := fun u => by
        simp only [μext]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [flowVal]
      simp_rw [hadd1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : ∑ u : Fin n, ∑ v : Fin n, μB u v = b := by
        calc ∑ u : Fin n, ∑ v : Fin n, μB u v
            = ∑ u ∈ B, ∑ v : Fin n, μB u v :=
              (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => Finset.sum_eq_zero fun v _ => by
                by_contra hne; exact hu (hμB_adj u v (Nat.pos_of_ne_zero hne)).1).symm
          _ = ∑ u ∈ B, ∑ v ∈ B, μB u v := Finset.sum_congr rfl fun u _ =>
              (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
                by_contra hne; exact hv (hμB_adj u v (Nat.pos_of_ne_zero hne)).2.1).symm
          _ = b := Finset.sum_congr rfl fun u hu => hμB_row u hu
      have h2 : ∑ u : Fin n, ∑ v : Fin n, ∑ s : Fin j,
          ((if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) +
           (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0)) = 2 * j := by
        have hswap1 : ∀ u : Fin n, ∑ v : Fin n, ∑ s : Fin j,
            ((if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) +
             (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0)) =
            ∑ s : Fin j, ∑ v : Fin n,
            ((if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) +
             (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0)) := fun u => Finset.sum_comm
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        have hterm : ∀ s : Fin j, ∑ u : Fin n, ∑ v : Fin n,
            ((if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) +
             (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0)) = 2 := fun s => by
          simp_rw [Finset.sum_add_distrib]
          have hA : ∑ u : Fin n, ∑ v : Fin n, (if (hEdges s).1 = u ∧ (hEdges s).2 = v then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single (hEdges s).1]
            · rw [Finset.sum_eq_single (hEdges s).2]; simp; intro v _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
            · intro u _ hne; exact Finset.sum_eq_zero fun v _ => by simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hB : ∑ u : Fin n, ∑ v : Fin n, (if (hEdges s).2 = u ∧ (hEdges s).1 = v then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single (hEdges s).2]
            · rw [Finset.sum_eq_single (hEdges s).1]; simp; intro v _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
            · intro u _ hne; exact Finset.sum_eq_zero fun v _ => by simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hA, hB]
        simp [hterm, mul_comm]
      have h3 : ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin d,
          ((if tList i = u ∧ pts i = v then 1 else 0) +
           (if pts i = u ∧ tList i = v then 1 else 0)) = 2 * d := by
        have hswap2 : ∀ u : Fin n, ∑ v : Fin n, ∑ i : Fin d,
            ((if tList i = u ∧ pts i = v then 1 else 0) +
             (if pts i = u ∧ tList i = v then 1 else 0)) =
            ∑ i : Fin d, ∑ v : Fin n,
            ((if tList i = u ∧ pts i = v then 1 else 0) +
             (if pts i = u ∧ tList i = v then 1 else 0)) := fun u => Finset.sum_comm
        simp_rw [hswap2]
        rw [Finset.sum_comm]
        have hterm : ∀ i : Fin d, ∑ u : Fin n, ∑ v : Fin n,
            ((if tList i = u ∧ pts i = v then 1 else 0) +
             (if pts i = u ∧ tList i = v then 1 else 0)) = 2 := fun i => by
          simp_rw [Finset.sum_add_distrib]
          have hA : ∑ u : Fin n, ∑ v : Fin n, (if tList i = u ∧ pts i = v then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single (tList i)]
            · rw [Finset.sum_eq_single (pts i)]; simp; intro v _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
            · intro u _ hne; exact Finset.sum_eq_zero fun v _ => by simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hB : ∑ u : Fin n, ∑ v : Fin n, (if pts i = u ∧ tList i = v then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single (pts i)]
            · rw [Finset.sum_eq_single (tList i)]; simp; intro v _ hne; simp [hne.symm]; intro h; exact absurd (Finset.mem_univ _) h
            · intro u _ hne; exact Finset.sum_eq_zero fun v _ => by simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hA, hB]
        simp [hterm, mul_comm]
      rw [h1, h2, h3]; omega
    have hqa : qVal G a = b + 2 * (d + j) := by
      have hle1 := qVal_le G a hyext_cov
      obtain ⟨yopt, hyopt, hco⟩ := exists_opt_halfCover G a
      have hle2 := flowVal_le_hcCost hμext_flow hyopt
      omega
    -- 4. Prove Bset G a = B!
    have hBa : Bset G a = B := by
      ext v
      constructor
      · intro hv
        have hyext_opt : hcCost a yext = qVal G a := by
          have := qVal_le G a hyext_cov; omega
        have hv1 := (Finset.mem_filter.mp hv).2.2 yext hyext_cov hyext_opt
        by_contra hnotB
        simp only [yext, hnotB, ↓reduceIte] at hv1
        split_ifs at hv1 <;> omega
      · intro hvB
        have hav : 0 < a v := by rw [hNB v (hB_sub_NB hvB)]; exact (Finset.mem_filter.mp hvB).2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, fun y' hy' hcy' => ?_⟩
        -- Complementary slackness with μext forces ∑_{B} a * y' = b!
        have ⟨hcs_e', hcs_v'⟩ := complementary_slackness hμext_flow hy' (by omega)
        have hcostB : ∑ w ∈ B, a₀ w * y' w ≤ b := by
          -- Every edge in μext on B × B has y' u + y' w = 2, and every vertex w ∈ B has μB-row/col sum = a₀ w!
          have h2 : 2 * ∑ w ∈ B, a₀ w * y' w = 2 * b := by
            have hA : ∑ u ∈ B, a₀ u * y' u = ∑ u ∈ B, y' u * ∑ w ∈ B, μB u w :=
              Finset.sum_congr rfl fun u hu => by rw [hμB_row u hu, mul_comm]
            have hB : ∑ w ∈ B, a₀ w * y' w = ∑ w ∈ B, y' w * ∑ u ∈ B, μB u w :=
              Finset.sum_congr rfl fun w hw => by rw [hμB_col w hw, mul_comm]
            have hS : (∑ u ∈ B, y' u * ∑ w ∈ B, μB u w) + (∑ w ∈ B, y' w * ∑ u ∈ B, μB u w) =
                ∑ u ∈ B, ∑ w ∈ B, (y' u + y' w) * μB u w := by
              simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _
            have h2b : ∑ u ∈ B, ∑ w ∈ B, (y' u + y' w) * μB u w = 2 * b := by
              calc ∑ u ∈ B, ∑ w ∈ B, (y' u + y' w) * μB u w
                  = ∑ u ∈ B, ∑ w ∈ B, 2 * μB u w := Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
                      by_cases h0 : μB u w = 0
                      · simp [h0]
                      · have hpos : 0 < μext u w := by simp only [μext]; omega
                        rw [hcs_e' u w hpos]
                _ = 2 * ∑ u ∈ B, ∑ w ∈ B, μB u w := by simp_rw [← Finset.mul_sum]
                _ = 2 * b := congrArg (2 * ·) (Finset.sum_congr rfl fun u hu => hμB_row u hu)
            omega
          omega
        exact hB_uniq y' ⟨hy'.1, fun u w huw => hy'.2 u w huw.2.2⟩ hcostB v hvB
    -- 5. Same nu and tau as a₀ via canonical_decomp!
    have ⟨_, hnu_a, htau_a, _, _, _⟩ := canonical_decomp G a
    have hnuB_eq : nuVal (indGraph G B) a = nuVal (indGraph G B) a₀ := by
      have hiff : ∀ k, IsOrdinaryMonomial (indGraph G B) k a ↔ IsOrdinaryMonomial (indGraph G B) k a₀ := fun k => by
        constructor <;> rintro ⟨e, hadj, hcap⟩ <;> refine ⟨e, hadj, fun w => ?_⟩
        · by_cases hwB : w ∈ B
          · rw [← hNB w (hB_sub_NB hwB)]; exact hcap w
          · have h0 : ∑ i : Fin k, ((if (e i).1 = w then 1 else 0) + (if (e i).2 = w then 1 else 0) : ℕ) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have h1 : (e i).1 ≠ w := fun h => hwB (h ▸ (hadj i).1)
                have h2 : (e i).2 ≠ w := fun h => hwB (h ▸ (hadj i).2.1)
                simp [h1, h2]
            rw [h0]; exact Nat.zero_le _
        · by_cases hwB : w ∈ B
          · rw [hNB w (hB_sub_NB hwB)]; exact hcap w
          · have h0 : ∑ i : Fin k, ((if (e i).1 = w then 1 else 0) + (if (e i).2 = w then 1 else 0) : ℕ) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have h1 : (e i).1 ≠ w := fun h => hwB (h ▸ (hadj i).1)
                have h2 : (e i).2 ≠ w := fun h => hwB (h ▸ (hadj i).2.1)
                simp [h1, h2]
            rw [h0]; exact Nat.zero_le _
      apply le_antisymm
      · exact (isOrdinary_iff_le_nuVal _ _ a₀).mp ((hiff _).mp ((isOrdinary_iff_le_nuVal _ _ a).mpr le_rfl))
      · exact (isOrdinary_iff_le_nuVal _ _ a).mp ((hiff _).mpr ((isOrdinary_iff_le_nuVal _ _ a₀).mpr le_rfl))
    have htauB_eq : tauVal (indGraph G B) a = tauVal (indGraph G B) a₀ := by
      have hiff : ∀ k, IsSymbolicMonomial (indGraph G B) k a ↔ IsSymbolicMonomial (indGraph G B) k a₀ := fun k => by
        constructor <;> intro h C hC
        · have hC' : ∀ u v, (indGraph G B).Adj u v → u ∈ C ∩ B ∨ v ∈ C ∩ B := fun u v huv => by
            rcases hC u v huv with hu | hv
            · exact Or.inl (Finset.mem_inter.mpr ⟨hu, huv.1⟩)
            · exact Or.inr (Finset.mem_inter.mpr ⟨hv, huv.2.1⟩)
          calc k ≤ ∑ w ∈ C ∩ B, a w := h (C ∩ B) hC'
            _ = ∑ w ∈ C ∩ B, a₀ w := Finset.sum_congr rfl fun w hw => hNB w (hB_sub_NB (Finset.mem_inter.mp hw).2)
            _ ≤ ∑ w ∈ C, a₀ w := Finset.sum_le_sum_of_subset Finset.inter_subset_left
        · have hC' : ∀ u v, (indGraph G B).Adj u v → u ∈ C ∩ B ∨ v ∈ C ∩ B := fun u v huv => by
            rcases hC u v huv with hu | hv
            · exact Or.inl (Finset.mem_inter.mpr ⟨hu, huv.1⟩)
            · exact Or.inr (Finset.mem_inter.mpr ⟨hv, huv.2.1⟩)
          calc k ≤ ∑ w ∈ C ∩ B, a₀ w := h (C ∩ B) hC'
            _ = ∑ w ∈ C ∩ B, a w := Finset.sum_congr rfl fun w hw => (hNB w (hB_sub_NB (Finset.mem_inter.mp hw).2)).symm
            _ ≤ ∑ w ∈ C, a w := Finset.sum_le_sum_of_subset Finset.inter_subset_left
      apply le_antisymm
      · exact (isSymbolic_iff_le_tauVal _ _ a₀).mp ((hiff _).mp ((isSymbolic_iff_le_tauVal _ _ a).mpr le_rfl))
      · exact (isSymbolic_iff_le_tauVal _ _ a).mp ((hiff _).mpr ((isSymbolic_iff_le_tauVal _ _ a₀).mpr le_rfl))
    have hd_a : ∑ t ∈ T, a t = d := Finset.sum_congr rfl fun t ht => hNB t (hT_sub_NB ht)
    rw [hBa, hja, hd_a, hnuB_eq] at hnu_a
    rw [hBa, hja, hd_a, htauB_eq] at htau_a
    have htau_eq_0 : tauVal G a = tauVal G a₀ := by
      dsimp only [B, T, H, d, j] at htau_a htau0 ⊢; omega
    have hnu_eq_0 : nuVal G a = nuVal G a₀ := by
      dsimp only [B, T, H, d, j] at hnu_a hnu0 ⊢; omega
    have hsym0 := (isSymbolic_iff_le_tauVal G s a₀).mp hdisc₀.1
    have hord0 : ¬ s ≤ nuVal G a₀ := fun h => hdisc₀.2 ((isOrdinary_iff_le_nuVal G s a₀).mpr h)
    refine ⟨hBa, hNB, hja, ?_, ?_⟩
    · rw [isSymbolic_iff_le_tauVal]; omega
    · rw [isOrdinary_iff_le_nuVal]; omega

/-! ### Part 5B: Lovasz 1975 proof of Tutte 1-factor theorem, Tutte-Berge barrier, and Lemma 3.7 -/

private def IsPerfMatch {M : ℕ} (F : SimpleGraph (Fin M)) (m : Fin M → Fin M) : Prop :=
  (∀ v, m (m v) = v) ∧ ∀ v, F.Adj v (m v)

private inductive ReachIn {M : ℕ} (F : SimpleGraph (Fin M)) (X : Finset (Fin M)) : Fin M → Fin M → Prop
  | refl (u : Fin M) : u ∉ X → ReachIn F X u u
  | step (u v w : Fin M) : ReachIn F X u v → w ∉ X → F.Adj v w → ReachIn F X u w

private lemma ReachIn.notMem_left {M : ℕ} {F : SimpleGraph (Fin M)} {X : Finset (Fin M)}
    {u v : Fin M} (h : ReachIn F X u v) : u ∉ X := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ _ _ ih => exact ih

private lemma ReachIn.notMem_right {M : ℕ} {F : SimpleGraph (Fin M)} {X : Finset (Fin M)}
    {u v : Fin M} (h : ReachIn F X u v) : v ∉ X := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ hw _ _ => exact hw

private lemma ReachIn.trans {M : ℕ} {F : SimpleGraph (Fin M)} {X : Finset (Fin M)}
    {u v w : Fin M} (h1 : ReachIn F X u v) (h2 : ReachIn F X v w) : ReachIn F X u w := by
  induction h2 with
  | refl _ => exact h1
  | step a b _ hb hab ih => exact ReachIn.step u a b ih hb hab

private lemma ReachIn.symm {M : ℕ} {F : SimpleGraph (Fin M)} {X : Finset (Fin M)}
    {u v : Fin M} (h : ReachIn F X u v) : ReachIn F X v u := by
  induction h with
  | refl hu => exact ReachIn.refl u hu
  | step a b hab hb hAdj ih =>
    exact (ReachIn.step b b a (ReachIn.refl b hb) hab.notMem_right hAdj.symm).trans ih

private lemma ReachIn.mono {M : ℕ} {F F' : SimpleGraph (Fin M)} {X : Finset (Fin M)}
    (hle : ∀ a b, F.Adj a b → F'.Adj a b) {u v : Fin M} (h : ReachIn F X u v) : ReachIn F' X u v := by
  induction h with
  | refl hu => exact ReachIn.refl u hu
  | step a b _ hb hab ih => exact ReachIn.step u a b ih hb (hle a b hab)

open Classical in
private noncomputable def compOf {M : ℕ} (F : SimpleGraph (Fin M)) (X : Finset (Fin M)) (u : Fin M) : Finset (Fin M) :=
  Finset.univ.filter (fun v => ReachIn F X u v)

open Classical in
private noncomputable def compsOf {M : ℕ} (F : SimpleGraph (Fin M)) (X : Finset (Fin M)) : Finset (Finset (Fin M)) :=
  (Finset.univ \ X).image (compOf F X)

open Classical in
private noncomputable def oddComps {M : ℕ} (F : SimpleGraph (Fin M)) (X : Finset (Fin M)) : Finset (Finset (Fin M)) :=
  (compsOf F X).filter (fun C => C.card % 2 = 1)

private lemma compOf_eq_of_mem {M : ℕ} {F : SimpleGraph (Fin M)} {X : Finset (Fin M)}
    {u v : Fin M} (hv : v ∈ compOf F X u) : compOf F X v = compOf F X u := by
  classical
  have huv : ReachIn F X u v := (Finset.mem_filter.mp hv).2
  ext w; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hvw => huv.trans hvw, fun huw => huv.symm.trans huw⟩

private lemma compsOf_disjoint {M : ℕ} {F : SimpleGraph (Fin M)} {X : Finset (Fin M)}
    {C₁ C₂ : Finset (Fin M)} (h1 : C₁ ∈ compsOf F X) (h2 : C₂ ∈ compsOf F X) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  classical
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp h2
  exact hne ((compOf_eq_of_mem hw1).symm.trans (compOf_eq_of_mem hw2))

private lemma compsOf_biUnion {M : ℕ} (F : SimpleGraph (Fin M)) (X : Finset (Fin M)) :
    (compsOf F X).biUnion id = Finset.univ \ X := by
  classical
  ext v
  simp only [Finset.mem_biUnion, id_eq, compsOf, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨u, _, rfl⟩, hv⟩
    exact (Finset.mem_filter.mp hv).2.notMem_right
  · intro hv
    exact ⟨compOf F X v, ⟨v, hv, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachIn.refl v hv⟩⟩

private lemma sum_mod_two_eq_filter_odd {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    (∑ x ∈ S, f x) % 2 = (S.filter (fun x => f x % 2 = 1)).card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem (by simp [ha])]; omega
    · omega

private lemma oddComps_mono {M : ℕ} {F F' : SimpleGraph (Fin M)} (hle : ∀ u v, F.Adj u v → F'.Adj u v)
    (X : Finset (Fin M)) : (oddComps F' X).card ≤ (oddComps F X).card := by
  classical
  have hex : ∀ C' ∈ oddComps F' X, ∃ C ∈ oddComps F X, C ⊆ C' := by
    intro C' hC'
    have hmem' := (Finset.mem_filter.mp hC').1
    have hodd' := (Finset.mem_filter.mp hC').2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hmem'
    let SubC : Finset (Finset (Fin M)) := (compsOf F X).filter (fun C => C ⊆ compOf F' X u)
    have hun : SubC.biUnion id = compOf F' X u := by
      ext v; simp only [Finset.mem_biUnion, id_eq, SubC, Finset.mem_filter]
      constructor
      · rintro ⟨C, ⟨_, hsub⟩, hvC⟩; exact hsub hvC
      · intro hv
        have hvX : v ∉ X := (Finset.mem_filter.mp hv).2.notMem_right
        refine ⟨compOf F X v, ⟨Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvX⟩, rfl⟩, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachIn.refl v hvX⟩⟩
        intro w hw
        have hvw : ReachIn F' X v w := (Finset.mem_filter.mp hw).2.mono hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.trans hvw⟩
    have hcard : (compOf F' X u).card = ∑ C ∈ SubC, C.card := by
      rw [← hun]
      exact Finset.card_biUnion fun C₁ h1 C₂ h2 hne =>
        compsOf_disjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
    have hmod := sum_mod_two_eq_filter_odd SubC Finset.card
    rw [← hcard, hodd'] at hmod
    have hne : (SubC.filter (fun C => C.card % 2 = 1)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨C, hC⟩ := hne
    have ⟨hCSub, hCodd⟩ := Finset.mem_filter.mp hC
    have ⟨hCcomp, hCsub'⟩ := Finset.mem_filter.mp hCSub
    exact ⟨C, Finset.mem_filter.mpr ⟨hCcomp, hCodd⟩, hCsub'⟩
  let pick : Finset (Fin M) → Finset (Fin M) := fun C' =>
    if h : C' ∈ oddComps F' X then Classical.choose (hex C' h) else ∅
  refine Finset.card_le_card_of_injOn pick (fun C' hC' => ?_) (fun C₁' h1 C₂' h2 heq => ?_)
  · rw [Finset.mem_coe] at hC' ⊢
    simp only [pick, dif_pos hC']; exact (Classical.choose_spec (hex C' hC')).1
  · rw [Finset.mem_coe] at h1 h2
    simp only [pick, dif_pos h1, dif_pos h2] at heq
    have hspec1 := Classical.choose_spec (hex C₁' h1)
    have hspec2 := Classical.choose_spec (hex C₂' h2)
    have hodd1 : (Classical.choose (hex C₁' h1)).card % 2 = 1 := (Finset.mem_filter.mp hspec1.1).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Classical.choose (hex C₁' h1)).card)
    have hw1 : w ∈ C₁' := hspec1.2 hw
    have hw2 : w ∈ C₂' := hspec2.2 (heq ▸ hw)
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
    exact (compOf_eq_of_mem hw1).symm.trans (compOf_eq_of_mem hw2)

private lemma exists_involution_of_even {M : ℕ} :
    ∀ (k : ℕ) (S : Finset (Fin M)), S.card = 2 * k →
      ∃ f : Fin M → Fin M,
        (∀ v ∈ S, f v ∈ S ∧ f v ≠ v ∧ f (f v) = v) ∧
        (∀ v ∉ S, f v = v) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS
    exact ⟨id, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => rfl⟩
  | succ k ih =>
    intro S hcard
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcard1 : (S.erase x).card = 2 * k + 1 := by
      have := Finset.card_erase_add_one hx; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x).card)
    have hyS : y ∈ S := Finset.mem_of_mem_erase hy
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    let S' := (S.erase x).erase y
    have hcard' : S'.card = 2 * k := by
      dsimp only [S']; have := Finset.card_erase_add_one hy; omega
    obtain ⟨f', hf'in, hf'out⟩ := ih S' hcard'
    let f : Fin M → Fin M := fun v => if v = x then y else if v = y then x else f' v
    refine ⟨f, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases hvx : v = x
      · subst hvx; simp [f, hyS, hxy.symm]
      · by_cases hvy : v = y
        · subst hvy; simp [f, hx, hxy, hxy.symm]
        · have hv' : v ∈ S' := Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hv⟩⟩
          have ⟨h1, h2, h3⟩ := hf'in v hv'
          have h1x : f' v ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h1)).1
          have h1y : f' v ≠ y := (Finset.mem_erase.mp h1).1
          have h1S : f' v ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1)
          simp [f, hvx, hvy, h1x, h1y, h1S, h2, h3]
    · have hvx : v ≠ x := fun h => hv (h ▸ hx)
      have hvy : v ≠ y := fun h => hv (h ▸ hyS)
      have hv' : v ∉ S' := fun h => hv (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      simp [f, hvx, hvy, hf'out v hv']

private def addEdgeGraph {M : ℕ} (F : SimpleGraph (Fin M)) (x y : Fin M) (hxy : x ≠ y) :
    SimpleGraph (Fin M) where
  Adj u v := F.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  symm := ⟨fun _ _ h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h => by rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩; exact F.loopless.irrefl u h; exact hxy h; exact hxy h.symm⟩

private lemma non_clique_gives_p3 {M : ℕ} (F : SimpleGraph (Fin M)) (U : Finset (Fin M))
    {x y : Fin M} (hreach : ReachIn F U x y) (hxy : x ≠ y) (hnadj : ¬ F.Adj x y) :
    ∃ a b c : Fin M, b ∉ U ∧ F.Adj a b ∧ F.Adj b c ∧ a ≠ c ∧ ¬ F.Adj a c := by
  classical
  let PathIn : ℕ → Fin M → Fin M → Prop := fun L u v =>
    ∃ p : Fin (L + 1) → Fin M, p ⟨0, Nat.succ_pos L⟩ = u ∧ p ⟨L, Nat.lt_succ_self L⟩ = v ∧
      (∀ i, p i ∉ U) ∧ ∀ i : Fin L, F.Adj (p ⟨i.val, by omega⟩) (p i.succ)
  have hreach_path : ∀ {u v : Fin M}, ReachIn F U u v → ∃ L, PathIn L u v := by
    intro u v hr
    induction hr with
    | refl hu => exact ⟨0, fun _ => u, rfl, rfl, fun _ => hu, fun i => i.elim0⟩
    | step a b _ hb hab ih =>
      obtain ⟨L, p, hp0, hpL, hpU, hpadj⟩ := ih
      let p' : Fin (L + 2) → Fin M := fun i => if h : i.val < L + 1 then p ⟨i.val, h⟩ else b
      refine ⟨L + 1, p', by simp only [p', Nat.succ_pos, ↓reduceDIte]; exact hp0, by simp [p'], fun i => by simp only [p']; split_ifs; exact hpU _; exact hb, fun i => ?_⟩
      simp only [p', Fin.val_succ]
      by_cases hi : i.val < L
      · have h1 : i.val < L + 1 := by omega
        have h2 : i.val + 1 < L + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact hpadj ⟨i.val, hi⟩
      · have hieq : i.val = L := by omega
        have h1 : i.val < L + 1 := by omega
        have h2 : ¬ i.val + 1 < L + 1 := by omega
        have hpe : (⟨i.val, h1⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hieq
        simp only [h1, h2, ↓reduceDIte, hpe, hpL]
        exact hab
  let Q : ℕ → Prop := fun L => ∃ u v, PathIn L u v ∧ u ≠ v ∧ ¬ F.Adj u v
  have hQ : ∃ L, Q L := by
    obtain ⟨L, hp⟩ := hreach_path hreach
    exact ⟨L, x, y, hp, hxy, hnadj⟩
  let L := Nat.find hQ
  obtain ⟨u, v, ⟨p, hp0, hpL, hpU, hpadj⟩, huv, hnuv⟩ := Nat.find_spec hQ
  have hmin : ∀ L' < L, ¬ Q L' := fun L' hL' => Nat.find_min hQ hL'
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hcases : L = 0 ∨ L = 1 := by omega
    rcases hcases with h0 | h1
    · have : (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext h0.symm
      exact huv (hp0.symm.trans (by rw [this]; exact hpL))
    · have h01 := hpadj ⟨0, by omega⟩
      have heq1 : (⟨0, by omega⟩ : Fin L).succ = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by simp; omega)
      rw [hp0, heq1, hpL] at h01
      exact hnuv h01
  let a := p ⟨0, by omega⟩
  let b := p ⟨1, by omega⟩
  let c := p ⟨2, by omega⟩
  have hab : F.Adj a b := by
    have h := hpadj ⟨0, by omega⟩
    have h1 : (⟨0, by omega⟩ : Fin L).succ = ⟨1, by omega⟩ := Fin.ext (by simp)
    rw [h1] at h; exact h
  have hbc : F.Adj b c := by
    have h := hpadj ⟨1, by omega⟩
    have h1 : (⟨1, by omega⟩ : Fin L).succ = ⟨2, by omega⟩ := Fin.ext (by simp)
    rw [h1] at h; exact h
  have hac_ne : a ≠ c := by
    intro heq
    let L' := L - 2
    let q : Fin (L' + 1) → Fin M := fun i => p ⟨i.val + 2, by omega⟩
    refine hmin L' (by omega) ⟨u, v, ⟨q, ?_, ?_, fun i => hpU _, fun i => ?_⟩, huv, hnuv⟩
    · simp only [q]; exact heq.symm.trans hp0
    · have : (⟨L' + 2, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp only [L']; omega)
      simp only [q, this]; exact hpL
    · have h := hpadj ⟨i.val + 2, by omega⟩
      have h1 : (⟨i.val + 2, by omega⟩ : Fin L).succ = ⟨i.succ.val + 2, by omega⟩ := Fin.ext (by simp)
      rw [h1] at h; exact h
  have hac_nadj : ¬ F.Adj a c := by
    intro hadj
    let L' := L - 1
    let q : Fin (L' + 1) → Fin M := fun i => if i.val = 0 then a else p ⟨i.val + 1, by omega⟩
    refine hmin L' (by omega) ⟨u, v, ⟨q, by simp [q, a, hp0], ?_, fun i => by simp only [q]; split_ifs; exact hpU _; exact hpU _, fun i => ?_⟩, huv, hnuv⟩
    · have hne0 : L' ≠ 0 := by omega
      have : (⟨L' + 1, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp only [L']; omega)
      simp only [q, hne0, ↓reduceIte, this]; exact hpL
    · simp only [q, Fin.val_succ]
      by_cases hi0 : i.val = 0
      · have hne : i.val + 1 ≠ 0 := by omega
        have heq2 : (⟨i.val + 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨2, by omega⟩ := Fin.ext (by change i.val + 1 + 1 = 2; omega)
        rw [if_pos hi0, if_neg hne, heq2]; exact hadj
      · have hne : i.val + 1 ≠ 0 := by omega
        rw [if_neg hi0, if_neg hne]
        have h := hpadj ⟨i.val + 1, by omega⟩
        have h1 : (⟨i.val + 1, by omega⟩ : Fin L).succ = ⟨i.val + 1 + 1, by omega⟩ := Fin.ext (by simp)
        rw [h1] at h; exact h
  exact ⟨a, b, c, hpU ⟨1, by omega⟩, hab, hbc, hac_ne, hac_nadj⟩

open Classical in
private theorem tutte_one_factor {M : ℕ} :
    ∀ (miss : ℕ) (F : SimpleGraph (Fin M)),
      ((Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 ≠ p.2 ∧ ¬ F.Adj p.1 p.2)).card = miss →
      (∀ X : Finset (Fin M), (oddComps F X).card ≤ X.card) →
      ∃ m : Fin M → Fin M, IsPerfMatch F m := by
  classical
  intro miss
  induction miss using Nat.strong_induction_on with
  | h miss ih =>
    intro F hmiss htutte
    by_contra hno
    -- Adding any missing edge strictly decreases missing pairs and preserves Tutte's condition -> has perfect matching!
    have hmax : ∀ (x y : Fin M) (hxy : x ≠ y), ¬ F.Adj x y → ∃ m, IsPerfMatch (addEdgeGraph F x y hxy) m := by
      intro x y hxy hnadj
      let F' := addEdgeGraph F x y hxy
      have hle : ∀ u v, F.Adj u v → F'.Adj u v := fun _ _ h => Or.inl h
      have hsub : (Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2 ∧ ¬ F'.Adj p.1 p.2)) ⊂
          (Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2 ∧ ¬ F.Adj p.1 p.2)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun heq => ?_⟩
        · have ⟨hne, hna⟩ := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, fun h => hna (Or.inl h)⟩
        · have hmem : (x, y) ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2 ∧ ¬ F.Adj p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hnadj⟩
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hlt : (Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2 ∧ ¬ F'.Adj p.1 p.2)).card < miss := by
        rw [← hmiss]; exact Finset.card_lt_card hsub
      exact ih _ hlt F' rfl (fun X => le_trans (oddComps_mono hle X) (htutte X))
    let U : Finset (Fin M) := Finset.univ.filter (fun u => ∀ v, v ≠ u → F.Adj u v)
    by_cases hcliques : ∀ C ∈ compsOf F U, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → F.Adj x y
    · -- Case 1: every component of F - U is a clique -> build perfect matching of F directly!
      have hM_even : M % 2 = 0 := by
        have h0 : (oddComps F ∅).card = 0 := Nat.eq_zero_of_le_zero (by simpa using htutte ∅)
        have hun := compsOf_biUnion F ∅
        have hcardM : M = ∑ C ∈ compsOf F ∅, C.card := by
          have h1 : (Finset.univ : Finset (Fin M)).card = ((compsOf F ∅).biUnion id).card := by
            rw [hun]; simp
          rw [Finset.card_univ, Fintype.card_fin] at h1
          exact h1.trans (Finset.card_biUnion fun C₁ h1 C₂ h2 hne => compsOf_disjoint h1 h2 hne)
        have hmod := sum_mod_two_eq_filter_odd (compsOf F ∅) Finset.card
        rw [← hcardM] at hmod
        change M % 2 = (oddComps F ∅).card % 2 at hmod
        omega
      let O := oddComps F U
      have hO_le_U : O.card ≤ U.card := htutte U
      have hU_parity : (U.card - O.card) % 2 = 0 := by
        have hun := compsOf_biUnion F U
        have hdisjU : Disjoint U (Finset.univ \ U) := Finset.disjoint_sdiff
        have hpart : U.card + ∑ C ∈ compsOf F U, C.card = M := by
          have h1 : (U ∪ (Finset.univ \ U)).card = M := by
            rw [Finset.union_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
          rw [Finset.card_union_of_disjoint hdisjU] at h1
          have h2 : (Finset.univ \ U).card = ∑ C ∈ compsOf F U, C.card := by
            rw [← hun]
            exact Finset.card_biUnion fun C₁ h1 C₂ h2 hne => compsOf_disjoint h1 h2 hne
          omega
        have hmod := sum_mod_two_eq_filter_odd (compsOf F U) Finset.card
        change (∑ C ∈ compsOf F U, C.card) % 2 = O.card % 2 at hmod
        omega
      let eqO : Fin O.card ≃ {C : Finset (Fin M) // C ∈ O} := (Fintype.equivFinOfCardEq (Fintype.card_coe O)).symm
      let eqU : Fin U.card ≃ {u : Fin M // u ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
      let cList : Fin O.card → Finset (Fin M) := fun k => (eqO k).1
      have hcList_ne : ∀ k : Fin O.card, (cList k).Nonempty := fun k =>
        Finset.card_pos.mp (by dsimp only [cList]; have := (Finset.mem_filter.mp (eqO k).2).2; omega)
      let repList : Fin O.card → Fin M := fun k => Classical.choose (hcList_ne k)
      have hrep_mem : ∀ k, repList k ∈ cList k := fun k => Classical.choose_spec (hcList_ne k)
      have hrep_notU : ∀ k, repList k ∉ U := fun k => by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (eqO k).2).1
        have hmem := hrep_mem k; dsimp only [cList] at hmem; rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2.notMem_right
      have hrep_inj : Function.Injective repList := by
        intro k₁ k₂ heq
        by_contra hne
        have hcne : cList k₁ ≠ cList k₂ := fun h => hne (eqO.injective (Subtype.ext h))
        have hdisj := compsOf_disjoint (Finset.mem_filter.mp (eqO k₁).2).1 (Finset.mem_filter.mp (eqO k₂).2).1 hcne
        exact Finset.disjoint_left.mp hdisj (hrep_mem k₁) (heq ▸ hrep_mem k₂)
      let uList : Fin O.card → Fin M := fun k => (eqU ⟨k.val, by omega⟩).1
      have hu_mem : ∀ k, uList k ∈ U := fun k => (eqU ⟨k.val, by omega⟩).2
      have hu_inj : Function.Injective uList := by
        intro k₁ k₂ heq
        have hsub : (⟨k₁.val, by omega⟩ : Fin U.card) = ⟨k₂.val, by omega⟩ := eqU.injective (Subtype.ext heq)
        exact Fin.ext (by simpa using congrArg Fin.val hsub)
      let Uused : Finset (Fin M) := Finset.univ.image uList
      have hUused_sub : Uused ⊆ U := fun v hv => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv; exact hu_mem k
      have hUused_card : Uused.card = O.card := by
        rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
      let Urem := U \ Uused
      have hUrem_card : Urem.card = 2 * ((U.card - O.card) / 2) := by
        have := Finset.card_sdiff_add_card_eq_card hUused_sub
        change Urem.card + Uused.card = U.card at this; omega
      obtain ⟨fU, hfU_in, _⟩ := exists_involution_of_even ((U.card - O.card) / 2) Urem hUrem_card
      let remOf : Finset (Fin M) → Finset (Fin M) := fun C =>
        if h : ∃ k : Fin O.card, cList k = C then C.erase (repList (Classical.choose h)) else C
      have hrem_even : ∀ C ∈ compsOf F U, ∃ t, (remOf C).card = 2 * t := by
        intro C hC
        simp only [remOf]; split_ifs with h
        · obtain ⟨k, hk⟩ := h
          let k₀ := Classical.choose (⟨k, hk⟩ : ∃ k, cList k = C)
          have hk' : cList k₀ = C := Classical.choose_spec (⟨k, hk⟩ : ∃ k, cList k = C)
          have hmem : repList k₀ ∈ C := hk' ▸ hrep_mem k₀
          have hodd : C.card % 2 = 1 := hk' ▸ (Finset.mem_filter.mp (eqO k₀).2).2
          have hce := Finset.card_erase_add_one hmem
          refine ⟨(C.card - 1) / 2, ?_⟩
          change (C.erase (repList k₀)).card = 2 * ((C.card - 1) / 2); omega
        · have heven : C.card % 2 = 0 := by
            by_contra hodd
            have hCO : C ∈ O := Finset.mem_filter.mpr ⟨hC, by omega⟩
            exact h ⟨eqO.symm ⟨C, hCO⟩, by simp [cList]⟩
          exact ⟨C.card / 2, by omega⟩
      let fC : Finset (Fin M) → Fin M → Fin M := fun C =>
        if h : C ∈ compsOf F U then
          Classical.choose (exists_involution_of_even _ (remOf C) (Classical.choose_spec (hrem_even C h)))
        else id
      have hfC_in : ∀ C (hC : C ∈ compsOf F U), ∀ v ∈ remOf C,
          fC C v ∈ remOf C ∧ fC C v ≠ v ∧ fC C (fC C v) = v := fun C hC => by
        simp only [fC, dif_pos hC]
        exact (Classical.choose_spec (exists_involution_of_even _ (remOf C) (Classical.choose_spec (hrem_even C hC)))).1
      let m : Fin M → Fin M := fun v =>
        if h1 : ∃ k : Fin O.card, v = repList k then uList (Classical.choose h1)
        else if h2 : ∃ k : Fin O.card, v = uList k then repList (Classical.choose h2)
        else if v ∈ U then fU v
        else fC (compOf F U v) v
      have hru_ne : ∀ k₁ k₂, repList k₁ ≠ uList k₂ := fun k₁ k₂ h => hrep_notU k₁ (h ▸ hu_mem k₂)
      have hm_perf : IsPerfMatch F m := by
        constructor
        · intro v
          by_cases h1 : ∃ k, v = repList k
          · have hk1 : v = repList (Classical.choose h1) := Classical.choose_spec h1
            let k := Classical.choose h1
            have hmv : m v = uList k := by simp only [m, dif_pos h1]; rfl
            rw [hmv]
            have hn1 : ¬ ∃ k', uList k = repList k' := fun ⟨k', h⟩ => hru_ne k' k h.symm
            have hy2 : ∃ k', uList k = uList k' := ⟨k, rfl⟩
            simp only [m, dif_neg hn1, dif_pos hy2]
            have heq : Classical.choose hy2 = k := hu_inj (Classical.choose_spec hy2).symm
            rw [heq]; exact hk1.symm
          · by_cases h2 : ∃ k, v = uList k
            · have hk2 : v = uList (Classical.choose h2) := Classical.choose_spec h2
              let k := Classical.choose h2
              have hmv : m v = repList k := by simp only [m, dif_neg h1, dif_pos h2]; rfl
              rw [hmv]
              have hy1 : ∃ k', repList k = repList k' := ⟨k, rfl⟩
              simp only [m, dif_pos hy1]
              have heq : Classical.choose hy1 = k := hrep_inj (Classical.choose_spec hy1).symm
              rw [heq]; exact hk2.symm
            · by_cases hvU : v ∈ U
              · have hmv : m v = fU v := by simp only [m, dif_neg h1, dif_neg h2, if_pos hvU]
                have hvrem : v ∈ Urem := Finset.mem_sdiff.mpr ⟨hvU, fun h => by
                  obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h; exact h2 ⟨k, heq.symm⟩⟩
                have ⟨hfu_mem, _, hfu_inv⟩ := hfU_in v hvrem
                have hfu_U : fU v ∈ U := (Finset.mem_sdiff.mp hfu_mem).1
                have hn1 : ¬ ∃ k, fU v = repList k := fun ⟨k, h⟩ => hrep_notU k (h ▸ hfu_U)
                have hn2 : ¬ ∃ k, fU v = uList k := fun ⟨k, h⟩ => (Finset.mem_sdiff.mp hfu_mem).2
                  (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
                rw [hmv]; simp only [m, dif_neg hn1, dif_neg hn2, if_pos hfu_U]; exact hfu_inv
              · have hmv : m v = fC (compOf F U v) v := by simp only [m, dif_neg h1, dif_neg h2, if_neg hvU]
                have hCmem : compOf F U v ∈ compsOf F U :=
                  Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩, rfl⟩
                have hv_in_C : v ∈ compOf F U v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachIn.refl v hvU⟩
                have hv_rem : v ∈ remOf (compOf F U v) := by
                  simp only [remOf]; split_ifs with h
                  · exact Finset.mem_erase.mpr ⟨fun heq => h1 ⟨Classical.choose h, heq⟩, hv_in_C⟩
                  · exact hv_in_C
                have ⟨hfc_rem, _, hfc_inv⟩ := hfC_in _ hCmem v hv_rem
                have hfc_C : fC (compOf F U v) v ∈ compOf F U v := by
                  simp only [remOf] at hfc_rem; split_ifs at hfc_rem
                  · exact Finset.mem_of_mem_erase hfc_rem
                  · exact hfc_rem
                have hfc_comp : compOf F U (fC (compOf F U v) v) = compOf F U v := compOf_eq_of_mem hfc_C
                have hfc_notU : fC (compOf F U v) v ∉ U := (Finset.mem_filter.mp hfc_C).2.notMem_right
                have hn2 : ¬ ∃ k, fC (compOf F U v) v = uList k := fun ⟨k, h⟩ => hfc_notU (h ▸ hu_mem k)
                have hn1 : ¬ ∃ k, fC (compOf F U v) v = repList k := by
                  rintro ⟨k, hk⟩
                  have hkc : cList k = compOf F U v := by
                    have h1' : fC (compOf F U v) v ∈ cList k := hk ▸ hrep_mem k
                    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (eqO k).2).1
                    dsimp only [cList] at h1' ⊢
                    rw [← hu] at h1' ⊢
                    exact (compOf_eq_of_mem h1').symm.trans hfc_comp
                  have hexk : ∃ k', cList k' = compOf F U v := ⟨k, hkc⟩
                  simp only [remOf, dif_pos hexk] at hfc_rem
                  have huniq : Classical.choose hexk = k := eqO.injective (Subtype.ext ((Classical.choose_spec hexk).trans hkc.symm))
                  rw [huniq] at hfc_rem
                  exact (Finset.mem_erase.mp hfc_rem).1 hk
                rw [hmv]; simp only [m, dif_neg hn1, dif_neg hn2, if_neg hfc_notU, hfc_comp]; exact hfc_inv
        · intro v
          by_cases h1 : ∃ k, v = repList k
          · let k := Classical.choose h1
            have hk1 : v = repList k := Classical.choose_spec h1
            have hmv : m v = uList k := by simp only [m, dif_pos h1]; rfl
            rw [hmv, hk1]
            exact ((Finset.mem_filter.mp (hu_mem k)).2 _ (hru_ne k k)).symm
          · by_cases h2 : ∃ k, v = uList k
            · let k := Classical.choose h2
              have hk2 : v = uList k := Classical.choose_spec h2
              have hmv : m v = repList k := by simp only [m, dif_neg h1, dif_pos h2]; rfl
              rw [hmv, hk2]
              exact (Finset.mem_filter.mp (hu_mem k)).2 _ (hru_ne k k)
            · by_cases hvU : v ∈ U
              · have hmv : m v = fU v := by simp only [m, dif_neg h1, dif_neg h2, if_pos hvU]
                have hvrem : v ∈ Urem := Finset.mem_sdiff.mpr ⟨hvU, fun h => by
                  obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h; exact h2 ⟨k, heq.symm⟩⟩
                rw [hmv]
                exact (Finset.mem_filter.mp hvU).2 _ (hfU_in v hvrem).2.1
              · have hmv : m v = fC (compOf F U v) v := by simp only [m, dif_neg h1, dif_neg h2, if_neg hvU]
                have hCmem : compOf F U v ∈ compsOf F U :=
                  Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩, rfl⟩
                have hv_in_C : v ∈ compOf F U v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachIn.refl v hvU⟩
                have hv_rem : v ∈ remOf (compOf F U v) := by
                  simp only [remOf]; split_ifs with h
                  · exact Finset.mem_erase.mpr ⟨fun heq => h1 ⟨Classical.choose h, heq⟩, hv_in_C⟩
                  · exact hv_in_C
                have ⟨hfc_rem, hfc_ne, _⟩ := hfC_in _ hCmem v hv_rem
                have hfc_C : fC (compOf F U v) v ∈ compOf F U v := by
                  simp only [remOf] at hfc_rem; split_ifs at hfc_rem
                  · exact Finset.mem_of_mem_erase hfc_rem
                  · exact hfc_rem
                rw [hmv]
                exact hcliques (compOf F U v) hCmem v hv_in_C _ hfc_C hfc_ne.symm
      exact hno ⟨m, hm_perf⟩
    · -- Case 2: some component of F - U is not a clique -> P3 a-b-c with b ∉ U, d non-adj to b!
      push Not at hcliques
      obtain ⟨C₀, hC0, x, hx, y, hy, hxy, hnxy⟩ := hcliques
      obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hC0
      have hreach_xy : ReachIn F U x y := (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
      obtain ⟨a, b, c, hbU, hab, hbc, hac_ne, hac_nadj⟩ := non_clique_gives_p3 F U hreach_xy hxy hnxy
      have hd_ex : ∃ d : Fin M, d ≠ b ∧ ¬ F.Adj b d := by
        by_contra hall; push Not at hall
        exact hbU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨d, hdb, hbd_nadj⟩ := hd_ex
      have hbd_ne : b ≠ d := hdb.symm
      obtain ⟨m₁, hm1_inv, hm1_adj⟩ := hmax a c hac_ne hac_nadj
      obtain ⟨m₂, hm2_inv, hm2_adj⟩ := hmax b d hbd_ne hbd_nadj
      have hm1_ac : m₁ a = c := by
        by_contra hne
        refine hno ⟨m₁, hm1_inv, fun v => ?_⟩
        rcases hm1_adj v with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact h
        · exact absurd h hne
        · exact absurd (by rw [← h, hm1_inv]) hne
      have hm1_ca : m₁ c = a := by rw [← hm1_ac, hm1_inv]
      have hm2_bd : m₂ b = d := by
        by_contra hne
        refine hno ⟨m₂, hm2_inv, fun v => ?_⟩
        rcases hm2_adj v with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact h
        · exact absurd h hne
        · exact absurd (by rw [← h, hm2_inv]) hne
      have hm2_db : m₂ d = b := by rw [← hm2_bd, hm2_inv]
      have hm1_F : ∀ v, v ≠ a → v ≠ c → F.Adj v (m₁ v) := fun v hva hvc => by
        rcases hm1_adj v with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h
        · exact absurd rfl hva
        · exact absurd rfl hvc
      have hm2_F : ∀ v, v ≠ b → v ≠ d → F.Adj v (m₂ v) := fun v hvb hvd => by
        rcases hm2_adj v with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h
        · exact absurd rfl hvb
        · exact absurd rfl hvd
      -- Alternating cycle starting at b: seq 0 = b, seq 1 = m₂ b = d, seq 2 = m₁ d, ...
      let seq : ℕ → Fin M := Nat.rec b (fun k prev => if k % 2 = 0 then m₂ prev else m₁ prev)
      have hseq0 : seq 0 = b := rfl
      have hseq_even : ∀ k, k % 2 = 0 → seq (k + 1) = m₂ (seq k) := fun k hk => by simp [seq, hk]
      have hseq_odd : ∀ k, k % 2 = 1 → seq (k + 1) = m₁ (seq k) := fun k hk => by simp [seq, hk]
      have hseq1 : seq 1 = d := by change seq (0 + 1) = d; rw [hseq_even 0 rfl, hseq0, hm2_bd]
      have hm1_ne : ∀ v, m₁ v ≠ v := fun v h => by
        have h' := hm1_adj v; rw [h] at h'; exact (addEdgeGraph F a c hac_ne).loopless.irrefl v h'
      have hm2_ne : ∀ v, m₂ v ≠ v := fun v h => by
        have h' := hm2_adj v; rw [h] at h'; exact (addEdgeGraph F b d hbd_ne).loopless.irrefl v h'
      have hrep_ex : ∃ s : ℕ, ∃ r < s, seq r = seq s := by
        have hlt : (Finset.univ : Finset (Fin M)).card < (Finset.univ : Finset (Fin (M + 1))).card := by simp
        obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
          (f := fun t : Fin (M + 1) => seq t.val) (fun _ _ => Finset.mem_univ _)
        rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
        · exact ⟨j.val, i.val, h, heq⟩
        · exact ⟨i.val, j.val, h, heq.symm⟩
      obtain ⟨s, ⟨r₀, hr0_lt, hseq_eq⟩, hmin_s⟩ :
          ∃ s, (∃ r < s, seq r = seq s) ∧ ∀ s' < s, ∀ r < s', seq r ≠ seq s' := by
        let _ : DecidablePred (fun n => ∃ r < n, seq r = seq n) := Classical.decPred _
        exact ⟨Nat.find hrep_ex, Nat.find_spec hrep_ex,
          fun s' hs' r hr heq => Nat.find_min hrep_ex hs' ⟨r, hr, heq⟩⟩
      -- Prove r₀ = 0 and s is even (≥ 2)!
      have hr0_zero : r₀ = 0 := by
        by_contra hr0_pos
        by_cases hpar : r₀ % 2 = s % 2
        · by_cases hev : r₀ % 2 = 0
          · have hr1 : (r₀ - 1) % 2 = 1 := by omega
            have hs1 : (s - 1) % 2 = 1 := by omega
            have he1 : seq r₀ = m₁ (seq (r₀ - 1)) := by
              have := hseq_odd (r₀ - 1) hr1; rwa [Nat.sub_add_cancel (by omega)] at this
            have he2 : seq s = m₁ (seq (s - 1)) := by
              have := hseq_odd (s - 1) hs1; rwa [Nat.sub_add_cancel (by omega)] at this
            have heq' : seq (r₀ - 1) = seq (s - 1) := by
              have := congrArg m₁ (he1.symm.trans (hseq_eq.trans he2))
              simpa [hm1_inv] using this
            exact hmin_s (s - 1) (by omega) (r₀ - 1) (by omega) heq'
          · have hr1 : (r₀ - 1) % 2 = 0 := by omega
            have hs1 : (s - 1) % 2 = 0 := by omega
            have he1 : seq r₀ = m₂ (seq (r₀ - 1)) := by
              have := hseq_even (r₀ - 1) hr1; rwa [Nat.sub_add_cancel (by omega)] at this
            have he2 : seq s = m₂ (seq (s - 1)) := by
              have := hseq_even (s - 1) hs1; rwa [Nat.sub_add_cancel (by omega)] at this
            have heq' : seq (r₀ - 1) = seq (s - 1) := by
              have := congrArg m₂ (he1.symm.trans (hseq_eq.trans he2))
              simpa [hm2_inv] using this
            exact hmin_s (s - 1) (by omega) (r₀ - 1) (by omega) heq'
        · by_cases hev : r₀ % 2 = 1
          · have hs1 : (s - 1) % 2 = 1 := by omega
            have he1 : seq (r₀ + 1) = m₁ (seq r₀) := hseq_odd r₀ hev
            have he2 : seq s = m₁ (seq (s - 1)) := by
              have := hseq_odd (s - 1) hs1; rwa [Nat.sub_add_cancel (by omega)] at this
            have heq' : seq (r₀ + 1) = seq (s - 1) := by
              rw [he1, hseq_eq, he2, hm1_inv]
            by_cases hlt' : r₀ + 1 < s - 1
            · exact hmin_s (s - 1) (by omega) (r₀ + 1) hlt' heq'
            · have : r₀ = s - 1 := by omega
              rw [this] at hseq_eq
              exact hm1_ne (seq (s - 1)) (he2.symm.trans hseq_eq.symm)
          · have hr0_ev : r₀ % 2 = 0 := by omega
            have hs1 : (s - 1) % 2 = 0 := by omega
            have he1 : seq (r₀ + 1) = m₂ (seq r₀) := hseq_even r₀ hr0_ev
            have he2 : seq s = m₂ (seq (s - 1)) := by
              have := hseq_even (s - 1) hs1; rwa [Nat.sub_add_cancel (by omega)] at this
            have heq' : seq (r₀ + 1) = seq (s - 1) := by
              rw [he1, hseq_eq, he2, hm2_inv]
            by_cases hlt' : r₀ + 1 < s - 1
            · exact hmin_s (s - 1) (by omega) (r₀ + 1) hlt' heq'
            · have : r₀ = s - 1 := by omega
              rw [this] at hseq_eq
              exact hm2_ne (seq (s - 1)) (he2.symm.trans hseq_eq.symm)
      subst hr0_zero
      have hs_even : s % 2 = 0 := by
        by_contra hodd
        have hs1 : (s - 1) % 2 = 0 := by omega
        have he2 : seq s = m₂ (seq (s - 1)) := by
          have := hseq_even (s - 1) hs1; rwa [Nat.sub_add_cancel (by omega)] at this
        have heq1 : seq (s - 1) = seq 1 := by
          rw [hseq1, ← hm2_bd, ← hseq0, hseq_eq, he2, hm2_inv]
        by_cases hs_eq1 : s = 1
        · rw [hs_eq1, hseq1, hseq0] at hseq_eq; exact hbd_ne hseq_eq
        · exact hmin_s (s - 1) (by omega) 1 (by omega) heq1.symm
      have hs_ge2 : 2 ≤ s := by omega
      have hseq_s : seq s = b := hseq_eq.symm.trans hseq0
      have hseq_inj : ∀ i < s, ∀ j < s, seq i = seq j → i = j := by
        intro i hi j hj heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hmin_s j hj i h heq
        · exact hmin_s i hi j h heq.symm
      let Cyc : Finset (Fin M) := (Finset.range s).image seq
      have hb_Cyc : b ∈ Cyc := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hseq0⟩
      have hd_Cyc : d ∈ Cyc := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), hseq1⟩
      have hCyc_m1 : ∀ v ∈ Cyc, m₁ v ∈ Cyc := by
        intro v hv; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_range] at ht
        by_cases hodd : t % 2 = 1
        · by_cases hts : t + 1 < s
          · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr hts, hseq_odd t hodd⟩
          · have hteq : t + 1 = s := by omega
            have h1 : m₁ (seq t) = b := by rw [← hseq_odd t hodd, hteq, hseq_s]
            rw [h1]; exact hb_Cyc
        · by_cases ht0 : t = 0
          · subst ht0
            have hs1 : (s - 1) % 2 = 1 := by omega
            have h1 : seq s = m₁ (seq (s - 1)) := by have := hseq_odd (s - 1) hs1; rwa [Nat.sub_add_cancel (by omega)] at this
            have h2 : m₁ (seq 0) = seq (s - 1) := by rw [hseq0, ← hseq_s, h1, hm1_inv]
            rw [h2]; exact Finset.mem_image.mpr ⟨s - 1, Finset.mem_range.mpr (by omega), rfl⟩
          · have ht1 : (t - 1) % 2 = 1 := by omega
            have h1 : seq t = m₁ (seq (t - 1)) := by have := hseq_odd (t - 1) ht1; rwa [Nat.sub_add_cancel (by omega)] at this
            have h2 : m₁ (seq t) = seq (t - 1) := by rw [h1, hm1_inv]
            rw [h2]; exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hCyc_m2 : ∀ v ∈ Cyc, m₂ v ∈ Cyc := by
        intro v hv; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_range] at ht
        by_cases hev : t % 2 = 0
        · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), hseq_even t hev⟩
        · have ht1 : (t - 1) % 2 = 0 := by omega
          have h1 : seq t = m₂ (seq (t - 1)) := by have := hseq_even (t - 1) ht1; rwa [Nat.sub_add_cancel (by omega)] at this
          have h2 : m₂ (seq t) = seq (t - 1) := by rw [h1, hm2_inv]
          rw [h2]; exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
      by_cases ha_Cyc : a ∈ Cyc
      · -- Subcase 2b: a ∈ Cyc -> unified odd-index rerouting!
        obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp ha_Cyc
        rw [Finset.mem_range] at ht
        have hab_ne : a ≠ b := F.ne_of_adj hab
        have hcb_ne : c ≠ b := (F.ne_of_adj hbc).symm
        have had_ne : a ≠ d := fun h => hbd_nadj (h ▸ hab.symm)
        have hcd_ne : c ≠ d := fun h => hbd_nadj (h ▸ hbc)
        have ht_ge2 : 2 ≤ t := by
          by_contra hlt
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl
          · exact hab_ne (hta.symm.trans hseq0)
          · exact had_ne (hta.symm.trans hseq1)
        let k_odd := if t % 2 = 0 then t - 1 else t
        have hk_odd : k_odd % 2 = 1 := by simp only [k_odd]; split_ifs <;> omega
        have hk_prop : 3 ≤ k_odd ∧ k_odd + 1 < s ∧ F.Adj b (seq k_odd) ∧
            ((seq k_odd = a ∧ seq (k_odd + 1) = c) ∨ (seq k_odd = c ∧ seq (k_odd + 1) = a)) := by
          by_cases htev : t % 2 = 0
          · have hk_eq : k_odd = t - 1 := by simp [k_odd, htev]
            have ht1_odd : (t - 1) % 2 = 1 := by omega
            have hsc : seq (t - 1) = c := by
              have h1 : seq t = m₁ (seq (t - 1)) := by have := hseq_odd (t - 1) ht1_odd; rwa [Nat.sub_add_cancel (by omega)] at this
              rw [← hm1_ac, ← hta, h1, hm1_inv]
            have hne1 : t - 1 ≠ 1 := fun h => hcd_ne (hsc.symm.trans (by rw [h, hseq1]))
            rw [hk_eq, Nat.sub_add_cancel (by omega)]
            exact ⟨by omega, ht, hsc ▸ hbc, Or.inr ⟨hsc, hta⟩⟩
          · have hk_eq : k_odd = t := by simp [k_odd, htev]
            have hsc : seq (t + 1) = c := by rw [hseq_odd t (by omega), hta, hm1_ac]
            have hlt_s : t + 1 < s := by
              by_contra hge
              have hteq : t + 1 = s := by omega
              exact hcb_ne (hsc.symm.trans (by rw [hteq, hseq_s]))
            rw [hk_eq]
            exact ⟨by omega, hlt_s, hta ▸ hab.symm, Or.inl ⟨hta, hsc⟩⟩
        obtain ⟨hk_ge3, hk_lt, hbw_adj, hpair_ac⟩ := hk_prop
        let A₁ : Finset (Fin M) := ((Finset.range k_odd).filter (fun i => 1 ≤ i)).image seq
        have hA1_m1 : ∀ v ∈ A₁, m₁ v ∈ A₁ := by
          intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          have hi' := Finset.mem_filter.mp hi
          have hilt : i < k_odd := Finset.mem_range.mp hi'.1
          have hige : 1 ≤ i := hi'.2
          by_cases hodd : i % 2 = 1
          · rw [← hseq_odd i hodd]
            exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩
          · have hi1 : (i - 1) % 2 = 1 := by omega
            have h1 : seq i = m₁ (seq (i - 1)) := by have := hseq_odd (i - 1) hi1; rwa [Nat.sub_add_cancel (by omega)] at this
            rw [h1, hm1_inv]
            exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩
        have hA1_not_b : b ∉ A₁ := by
          intro h; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
          have hi' := Finset.mem_filter.mp hi
          have hilt : i < k_odd := Finset.mem_range.mp hi'.1; have hige : 1 ≤ i := hi'.2
          have := hseq_inj i (by omega) 0 (by omega) (heq.trans hseq0.symm); omega
        have hA1_not_w : seq k_odd ∉ A₁ := by
          intro h; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
          have hi' := Finset.mem_filter.mp hi
          have hilt : i < k_odd := Finset.mem_range.mp hi'.1
          have := hseq_inj i (by omega) k_odd (by omega) heq; omega
        have hA1_not_ac : a ∉ A₁ ∧ c ∉ A₁ := by
          have hnot_succ : seq (k_odd + 1) ∉ A₁ := by
            intro h; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
            have hi' := Finset.mem_filter.mp hi
            have hilt : i < k_odd := Finset.mem_range.mp hi'.1
            have := hseq_inj i (by omega) (k_odd + 1) hk_lt heq; omega
          rcases hpair_ac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hA1_not_w, hnot_succ⟩
          · exact ⟨hnot_succ, hA1_not_w⟩
        have hd_A1 : d ∈ A₁ := Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩, hseq1⟩
        let Bset_m := insert b (insert (seq k_odd) A₁)
        have hB_not_m2 : ∀ v ∉ Bset_m, m₂ v ∉ Bset_m := by
          intro v hv hmv
          have hv_ne_b : v ≠ b := fun h => hv (by simp [Bset_m, h])
          have hv_ne_w : v ≠ seq k_odd := fun h => hv (by simp [Bset_m, h])
          have hv_notA1 : v ∉ A₁ := fun h => hv (by simp [Bset_m, h])
          simp only [Bset_m, Finset.mem_insert] at hmv
          rcases hmv with h | h | h
          · have hvd : v = d := by rw [← hm2_bd, ← h, hm2_inv]
            exact hv_notA1 (hvd ▸ hd_A1)
          · have h1 : seq k_odd = m₂ (seq (k_odd - 1)) := by
              have := hseq_even (k_odd - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
            have h2 : v = seq (k_odd - 1) := by rw [← hm2_inv v, h, h1, hm2_inv]
            exact hv_notA1 (h2 ▸ Finset.mem_image.mpr ⟨k_odd - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩)
          · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
            have hi' := Finset.mem_filter.mp hi
            have hilt : i < k_odd := Finset.mem_range.mp hi'.1; have hige : 1 ≤ i := hi'.2
            by_cases hi1 : i = 1
            · subst hi1
              have : v = b := by rw [← hm2_inv v, ← heq, hseq1, hm2_db]
              exact hv_ne_b this
            · by_cases hev : i % 2 = 0
              · have h2 : v = seq (i + 1) := by rw [← hm2_inv v, ← heq, ← hseq_even i hev]
                by_cases hlt' : i + 1 < k_odd
                · exact hv_notA1 (h2 ▸ Finset.mem_image.mpr ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', by omega⟩, rfl⟩)
                · have : i + 1 = k_odd := by omega
                  exact hv_ne_w (h2.trans (by rw [this]))
              · have h1 : seq i = m₂ (seq (i - 1)) := by
                  have := hseq_even (i - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
                have h2 : v = seq (i - 1) := by rw [← hm2_inv v, ← heq, h1, hm2_inv]
                exact hv_notA1 (h2 ▸ Finset.mem_image.mpr ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩)
        let m : Fin M → Fin M := fun v =>
          if v = b then seq k_odd
          else @ite _ (v = seq k_odd) ((inferInstance : DecidableEq (Fin M)) v (seq k_odd)) b
            (if v ∈ A₁ then m₁ v else m₂ v)
        have hbw_ne : b ≠ seq k_odd := F.ne_of_adj hbw_adj
        refine hno ⟨m, fun v => ?_, fun v => ?_⟩
        · rcases eq_or_ne v b with rfl | hvb
          · simp [m, hbw_ne.symm]
          · rcases eq_or_ne v (seq k_odd) with hvw | hvw
            · rw [hvw]
              simp [m, hbw_ne.symm]
            · by_cases hvA : v ∈ A₁
              · have h1 := hA1_m1 v hvA
                have hnb : m₁ v ≠ b := fun h => hA1_not_b (h ▸ h1)
                have hnw : m₁ v ≠ seq k_odd := fun h => hA1_not_w (h ▸ h1)
                simp [m, hvb, hvw, hvA, h1, hnb, hnw, hm1_inv]
              · have hvB : v ∉ Bset_m := by simp [Bset_m, hvb, hvw, hvA]
                have hmvB := hB_not_m2 v hvB
                simp only [Bset_m, Finset.mem_insert, not_or] at hmvB
                simp [m, hvb, hvw, hvA, hmvB.1, hmvB.2.1, hmvB.2.2, hm2_inv]
        · rcases eq_or_ne v b with rfl | hvb
          · simp [m, hbw_adj]
          · rcases eq_or_ne v (seq k_odd) with hvw | hvw
            · rw [hvw]
              simp [m, hbw_ne.symm, hbw_adj.symm]
            · by_cases hvA : v ∈ A₁
              · simp only [m, hvb, hvw, hvA, ↓reduceIte]
                exact hm1_F v (fun h => hA1_not_ac.1 (h ▸ hvA)) (fun h => hA1_not_ac.2 (h ▸ hvA))
              · simp only [m, hvb, hvw, hvA, ↓reduceIte]
                exact hm2_F v hvb (fun h => hvA (h ▸ hd_A1))
      · -- Subcase 2a: a ∉ Cyc -> use m₁ on Cyc and m₂ outside Cyc!
        have hc_notCyc : c ∉ Cyc := fun hc => ha_Cyc (hm1_ca ▸ hCyc_m1 c hc)
        let m : Fin M → Fin M := fun v => if v ∈ Cyc then m₁ v else m₂ v
        refine hno ⟨m, fun v => ?_, fun v => ?_⟩
        · by_cases hv : v ∈ Cyc
          · simp [m, hv, hCyc_m1 v hv, hm1_inv]
          · have hmv : m₂ v ∉ Cyc := fun h => hv (hm2_inv v ▸ hCyc_m2 (m₂ v) h)
            simp [m, hv, hmv, hm2_inv]
        · by_cases hv : v ∈ Cyc
          · simp only [m, hv, ↓reduceIte]
            exact hm1_F v (fun h => ha_Cyc (h ▸ hv)) (fun h => hc_notCyc (h ▸ hv))
          · simp only [m, hv, ↓reduceIte]
            exact hm2_F v (fun h => hv (h ▸ hb_Cyc)) (fun h => hv (h ▸ hd_Cyc))

private lemma tutte_berge_barrier {M : ℕ} (F : SimpleGraph (Fin M)) (ν : ℕ)
    (hnomatch : ¬ IsOrdinaryMonomial F (ν + 1) (fun _ => 1))
    (hdef : 2 ≤ M - 2 * ν) :
    ∃ X : Finset (Fin M), X.card + (M - 2 * ν) ≤ (oddComps F X).card := by
  classical
  let δ := M - 2 * ν
  let k := δ - 2
  let F' : SimpleGraph (Fin (M + k)) := {
    Adj := fun x y => x ≠ y ∧
      if hx : x.val < M then
        if hy : y.val < M then F.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ else True
      else True
    symm := ⟨fun x y h => by
      refine ⟨h.1.symm, ?_⟩
      by_cases hx : x.val < M <;> by_cases hy : y.val < M <;> simp [hx, hy] at h ⊢
      exact h.2.symm⟩
    loopless := ⟨fun x h => h.1 rfl⟩
  }
  -- F' has no perfect matching (else F has a matching of size ν + 1)!
  have hno_perf : ¬ ∃ m : Fin (M + k) → Fin (M + k), IsPerfMatch F' m := by
    rintro ⟨m, hm_inv, hm_adj⟩
    let S : Finset (Fin M) := Finset.univ.filter (fun v => (m ⟨v.val, by omega⟩).val < M)
    let Out : Finset (Fin M) := Finset.univ \ S
    have hOut_le : Out.card ≤ k := by
      by_cases hk0 : k = 0
      · have hOut0 : Out = ∅ := by
          ext v; simp only [Out, S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, Finset.notMem_empty, iff_false, not_not]
          have := (m ⟨v.val, by omega⟩).isLt; omega
        rw [hOut0]; simp
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        let toK : Fin M → Fin k := fun v =>
          if h : (m ⟨v.val, by omega⟩).val < M then ⟨0, hkpos⟩
          else ⟨(m ⟨v.val, by omega⟩).val - M, by have := (m ⟨v.val, by omega⟩).isLt; omega⟩
        have hcardK : (Finset.univ : Finset (Fin k)).card = k := by simp
        rw [← hcardK]
        refine Finset.card_le_card_of_injOn toK (fun _ _ => Finset.mem_univ _) fun v₁ hv1 v₂ hv2 heq => ?_
        rw [Finset.mem_coe] at hv1 hv2
        have hn1 : ¬ (m ⟨v₁.val, by omega⟩).val < M := by have := (Finset.mem_sdiff.mp hv1).2; simpa [S] using this
        have hn2 : ¬ (m ⟨v₂.val, by omega⟩).val < M := by have := (Finset.mem_sdiff.mp hv2).2; simpa [S] using this
        simp only [toK, dif_neg hn1, dif_neg hn2] at heq
        have hval : (m ⟨v₁.val, by omega⟩).val = (m ⟨v₂.val, by omega⟩).val := by
          have := congrArg Fin.val heq; dsimp at this; omega
        have hmeq : m ⟨v₁.val, by omega⟩ = m ⟨v₂.val, by omega⟩ := Fin.ext hval
        have heqv := congrArg m hmeq
        simp only [hm_inv] at heqv
        exact Fin.ext (by simpa using congrArg Fin.val heqv)
    have hS_ge : 2 * ν + 2 ≤ S.card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin] at this
      change Out.card + S.card = M at this
      dsimp only [k, δ] at hOut_le; omega
    let fS : Fin M → Fin M := fun v =>
      if h : (m ⟨v.val, by omega⟩).val < M then ⟨(m ⟨v.val, by omega⟩).val, h⟩ else v
    have hfS_prop : ∀ v ∈ S, fS v ∈ S ∧ fS v ≠ v ∧ fS (fS v) = v ∧ F.Adj v (fS v) := by
      intro v hv
      have hlt : (m ⟨v.val, by omega⟩).val < M := (Finset.mem_filter.mp hv).2
      have hfv : fS v = ⟨(m ⟨v.val, by omega⟩).val, hlt⟩ := by simp [fS, hlt]
      have hm_fv : m ⟨(fS v).val, by omega⟩ = ⟨v.val, by omega⟩ := by
        have : (⟨(fS v).val, by omega⟩ : Fin (M + k)) = m ⟨v.val, by omega⟩ := Fin.ext (by simp [hfv])
        rw [this, hm_inv]
      have hfv_S : fS v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hm_fv]; exact v.isLt⟩
      have hfv_inv : fS (fS v) = v := by
        have hlt2 : (m ⟨(fS v).val, by omega⟩).val < M := (Finset.mem_filter.mp hfv_S).2
        have hstep : fS (fS v) = ⟨(m ⟨(fS v).val, by omega⟩).val, hlt2⟩ := dif_pos hlt2
        rw [hstep]
        exact Fin.ext (by simp [hm_fv])
      have hadj' := hm_adj ⟨v.val, by omega⟩
      have hadjF : F.Adj v (fS v) := by
        have h1 := hadj'.2
        simp only [v.isLt, hlt, ↓reduceDIte] at h1
        simpa [hfv] using h1
      exact ⟨hfv_S, (F.ne_of_adj hadjF).symm, hfv_inv, hadjF⟩
    let Pairs : Finset (Fin M) := S.filter (fun v => v.val < (fS v).val)
    have hS_eq_2P : S.card = 2 * Pairs.card := by
      let Pairs2 := Pairs.image fS
      have hdisj : Disjoint Pairs Pairs2 := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv2
        have h1 := (Finset.mem_filter.mp hu).2
        have h2 := (Finset.mem_filter.mp hv1).2
        have h3 := (hfS_prop u (Finset.mem_filter.mp hu).1).2.2.1
        rw [h3] at h2; omega
      have hun : Pairs ∪ Pairs2 = S := by
        ext v; simp only [Finset.mem_union, Pairs, Pairs2, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro (⟨hvS, _⟩ | ⟨u, ⟨huS, _⟩, rfl⟩)
          · exact hvS
          · exact (hfS_prop u huS).1
        · intro hvS
          have ⟨hfvS, hne, hinv, _⟩ := hfS_prop v hvS
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h).symm) with hlt | hgt
          · left; exact ⟨hvS, hlt⟩
          · right; exact ⟨fS v, ⟨hfvS, by rw [hinv]; exact hgt⟩, hinv⟩
      have hcard2 : Pairs2.card = Pairs.card := Finset.card_image_of_injOn fun u₁ h1 u₂ h2 heq => by
        have h1' := (hfS_prop u₁ (Finset.mem_filter.mp h1).1).2.2.1
        have h2' := (hfS_prop u₂ (Finset.mem_filter.mp h2).1).2.2.1
        rw [← h1', ← h2', heq]
      rw [← hun, Finset.card_union_of_disjoint hdisj, hcard2]; omega
    have hP_ge : ν + 1 ≤ Pairs.card := by omega
    let eqP : Fin Pairs.card ≃ {v : Fin M // v ∈ Pairs} := (Fintype.equivFinOfCardEq (Fintype.card_coe Pairs)).symm
    let edges : Fin (ν + 1) → Fin M × Fin M := fun t =>
      let v := (eqP ⟨t.val, by omega⟩).1
      (v, fS v)
    refine hnomatch ⟨edges, fun t => (hfS_prop _ (Finset.mem_filter.mp (eqP ⟨t.val, by omega⟩).2).1).2.2.2, fun w => ?_⟩
    have hdisj_e : ∀ t₁ t₂ : Fin (ν + 1), t₁ ≠ t₂ →
        (edges t₁).1 ≠ (edges t₂).1 ∧ (edges t₁).1 ≠ (edges t₂).2 ∧ (edges t₁).2 ≠ (edges t₂).1 ∧ (edges t₁).2 ≠ (edges t₂).2 := by
      intro t₁ t₂ hne
      let v₁ := (eqP ⟨t₁.val, by omega⟩).1
      let v₂ := (eqP ⟨t₂.val, by omega⟩).1
      have hv12 : v₁ ≠ v₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val (eqP.injective (Subtype.ext h)); simpa using this))
      have hv1P := (eqP ⟨t₁.val, by omega⟩).2
      have hv2P := (eqP ⟨t₂.val, by omega⟩).2
      have hp1 := hfS_prop v₁ (Finset.mem_filter.mp hv1P).1
      have hp2 := hfS_prop v₂ (Finset.mem_filter.mp hv2P).1
      refine ⟨hv12, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · change v₁ = fS v₂ at h
        have h1 : v₁.val < (fS v₁).val := (Finset.mem_filter.mp hv1P).2
        have h2 : v₂.val < (fS v₂).val := (Finset.mem_filter.mp hv2P).2
        rw [h, hp2.2.2.1] at h1; omega
      · change fS v₁ = v₂ at h
        have h1 : v₁.val < (fS v₁).val := (Finset.mem_filter.mp hv1P).2
        have h2 : v₂.val < (fS v₂).val := (Finset.mem_filter.mp hv2P).2
        rw [← h, hp1.2.2.1] at h2; omega
      · change fS v₁ = fS v₂ at h
        exact hv12 (by rw [← hp1.2.2.1, ← hp2.2.2.1, h])
    by_cases hw : ∃ t : Fin (ν + 1), (edges t).1 = w ∨ (edges t).2 = w
    · obtain ⟨t₀, ht0⟩ := hw
      rw [Finset.sum_eq_single t₀]
      · have hne0 : (edges t₀).1 ≠ (edges t₀).2 := F.ne_of_adj (hfS_prop _ (Finset.mem_filter.mp (eqP ⟨t₀.val, by omega⟩).2).1).2.2.2
        rcases ht0 with rfl | rfl
        · simp [hne0.symm]
        · simp [hne0]
      · intro t _ hne
        have hd := hdisj_e t t₀ hne
        rcases ht0 with rfl | rfl
        · simp [hd.1, hd.2.2.1]
        · simp [hd.2.1, hd.2.2.2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hw
      have h0 : ∑ t : Fin (ν + 1), ((if (edges t).1 = w then 1 else 0) + (if (edges t).2 = w then 1 else 0) : ℕ) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [(hw t).1, (hw t).2]
      omega
  -- Contrapositive of tutte_one_factor gives X' with X'.card < (oddComps F' X').card!
  have hviol : ∃ X' : Finset (Fin (M + k)), X'.card < (oddComps F' X').card := by
    by_contra hall; push Not at hall
    exact hno_perf (tutte_one_factor _ F' rfl hall)
  obtain ⟨X', hX'lt⟩ := hviol
  -- Every added vertex (≥ M) MUST lie in X'!
  have hall_added : ∀ z : Fin (M + k), M ≤ z.val → z ∈ X' := by
    intro z hz
    by_contra hznot
    -- Every vertex outside X' is adjacent to or equal to z, so compsOf F' X' has card ≤ 1!
    have hcomp_le1 : (oddComps F' X').card ≤ 1 := by
      have hsub : oddComps F' X' ⊆ {compOf F' X' z} := by
        intro C hC
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
        have huX : u ∉ X' := (Finset.mem_sdiff.mp hu).2
        have hreach : ReachIn F' X' z u := by
          by_cases hzu : z = u
          · subst hzu; exact ReachIn.refl z hznot
          · refine ReachIn.step z z u (ReachIn.refl z hznot) huX ⟨hzu, ?_⟩
            have hnotM : ¬ z.val < M := by omega
            simp [hnotM]
        exact Finset.mem_singleton.mpr (compOf_eq_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩))
      exact le_trans (Finset.card_le_card hsub) (by simp)
    by_cases hX0 : X'.card = 0
    · have hXemp : X' = ∅ := Finset.card_eq_zero.mp hX0
      have hcard_all : (compOf F' X' z).card = M + k := by
        have hcomp_univ : compOf F' X' z = Finset.univ := by
          ext u; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases hzu : z = u
          · subst hzu; exact ReachIn.refl z hznot
          · refine ReachIn.step z z u (ReachIn.refl z hznot) (by simp [hXemp]) ⟨hzu, ?_⟩
            have hnotM : ¬ z.val < M := by omega
            simp [hnotM]
        rw [hcomp_univ, Finset.card_univ, Fintype.card_fin]
      have heven_tot : (M + k) % 2 = 0 := by dsimp only [k, δ]; omega
      obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < (oddComps F' X').card)
      have hCeq : C = compOf F' X' z := by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
        have huX : u ∉ X' := (Finset.mem_sdiff.mp hu).2
        by_cases hzu : z = u
        · subst hzu; rfl
        · have hreach : ReachIn F' X' z u := ReachIn.step z z u (ReachIn.refl z hznot) huX ⟨hzu, by simp [show ¬ z.val < M by omega]⟩
          exact compOf_eq_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
      have hodd := (Finset.mem_filter.mp hC).2
      rw [hCeq, hcard_all] at hodd; omega
    · omega
  let emb : Fin M → Fin (M + k) := fun v => ⟨v.val, by omega⟩
  let X : Finset (Fin M) := Finset.univ.filter (fun v => emb v ∈ X')
  have hX'_card : X'.card = X.card + k := by
    let OldX := X'.filter (fun x => x.val < M)
    let NewX := X'.filter (fun x => ¬ x.val < M)
    have hdisj : Disjoint OldX NewX := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun : OldX ∪ NewX = X' := by ext x; simp only [OldX, NewX, Finset.mem_union, Finset.mem_filter]; by_cases h : x.val < M <;> simp [h]
    have hOld : OldX.card = X.card := by
      refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro v hv; exact ⟨emb v, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, v.isLt⟩, Fin.ext rfl⟩
    have hNew : NewX.card = k := by
      conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ]
      refine Finset.card_bij (fun x hx => ⟨x.val - M, by have := (Finset.mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx1 x₂ hx2 h
        have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j _
        exact ⟨⟨M + j.val, by omega⟩, Finset.mem_filter.mpr ⟨hall_added ⟨M + j.val, by omega⟩ (by change M ≤ M + j.val; omega), by change ¬ M + j.val < M; omega⟩, Fin.ext (by simp)⟩
    rw [← hun, Finset.card_union_of_disjoint hdisj, hOld, hNew]
  -- Bijection between oddComps F X and oddComps F' X'!
  have hreach_iff : ∀ u v : Fin M, ReachIn F X u v ↔ ReachIn F' X' (emb u) (emb v) := by
    intro u v; constructor
    · intro hr; induction hr with
      | refl ha => exact ReachIn.refl (emb u) (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      | step b c _ hc hbc ih =>
        exact ReachIn.step (emb u) (emb b) (emb c) ih (fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          ⟨fun h => F.ne_of_adj hbc (Fin.ext (by simpa [emb] using congrArg Fin.val h)), by simp [emb, b.isLt, c.isLt, hbc]⟩
    · intro hr
      have hgen : ∀ x y : Fin (M + k), ReachIn F' X' x y →
          ∀ (hx : x.val < M) (hy : y.val < M), ReachIn F X ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
        intro x y h; induction h with
        | refl ha =>
          intro haM _
          exact ReachIn.refl ⟨x.val, haM⟩ (fun h => ha (Finset.mem_filter.mp h).2)
        | step b c hab hc hbc ih =>
          intro haM hcM
          have hbM : b.val < M := by by_contra hge; exact hab.notMem_right (hall_added b (by omega))
          have hadjF : F.Adj ⟨b.val, hbM⟩ ⟨c.val, hcM⟩ := by
            have h2 := hbc.2; simp only [hbM, hcM, ↓reduceDIte] at h2; exact h2
          exact ReachIn.step _ _ _ (ih haM hbM) (fun h => hc (Finset.mem_filter.mp h).2) hadjF
      exact hgen (emb u) (emb v) hr u.isLt v.isLt
  have hcomp_map : ∀ u : Fin M, compOf F' X' (emb u) = (compOf F X u).image emb := by
    intro u; ext y; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      have hyM : y.val < M := by by_contra hge; exact hr.notMem_right (hall_added y (by omega))
      exact ⟨⟨y.val, hyM⟩, (hreach_iff u ⟨y.val, hyM⟩).mpr hr, Fin.ext rfl⟩
    · rintro ⟨v, hr, rfl⟩; exact (hreach_iff u v).mp hr
  have hodd_eq : (oddComps F' X').card = (oddComps F X).card := by
    refine Finset.card_bij (fun C' _ => Finset.univ.filter (fun v : Fin M => emb v ∈ C')) ?_ ?_ ?_
    · intro C' hC'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC').1
      have hxX : x ∉ X' := (Finset.mem_sdiff.mp hx).2
      have hxM : x.val < M := by by_contra hge; exact hxX (hall_added x (by omega))
      let u : Fin M := ⟨x.val, hxM⟩
      have hxu : x = emb u := Fin.ext rfl
      have hfilt_eq : Finset.univ.filter (fun v : Fin M => emb v ∈ compOf F' X' x) = compOf F X u := by
        ext v; rw [hxu, hcomp_map u]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨w, hw, heq⟩ => by have : w = v := Fin.ext (by simpa [emb] using congrArg Fin.val heq); exact this ▸ hw,
          fun hv => ⟨v, hv, rfl⟩⟩
      rw [hfilt_eq]
      have hcard_eq : (compOf F X u).card = (compOf F' X' x).card := by
        rw [hxu, hcomp_map u, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h))]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hxX (Finset.mem_filter.mp h).2⟩, rfl⟩,
        by rw [hcard_eq]; exact (Finset.mem_filter.mp hC').2⟩
    · intro C₁' h1 C₂' h2 heq
      have hsubM : ∀ C' ∈ oddComps F' X', ∀ y ∈ C', y.val < M := fun C' hC' y hy => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC').1
        by_contra hge; exact (Finset.mem_filter.mp hy).2.notMem_right (hall_added y (by omega))
      ext y; constructor <;> intro hy
      · have hyM := hsubM C₁' h1 y hy
        have hmem : (⟨y.val, hyM⟩ : Fin M) ∈ Finset.univ.filter (fun v => emb v ∈ C₁') :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        rw [heq] at hmem; exact (Finset.mem_filter.mp hmem).2
      · have hyM := hsubM C₂' h2 y hy
        have hmem : (⟨y.val, hyM⟩ : Fin M) ∈ Finset.univ.filter (fun v => emb v ∈ C₂') :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2
    · intro C hC
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
      have huX : u ∉ X := (Finset.mem_sdiff.mp hu).2
      have hC'mem : compOf F' X' (emb u) ∈ oddComps F' X' := by
        have hcard_eq : (compOf F' X' (emb u)).card = (compOf F X u).card := by
          rw [hcomp_map u, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h))]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨emb u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => huX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩, rfl⟩,
          by rw [hcard_eq]; exact (Finset.mem_filter.mp hC).2⟩
      refine ⟨compOf F' X' (emb u), hC'mem, ?_⟩
      ext v; rw [hcomp_map u]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨w, hw, heq⟩ => by have : w = v := Fin.ext (by simpa [emb] using congrArg Fin.val heq); exact this ▸ hw,
        fun hv => ⟨v, hv, rfl⟩⟩
  -- Parity: M ≡ X.card + (oddComps F X).card (mod 2), and δ = M - 2 * ν ≡ M (mod 2)!
  have hparity : (X.card + (oddComps F X).card) % 2 = M % 2 := by
    have hun := compsOf_biUnion F X
    have hdisjX : Disjoint X (Finset.univ \ X) := Finset.disjoint_sdiff
    have hpart : X.card + ∑ C ∈ compsOf F X, C.card = M := by
      have h1 : (X ∪ (Finset.univ \ X)).card = M := by
        rw [Finset.union_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisjX] at h1
      have h2 : (Finset.univ \ X).card = ∑ C ∈ compsOf F X, C.card := by
        rw [← hun]
        exact Finset.card_biUnion fun C₁ h1 C₂ h2 hne => compsOf_disjoint h1 h2 hne
      omega
    have hmod := sum_mod_two_eq_filter_odd (compsOf F X) Finset.card
    change (∑ C ∈ compsOf F X, C.card) % 2 = (oddComps F X).card % 2 at hmod
    omega
  refine ⟨X, ?_⟩
  dsimp only [k, δ] at hX'_card hX'lt
  omega

/-! Lemma 3.7: Induced matching of size max 1 (b - 2 * ν_B) in G[B] -/

private lemma lemma_3_7_induced_matching {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n)
    (hBne : (Bset G a).Nonempty) :
    let B := Bset G a
    let b := ∑ v ∈ B, a v
    let νB := nuVal (indGraph G B) a
    let m := max 1 (b - 2 * νB)
    ∃ eu ev : Fin m → Fin n,
      (∀ t, eu t ∈ B ∧ ev t ∈ B ∧ G.Adj (eu t) (ev t)) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ →
        eu t₁ ≠ eu t₂ ∧ eu t₁ ≠ ev t₂ ∧ ev t₁ ≠ eu t₂ ∧ ev t₁ ≠ ev t₂ ∧
        ¬ G.Adj (eu t₁) (eu t₂) ∧ ¬ G.Adj (eu t₁) (ev t₂) ∧
        ¬ G.Adj (ev t₁) (eu t₂) ∧ ¬ G.Adj (ev t₁) (ev t₂)) := by
  classical
  intro B b νB m
  have ⟨_, _, _, ⟨μB, hμB_adj, hμB_row, hμB_col⟩, _, _⟩ := canonical_decomp G a
  by_cases hδ : b - 2 * νB ≤ 1
  · have hm1 : m = 1 := by dsimp only [m]; omega
    obtain ⟨u₀, hu0⟩ := hBne
    have ha0 : 0 < a u₀ := (Finset.mem_filter.mp hu0).2.1
    have hsum0 : ∑ v ∈ B, μB u₀ v = a u₀ := hμB_row u₀ hu0
    have hexv : ∃ v ∈ B, 0 < μB u₀ v := by
      by_contra hno; push Not at hno
      have : ∑ v ∈ B, μB u₀ v = 0 := Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hno v hv)
      omega
    obtain ⟨v₀, hv0, hpos⟩ := hexv
    exact ⟨fun _ => u₀, fun _ => v₀, fun _ => ⟨hu0, hv0, (hμB_adj u₀ v₀ hpos).2.2⟩,
      fun t₁ t₂ hne => absurd (Fin.ext (by omega)) hne⟩
  · have hδ2 : 2 ≤ b - 2 * νB := by omega
    have hm_eq : m = b - 2 * νB := by dsimp only [m]; omega
    obtain ⟨proj, hproj_B, hproj_card⟩ := exists_tList B a
    let F : SimpleGraph (Fin b) := {
      Adj := fun x y => G.Adj (proj x) (proj y)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => G.loopless.irrefl (proj x) h⟩
    }
    -- No matching of size νB + 1 in F (else IsOrdinaryMonomial (indGraph G B) (νB + 1) a)!
    have hnomatch : ¬ IsOrdinaryMonomial F (νB + 1) (fun _ => 1) := by
      rintro ⟨edges, hadj, hcap⟩
      have hordB : IsOrdinaryMonomial (indGraph G B) (νB + 1) a := by
        refine ⟨fun t => (proj (edges t).1, proj (edges t).2),
          fun t => ⟨hproj_B _, hproj_B _, hadj t⟩, fun w => ?_⟩
        by_cases hwB : w ∈ B
        · rw [← hproj_card w hwB]
          calc ∑ t : Fin (νB + 1), ((if proj (edges t).1 = w then 1 else 0) + (if proj (edges t).2 = w then 1 else 0) : ℕ)
              = ∑ t : Fin (νB + 1), ∑ x ∈ Finset.univ.filter (fun x : Fin b => proj x = w),
                  ((if (edges t).1 = x then 1 else 0) + (if (edges t).2 = x then 1 else 0) : ℕ) :=
                Finset.sum_congr rfl fun t _ => by
                  rw [Finset.sum_add_distrib]
                  congr 1
                  · by_cases h : proj (edges t).1 = w
                    · rw [if_pos h, Finset.sum_eq_single (edges t).1]
                      · simp
                      · intro x _ hne; simp [hne.symm]
                      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (edges t).1, h⟩) hnot
                    · rw [if_neg h]; symm; refine Finset.sum_eq_zero fun x hx => ?_
                      have hne : (edges t).1 ≠ x := fun heq => h (heq ▸ (Finset.mem_filter.mp hx).2)
                      simp [hne]
                  · by_cases h : proj (edges t).2 = w
                    · rw [if_pos h, Finset.sum_eq_single (edges t).2]
                      · simp
                      · intro x _ hne; simp [hne.symm]
                      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (edges t).2, h⟩) hnot
                    · rw [if_neg h]; symm; refine Finset.sum_eq_zero fun x hx => ?_
                      have hne : (edges t).2 ≠ x := fun heq => h (heq ▸ (Finset.mem_filter.mp hx).2)
                      simp [hne]
            _ = ∑ x ∈ Finset.univ.filter (fun x : Fin b => proj x = w),
                  ∑ t : Fin (νB + 1), ((if (edges t).1 = x then 1 else 0) + (if (edges t).2 = x then 1 else 0) : ℕ) :=
                Finset.sum_comm
            _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin b => proj x = w), 1 := Finset.sum_le_sum fun x _ => hcap x
            _ = (Finset.univ.filter (fun x : Fin b => proj x = w)).card := by simp
        · have h0 : ∑ t : Fin (νB + 1), ((if proj (edges t).1 = w then 1 else 0) + (if proj (edges t).2 = w then 1 else 0) : ℕ) = 0 :=
            Finset.sum_eq_zero fun t _ => by
              have h1 : proj (edges t).1 ≠ w := fun h => hwB (h ▸ hproj_B _)
              have h2 : proj (edges t).2 ≠ w := fun h => hwB (h ▸ hproj_B _)
              simp [h1, h2]
          dsimp only; rw [h0]; exact Nat.zero_le _
      have := (isOrdinary_iff_le_nuVal (indGraph G B) (νB + 1) a).mp hordB
      dsimp only [νB] at this; omega
    obtain ⟨X, hXbar⟩ := tutte_berge_barrier F νB hnomatch hδ2
    let Single := (oddComps F X).filter (fun C => C.card = 1)
    let Big := (oddComps F X).filter (fun C => 3 ≤ C.card)
    have hsplit_odd : Single.card + Big.card = (oddComps F X).card := by
      have hdisj : Disjoint Single Big := Finset.disjoint_left.mpr fun C h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hun : Single ∪ Big = oddComps F X := by
        ext C; simp only [Single, Big, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; have hodd := (Finset.mem_filter.mp h).2
          by_cases h1 : C.card = 1
          · left; exact ⟨h, h1⟩
          · right; exact ⟨h, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    -- 6-line μB bound: Single.card ≤ X.card!
    have hSingle_le_X : Single.card ≤ X.card := by
      let I₁ : Finset (Fin b) := Single.biUnion id
      have hI1_card : I₁.card = Single.card := by
        have hcardI : I₁.card = ∑ C ∈ Single, C.card :=
          Finset.card_biUnion fun C₁ h1 C₂ h2 hne =>
            compsOf_disjoint (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 hne
        rw [hcardI]
        calc ∑ C ∈ Single, C.card = ∑ _C ∈ Single, 1 := Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2
          _ = Single.card := by simp
      let Sset : Finset (Fin n) := I₁.image proj
      have hSset_B : Sset ⊆ B := fun u hu => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact hproj_B x
      let NS : Finset (Fin n) := B.filter (fun v => ∃ u ∈ Sset, G.Adj u v)
      have hI1_le_S : I₁.card ≤ ∑ u ∈ Sset, a u := by
        have hsub : I₁ ⊆ Finset.univ.filter (fun x : Fin b => proj x ∈ Sset) := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem proj hx⟩
        have hcard_pre : (Finset.univ.filter (fun x : Fin b => proj x ∈ Sset)).card = ∑ u ∈ Sset, a u := by
          have hun : Finset.univ.filter (fun x : Fin b => proj x ∈ Sset) =
              Sset.biUnion (fun u => Finset.univ.filter (fun x : Fin b => proj x = u)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            exact ⟨fun h => ⟨proj x, h, rfl⟩, fun ⟨u, hu, heq⟩ => heq ▸ hu⟩
          rw [hun, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun u hu => hproj_card u (hSset_B hu)
          · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← hcard_pre]; exact Finset.card_le_card hsub
      have hNS_sub_X : Finset.univ.filter (fun y : Fin b => proj y ∈ NS) ⊆ X := by
        intro y hy
        obtain ⟨u, huS, huv⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
        obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp huS
        obtain ⟨C, hCS, hxC⟩ := Finset.mem_biUnion.mp hxI
        have hC_card1 : C.card = 1 := (Finset.mem_filter.mp hCS).2
        have hC_comp : C ∈ compsOf F X := (Finset.mem_filter.mp (Finset.mem_filter.mp hCS).1).1
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC_comp
        have hx_notX : x ∉ X := (Finset.mem_filter.mp hxC).2.notMem_right
        have hC_eq : compOf F X z = compOf F X x := (compOf_eq_of_mem hxC).symm
        by_contra hy_notX
        have hy_in : y ∈ compOf F X z := by
          rw [hC_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachIn.step x x y (ReachIn.refl x hx_notX) hy_notX huv⟩
        have hxy : y = x := by
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hC_card1
          have h1 : x = w := Finset.mem_singleton.mp (hw ▸ hxC)
          have h2 : y = w := Finset.mem_singleton.mp (hw ▸ hy_in)
          exact h2.trans h1.symm
        exact G.loopless.irrefl (proj x) (hxy ▸ huv)
      have hNS_le_X : ∑ v ∈ NS, a v ≤ X.card := by
        have hcard_pre : (Finset.univ.filter (fun y : Fin b => proj y ∈ NS)).card = ∑ v ∈ NS, a v := by
          have hun : Finset.univ.filter (fun y : Fin b => proj y ∈ NS) =
              NS.biUnion (fun v => Finset.univ.filter (fun y : Fin b => proj y = v)) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            exact ⟨fun h => ⟨proj y, h, rfl⟩, fun ⟨v, hv, heq⟩ => heq ▸ hv⟩
          rw [hun, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun v hv => hproj_card v (Finset.mem_filter.mp hv).1
          · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro y h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← hcard_pre]; exact Finset.card_le_card hNS_sub_X
      have hS_le_NS : ∑ u ∈ Sset, a u ≤ ∑ v ∈ NS, a v := by
        calc ∑ u ∈ Sset, a u = ∑ u ∈ Sset, ∑ v ∈ B, μB u v :=
              Finset.sum_congr rfl fun u hu => (hμB_row u (hSset_B hu)).symm
          _ = ∑ u ∈ Sset, ∑ v ∈ NS, μB u v := Finset.sum_congr rfl fun u hu =>
              (Finset.sum_subset (Finset.filter_subset _ B) fun v hvB hvNS => by
                by_contra hne
                have hadj := (hμB_adj u v (Nat.pos_of_ne_zero hne)).2.2
                exact hvNS (Finset.mem_filter.mpr ⟨hvB, u, hu, hadj⟩)).symm
          _ = ∑ v ∈ NS, ∑ u ∈ Sset, μB u v := Finset.sum_comm
          _ ≤ ∑ v ∈ NS, ∑ u ∈ B, μB u v := Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset hSset_B
          _ = ∑ v ∈ NS, a v := Finset.sum_congr rfl fun v hv => hμB_col v (Finset.mem_filter.mp hv).1
      omega
    have hm_le_Big : m ≤ Big.card := by omega
    -- Each C ∈ Big has an edge (x, y) in F inside C!
    have hBig_edge : ∀ C ∈ Big, ∃ p : Fin b × Fin b, p.1 ∈ C ∧ p.2 ∈ C ∧ F.Adj p.1 p.2 := by
      intro C hC
      have hC3 : 3 ≤ C.card := (Finset.mem_filter.mp hC).2
      have hCcomp : C ∈ compsOf F X := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hCcomp
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (compOf F X z).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one hx; omega : 0 < ((compOf F X z).erase x).card)
      have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hyC : y ∈ compOf F X z := Finset.mem_of_mem_erase hy
      have hr : ReachIn F X x y := (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hyC).2
      cases hr with
      | refl _ => exact absurd rfl hxy
      | step v _ hxv _ hvy =>
        have hvC : v ∈ compOf F X z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hxv⟩
        exact ⟨(v, y), hvC, hyC, hvy⟩
    let eqBig : Fin Big.card ≃ {C : Finset (Fin b) // C ∈ Big} := (Fintype.equivFinOfCardEq (Fintype.card_coe Big)).symm
    let pickC : Fin m → Finset (Fin b) := fun t => (eqBig ⟨t.val, by omega⟩).1
    have hpickC_mem : ∀ t, pickC t ∈ Big := fun t => (eqBig ⟨t.val, by omega⟩).2
    let pickE : Fin m → Fin b × Fin b := fun t => Classical.choose (hBig_edge (pickC t) (hpickC_mem t))
    have hpickE : ∀ t, (pickE t).1 ∈ pickC t ∧ (pickE t).2 ∈ pickC t ∧ F.Adj (pickE t).1 (pickE t).2 :=
      fun t => Classical.choose_spec (hBig_edge (pickC t) (hpickC_mem t))
    let eu : Fin m → Fin n := fun t => proj (pickE t).1
    let ev : Fin m → Fin n := fun t => proj (pickE t).2
    refine ⟨eu, ev, fun t => ⟨hproj_B _, hproj_B _, (hpickE t).2.2⟩, fun t₁ t₂ hne => ?_⟩
    have hCne : pickC t₁ ≠ pickC t₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val (eqBig.injective (Subtype.ext h)); simpa using this))
    have hnoF : ∀ p ∈ pickC t₁, ∀ q ∈ pickC t₂, ¬ F.Adj p q := by
      intro p hp q hq hadj
      obtain ⟨z₁, _, h1⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hpickC_mem t₁)).1).1
      obtain ⟨z₂, _, h2⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hpickC_mem t₂)).1).1
      rw [← h1] at hp; rw [← h2] at hq
      have hreach : ReachIn F X z₁ z₂ :=
        ((Finset.mem_filter.mp hp).2.trans (ReachIn.step p p q (ReachIn.refl p (Finset.mem_filter.mp hp).2.notMem_right)
          (Finset.mem_filter.mp hq).2.notMem_right hadj)).trans (Finset.mem_filter.mp hq).2.symm
      exact hCne (h1.symm.trans ((compOf_eq_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)).symm.trans h2))
    have h1 := hpickE t₁; have h2 := hpickE t₂
    have hn11 : ¬ G.Adj (eu t₁) (eu t₂) := hnoF _ h1.1 _ h2.1
    have hn12 : ¬ G.Adj (eu t₁) (ev t₂) := hnoF _ h1.1 _ h2.2.1
    have hn21 : ¬ G.Adj (ev t₁) (eu t₂) := hnoF _ h1.2.1 _ h2.1
    have hn22 : ¬ G.Adj (ev t₁) (ev t₂) := hnoF _ h1.2.1 _ h2.2.1
    refine ⟨?_, ?_, ?_, ?_, hn11, hn12, hn21, hn22⟩
    · intro heq; exact hn12 (heq ▸ h2.2.2)
    · intro heq; exact hn11 (heq ▸ h2.2.2.symm)
    · intro heq; exact hn22 (heq ▸ h2.2.2)
    · intro heq; exact hn21 (heq ▸ h2.2.2.symm)

/-! ### Part 5C: Proposition 3.5, Theorem 3.8, finite regularity bound, and Minh's Regularity Conjecture -/

private theorem chen_hu_theorem_3_8 {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) (s : ℕ) (hs : 0 < s) {r : ℤ}
    (hregG : QRegLe K (fun a => ¬ IsSymbolicMonomial G s a) r) :
    QRegLe K (fun a => IsSymbolicMonomial G s a ∧ ¬ IsOrdinaryMonomial G s a) r := by
  classical
  let D : Exponent n → Prop := fun a => IsSymbolicMonomial G s a ∧ ¬ IsOrdinaryMonomial G s a
  have hD_quot : IsMonomialQuot D := isMonomialQuot_diff (isMonomialIdeal_symbolic G s) (isMonomialIdeal_ordinary G s)
  -- Step 1: Every slice Slice a₀ has QRegLe K (Slice a₀) r!
  have hslice_bound : ∀ a₀ : Exponent n, D a₀ →
      let B := Bset G a₀
      let NB := NClosed G B
      let H := Hset G B
      let j := tauVal (indGraph G H) a₀
      QRegLe K (fun a => Bset G a = B ∧ (∀ w ∈ NB, a w = a₀ w) ∧ tauVal (indGraph G H) a = j ∧ D a) r := by
    intro a₀ ha0 B NB H j
    let T := Tset G B
    let b := ∑ v ∈ B, a₀ v
    let d := ∑ t ∈ T, a₀ t
    let νB := nuVal (indGraph G B) a₀
    have ⟨hq0, hnu0, htau0, _, _, _⟩ := canonical_decomp G a₀
    have hBne : B.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have htau_empty : tauVal (indGraph G B) a₀ = 0 := by
        have hle : tauVal (indGraph G B) a₀ ≤ ∑ u ∈ (∅ : Finset (Fin n)), a₀ u :=
          Finset.inf'_le (f := fun C => ∑ u ∈ C, a₀ u)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (∅ : Finset (Fin n)),
              fun u v h => absurd (hemp ▸ h.1) (Finset.notMem_empty _)⟩)
        simpa using hle
      have hnu_empty : nuVal (indGraph G B) a₀ = 0 := by
        by_contra hne0
        have hord1 := (isOrdinary_iff_le_nuVal (indGraph G B) 1 a₀).mpr (Nat.pos_of_ne_zero hne0)
        obtain ⟨e, hadj, _⟩ := hord1
        exact Finset.notMem_empty _ (hemp ▸ (hadj ⟨0, Nat.zero_lt_one⟩).1)
      have hsym0 := (isSymbolic_iff_le_tauVal G s a₀).mp ha0.1
      have hord0 : ¬ s ≤ nuVal G a₀ := fun h => ha0.2 ((isOrdinary_iff_le_nuVal G s a₀).mpr h)
      dsimp only [B, T, H] at htau_empty hnu_empty htau0 hnu0
      omega
    let m := max 1 (b - 2 * νB)
    have hm_pos : 0 < m := by dsimp only [m]; omega
    obtain ⟨eu, ev, heB, he_ind⟩ := lemma_3_7_induced_matching G a₀ hBne
    have he_disj_H : ∀ t : Fin m, ∀ w ∈ H, ¬ G.Adj (eu t) w ∧ ¬ G.Adj (ev t) w ∧ eu t ≠ w ∧ ev t ≠ w := by
      intro t w hwH
      have hwnNB := (Finset.mem_sdiff.mp hwH).2
      have h1 := (heB t).1; have h2 := (heB t).2.1
      refine ⟨fun h => hwnNB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨eu t, h1, h⟩⟩),
        fun h => hwnNB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ev t, h2, h⟩⟩),
        fun h => hwnNB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (h ▸ h1)⟩),
        fun h => hwnNB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (h ▸ h2)⟩)⟩
    have hregH := matching_plus_residual_lower_bound K G s hs H m hm_pos eu ev
      (fun t => (heB t).2.2) he_disj_H he_ind hregG
    obtain ⟨tList, htList, hcard_t⟩ := exists_tList T a₀
    let U : Fin d → Finset (Fin n) := fun i => Finset.univ.filter (fun w => w ∈ H ∧ G.Adj (tList i) w)
    have hregW := chen_hu_theorem_3_6 K (indGraph G H) j d U hregH
    have hslice_eq := lemma_3_4_slice G s a₀ ha0 tList htList hcard_t
    have hregS := qreg_fix_coords K NB a₀ (InW (indGraph G H) j d U)
      (fun a => Bset G a = B ∧ (∀ w ∈ NB, a w = a₀ w) ∧ tauVal (indGraph G H) a = j ∧ D a)
      (fun a => hslice_eq a) _ hregW
    -- Arithmetic check: (2*j + d) + ∑_{NB} a₀ = b + 2*(d + j) ≤ 2*s + m - 2!
    have hsum_NB : ∑ u ∈ NB, a₀ u = b + d := by
      have hB_sub_NB : B ⊆ NB := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩
      have hun : B ∪ T = NB := Finset.union_sdiff_of_subset hB_sub_NB
      have hdisj : Disjoint B T := Finset.disjoint_sdiff
      rw [← hun, Finset.sum_union hdisj]
    have h2nuB_le_b : 2 * νB ≤ b := by
      have hordB := (isOrdinary_iff_le_nuVal (indGraph G B) νB a₀).mpr le_rfl
      obtain ⟨edges, hadj, hcap⟩ := hordB
      calc 2 * νB = ∑ _t : Fin νB, 2 := by simp [mul_comm]
        _ = ∑ t : Fin νB, ∑ u ∈ B, ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) :=
            Finset.sum_congr rfl fun t _ => by rw [Finset.sum_add_distrib]; simp [(hadj t).1, (hadj t).2.1]
        _ = ∑ u ∈ B, ∑ t : Fin νB, ((if (edges t).1 = u then 1 else 0) + (if (edges t).2 = u then 1 else 0) : ℕ) :=
            Finset.sum_comm
        _ ≤ ∑ u ∈ B, a₀ u := Finset.sum_le_sum fun u _ => hcap u
    have hnu_lt : nuVal G a₀ < s := by
      by_contra hge; exact ha0.2 ((isOrdinary_iff_le_nuVal G s a₀).mpr (by omega))
    have harith : (2 * j + d) + (b + d) ≤ 2 * s + m - 2 := by
      dsimp only [m, νB, b, d, j, B, T, H] at hnu0 h2nuB_le_b ⊢
      omega
    refine qreg_mono_r K hregS ?_
    rw [hsum_NB]
    have h2sm : 2 ≤ 2 * s + m := by omega
    omega
  -- Step 2: Fixed (q, b) layer via qreg_disjoint_pieces!
  let Layer : ℕ → ℕ → Exponent n → Prop := fun q b a => D a ∧ qVal G a = q ∧ (∑ v ∈ Bset G a, a v) = b
  have hlayer_bound : ∀ q b : ℕ, QRegLe K (Layer q b) r := by
    intro q b
    let Piece : (Finset (Fin n) × Exponent n × ℕ) → Exponent n → Prop := fun t a =>
      Layer q b a ∧ Bset G a = t.1 ∧ (∀ w ∈ NClosed G t.1, a w = t.2.1 w) ∧
      (∀ w ∉ NClosed G t.1, t.2.1 w = 0) ∧ tauVal (indGraph G (Hset G t.1)) a = t.2.2
    have hstep_same : ∀ a c : Exponent n, leVec a c → Layer q b a → Layer q b c →
        Bset G c = Bset G a ∧ (∀ w ∈ NClosed G (Bset G a), c w = a w) ∧
        tauVal (indGraph G (Hset G (Bset G a))) c = tauVal (indGraph G (Hset G (Bset G a))) a := by
      intro a c hac ha hc
      have ⟨_, _, hst⟩ := lemma_3_3_leVec G ((∑ w, c w) - (∑ w, a w)) a c hac rfl
      have ⟨hBc, hNc⟩ := hst (hc.2.1.trans ha.2.1.symm) (hc.2.2.trans ha.2.2.symm)
      have hqa := (canonical_decomp G a).1
      have hqc := (canonical_decomp G c).1
      have hd_eq : ∑ v ∈ Tset G (Bset G a), c v = ∑ v ∈ Tset G (Bset G a), a v :=
        Finset.sum_congr rfl fun v hv => hNc v (Finset.sdiff_subset hv)
      have hb_eq : ∑ v ∈ Bset G a, c v = ∑ v ∈ Bset G a, a v := by
        have h1 := hc.2.2.trans ha.2.2.symm; rw [hBc] at h1; exact h1
      have hj_eq : tauVal (indGraph G (Hset G (Bset G a))) c = tauVal (indGraph G (Hset G (Bset G a))) a := by
        rw [hBc] at hqc
        have hqa_eq := ha.2.1; have hqc_eq := hc.2.1; omega
      exact ⟨hBc, hNc, hj_eq⟩
    refine qreg_disjoint_pieces K (ι := Finset (Fin n) × Exponent n × ℕ) (M := Layer q b) (P := Piece) ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha
      refine ⟨(Bset G a, fun w => if w ∈ NClosed G (Bset G a) then a w else 0, tauVal (indGraph G (Hset G (Bset G a))) a),
        ha, rfl, fun w hw => by simp [hw], fun w hw => by simp [hw], rfl⟩
    · exact fun _ _ h => h.1
    · intro ⟨B₁, α₁, j₁⟩ ⟨B₂, α₂, j₂⟩ a h1 h2
      have hB : B₁ = B₂ := h1.2.1.symm.trans h2.2.1
      subst hB
      have hj : j₁ = j₂ := h1.2.2.2.2.symm.trans h2.2.2.2.2
      have hα : α₁ = α₂ := funext fun w => by
        by_cases hw : w ∈ NClosed G B₁
        · exact (h1.2.2.1 w hw).symm.trans (h2.2.2.1 w hw)
        · exact (h1.2.2.2.1 w hw).trans (h2.2.2.2.1 w hw).symm
      rw [hα, hj]
    · intro ⟨B, α, j⟩ a c hac ha hc
      obtain ⟨hBc, hNc, hjc⟩ := hstep_same a c hac ha.1 hc
      have hBa := ha.2.1
      refine ⟨hc, hBc.trans hBa, fun w hw => (hNc w (hBa.symm ▸ hw)).trans (ha.2.2.1 w hw), ha.2.2.2.1, ?_⟩
      rw [← hBa, hjc, hBa]; exact ha.2.2.2.2
    · intro ⟨B, α, j⟩ a c hac ha hc
      obtain ⟨hBc, hNc, hjc⟩ := hstep_same a c hac ha hc.1
      have hBa : Bset G a = B := hBc.symm.trans hc.2.1
      refine ⟨ha, hBa, fun w hw => (hNc w (hBa.symm ▸ hw)).symm.trans (hc.2.2.1 w hw), hc.2.2.2.1, ?_⟩
      rw [← hBa, ← hjc, hBa]; exact hc.2.2.2.2
    · intro ⟨B, α, j⟩
      by_cases hex : ∃ a₀, Piece (B, α, j) a₀
      · obtain ⟨a₀, ha0⟩ := hex
        have hBa0 : Bset G a₀ = B := ha0.2.1
        have hja0 : tauVal (indGraph G (Hset G B)) a₀ = j := ha0.2.2.2.2
        have hsb := hslice_bound a₀ ha0.1.1
        refine (qreg_iff_eq K (fun a => ?_) r).mpr hsb
        dsimp only [Piece, Layer]
        constructor
        · rintro ⟨⟨hDa, _, _⟩, hBa, hαa, _, hja⟩
          refine ⟨hBa.trans hBa0.symm, fun w hw => ?_, ?_, hDa⟩
          · rw [hBa0] at hw; exact (hαa w hw).trans (ha0.2.2.1 w hw).symm
          · rw [hBa0]; exact hja.trans hja0.symm
        · rintro ⟨hBa, hNBa, hja, hDa⟩
          have hBa' : Bset G a = B := hBa.trans hBa0
          have hja' : tauVal (indGraph G (Hset G B)) a = j := by rw [hBa0] at hja; exact hja.trans hja0
          have hNBa' : ∀ w ∈ NClosed G B, a w = a₀ w := fun w hw => hNBa w (hBa0.symm ▸ hw)
          have hba : ∑ v ∈ Bset G a, a v = b := by
            rw [← ha0.1.2.2, hBa', hBa0]
            exact Finset.sum_congr rfl fun v hv => hNBa' v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩)
          have hqa : qVal G a = q := by
            have h1 := (canonical_decomp G a).1
            have h2 := (canonical_decomp G a₀).1
            rw [hBa', hja'] at h1; rw [hBa0, hja0] at h2
            have hd_eq : ∑ v ∈ Tset G B, a v = ∑ v ∈ Tset G B, a₀ v :=
              Finset.sum_congr rfl fun v hv => hNBa' v (Finset.sdiff_subset hv)
            have hb_eq : ∑ v ∈ B, a v = ∑ v ∈ B, a₀ v :=
              Finset.sum_congr rfl fun v hv => hNBa' v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩)
            have := ha0.1.2.1; omega
          exact ⟨⟨hDa, hqa, hba⟩, hBa', fun w hw => (hNBa' w hw).trans (ha0.2.2.1 w hw), ha0.2.2.2.1, hja'⟩
      · refine (qreg_iff_eq K (fun a => ⟨fun h => absurd ⟨a, h⟩ hex, False.elim⟩) r).mpr (qreg_empty K r)
  -- Step 3: Combine b-layers at fixed q by downward induction on b ≤ q!
  have hq_layer : ∀ q : ℕ, QRegLe K (fun a => D a ∧ qVal G a = q) r := by
    intro q
    let GeB : ℕ → Exponent n → Prop := fun b₀ a => D a ∧ qVal G a = q ∧ b₀ ≤ ∑ v ∈ Bset G a, a v
    have hind : ∀ δ : ℕ, δ ≤ q + 1 → QRegLe K (GeB (q + 1 - δ)) r := by
      intro δ
      induction δ with
      | zero =>
        intro _
        refine (qreg_iff_eq K (fun a => ⟨fun h => ?_, False.elim⟩) r).mpr (qreg_empty K r)
        have := bVal_le_qVal G a; have := h.2.1; have := h.2.2; omega
      | succ δ ih =>
        intro hle
        have hprev := ih (by omega)
        let b₀ := q + 1 - (δ + 1)
        have hb_eq : q + 1 - δ = b₀ + 1 := by dsimp only [b₀]; omega
        rw [hb_eq] at hprev
        have hM : IsMonomialQuot (GeB b₀) := fun a x c hax hxc ha hc => by
          have hDx := hD_quot a x c hax hxc ha.1 hc.1
          have hq1 := (lemma_3_3_leVec G _ a x hax rfl).1
          have hq2 := (lemma_3_3_leVec G _ x c hxc rfl).1
          have hqx : qVal G x = q := by have := ha.2.1; have := hc.2.1; omega
          have hb1 := (lemma_3_3_leVec G _ a x hax rfl).2.1 (hqx.trans ha.2.1.symm)
          exact ⟨hDx, hqx, le_trans ha.2.2 hb1⟩
        exact qreg_extension K hM
          (fun a => by
            dsimp only [GeB, Layer]
            constructor
            · intro h
              by_cases h' : b₀ + 1 ≤ ∑ v ∈ Bset G a, a v
              · exact Or.inl ⟨h.1, h.2.1, h'⟩
              · exact Or.inr ⟨h.1, h.2.1, by omega⟩
            · rintro (h | h)
              · exact ⟨h.1, h.2.1, by omega⟩
              · exact ⟨h.1, h.2.1, by omega⟩)
          (fun a ⟨h1, h2⟩ => by dsimp only [GeB, Layer] at h1 h2; omega)
          (fun a c hac ha hc => by
            have hb1 := (lemma_3_3_leVec G _ a c hac rfl).2.1 (hc.2.1.trans ha.2.1.symm)
            exact ⟨hc.1, hc.2.1, le_trans ha.2.2 hb1⟩)
          hprev (hlayer_bound q b₀)
    have h0 := hind (q + 1) le_rfl
    simp only [Nat.sub_self] at h0
    exact (qreg_iff_eq K (fun a => by dsimp only [GeB]; exact ⟨fun h => ⟨h.1, h.2, Nat.zero_le _⟩, fun h => ⟨h.1, h.2.1⟩⟩) r).mpr h0
  -- Step 4: Combine q-layers by downward induction on q ≤ 4 * s!
  let GeQ : ℕ → Exponent n → Prop := fun q₀ a => D a ∧ q₀ ≤ qVal G a
  have hq_le_4s : ∀ a, D a → qVal G a ≤ 4 * s := by
    intro a ha
    have hnu : nuVal G a < s := by by_contra h; exact ha.2 ((isOrdinary_iff_le_nuVal G s a).mpr (by omega))
    have h1 := tauVal_le_two_mul_nuVal G a
    have h2 := qVal_le_two_mul_tauVal G a
    omega
  have hindQ : ∀ δ : ℕ, δ ≤ 4 * s + 1 → QRegLe K (GeQ (4 * s + 1 - δ)) r := by
    intro δ
    induction δ with
    | zero =>
      intro _
      refine (qreg_iff_eq K (fun a => ⟨fun h => ?_, False.elim⟩) r).mpr (qreg_empty K r)
      have := hq_le_4s a h.1; have := h.2; omega
    | succ δ ih =>
      intro hle
      have hprev := ih (by omega)
      let q₀ := 4 * s + 1 - (δ + 1)
      have hq_eq : 4 * s + 1 - δ = q₀ + 1 := by dsimp only [q₀]; omega
      rw [hq_eq] at hprev
      have hM : IsMonomialQuot (GeQ q₀) := fun a x c hax hxc ha hc =>
        ⟨hD_quot a x c hax hxc ha.1 hc.1, le_trans ha.2 (lemma_3_3_leVec G _ a x hax rfl).1⟩
      exact qreg_extension K hM
        (fun a => by
          dsimp only [GeQ]
          constructor
          · intro h
            by_cases h' : q₀ + 1 ≤ qVal G a
            · exact Or.inl ⟨h.1, h'⟩
            · exact Or.inr ⟨h.1, by omega⟩
          · rintro (h | h)
            · exact ⟨h.1, by omega⟩
            · exact ⟨h.1, by omega⟩)
        (fun a ⟨h1, h2⟩ => by dsimp only [GeQ] at h1 h2; omega)
        (fun a c hac ha hc => ⟨hc.1, le_trans ha.2 (lemma_3_3_leVec G _ a c hac rfl).1⟩)
        hprev (hq_layer q₀)
  have h0 := hindQ (4 * s + 1) le_rfl
  simp only [Nat.sub_self] at h0
  exact (qreg_iff_eq K (fun a => by dsimp only [GeQ]; exact ⟨fun h => ⟨h, Nat.zero_le _⟩, fun h => h.1⟩) r).mpr h0

/-! Finite regularity upper bound for S/I^{(k)} and non-negativity of ideal regularity -/

private lemma qhom_coord_le {n : ℕ} (K : Type) [Field K] {M : Exponent n → Prop}
    (v : Fin n) (B : ℕ)
    (hstab : ∀ b : Exponent n, B ≤ b v → (M (Function.update b v (b v + 1)) ↔ M b))
    {a : Exponent n} {i : ℕ} (h : HasNonzeroQHom K M a i) : a v ≤ B := by
  classical
  by_contra hgt
  have hv_pos : 0 < a v := by omega
  obtain ⟨z, hz, hcyc, hnb⟩ := h
  have hM_eq : ∀ S, M (subVec a (S.erase v)) ↔ M (subVec a S) := by
    intro S
    by_cases hvS : v ∈ S
    · have hB : B ≤ (subVec a S) v := by simp [subVec, hvS]; omega
      have hupd : subVec a (S.erase v) = Function.update (subVec a S) v ((subVec a S) v + 1) := by
        funext u; by_cases huv : u = v
        · subst huv; simp [subVec, hvS]; omega
        · simp [subVec, huv, Finset.mem_erase]
      rw [hupd]; exact hstab (subVec a S) hB
    · rw [Finset.erase_eq_of_notMem hvS]
  let w : Support n → K := fun T =>
    if v ∈ T then ksign (T.erase v) v * z (T.erase v) else 0
  have hw : IsKoszulChain M a (i + 1) w := by
    intro T hne
    simp only [w] at hne; split_ifs at hne with hvT
    · have hze : z (T.erase v) ≠ 0 := right_ne_zero_of_mul hne
      have ⟨hc, hp, hMT⟩ := hz (T.erase v) hze
      refine ⟨by have := Finset.card_erase_add_one hvT; omega, fun u hu => ?_, (hM_eq T).mp hMT⟩
      by_cases huv : u = v
      · subst huv; exact hv_pos
      · exact hp u (Finset.mem_erase.mpr ⟨huv, hu⟩)
    · exact absurd rfl hne
  refine hnb ⟨w, hw, fun S hMS => ?_⟩
  by_cases hvS : v ∈ S
  · have h1 : boundary w S =
        ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
          ksign S u * (ksign ((insert u S).erase v) v * z ((insert u S).erase v)) := by
      rw [boundary_eq_ksign]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [w, if_pos (Finset.mem_insert_of_mem hvS)]
    have h2 : boundary z (S.erase v) = 0 := hcyc (S.erase v) ((hM_eq S).mpr hMS)
    have hfilt : Finset.univ.filter (fun u => u ∉ S.erase v) =
        insert v (Finset.univ.filter (fun u => u ∉ S)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, not_and]
      by_cases huv : u = v
      · subst huv; simp [hvS]
      · simp [huv]
    have hv_not : v ∉ Finset.univ.filter (fun u => u ∉ S) := by simp [hvS]
    rw [boundary_eq_ksign, hfilt, Finset.sum_insert hv_not, Finset.insert_erase hvS] at h2
    have hrest : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
        ksign S u * (ksign ((insert u S).erase v) v * z ((insert u S).erase v)) =
        - ksign (S.erase v) v *
          ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
            ksign (S.erase v) u * z (insert u (S.erase v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huS : u ∉ S := (Finset.mem_filter.mp hu).2
      have huv : u ≠ v := fun h => huS (h ▸ hvS)
      have her : (insert u S).erase v = insert u (S.erase v) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        by_cases hxu : x = u <;> simp [hxu, huv]
      rw [her]
      have hswap := ksign_swap (K := K) (S.erase v) huv
        (fun h => huS (Finset.mem_of_mem_erase h)) (Finset.notMem_erase v S)
      rw [Finset.insert_erase hvS] at hswap
      have hrel : ksign (K := K) (S.erase v) v * ksign S u =
          -(ksign (S.erase v) u * ksign (insert u (S.erase v)) v) := by linear_combination hswap
      have hks : ksign (K := K) S u * ksign (insert u (S.erase v)) v =
          -(ksign (S.erase v) v * ksign (S.erase v) u) := by
        have h1' := congrArg (fun t => ksign (K := K) (S.erase v) v * t) hrel
        have hs' := ksign_mul_self (K := K) (S.erase v) v
        have h2' : ksign (K := K) S u =
            -(ksign (S.erase v) v * ksign (S.erase v) u * ksign (insert u (S.erase v)) v) := by
          linear_combination h1' - ksign S u * hs'
        have hs3' := ksign_mul_self (K := K) (insert u (S.erase v)) v
        linear_combination ksign (insert u (S.erase v)) v * h2' -
          ksign (S.erase v) v * ksign (S.erase v) u * hs3'
      rw [← mul_assoc, hks]; ring
    rw [h1, hrest]
    have hs' := ksign_mul_self (K := K) (S.erase v) v
    have hsum_eq : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
        ksign (S.erase v) u * z (insert u (S.erase v)) = -(ksign (S.erase v) v * z S) := by
      linear_combination h2
    rw [hsum_eq]; linear_combination z S * hs'
  · have h1 : boundary w S = ksign S v * w (insert v S) := by
      rw [boundary_eq_ksign, Finset.sum_eq_single v]
      · intro u _ huv
        have hnotv : v ∉ insert u S := by simp [hvS, huv.symm]
        simp [w, hnotv]
      · intro hv_not; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS⟩) hv_not
    rw [h1]
    simp only [w, if_pos (Finset.mem_insert_self v S), Finset.erase_insert hvS]
    rw [← mul_assoc, ksign_mul_self, one_mul]

private lemma qreg_symbolic_quot_finite {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) (k : ℕ) :
    QRegLe K (fun a => ¬ IsSymbolicMonomial G k a) ((n * k : ℕ) : ℤ) := by
  intro a i h
  have hle : ∀ v : Fin n, a v ≤ k := fun v =>
    qhom_coord_le K v k (fun b hbv => not_iff_not.mpr ⟨fun hsym C hC => by
      by_cases hvC : v ∈ C
      · exact le_trans hbv (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvC)
      · have hsum : ∑ u ∈ C, Function.update b v (b v + 1) u = ∑ u ∈ C, b u :=
          Finset.sum_congr rfl fun u hu => by simp [show u ≠ v from fun h => hvC (h ▸ hu)]
        rw [← hsum]; exact hsym C hC,
      fun hsym => isMonomialIdeal_symbolic G k b _ (fun u => by by_cases h : u = v; subst h; simp; simp [h]) hsym⟩) h
  have hsum : ∑ v : Fin n, a v ≤ n * k :=
    calc ∑ v : Fin n, a v ≤ ∑ _v : Fin n, k := Finset.sum_le_sum fun v _ => hle v
      _ = n * k := by simp
  omega

private lemma qreg_ge_one_of_nonempty_proper {n : ℕ} (K : Type) [Field K]
    {I : Exponent n → Prop} (h0 : ¬ I (fun _ => 0)) (hne : ∃ a, I a)
    {r : ℤ} (hreg : QRegLe K I r) : 1 ≤ r := by
  classical
  have hex : ∃ d : ℕ, ∃ a : Exponent n, I a ∧ (∑ u : Fin n, a u) = d := by
    obtain ⟨a, ha⟩ := hne; exact ⟨∑ u, a u, a, ha, rfl⟩
  let d := Nat.find hex
  obtain ⟨a₀, ha0, hsum0⟩ := Nat.find_spec hex
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have ha0_z : a₀ = fun _ => 0 := funext fun u => by
      have := Finset.single_le_sum (f := a₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u); omega
    exact h0 (ha0_z ▸ ha0)
  have hhom : HasNonzeroQHom K I a₀ 0 := by
    have hsub0 : subVec a₀ ∅ = a₀ := funext fun u => by simp [subVec]
    let z : Support n → K := fun S => if S = ∅ then 1 else 0
    refine ⟨z, fun S hne => ?_, fun S _ => ?_, ?_⟩
    · simp only [z] at hne; split_ifs at hne with hS
      · subst hS; exact ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _), by change I (subVec a₀ ∅); rw [hsub0]; exact ha0⟩
      · exact absurd rfl hne
    · refine Finset.sum_eq_zero fun u _ => ?_
      have hne' : insert u S ≠ ∅ := Finset.insert_ne_empty u S
      simp [z, hne']
    · rintro ⟨w, hw, hbw⟩
      have hb0 : boundary w ∅ = 1 := by
        have := hbw ∅ (by rw [hsub0]; exact ha0)
        simpa [z] using this
      obtain ⟨u, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [boundary_eq_ksign] at hb0; rw [hb0]; exact one_ne_zero)
      have hwne : w (insert u ∅) ≠ 0 := right_ne_zero_of_mul hterm
      have ⟨_, hpos, hIsub⟩ := hw (insert u ∅) hwne
      have hau : 0 < a₀ u := hpos u (Finset.mem_insert_self u ∅)
      have hsum_lt : ∑ v : Fin n, subVec a₀ (insert u ∅) v < d := by
        have h1 : ∑ v : Fin n, a₀ v = a₀ u + ∑ v ∈ Finset.univ.erase u, a₀ v :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
        have h2 : ∑ v : Fin n, subVec a₀ (insert u ∅) v = (a₀ u - 1) + ∑ v ∈ Finset.univ.erase u, a₀ v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          congr 1
          · simp [subVec]
          · exact Finset.sum_congr rfl fun v hv => by simp [subVec, (Finset.mem_erase.mp hv).1]
        omega
      exact Nat.find_min hex hsum_lt ⟨subVec a₀ (insert u ∅), hIsub, rfl⟩
  have hle := hreg a₀ 0 hhom
  rw [hsum0] at hle; omega

private theorem minh_regularity_conjecture :
    ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ),
      0 < k → ∀ r : ℤ,
        (RegularityAtMost K (IsSymbolicMonomial G k) r ↔
          RegularityAtMost K (IsOrdinaryMonomial G k) r) := by
  intro n K _ G k hk r
  by_cases hedge : ∃ u₀ v₀ : Fin n, G.Adj u₀ v₀
  · obtain ⟨u₀, v₀, huv0⟩ := hedge
    have hI_sym := isMonomialIdeal_symbolic G k
    have hI_ord := isMonomialIdeal_ordinary G k
    rw [← qRegLe_iff_ideal K hI_sym, ← qRegLe_iff_ideal K hI_ord]
    have h0_sym : ¬ IsSymbolicMonomial G k (fun _ => 0) := fun h => by
      have := h Finset.univ (fun _ _ _ => Or.inl (Finset.mem_univ _)); simp at this; omega
    have h0_ord : ¬ IsOrdinaryMonomial G k (fun _ => 0) := fun h => h0_sym (isSymbolic_of_ordinary h)
    have hne_ord : ∃ a, IsOrdinaryMonomial G k a := by
      refine ⟨fun w => if w = u₀ ∨ w = v₀ then k else 0, fun _ => (u₀, v₀), fun _ => huv0, fun w => ?_⟩
      have hne0 := G.ne_of_adj huv0
      by_cases h1 : w = u₀
      · subst h1; simp [hne0.symm]
      · by_cases h2 : w = v₀
        · subst h2; simp [hne0]
        · simp [Ne.symm h1, Ne.symm h2]
    have hne_sym : ∃ a, IsSymbolicMonomial G k a := by
      obtain ⟨a, ha⟩ := hne_ord; exact ⟨a, isSymbolic_of_ordinary ha⟩
    by_cases hr1 : 1 ≤ r
    · rw [qreg_ideal_iff_quot K hI_sym hr1, qreg_ideal_iff_quot K hI_ord hr1]
      let U : Exponent n → Prop := fun a => IsSymbolicMonomial G k a ∧ ¬ IsOrdinaryMonomial G k a
      let M : Exponent n → Prop := fun a => ¬ IsOrdinaryMonomial G k a
      let W : Exponent n → Prop := fun a => ¬ IsSymbolicMonomial G k a
      have hM : IsMonomialQuot M := isMonomialQuot_not_ideal hI_ord
      have hcov : ∀ x, M x ↔ U x ∨ W x := fun x => by
        dsimp only [M, U, W]; by_cases h : IsSymbolicMonomial G k x <;> simp [h]
        exact fun h' => h (isSymbolic_of_ordinary h')
      have hdisj : ∀ x, ¬ (U x ∧ W x) := fun _ h => h.2 h.1.1
      have hU_up : ∀ x y, leVec x y → U x → M y → U y := fun x y hxy hx hy =>
        ⟨hI_sym x y hxy hx.1, hy⟩
      constructor
      · intro hW
        have hU : QRegLe K U (r - 1) := chen_hu_theorem_3_8 K G k hk hW
        exact qreg_extension K hM hcov hdisj hU_up hU hW
      · intro hMreg
        -- Downward induction on d: QRegLe K W ((r - 1) + d) → QRegLe K W (r - 1)!
        have hdesc : ∀ d : ℕ, QRegLe K W ((r - 1) + (d : ℤ)) → QRegLe K W (r - 1) := by
          intro d
          induction d with
          | zero => intro h; simpa using h
          | succ d ih =>
            intro hW_next
            have hU_next : QRegLe K U ((r - 1) + (d : ℤ) + 1) := by
              have := chen_hu_theorem_3_8 K G k hk hW_next
              exact qreg_mono_r K this (by push_cast; omega)
            have hM_d : QRegLe K M ((r - 1) + (d : ℤ)) := qreg_mono_r K hMreg (by omega)
            exact ih (qreg_quotient K hM hcov hdisj hU_up hM_d hU_next)
        let d := Int.toNat (((n * k : ℕ) : ℤ) - (r - 1))
        have hfin : QRegLe K W ((r - 1) + (d : ℤ)) :=
          qreg_mono_r K (qreg_symbolic_quot_finite K G k) (by dsimp only [d]; omega)
        exact hdesc d hfin
    · exact ⟨fun h => absurd (qreg_ge_one_of_nonempty_proper K h0_sym hne_sym h) hr1,
        fun h => absurd (qreg_ge_one_of_nonempty_proper K h0_ord hne_ord h) hr1⟩
  · push Not at hedge
    have heq : IsSymbolicMonomial G k = IsOrdinaryMonomial G k := by
      funext a; apply propext; constructor
      · intro h
        have h0 := h ∅ (fun u v huv => absurd huv (hedge u v))
        simp at h0; omega
      · rintro ⟨e, hadj, _⟩
        exact absurd (hadj ⟨0, hk⟩) (hedge _ _)
    rw [heq]

end OMA.P_arxiv_2411_11537

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_11537.main :=
  OMA.P_arxiv_2411_11537.minh_regularity_conjecture





