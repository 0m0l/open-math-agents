import OMAReductions.R_opg_p_vs_bpp_R1_H2_R1
import Mathlib

open Computability Turing StateTransition OMA.R_opg_p_vs_bpp_R1_H2_R1

namespace OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof

/-! ### Section 1: Amplification Definition and Pure-`ℤ` 4th-Moment Bound -/

private noncomputable def ampPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 16000 * (p + 1) * p

private def ampV (p : Polynomial ℕ) (V : ℕ → Bool) (w : ℕ) : Bool :=
  let xr := Nat.unpair w
  let x := xr.1
  let R := xr.2
  let d := p.eval (encodeNat x).length
  let t := 16000 * (d + 1)
  decide (t < 2 * ((List.range t).filter (fun i => V (Nat.pair x ((R / (2 ^ d) ^ i) % 2 ^ d)))).length)

private def toDigits (N t : ℕ) (hN : 0 < N) (R : ℕ) : Fin t → Fin N :=
  fun i => ⟨(R / N ^ i.val) % N, Nat.mod_lt _ hN⟩

private def ofDigits (N : ℕ) : ∀ {t : ℕ}, (Fin t → Fin N) → ℕ
  | 0, _ => 0
  | _ + 1, ω => (ω 0).val + N * ofDigits N (fun i => ω i.succ)

private lemma ofDigits_lt (N : ℕ) : ∀ {t : ℕ} (ω : Fin t → Fin N), ofDigits N ω < N ^ t
  | 0, _ => by simp [ofDigits]
  | t + 1, ω => by
    have h0 : (ω 0).val < N := (ω 0).isLt
    have ih : ofDigits N (fun i => ω i.succ) < N ^ t := ofDigits_lt N (fun i => ω i.succ)
    dsimp only [ofDigits]
    calc (ω 0).val + N * ofDigits N (fun i => ω i.succ)
        < N + N * ofDigits N (fun i => ω i.succ) := by omega
      _ = N * (ofDigits N (fun i => ω i.succ) + 1) := by ring
      _ ≤ N * N ^ t := Nat.mul_le_mul_left N ih
      _ = N ^ (t + 1) := by rw [pow_succ']

private lemma toDigits_ofDigits (N : ℕ) (hN : 0 < N) :
    ∀ {t : ℕ} (ω : Fin t → Fin N), toDigits N t hN (ofDigits N ω) = ω
  | 0, ω => by ext i; exact Fin.elim0 i
  | t + 1, ω => by
    ext i
    refine Fin.cases ?_ ?_ i
    · dsimp only [toDigits, ofDigits]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ω 0).isLt]
    · intro j
      have ih := congrFun (toDigits_ofDigits N hN (fun k => ω k.succ)) j
      have ih' := congrArg Fin.val ih
      dsimp only [toDigits, ofDigits] at ih' ⊢
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (ω 0).isLt, zero_add]
      exact ih'

private lemma ofDigits_toDigits (N : ℕ) (hN : 0 < N) :
    ∀ {t : ℕ} {R : ℕ}, R < N ^ t → ofDigits N (toDigits N t hN R) = R
  | 0, R, hR => by simp [ofDigits] at hR ⊢; omega
  | t + 1, R, hR => by
    have hdiv : R / N < N ^ t := by
      rw [Nat.div_lt_iff_lt_mul hN, mul_comm, ← pow_succ']
      exact hR
    have ih := ofDigits_toDigits N hN hdiv
    dsimp only [ofDigits]
    have hsub : (fun i : Fin t => toDigits N (t + 1) hN R i.succ) = toDigits N t hN (R / N) := by
      ext i
      dsimp only [toDigits]
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hsub, ih]
    dsimp only [toDigits]
    simp only [Fin.val_zero, pow_zero, Nat.div_one]
    exact Nat.mod_add_div R N

private lemma card_range_pow_eq_card_pi (N t : ℕ) (hN : 0 < N)
    (P : (Fin t → Fin N) → Prop) [DecidablePred P] :
    ((Finset.range (N ^ t)).filter (fun R => P (toDigits N t hN R))).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_nbij' (toDigits N t hN) (ofDigits N) ?_ ?_ ?_ ?_
  · intro R hR
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hR ⊢
    exact ⟨Finset.mem_univ _, hR.2⟩
  · intro ω hω
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hω ⊢
    exact ⟨ofDigits_lt N ω, by rw [toDigits_ofDigits N hN ω]; exact hω.2⟩
  · intro R hR
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hR
    exact ofDigits_toDigits N hN hR.1
  · intro ω _
    exact toDigits_ofDigits N hN ω

private lemma list_range_filter_length_eq_fin_card (t : ℕ) (f : ℕ → Bool) :
    ((List.range t).filter f).length =
      (Finset.univ.filter (fun i : Fin t => f i.val = true)).card := by
  have h1 : ((List.range t).filter f).length =
      ((Finset.range t).filter (fun i => f i = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext x
    simp
  rw [h1]
  refine Finset.card_nbij (fun i : Fin t => i.val) ?_ ?_ ?_ |>.symm
  · intro i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hi ⊢
    exact ⟨i.isLt, hi.2⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Set.mem_image] at ha ⊢
    exact ⟨⟨a, ha.1⟩, ⟨Finset.mem_univ _, ha.2⟩, rfl⟩

private def splitAtEquiv {t N : ℕ} (m : Fin t) :
    (Fin t → Fin N) ≃ Fin N × ({s : Fin t // s ≠ m} → Fin N) where
  toFun ω := (ω m, fun s => ω s.val)
  invFun p i := if h : i = m then p.1 else p.2 ⟨i, h⟩
  left_inv ω := by
    funext i
    by_cases h : i = m <;> simp [h]
  right_inv p := by
    rcases p with ⟨a, f⟩
    ext
    · simp
    · rename_i s
      simp [s.2]

private lemma sum_pi_isolated_eq_zero {t N : ℕ} (m : Fin t) (F : Fin N → ℤ)
    (hF : ∑ r : Fin N, F r = 0) (G : ({s : Fin t // s ≠ m} → Fin N) → ℤ) :
    ∑ ω : Fin t → Fin N, F (ω m) * G (fun s => ω s.val) = 0 := by
  have h1 : ∑ ω : Fin t → Fin N, F (ω m) * G (fun s => ω s.val) =
      ∑ p : Fin N × ({s : Fin t // s ≠ m} → Fin N), F p.1 * G p.2 :=
    Fintype.sum_equiv (splitAtEquiv m) _ (fun p => F p.1 * G p.2) (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hF, zero_mul]

private lemma sum_pi_quad_eq_zero_of_isolated {t N : ℕ} (Y : Fin N → ℤ)
    (hY : ∑ r : Fin N, Y r = 0) (i j u v : Fin t)
    (hiso : (i ≠ j ∧ i ≠ u ∧ i ≠ v) ∨ (j ≠ i ∧ j ≠ u ∧ j ≠ v) ∨
            (u ≠ i ∧ u ≠ j ∧ u ≠ v) ∨ (v ≠ i ∧ v ≠ j ∧ v ≠ u)) :
    ∑ ω : Fin t → Fin N, Y (ω i) * Y (ω j) * Y (ω u) * Y (ω v) = 0 := by
  rcases hiso with ⟨hij, hiu, hiv⟩ | ⟨hji, hju, hjv⟩ | ⟨hui, huj, huv⟩ | ⟨hvi, hvj, hvu⟩
  · simpa [mul_assoc] using sum_pi_isolated_eq_zero i Y hY
      (fun g => Y (g ⟨j, hij.symm⟩) * (Y (g ⟨u, hiu.symm⟩) * Y (g ⟨v, hiv.symm⟩)))
  · have hrew : ∀ ω : Fin t → Fin N,
        Y (ω i) * Y (ω j) * Y (ω u) * Y (ω v) =
          Y (ω j) * (Y (ω i) * Y (ω u) * Y (ω v)) := fun _ => by ring
    simp_rw [hrew]
    exact sum_pi_isolated_eq_zero j Y hY
      (fun g => Y (g ⟨i, hji.symm⟩) * Y (g ⟨u, hju.symm⟩) * Y (g ⟨v, hjv.symm⟩))
  · have hrew : ∀ ω : Fin t → Fin N,
        Y (ω i) * Y (ω j) * Y (ω u) * Y (ω v) =
          Y (ω u) * (Y (ω i) * Y (ω j) * Y (ω v)) := fun _ => by ring
    simp_rw [hrew]
    exact sum_pi_isolated_eq_zero u Y hY
      (fun g => Y (g ⟨i, hui.symm⟩) * Y (g ⟨j, huj.symm⟩) * Y (g ⟨v, huv.symm⟩))
  · have hrew : ∀ ω : Fin t → Fin N,
        Y (ω i) * Y (ω j) * Y (ω u) * Y (ω v) =
          Y (ω v) * (Y (ω i) * Y (ω j) * Y (ω u)) := fun _ => by ring
    simp_rw [hrew]
    exact sum_pi_isolated_eq_zero v Y hY
      (fun g => Y (g ⟨i, hvi.symm⟩) * Y (g ⟨j, hvj.symm⟩) * Y (g ⟨u, hvu.symm⟩))

private lemma fourth_moment_bound {t N : ℕ} (g : Fin N → Bool) :
    let A : ℕ := (Finset.univ.filter (fun r : Fin N => g r = true)).card
    ∑ ω : Fin t → Fin N,
      ((N : ℤ) * ((Finset.univ.filter (fun i : Fin t => g (ω i) = true)).card : ℤ) -
        (t : ℤ) * (A : ℤ)) ^ 4 ≤
      3 * (t : ℤ) ^ 2 * (N : ℤ) ^ 4 * (N : ℤ) ^ t := by
  intro A
  let Y : Fin N → ℤ := fun r => (if g r = true then (N : ℤ) else 0) - (A : ℤ)
  have hY_sum : ∑ r : Fin N, Y r = 0 := by
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]
    ring
  have hY_abs : ∀ r : Fin N, |Y r| ≤ (N : ℤ) := by
    intro r
    have hAle : A ≤ N := by
      calc A ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
        _ = N := by simp
    dsimp only [Y]
    split_ifs <;> rw [abs_le] <;> omega
  have hsum_Y : ∀ ω : Fin t → Fin N,
      ∑ i : Fin t, Y (ω i) =
        (N : ℤ) * ((Finset.univ.filter (fun i : Fin t => g (ω i) = true)).card : ℤ) -
          (t : ℤ) * (A : ℤ) := by
    intro ω
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [← hsum_Y]
  have hexpand : ∀ ω : Fin t → Fin N,
      (∑ i : Fin t, Y (ω i)) ^ 4 =
        ∑ q : (Fin t × Fin t) × (Fin t × Fin t),
          Y (ω q.1.1) * Y (ω q.1.2) * Y (ω q.2.1) * Y (ω q.2.2) := by
    intro ω
    have h4 : (∑ i : Fin t, Y (ω i)) ^ 4 =
        ((∑ i : Fin t, Y (ω i)) * (∑ j : Fin t, Y (ω j))) *
        ((∑ u : Fin t, Y (ω u)) * (∑ v : Fin t, Y (ω v))) := by ring
    rw [h4, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    calc ((∑ i : Fin t, Y (ω i)) * ∑ j : Fin t, Y (ω j)) *
          ((∑ u : Fin t, Y (ω u)) * ∑ v : Fin t, Y (ω v))
        = (∑ i : Fin t, ∑ j : Fin t, Y (ω i) * Y (ω j)) *
          (∑ u : Fin t, ∑ v : Fin t, Y (ω u) * Y (ω v)) := by
            congr 1 <;> (rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..)
      _ = ∑ i : Fin t, ∑ j : Fin t, ∑ u : Fin t, ∑ v : Fin t,
            (Y (ω i) * Y (ω j)) * (Y (ω u) * Y (ω v)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ i : Fin t, ∑ j : Fin t, ∑ u : Fin t, ∑ v : Fin t,
            Y (ω i) * Y (ω j) * Y (ω u) * Y (ω v) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  let S : Finset ((Fin t × Fin t) × (Fin t × Fin t)) :=
    Finset.univ.filter (fun q =>
      (q.1.1 = q.1.2 ∧ q.2.1 = q.2.2) ∨
      (q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨
      (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1))
  have hzero : ∀ q : (Fin t × Fin t) × (Fin t × Fin t), q ∉ S →
      ∑ ω : Fin t → Fin N, Y (ω q.1.1) * Y (ω q.1.2) * Y (ω q.2.1) * Y (ω q.2.2) = 0 := by
    intro ⟨⟨i, j⟩, ⟨u, v⟩⟩ hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at hq
    apply sum_pi_quad_eq_zero_of_isolated Y hY_sum i j u v
    by_cases hij : i = j
    · by_cases huv : u = v
      · exact absurd huv (hq.1 hij)
      · by_cases hiu : i = u
        · right; right; right; exact ⟨by omega, by omega, Ne.symm huv⟩
        · right; right; left; exact ⟨Ne.symm hiu, by omega, huv⟩
    · by_cases hiu : i = u
      · by_cases hjv : j = v
        · exact absurd hjv (hq.2.1 hiu)
        · right; left; exact ⟨Ne.symm hij, by omega, hjv⟩
      · by_cases hiv : i = v
        · by_cases hju : j = u
          · exact absurd hju (hq.2.2 hiv)
          · right; left; exact ⟨Ne.symm hij, hju, by omega⟩
        · left; exact ⟨hij, hiu, hiv⟩
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun q _ hq => hzero q hq)]
  have hterm : ∀ q ∈ S,
      ∑ ω : Fin t → Fin N, Y (ω q.1.1) * Y (ω q.1.2) * Y (ω q.2.1) * Y (ω q.2.2) ≤
        (N : ℤ) ^ 4 * (N : ℤ) ^ t := by
    intro q _
    calc ∑ ω : Fin t → Fin N, Y (ω q.1.1) * Y (ω q.1.2) * Y (ω q.2.1) * Y (ω q.2.2)
        ≤ ∑ _ω : Fin t → Fin N, (N : ℤ) ^ 4 := by
          apply Finset.sum_le_sum
          intro ω _
          have h1 := hY_abs (ω q.1.1)
          have h2 := hY_abs (ω q.1.2)
          have h3 := hY_abs (ω q.2.1)
          have h4 := hY_abs (ω q.2.2)
          have hprod : |Y (ω q.1.1) * Y (ω q.1.2) * Y (ω q.2.1) * Y (ω q.2.2)| ≤ (N : ℤ) ^ 4 := by
            rw [abs_mul, abs_mul, abs_mul]
            calc |Y (ω q.1.1)| * |Y (ω q.1.2)| * |Y (ω q.2.1)| * |Y (ω q.2.2)|
                ≤ (N : ℤ) * (N : ℤ) * (N : ℤ) * (N : ℤ) := by
                  gcongr
              _ = (N : ℤ) ^ 4 := by ring
          exact le_trans (le_abs_self _) hprod
      _ = (N : ℤ) ^ 4 * (N : ℤ) ^ t := by
          simp [Finset.sum_const, Fintype.card_pi, mul_comm]
  have hScard : S.card ≤ 3 * t ^ 2 := by
    let f1 : Fin t × Fin t → (Fin t × Fin t) × (Fin t × Fin t) := fun p => ((p.1, p.1), (p.2, p.2))
    let f2 : Fin t × Fin t → (Fin t × Fin t) × (Fin t × Fin t) := fun p => ((p.1, p.2), (p.1, p.2))
    let f3 : Fin t × Fin t → (Fin t × Fin t) × (Fin t × Fin t) := fun p => ((p.1, p.2), (p.2, p.1))
    have hsub : S ⊆ Finset.univ.image f1 ∪ (Finset.univ.image f2 ∪ Finset.univ.image f3) := by
      intro ⟨⟨i, j⟩, ⟨u, v⟩⟩ hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, f1, f2, f3]
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨(i, u), rfl⟩
      · right; left; exact ⟨(i, j), rfl⟩
      · right; right; exact ⟨(i, j), rfl⟩
    calc S.card
        ≤ (Finset.univ.image f1 ∪ (Finset.univ.image f2 ∪ Finset.univ.image f3)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.image f1).card + (Finset.univ.image f2 ∪ Finset.univ.image f3).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ.image f1).card + ((Finset.univ.image f2).card + (Finset.univ.image f3).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ (Finset.univ : Finset (Fin t × Fin t)).card +
            ((Finset.univ : Finset (Fin t × Fin t)).card +
             (Finset.univ : Finset (Fin t × Fin t)).card) := by
          gcongr <;> exact Finset.card_image_le
      _ = 3 * t ^ 2 := by simp [pow_two]; ring
  calc ∑ q ∈ S, ∑ ω : Fin t → Fin N, Y (ω q.1.1) * Y (ω q.1.2) * Y (ω q.2.1) * Y (ω q.2.2)
      ≤ ∑ _q ∈ S, ((N : ℤ) ^ 4 * (N : ℤ) ^ t) := Finset.sum_le_sum hterm
    _ = (S.card : ℤ) * ((N : ℤ) ^ 4 * (N : ℤ) ^ t) := by simp
    _ ≤ (3 * (t : ℤ) ^ 2) * ((N : ℤ) ^ 4 * (N : ℤ) ^ t) := by
        have hSc : (S.card : ℤ) ≤ 3 * (t : ℤ) ^ 2 := by exact_mod_cast hScard
        have hnn : 0 ≤ (N : ℤ) ^ 4 * (N : ℤ) ^ t := by positivity
        exact mul_le_mul_of_nonneg_right hSc hnn
    _ = 3 * (t : ℤ) ^ 2 * (N : ℤ) ^ 4 * (N : ℤ) ^ t := by ring

private lemma fourth_moment_tail {t N : ℕ} (hN : 0 < N) (ht : 0 < t) (g : Fin N → Bool)
    (P : (Fin t → Fin N) → Prop) [DecidablePred P]
    (hsep : ∀ ω : Fin t → Fin N, P ω →
      let A : ℕ := (Finset.univ.filter (fun r : Fin N => g r = true)).card
      let yes : ℕ := (Finset.univ.filter (fun i : Fin t => g (ω i) = true)).card
      (N : ℤ) ^ 4 * (t : ℤ) ^ 4 ≤ 1296 * ((N : ℤ) * (yes : ℤ) - (t : ℤ) * (A : ℤ)) ^ 4) :
    (Finset.univ.filter P).card * t ^ 2 ≤ 3888 * N ^ t := by
  let A : ℕ := (Finset.univ.filter (fun r : Fin N => g r = true)).card
  let bad := Finset.univ.filter P
  have h1 : (bad.card : ℤ) * ((N : ℤ) ^ 4 * (t : ℤ) ^ 4) ≤
      1296 * (3 * (t : ℤ) ^ 2 * (N : ℤ) ^ 4 * (N : ℤ) ^ t) := by
    calc (bad.card : ℤ) * ((N : ℤ) ^ 4 * (t : ℤ) ^ 4)
        = ∑ _ω ∈ bad, ((N : ℤ) ^ 4 * (t : ℤ) ^ 4) := by simp
      _ ≤ ∑ ω ∈ bad, 1296 * ((N : ℤ) *
            ((Finset.univ.filter (fun i : Fin t => g (ω i) = true)).card : ℤ) -
              (t : ℤ) * (A : ℤ)) ^ 4 := by
          apply Finset.sum_le_sum
          intro ω hω
          exact hsep ω (Finset.mem_filter.mp hω).2
      _ = 1296 * ∑ ω ∈ bad, ((N : ℤ) *
            ((Finset.univ.filter (fun i : Fin t => g (ω i) = true)).card : ℤ) -
              (t : ℤ) * (A : ℤ)) ^ 4 := by rw [Finset.mul_sum]
      _ ≤ 1296 * ∑ ω : Fin t → Fin N, ((N : ℤ) *
            ((Finset.univ.filter (fun i : Fin t => g (ω i) = true)).card : ℤ) -
              (t : ℤ) * (A : ℤ)) ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_univ_sum_of_nonneg
          intro ω
          positivity
      _ ≤ 1296 * (3 * (t : ℤ) ^ 2 * (N : ℤ) ^ 4 * (N : ℤ) ^ t) := by
          apply mul_le_mul_of_nonneg_left (fourth_moment_bound g) (by norm_num)
  have hpos : (0 : ℤ) < (N : ℤ) ^ 4 * (t : ℤ) ^ 2 := by positivity
  have h2 : ((bad.card : ℤ) * (t : ℤ) ^ 2) * ((N : ℤ) ^ 4 * (t : ℤ) ^ 2) ≤
      (3888 * (N : ℤ) ^ t) * ((N : ℤ) ^ 4 * (t : ℤ) ^ 2) := by
    linarith
  have h3 : (bad.card : ℤ) * (t : ℤ) ^ 2 ≤ 3888 * (N : ℤ) ^ t :=
    le_of_mul_le_mul_right h2 hpos
  exact_mod_cast h3

private lemma ampV_error_bounds_aux (d t : ℕ) (ht_def : t = 16000 * (d + 1))
    (f : ℕ → Bool) :
    let N := 2 ^ d
    let F : ℕ → Bool := fun R =>
      decide (t < 2 * ((List.range t).filter (fun i => f ((R / N ^ i) % N))).length)
    (2 * N ≤ 3 * ((Finset.range N).filter fun r => f r = true).card →
      4 * (t * d + 1) * ((Finset.range (N ^ t)).filter fun R => F R = false).card ≤ N ^ t) ∧
    (3 * ((Finset.range N).filter fun r => f r = true).card ≤ N →
      4 * (t * d + 1) * ((Finset.range (N ^ t)).filter fun R => F R = true).card ≤ N ^ t) := by
  intro N F
  have hN : 0 < N := by positivity
  have ht : 0 < t := by omega
  let g : Fin N → Bool := fun r => f r.val
  have hA_eq : ((Finset.range N).filter fun r => f r = true).card =
      (Finset.univ.filter fun r : Fin N => g r = true).card := by
    refine Finset.card_nbij (fun r : Fin N => r.val) ?_ ?_ ?_ |>.symm
    · intro r hr
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hr ⊢
      exact ⟨r.isLt, hr.2⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Set.mem_image] at hr ⊢
      exact ⟨⟨r, hr.1⟩, ⟨Finset.mem_univ _, hr.2⟩, rfl⟩
  have hamp_iff : ∀ R : ℕ, F R = true ↔
      t < 2 * (Finset.univ.filter (fun i : Fin t => g (toDigits N t hN R i) = true)).card := by
    intro R
    simp only [F, decide_eq_true_eq]
    rw [list_range_filter_length_eq_fin_card]
    rfl
  have hmul_const : 4 * (t * d + 1) * 3888 ≤ t ^ 2 := by
    have h1 : 4 * (t * d + 1) * 3888 ≤ 15552 * (t * (d + 1)) := by
      have ht1 : 1 ≤ t := ht
      nlinarith
    have h2 : 15552 * (t * (d + 1)) ≤ (16000 * (d + 1)) * t := by nlinarith
    have hsq : t ^ 2 = (16000 * (d + 1)) * t := by rw [pow_two, ← ht_def]
    omega
  constructor
  · intro hyes
    rw [hA_eq] at hyes
    set A := (Finset.univ.filter fun r : Fin N => g r = true).card
    have hcard_eq : ((Finset.range (N ^ t)).filter fun R => F R = false).card =
        (Finset.univ.filter fun ω : Fin t → Fin N =>
          2 * (Finset.univ.filter fun i : Fin t => g (ω i) = true).card ≤ t).card := by
      rw [← card_range_pow_eq_card_pi N t hN]
      congr 1
      apply Finset.filter_congr
      intro R _
      rw [Bool.eq_false_iff, ne_eq, hamp_iff R, not_lt]
    rw [hcard_eq]
    have htail := fourth_moment_tail hN ht g
      (fun ω => 2 * (Finset.univ.filter fun i : Fin t => g (ω i) = true).card ≤ t) (by
        intro ω hω
        dsimp only
        set yes := (Finset.univ.filter fun i : Fin t => g (ω i) = true).card
        have hgap : (N : ℤ) * (t : ℤ) ≤ 6 * ((t : ℤ) * (A : ℤ) - (N : ℤ) * (yes : ℤ)) := by
          have h1 : 2 * (N : ℤ) ≤ 3 * (A : ℤ) := by exact_mod_cast hyes
          have h2 : 2 * (yes : ℤ) ≤ (t : ℤ) := by exact_mod_cast hω
          nlinarith
        have hnn : 0 ≤ (N : ℤ) * (t : ℤ) := by positivity
        have hpow4 : ((N : ℤ) * (t : ℤ)) ^ 4 ≤
            (6 * ((t : ℤ) * (A : ℤ) - (N : ℤ) * (yes : ℤ))) ^ 4 :=
          pow_le_pow_left₀ hnn hgap 4
        have hrew1 : ((N : ℤ) * (t : ℤ)) ^ 4 = (N : ℤ) ^ 4 * (t : ℤ) ^ 4 := by ring
        have hrew2 : (6 * ((t : ℤ) * (A : ℤ) - (N : ℤ) * (yes : ℤ))) ^ 4 =
            1296 * ((N : ℤ) * (yes : ℤ) - (t : ℤ) * (A : ℤ)) ^ 4 := by ring
        linarith)
    have hstep : 4 * (t * d + 1) *
        ((Finset.univ.filter fun ω : Fin t → Fin N =>
          2 * (Finset.univ.filter fun i : Fin t => g (ω i) = true).card ≤ t).card * t ^ 2) ≤
        t ^ 2 * N ^ t := by
      calc 4 * (t * d + 1) *
            ((Finset.univ.filter fun ω : Fin t → Fin N =>
              2 * (Finset.univ.filter fun i : Fin t => g (ω i) = true).card ≤ t).card * t ^ 2)
          ≤ 4 * (t * d + 1) * (3888 * N ^ t) := Nat.mul_le_mul_left _ htail
        _ = (4 * (t * d + 1) * 3888) * N ^ t := by ring
        _ ≤ t ^ 2 * N ^ t := Nat.mul_le_mul_right _ hmul_const
    have ht2 : 0 < t ^ 2 := by positivity
    exact Nat.le_of_mul_le_mul_right (by linarith) ht2
  · intro hno
    rw [hA_eq] at hno
    set A := (Finset.univ.filter fun r : Fin N => g r = true).card
    have hcard_eq : ((Finset.range (N ^ t)).filter fun R => F R = true).card =
        (Finset.univ.filter fun ω : Fin t → Fin N =>
          t < 2 * (Finset.univ.filter fun i : Fin t => g (ω i) = true).card).card := by
      rw [← card_range_pow_eq_card_pi N t hN]
      congr 1
      apply Finset.filter_congr
      intro R _
      exact hamp_iff R
    rw [hcard_eq]
    have htail := fourth_moment_tail hN ht g
      (fun ω => t < 2 * (Finset.univ.filter fun i : Fin t => g (ω i) = true).card) (by
        intro ω hω
        dsimp only
        set yes := (Finset.univ.filter fun i : Fin t => g (ω i) = true).card
        have hgap : (N : ℤ) * (t : ℤ) ≤ 6 * ((N : ℤ) * (yes : ℤ) - (t : ℤ) * (A : ℤ)) := by
          have h1 : 3 * (A : ℤ) ≤ (N : ℤ) := by exact_mod_cast hno
          have h2 : (t : ℤ) < 2 * (yes : ℤ) := by exact_mod_cast hω
          nlinarith
        have hnn : 0 ≤ (N : ℤ) * (t : ℤ) := by positivity
        have hpow4 : ((N : ℤ) * (t : ℤ)) ^ 4 ≤
            (6 * ((N : ℤ) * (yes : ℤ) - (t : ℤ) * (A : ℤ))) ^ 4 :=
          pow_le_pow_left₀ hnn hgap 4
        have hrew1 : ((N : ℤ) * (t : ℤ)) ^ 4 = (N : ℤ) ^ 4 * (t : ℤ) ^ 4 := by ring
        have hrew2 : (6 * ((N : ℤ) * (yes : ℤ) - (t : ℤ) * (A : ℤ))) ^ 4 =
            1296 * ((N : ℤ) * (yes : ℤ) - (t : ℤ) * (A : ℤ)) ^ 4 := by ring
        linarith)
    have hstep : 4 * (t * d + 1) *
        ((Finset.univ.filter fun ω : Fin t → Fin N =>
          t < 2 * (Finset.univ.filter fun i : Fin t => g (ω i) = true).card).card * t ^ 2) ≤
        t ^ 2 * N ^ t := by
      calc 4 * (t * d + 1) *
            ((Finset.univ.filter fun ω : Fin t → Fin N =>
              t < 2 * (Finset.univ.filter fun i : Fin t => g (ω i) = true).card).card * t ^ 2)
          ≤ 4 * (t * d + 1) * (3888 * N ^ t) := Nat.mul_le_mul_left _ htail
        _ = (4 * (t * d + 1) * 3888) * N ^ t := by ring
        _ ≤ t ^ 2 * N ^ t := Nat.mul_le_mul_right _ hmul_const
    have ht2 : 0 < t ^ 2 := by positivity
    exact Nat.le_of_mul_le_mul_right (by linarith) ht2

private lemma ampV_error_bounds (p : Polynomial ℕ) (V : ℕ → Bool) (x : ℕ) :
    (2 * 2 ^ p.eval (encodeNat x).length ≤
        3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (Nat.pair x r) = true).card →
      4 * ((ampPoly p).eval (encodeNat x).length + 1) *
          ((Finset.range (2 ^ (ampPoly p).eval (encodeNat x).length)).filter
            fun r => ampV p V (Nat.pair x r) = false).card ≤
          2 ^ (ampPoly p).eval (encodeNat x).length) ∧
    (3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (Nat.pair x r) = true).card ≤ 2 ^ p.eval (encodeNat x).length →
      4 * ((ampPoly p).eval (encodeNat x).length + 1) *
          ((Finset.range (2 ^ (ampPoly p).eval (encodeNat x).length)).filter
            fun r => ampV p V (Nat.pair x r) = true).card ≤
          2 ^ (ampPoly p).eval (encodeNat x).length) := by
  have hk_eq : (ampPoly p).eval (encodeNat x).length =
      (16000 * (p.eval (encodeNat x).length + 1)) * p.eval (encodeNat x).length := by
    simp [ampPoly]
  have hpow_eq : 2 ^ (ampPoly p).eval (encodeNat x).length =
      (2 ^ p.eval (encodeNat x).length) ^ (16000 * (p.eval (encodeNat x).length + 1)) := by
    rw [hk_eq, mul_comm, pow_mul]
  rw [hpow_eq, hk_eq]
  simpa only [ampV, Nat.unpair_pair] using
    ampV_error_bounds_aux (p.eval (encodeNat x).length)
      (16000 * (p.eval (encodeNat x).length + 1)) rfl (fun r => V (Nat.pair x r))

/-! ### Section 2: Bit-Encoding and Common `FinTM2` Helpers -/

private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

private lemma bitsVal_append (xs ys : List Bool) :
    bitsVal (xs ++ ys) = bitsVal xs + 2 ^ xs.length * bitsVal ys := by
  induction xs with
  | nil => simp [bitsVal]
  | cons b xs ih =>
    simp only [List.cons_append, bitsVal, ih, List.length_cons, pow_succ']
    ring

private lemma bitsVal_encodePosNum (m : PosNum) : bitsVal (encodePosNum m) = (m : ℕ) := by
  induction m with
  | one => rfl
  | bit0 m ih =>
    simp only [encodePosNum, bitsVal, Bool.toNat_false, zero_add, ih, PosNum.cast_bit0]
    omega
  | bit1 m ih =>
    simp only [encodePosNum, bitsVal, Bool.toNat_true, ih, PosNum.cast_bit1]
    omega

private lemma bitsVal_encodeNat (n : ℕ) : bitsVal (encodeNat n) = n := by
  have h := Num.to_of_nat n
  unfold encodeNat
  cases hm : (n : Num) with
  | zero =>
    rw [hm] at h
    simpa [encodeNum, bitsVal] using h
  | pos m =>
    rw [hm] at h
    rw [encodeNum, bitsVal_encodePosNum]
    simpa using h

private lemma bitsVal_lt_two_pow (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma encodeNat_two_mul_add (b : Bool) {m : ℕ} (hm : 0 < m) :
    encodeNat (b.toNat + 2 * m) = b :: encodeNat m := by
  have hne : m ≠ 0 := Nat.ne_of_gt hm
  have hpos : ∃ p : PosNum, (m : Num) = Num.pos p := by
    cases h : (m : Num) with
    | zero =>
      exfalso
      have h0 := Num.to_of_nat m
      rw [h] at h0
      exact hne h0.symm
    | pos p => exact ⟨p, rfl⟩
  rcases hpos with ⟨p, hp⟩
  have hpm : (p : ℕ) = m := by
    have h0 := Num.to_of_nat m
    rw [hp] at h0
    simpa using h0
  cases b
  · have hcast : ((0 + 2 * m : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
      have : (2 * m : ℕ) = ((Num.pos (PosNum.bit0 p) : Num) : ℕ) := by
        simp [PosNum.cast_bit0, hpm]; ring
      simpa [← this] using (Num.of_to_nat (Num.pos (PosNum.bit0 p)))
    simpa [encodeNat, encodeNum, encodePosNum, hp] using congrArg encodeNum hcast
  · have hcast : ((1 + 2 * m : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
      have : (1 + 2 * m : ℕ) = ((Num.pos (PosNum.bit1 p) : Num) : ℕ) := by
        simp [PosNum.cast_bit1, hpm]; ring
      simpa [← this] using (Num.of_to_nat (Num.pos (PosNum.bit1 p)))
    simpa [encodeNat, encodeNum, encodePosNum, hp] using congrArg encodeNum hcast

private def stripLeadingFalse : List Bool → List Bool
  | false :: bs => stripLeadingFalse bs
  | bs => bs

private def canonicalBits (bs : List Bool) : List Bool :=
  (stripLeadingFalse bs.reverse).reverse

private lemma bitsVal_stripLeadingFalse_reverse (rs : List Bool) :
    bitsVal (stripLeadingFalse rs).reverse = bitsVal rs.reverse := by
  induction rs with
  | nil => rfl
  | cons b rs ih =>
    cases b
    · simp only [stripLeadingFalse, ih, List.reverse_cons, bitsVal_append, bitsVal,
        Bool.toNat_false, mul_zero, add_zero]
    · rfl

private lemma stripLeadingFalse_head_ne_false (rs : List Bool) :
    ∀ b xs, stripLeadingFalse rs = b :: xs → b = true := by
  induction rs with
  | nil => intro b xs h; simp [stripLeadingFalse] at h
  | cons a rs ih =>
    cases a
    · intro b xs h; exact ih b xs h
    · intro b xs h; simp [stripLeadingFalse] at h; exact h.1

private lemma eq_encodeNat_of_last_true :
    ∀ l : List Bool, (l = [] ∨ l.getLast? = some true) → l = encodeNat (bitsVal l)
  | [], _ => rfl
  | [b], h => by
    rcases h with h | h
    · cases h
    · simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      rfl
  | b :: c :: cs, h => by
    have hlast : (c :: cs).getLast? = some true := by
      rcases h with h | h
      · cases h
      · simpa using h
    have ih := eq_encodeNat_of_last_true (c :: cs) (Or.inr hlast)
    have hpos : 0 < bitsVal (c :: cs) := by
      by_contra h0
      have hzero : bitsVal (c :: cs) = 0 := by omega
      rw [hzero] at ih
      simp [encodeNat, encodeNum] at ih
    change b :: c :: cs = encodeNat (b.toNat + 2 * bitsVal (c :: cs))
    rw [encodeNat_two_mul_add b hpos, ← ih]

private lemma canonicalBits_eq_encodeNat (bs : List Bool) :
    canonicalBits bs = encodeNat (bitsVal bs) := by
  have hval : bitsVal (canonicalBits bs) = bitsVal bs := by
    unfold canonicalBits
    rw [bitsVal_stripLeadingFalse_reverse, List.reverse_reverse]
  rw [← hval]
  apply eq_encodeNat_of_last_true
  unfold canonicalBits
  cases hs : stripLeadingFalse bs.reverse with
  | nil => left; rfl
  | cons a xs =>
    right
    have ha : a = true := stripLeadingFalse_head_ne_false bs.reverse a xs hs
    subst ha
    simp

private lemma bitsVal_take (bs : List Bool) (d : ℕ) :
    bitsVal (bs.take d) = bitsVal bs % 2 ^ d := by
  induction d generalizing bs with
  | zero => simp [bitsVal, Nat.mod_one]
  | succ d ih =>
    cases bs with
    | nil => simp [bitsVal]
    | cons b bs =>
      simp only [List.take_succ_cons, bitsVal, ih, pow_succ']
      have hdiv := Nat.div_add_mod (bitsVal bs) (2 ^ d)
      have hlt : bitsVal bs % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by positivity)
      have hq : b.toNat + 2 * bitsVal bs =
          (b.toNat + 2 * (bitsVal bs % 2 ^ d)) + (2 * 2 ^ d) * (bitsVal bs / 2 ^ d) := by
        linarith
      have hlt2 : b.toNat + 2 * (bitsVal bs % 2 ^ d) < 2 * 2 ^ d := by
        cases b <;> simp <;> omega
      rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]

private lemma bitsVal_drop (bs : List Bool) (d : ℕ) :
    bitsVal (bs.drop d) = bitsVal bs / 2 ^ d := by
  induction d generalizing bs with
  | zero => simp
  | succ d ih =>
    cases bs with
    | nil => simp [bitsVal]
    | cons b bs =>
      simp only [List.drop_succ_cons, ih, bitsVal, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      congr 1
      cases b with
      | false => simp
      | true => simp; omega

private lemma length_encodeNat_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeNat n).length ≤ k := by
  rw [len_encodeNat]
  exact Nat.size_le.mpr h

private lemma lt_two_pow_length_encodeNat (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  simpa [bitsVal_encodeNat] using bitsVal_lt_two_pow (encodeNat n)

private lemma length_encodeNat_pair_le (a b : ℕ) :
    (encodeNat (Nat.pair a b)).length ≤ 2 * ((encodeNat a).length + (encodeNat b).length) := by
  apply length_encodeNat_le_of_lt_pow
  have ha : a < 2 ^ (encodeNat a).length := lt_two_pow_length_encodeNat a
  have hb : b < 2 ^ (encodeNat b).length := lt_two_pow_length_encodeNat b
  have hmax : max a b + 1 ≤ 2 ^ ((encodeNat a).length + (encodeNat b).length) := by
    have h1 : a + 1 ≤ 2 ^ ((encodeNat a).length + (encodeNat b).length) := by
      have : 2 ^ (encodeNat a).length ≤ 2 ^ ((encodeNat a).length + (encodeNat b).length) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
      omega
    have h2 : b + 1 ≤ 2 ^ ((encodeNat a).length + (encodeNat b).length) := by
      have : 2 ^ (encodeNat b).length ≤ 2 ^ ((encodeNat a).length + (encodeNat b).length) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
      omega
    omega
  calc Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
    _ ≤ (2 ^ ((encodeNat a).length + (encodeNat b).length)) ^ 2 := Nat.pow_le_pow_left hmax 2
    _ = 2 ^ (2 * ((encodeNat a).length + (encodeNat b).length)) := by rw [← pow_mul, mul_comm]

private def encodeBitsWithEnd : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: encodeBitsWithEnd bs

private lemma length_encodeBitsWithEnd (x : List Bool) :
    (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons _ xs ih => simp [encodeBitsWithEnd, ih]; omega

private def encodeNatPair (p : ℕ × ℕ) : List Bool :=
  encodeBitsWithEnd (encodeNat p.1) ++ encodeNat p.2

private lemma length_encodeNatPair (p : ℕ × ℕ) :
    (encodeNatPair p).length = 2 * (encodeNat p.1).length + 1 + (encodeNat p.2).length := by
  simp [encodeNatPair, length_encodeBitsWithEnd]

private def encPush {α : Type*} (f : Bool → α) : List Bool → List α → List α
  | [], w => w
  | b :: r, w => encPush f r (f true :: f b :: w)

private lemma encPush_append {α : Type*} (f : Bool → α) (r₁ r₂ : List Bool) (w : List α) :
    encPush f (r₁ ++ r₂) w = encPush f r₂ (encPush f r₁ w) := by
  induction r₁ generalizing w with
  | nil => rfl
  | cons b r₁ ih => exact ih (f true :: f b :: w)

private lemma encPush_reverse {α : Type*} (f : Bool → α) (x rest : List Bool) :
    encPush f x.reverse (f false :: List.map f rest) =
      List.map f (encodeBitsWithEnd x ++ rest) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons, encPush_append, ih]
    rfl

private lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_trans {α : Type*} {f : α → Option α} {a b d : α} {m n : ℕ}
    (h1 : (flip bind f)^[m] (some a) = some b)
    (h2 : (flip bind f)^[n] (some b) = some d) :
    (flip bind f)^[m + n] (some a) = some d := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

private lemma iterate_one {α : Type*} {f : α → Option α} {a b : α}
    (h : f a = some b) :
    (flip bind f)^[1] (some a) = some b := by
  simpa [flip] using h

private lemma iterate_succ_of_step {α : Type*} {f : α → Option α} {a b d : α} {n : ℕ}
    (h1 : f a = some b) (h2 : (flip bind f)^[n] (some b) = some d) :
    (flip bind f)^[n + 1] (some a) = some d := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[n] (f a) = some d
  rw [h1]
  exact h2

private noncomputable def evalsOfExists {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m : ℕ}
    (h : ∃ steps, steps ≤ m ∧ (flip bind f)^[steps] (some a) = b) : EvalsToInTime f a b m :=
  { steps := Classical.choose h
    evals_in_steps := (Classical.choose_spec h).2
    steps_le_m := (Classical.choose_spec h).1 }

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]
  rw [dif_pos rfl]
  rfl

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]
  rw [dif_neg hk]

private def singleK₀ (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : ∀ s, List (tm.Γ s) :=
  @Function.update _ _ tm.kDecidableEq (fun _ => []) tm.k₀ w

private lemma singleK₀_self (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK₀ tm w tm.k₀ = w := by
  simp [singleK₀]

private lemma update_singleK₀ (tm : FinTM2) (w w' : List (tm.Γ tm.k₀)) :
    @Function.update _ _ tm.kDecidableEq (singleK₀ tm w) tm.k₀ w' = singleK₀ tm w' := by
  simp [singleK₀]

private lemma singleK₀_eq_initList_stk (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK₀ tm w = (initList tm w).stk := by
  funext s
  dsimp only [singleK₀, initList]
  by_cases h : s = tm.k₀
  · subst h
    simp [Function.update]
  · simp [Function.update, h]

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => TM2.Stmt.push k (fun _ => x) (pushList k xs q)

private lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (l : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil => simp [pushList, Function.update_eq_self]
  | cons x xs ih =>
    simp only [pushList, TM2.stepAux, ih, Function.update_self, Function.update_idem,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ### Section 3: Polynomial-Time `FinTM2` Composition Combinator -/

private abbrev compΓ (tm1 tm2 : FinTM2) : (tm1.K ⊕ tm2.K) ⊕ Unit → Type
  | .inl (.inl s) => tm1.Γ s
  | .inl (.inr s) => tm2.Γ s
  | .inr () => tm2.Γ tm2.k₀

private def compLift1 (tm1 tm2 : FinTM2) :
    TM2.Stmt tm1.Γ tm1.Λ tm1.σ →
      TM2.Stmt (compΓ tm1 tm2) ((tm1.Λ ⊕ tm2.Λ) ⊕ Bool)
        (tm1.σ × tm2.σ × Option (tm2.Γ tm2.k₀))
  | .push s f q => .push (.inl (.inl s)) (fun v => f v.1) (compLift1 tm1 tm2 q)
  | .peek s f q => .peek (.inl (.inl s)) (fun v o => (f v.1 o, v.2)) (compLift1 tm1 tm2 q)
  | .pop s f q => .pop (.inl (.inl s)) (fun v o => (f v.1 o, v.2)) (compLift1 tm1 tm2 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (compLift1 tm1 tm2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (compLift1 tm1 tm2 q₁) (compLift1 tm1 tm2 q₂)
  | .goto f => .goto (fun v => .inl (.inl (f v.1)))
  | .halt => .goto (fun _ => .inr false)

private def compLift2 (tm1 tm2 : FinTM2) :
    TM2.Stmt tm2.Γ tm2.Λ tm2.σ →
      TM2.Stmt (compΓ tm1 tm2) ((tm1.Λ ⊕ tm2.Λ) ⊕ Bool)
        (tm1.σ × tm2.σ × Option (tm2.Γ tm2.k₀))
  | .push s f q => .push (.inl (.inr s)) (fun v => f v.2.1) (compLift2 tm1 tm2 q)
  | .peek s f q => .peek (.inl (.inr s)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (compLift2 tm1 tm2 q)
  | .pop s f q => .pop (.inl (.inr s)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (compLift2 tm1 tm2 q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (compLift2 tm1 tm2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (compLift2 tm1 tm2 q₁) (compLift2 tm1 tm2 q₂)
  | .goto f => .goto (fun v => .inl (.inr (f v.2.1)))
  | .halt => .halt

private noncomputable abbrev compTM {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hnonempty : Nonempty (c2.tm.Γ c2.tm.k₀)) : FinTM2 where
  K := (c1.tm.K ⊕ c2.tm.K) ⊕ Unit
  kDecidableEq := @instDecidableEqSum _ _ (@instDecidableEqSum _ _ c1.tm.kDecidableEq c2.tm.kDecidableEq) inferInstance
  kFin := @instFintypeSum _ _ (@instFintypeSum _ _ c1.tm.kFin c2.tm.kFin) inferInstance
  k₀ := .inl (.inl c1.tm.k₀)
  k₁ := .inl (.inr c2.tm.k₁)
  Γ := compΓ c1.tm c2.tm
  Λ := (c1.tm.Λ ⊕ c2.tm.Λ) ⊕ Bool
  main := .inl (.inl c1.tm.main)
  ΛFin := @instFintypeSum _ _ (@instFintypeSum _ _ c1.tm.ΛFin c2.tm.ΛFin) inferInstance
  σ := c1.tm.σ × c2.tm.σ × Option (c2.tm.Γ c2.tm.k₀)
  initialState := (c1.tm.initialState, c2.tm.initialState, none)
  σFin := @instFintypeProd _ _ c1.tm.σFin
    (@instFintypeProd _ _ c2.tm.σFin (@instFintypeOption _ c2.tm.Γk₀Fin))
  Γk₀Fin := c1.tm.Γk₀Fin
  m
    | .inl (.inl l) => compLift1 c1.tm c2.tm (c1.tm.m l)
    | .inl (.inr l) => compLift2 c1.tm c2.tm (c2.tm.m l)
    | .inr b =>
      let dflt : c2.tm.Γ c2.tm.k₀ := Classical.choice hnonempty
      match b with
      | false =>
        .pop (.inl (.inl c1.tm.k₁))
          (fun v o => (v.1, v.2.1, o.map (fun sym => c2.inputAlphabet.invFun (c1.outputAlphabet sym))))
          (.branch (fun v => v.2.2.isSome)
            (.push (.inr ()) (fun v => v.2.2.getD dflt) (.goto (fun _ => .inr false)))
            (.goto (fun _ => .inr true)))
      | true =>
        .pop (.inr ()) (fun v o => (v.1, v.2.1, o))
          (.branch (fun v => v.2.2.isSome)
            (.push (.inl (.inr c2.tm.k₀)) (fun v => v.2.2.getD dflt) (.goto (fun _ => .inr true)))
            (.load (fun _ => (c1.tm.initialState, c2.tm.initialState, none))
              (.goto (fun _ => .inl (.inr c2.tm.main)))))

private def compMkStk (tm1 tm2 : FinTM2)
    (S1 : ∀ s, List (tm1.Γ s)) (S2 : ∀ s, List (tm2.Γ s)) (tmp : List (tm2.Γ tm2.k₀)) :
    ∀ s', List (compΓ tm1 tm2 s')
  | .inl (.inl s) => S1 s
  | .inl (.inr s) => S2 s
  | .inr () => tmp

private lemma update_compMkStk_inl1 (tm1 tm2 : FinTM2)
    (S1 : ∀ s, List (tm1.Γ s)) (S2 : ∀ s, List (tm2.Γ s)) (tmp : List (tm2.Γ tm2.k₀))
    (s : tm1.K) (xs : List (tm1.Γ s)) :
    @Function.update ((tm1.K ⊕ tm2.K) ⊕ Unit) (fun s' => List (compΓ tm1 tm2 s'))
      (@instDecidableEqSum _ _ (@instDecidableEqSum _ _ tm1.kDecidableEq tm2.kDecidableEq) inferInstance)
      (compMkStk tm1 tm2 S1 S2 tmp) (.inl (.inl s)) xs =
      compMkStk tm1 tm2 (@Function.update _ _ tm1.kDecidableEq S1 s xs) S2 tmp := by
  funext s'
  rcases s' with (j | j) | ⟨⟩
  · by_cases h : j = s
    · subst h
      simp only [Function.update, ↓reduceDIte, compMkStk]
    · have hne : ((Sum.inl (Sum.inl j) : (tm1.K ⊕ tm2.K) ⊕ Unit) ≠ .inl (.inl s)) := by simp [h]
      simp only [Function.update, hne, ↓reduceDIte, h, compMkStk]
  · simp [Function.update, compMkStk]
  · simp [Function.update, compMkStk]

private lemma update_compMkStk_inl2 (tm1 tm2 : FinTM2)
    (S1 : ∀ s, List (tm1.Γ s)) (S2 : ∀ s, List (tm2.Γ s)) (tmp : List (tm2.Γ tm2.k₀))
    (s : tm2.K) (xs : List (tm2.Γ s)) :
    @Function.update ((tm1.K ⊕ tm2.K) ⊕ Unit) (fun s' => List (compΓ tm1 tm2 s'))
      (@instDecidableEqSum _ _ (@instDecidableEqSum _ _ tm1.kDecidableEq tm2.kDecidableEq) inferInstance)
      (compMkStk tm1 tm2 S1 S2 tmp) (.inl (.inr s)) xs =
      compMkStk tm1 tm2 S1 (@Function.update _ _ tm2.kDecidableEq S2 s xs) tmp := by
  funext s'
  rcases s' with (j | j) | ⟨⟩
  · simp [Function.update, compMkStk]
  · by_cases h : j = s
    · subst h
      simp only [Function.update, ↓reduceDIte, compMkStk]
    · have hne : ((Sum.inl (Sum.inr j) : (tm1.K ⊕ tm2.K) ⊕ Unit) ≠ .inl (.inr s)) := by simp [h]
      simp only [Function.update, hne, ↓reduceDIte, h, compMkStk]
  · simp [Function.update, compMkStk]

private lemma update_compMkStk_tmp (tm1 tm2 : FinTM2)
    (S1 : ∀ s, List (tm1.Γ s)) (S2 : ∀ s, List (tm2.Γ s)) (tmp l : List (tm2.Γ tm2.k₀)) :
    @Function.update ((tm1.K ⊕ tm2.K) ⊕ Unit) (fun s' => List (compΓ tm1 tm2 s'))
      (@instDecidableEqSum _ _ (@instDecidableEqSum _ _ tm1.kDecidableEq tm2.kDecidableEq) inferInstance)
      (compMkStk tm1 tm2 S1 S2 tmp) (.inr ()) l =
      compMkStk tm1 tm2 S1 S2 l := by
  funext s'
  rcases s' with (j | j) | ⟨⟩ <;> simp [Function.update, compMkStk]

private def compLiftCfg1 {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hne : Nonempty (c2.tm.Γ c2.tm.k₀))
    (cfg : c1.tm.Cfg) : (compTM c1 c2 hne).Cfg where
  l := match cfg.l with
    | some l => some (.inl (.inl l))
    | none => some (.inr false)
  var := (cfg.var, c2.tm.initialState, none)
  stk := compMkStk c1.tm c2.tm cfg.stk (fun _ => []) []

private def compLiftCfg2 {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hne : Nonempty (c2.tm.Γ c2.tm.k₀))
    (cfg : c2.tm.Cfg) : (compTM c1 c2 hne).Cfg where
  l := match cfg.l with
    | some l => some (.inl (.inr l))
    | none => none
  var := (c1.tm.initialState, cfg.var, none)
  stk := compMkStk c1.tm c2.tm (fun _ => []) cfg.stk []

private lemma comp_stepAux_lift1 {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hne : Nonempty (c2.tm.Γ c2.tm.k₀))
    (q : TM2.Stmt c1.tm.Γ c1.tm.Λ c1.tm.σ) (v : c1.tm.σ) (S : ∀ s, List (c1.tm.Γ s)) :
    TM2.stepAux (K := (compTM c1 c2 hne).K) (compLift1 c1.tm c2.tm q)
      (v, c2.tm.initialState, none) (compMkStk c1.tm c2.tm S (fun _ => []) []) =
      compLiftCfg1 c1 c2 hne (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push s fn q ih =>
    simp only [compLift1, TM2.stepAux, compMkStk]
    rw [update_compMkStk_inl1]
    exact ih v (@Function.update _ _ c1.tm.kDecidableEq S s (fn v :: S s))
  | peek s fn q ih =>
    simp only [compLift1, TM2.stepAux, compMkStk]
    exact ih (fn v (S s).head?) S
  | pop s fn q ih =>
    simp only [compLift1, TM2.stepAux, compMkStk]
    rw [update_compMkStk_inl1]
    exact ih (fn v (S s).head?) (@Function.update _ _ c1.tm.kDecidableEq S s (S s).tail)
  | load fn q ih =>
    simp only [compLift1, TM2.stepAux]
    exact ih (fn v) S
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [compLift1, TM2.stepAux]
    cases fn v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto fn => rfl
  | halt => rfl

private lemma comp_stepAux_lift2 {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hne : Nonempty (c2.tm.Γ c2.tm.k₀))
    (q : TM2.Stmt c2.tm.Γ c2.tm.Λ c2.tm.σ) (v : c2.tm.σ) (S : ∀ s, List (c2.tm.Γ s)) :
    TM2.stepAux (K := (compTM c1 c2 hne).K) (compLift2 c1.tm c2.tm q)
      (c1.tm.initialState, v, none) (compMkStk c1.tm c2.tm (fun _ => []) S []) =
      compLiftCfg2 c1 c2 hne (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push s fn q ih =>
    simp only [compLift2, TM2.stepAux, compMkStk]
    rw [update_compMkStk_inl2]
    exact ih v (@Function.update _ _ c2.tm.kDecidableEq S s (fn v :: S s))
  | peek s fn q ih =>
    simp only [compLift2, TM2.stepAux, compMkStk]
    exact ih (fn v (S s).head?) S
  | pop s fn q ih =>
    simp only [compLift2, TM2.stepAux, compMkStk]
    rw [update_compMkStk_inl2]
    exact ih (fn v (S s).head?) (@Function.update _ _ c2.tm.kDecidableEq S s (S s).tail)
  | load fn q ih =>
    simp only [compLift2, TM2.stepAux]
    exact ih (fn v) S
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [compLift2, TM2.stepAux]
    cases fn v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto fn => rfl
  | halt => rfl

private lemma comp_iterate_lift1 {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hne : Nonempty (c2.tm.Γ c2.tm.k₀))
    (n : ℕ) {cfg cfg' : c1.tm.Cfg}
    (h : (flip bind c1.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (compTM c1 c2 hne).step)^[n] (some (compLiftCfg1 c1 c2 hne cfg)) =
      some (compLiftCfg1 c1 c2 hne cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind c1.tm.step)^[n] (c1.tm.step cfg) = some cfg' at h
    cases hstep : c1.tm.step cfg with
    | none => rw [hstep, iterate_flip_bind_none] at h; cases h
    | some cfg₁ =>
      rw [hstep] at h
      have hs : (compTM c1 c2 hne).step (compLiftCfg1 c1 c2 hne cfg) =
          some (compLiftCfg1 c1 c2 hne cfg₁) := by
        cases cfg with
        | mk l v S =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at hstep
          | some l =>
            simp only [FinTM2.step, TM2.step] at hstep
            cases hstep
            exact congrArg some (comp_stepAux_lift1 c1 c2 hne (c1.tm.m l) v S)
      change (flip bind (compTM c1 c2 hne).step)^[n] ((compTM c1 c2 hne).step _) = _
      rw [hs]
      exact ih h

private lemma comp_iterate_lift2 {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hne : Nonempty (c2.tm.Γ c2.tm.k₀))
    (n : ℕ) {cfg cfg' : c2.tm.Cfg}
    (h : (flip bind c2.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (compTM c1 c2 hne).step)^[n] (some (compLiftCfg2 c1 c2 hne cfg)) =
      some (compLiftCfg2 c1 c2 hne cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind c2.tm.step)^[n] (c2.tm.step cfg) = some cfg' at h
    cases hstep : c2.tm.step cfg with
    | none => rw [hstep, iterate_flip_bind_none] at h; cases h
    | some cfg₁ =>
      rw [hstep] at h
      have hs : (compTM c1 c2 hne).step (compLiftCfg2 c1 c2 hne cfg) =
          some (compLiftCfg2 c1 c2 hne cfg₁) := by
        cases cfg with
        | mk l v S =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at hstep
          | some l =>
            simp only [FinTM2.step, TM2.step] at hstep
            cases hstep
            exact congrArg some (comp_stepAux_lift2 c1 c2 hne (c2.tm.m l) v S)
      change (flip bind (compTM c1 c2 hne).step)^[n] ((compTM c1 c2 hne).step _) = _
      rw [hs]
      exact ih h

private lemma comp_run_copyToTmp {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hne : Nonempty (c2.tm.Γ c2.tm.k₀))
    (xs : List (c1.tm.Γ c1.tm.k₁)) (tmp : List (c2.tm.Γ c2.tm.k₀))
    (ov : Option (c2.tm.Γ c2.tm.k₀)) :
    (flip bind (compTM c1 c2 hne).step)^[xs.length + 1]
      (some ⟨some (.inr false), (c1.tm.initialState, c2.tm.initialState, ov),
        compMkStk c1.tm c2.tm ((haltList c1.tm xs).stk) (fun _ => []) tmp⟩) =
      some ⟨some (.inr true), (c1.tm.initialState, c2.tm.initialState, none),
        compMkStk c1.tm c2.tm (fun _ => []) (fun _ => [])
          ((xs.map (fun sym => c2.inputAlphabet.invFun (c1.outputAlphabet sym))).reverse ++ tmp)⟩ := by
  induction xs generalizing tmp ov with
  | nil =>
    refine iterate_one ?_
    have hstk : (haltList c1.tm []).stk = fun _ => [] := by
      funext s; by_cases h : s = c1.tm.k₁
      · subst h; exact haltList_stk_self c1.tm []
      · exact haltList_stk_ne c1.tm [] h
    simp only [FinTM2.step, TM2.step, compTM, TM2.stepAux, compMkStk, haltList_stk_self,
      List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
      update_compMkStk_inl1, List.map_nil, List.reverse_nil, List.nil_append]
    congr 2
    funext s'
    rcases s' with (j | j) | ⟨⟩
    · by_cases hj : j = c1.tm.k₁
      · subst hj; simp [compMkStk, Function.update]
      · simp [compMkStk, Function.update, hj, hstk]
    · rfl
    · rfl
  | cons x xs ih =>
    have hupd : @Function.update _ _ c1.tm.kDecidableEq (haltList c1.tm (x :: xs)).stk c1.tm.k₁ xs =
        (haltList c1.tm xs).stk := by
      funext s
      by_cases h : s = c1.tm.k₁
      · subst h
        simp only [Function.update, ↓reduceDIte, haltList_stk_self]
      · simp only [Function.update, h, ↓reduceDIte, haltList_stk_ne _ _ h]
    have hstep : (compTM c1 c2 hne).step
        ⟨some (.inr false), (c1.tm.initialState, c2.tm.initialState, ov),
          compMkStk c1.tm c2.tm ((haltList c1.tm (x :: xs)).stk) (fun _ => []) tmp⟩ =
        some ⟨some (.inr false),
          (c1.tm.initialState, c2.tm.initialState,
            some (c2.inputAlphabet.invFun (c1.outputAlphabet x))),
          compMkStk c1.tm c2.tm ((haltList c1.tm xs).stk) (fun _ => [])
            (c2.inputAlphabet.invFun (c1.outputAlphabet x) :: tmp)⟩ := by
      simp only [FinTM2.step, TM2.step, compTM, TM2.stepAux, compMkStk, haltList_stk_self,
        List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_compMkStk_inl1, update_compMkStk_tmp, hupd]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using
      ih (c2.inputAlphabet.invFun (c1.outputAlphabet x) :: tmp)
        (some (c2.inputAlphabet.invFun (c1.outputAlphabet x)))

private lemma comp_run_copyToK2 {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hne : Nonempty (c2.tm.Γ c2.tm.k₀))
    (tmp w : List (c2.tm.Γ c2.tm.k₀)) (ov : Option (c2.tm.Γ c2.tm.k₀)) :
    (flip bind (compTM c1 c2 hne).step)^[tmp.length + 1]
      (some ⟨some (.inr true), (c1.tm.initialState, c2.tm.initialState, ov),
        compMkStk c1.tm c2.tm (fun _ => []) (singleK₀ c2.tm w) tmp⟩) =
      some (compLiftCfg2 c1 c2 hne (initList c2.tm (tmp.reverse ++ w))) := by
  induction tmp generalizing w ov with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, compTM, TM2.stepAux, compMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_compMkStk_tmp, List.reverse_nil, List.nil_append, compLiftCfg2, initList]
    congr 2
    rw [singleK₀_eq_initList_stk]
    rfl
  | cons x xs ih =>
    have hstep : (compTM c1 c2 hne).step
        ⟨some (.inr true), (c1.tm.initialState, c2.tm.initialState, ov),
          compMkStk c1.tm c2.tm (fun _ => []) (singleK₀ c2.tm w) (x :: xs)⟩ =
        some ⟨some (.inr true), (c1.tm.initialState, c2.tm.initialState, some x),
          compMkStk c1.tm c2.tm (fun _ => []) (singleK₀ c2.tm (x :: w)) xs⟩ := by
      simp only [FinTM2.step, TM2.step, compTM, TM2.stepAux, compMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_compMkStk_tmp, singleK₀_self, update_compMkStk_inl2,
        update_singleK₀]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: w) (some x)

private noncomputable def tmComp {α β γ αΓ βΓ γΓ : Type}
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (c1 : TM2ComputableInPolyTime eα eβ f)
    (c2 : TM2ComputableInPolyTime eβ eγ g)
    (hne : Nonempty (c2.tm.Γ c2.tm.k₀))
    (q : Polynomial ℕ) (hq : ∀ a, (eβ (f a)).length ≤ q.eval (eα a).length) :
    TM2ComputableInPolyTime eα eγ (g ∘ f) where
  tm := compTM c1 c2 hne
  inputAlphabet := c1.inputAlphabet
  outputAlphabet := c2.outputAlphabet
  time := c1.time + 2 * q + 2 + c2.time.comp q
  outputsFun := fun a => by
    have h1 := c1.outputsFun a
    have h2 := c2.outputsFun (f a)
    have hinit : initList (compTM c1 c2 hne) (List.map c1.inputAlphabet.invFun (eα a)) =
        compLiftCfg1 c1 c2 hne (initList c1.tm (List.map c1.inputAlphabet.invFun (eα a))) := by
      simp only [initList, compLiftCfg1, compTM]
      congr 1
      funext s'
      rcases s' with (j | j) | ⟨⟩
      · by_cases hj : j = c1.tm.k₀
        · subst hj; simp [compMkStk]
        · have hne' : ((Sum.inl (Sum.inl j) : (c1.tm.K ⊕ c2.tm.K) ⊕ Unit) ≠ .inl (.inl c1.tm.k₀)) := by
            simp [hj]
          simp [compMkStk, hne', hj]
      · simp [compMkStk]
      · simp [compMkStk]
    have hhalt : compLiftCfg2 c1 c2 hne
        (haltList c2.tm (List.map c2.outputAlphabet.invFun (eγ (g (f a))))) =
        haltList (compTM c1 c2 hne) (List.map c2.outputAlphabet.invFun (eγ (g (f a)))) := by
      simp only [haltList, compLiftCfg2, compTM]
      congr 1
      funext s'
      rcases s' with (j | j) | ⟨⟩
      · simp [compMkStk]
      · by_cases hj : j = c2.tm.k₁
        · subst hj; simp [compMkStk]
        · have hne' : ((Sum.inl (Sum.inr j) : (c1.tm.K ⊕ c2.tm.K) ⊕ Unit) ≠ .inl (.inr c2.tm.k₁)) := by
            simp [hj]
          simp [compMkStk, hne', hj]
      · simp [compMkStk]
    have hr1 := comp_iterate_lift1 c1 c2 hne h1.steps h1.evals_in_steps
    have hbr1 := comp_run_copyToTmp c1 c2 hne
      (List.map c1.outputAlphabet.invFun (eβ (f a))) [] none
    simp only [List.append_nil, List.length_map, List.map_map] at hbr1
    have hmap_eq : List.map ((fun sym => c2.inputAlphabet.invFun (c1.outputAlphabet sym)) ∘
        c1.outputAlphabet.invFun) (eβ (f a)) = List.map c2.inputAlphabet.invFun (eβ (f a)) := by
      simp [Function.comp_def]
    rw [hmap_eq] at hbr1
    have hbr2 := comp_run_copyToK2 c1 c2 hne
      (List.map c2.inputAlphabet.invFun (eβ (f a))).reverse [] none
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_map] at hbr2
    have hsk0 : singleK₀ c2.tm [] = fun _ => [] := by
      funext s; dsimp only [singleK₀]; by_cases h : s = c2.tm.k₀
      · subst h; simp
      · rw [Function.update_of_ne h]
    rw [hsk0] at hbr2
    have hr2 := comp_iterate_lift2 c1 c2 hne h2.steps h2.evals_in_steps
    have hcomb := iterate_trans (iterate_trans (iterate_trans hr1 hbr1) hbr2) hr2
    rw [← hinit, hhalt] at hcomb
    refine {
      steps := ((h1.steps + ((eβ (f a)).length + 1)) + ((eβ (f a)).length + 1)) + h2.steps
      evals_in_steps := hcomb
      steps_le_m := ?_
    }
    have h1le := h1.steps_le_m
    have h2le : h2.steps ≤ (c2.time.comp q).eval (eα a).length := by
      rw [Polynomial.eval_comp]
      exact le_trans h2.steps_le_m (eval_mono_nat c2.time (hq a))
    have hqle := hq a
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega

/-! ### Section 4: Polynomial-Time Binary `Nat.unpair` (`FinTM2`) -/

private def subBit (x y br : Bool) : Bool :=
  xor (xor x y) br

private def subBorrow (x y br : Bool) : Bool :=
  (!x && y) || (!x && br) || (y && br)

private lemma subBit_spec (x y br : Bool) :
    x.toNat + 2 * (subBorrow x y br).toNat = y.toNat + br.toNat + (subBit x y br).toNat := by
  cases x <;> cases y <;> cases br <;> decide

private def subStepAux : List Bool → List Bool → Bool → List Bool → List Bool × Bool
  | [], [], br, acc => (acc, br)
  | x :: xs, [], br, acc =>
    subStepAux xs [] (subBorrow x false br) (subBit x false br :: acc)
  | [], y :: ys, br, acc =>
    subStepAux [] ys (subBorrow false y br) (subBit false y br :: acc)
  | x :: xs, y :: ys, br, acc =>
    subStepAux xs ys (subBorrow x y br) (subBit x y br :: acc)

private lemma subStepAux_acc (xs ys : List Bool) (br : Bool) (acc : List Bool) :
    (subStepAux xs ys br acc).1 = (subStepAux xs ys br []).1 ++ acc ∧
    (subStepAux xs ys br acc).2 = (subStepAux xs ys br []).2 := by
  induction xs generalizing ys br acc with
  | nil =>
    induction ys generalizing br acc with
    | nil => simp [subStepAux]
    | cons y ys ih =>
      simp only [subStepAux]
      have h1 := ih (subBorrow false y br) (subBit false y br :: acc)
      have h2 := ih (subBorrow false y br) [subBit false y br]
      exact ⟨by rw [h1.1, h2.1, List.append_assoc]; rfl, by rw [h1.2, h2.2]⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [subStepAux]
      have h1 := ih [] (subBorrow x false br) (subBit x false br :: acc)
      have h2 := ih [] (subBorrow x false br) [subBit x false br]
      exact ⟨by rw [h1.1, h2.1, List.append_assoc]; rfl, by rw [h1.2, h2.2]⟩
    | cons y ys =>
      simp only [subStepAux]
      have h1 := ih ys (subBorrow x y br) (subBit x y br :: acc)
      have h2 := ih ys (subBorrow x y br) [subBit x y br]
      exact ⟨by rw [h1.1, h2.1, List.append_assoc]; rfl, by rw [h1.2, h2.2]⟩

private lemma subStepAux_length (xs ys : List Bool) (br : Bool) (acc : List Bool) :
    (subStepAux xs ys br acc).1.length = max xs.length ys.length + acc.length := by
  induction xs generalizing ys br acc with
  | nil =>
    induction ys generalizing br acc with
    | nil => simp [subStepAux]
    | cons y ys ih =>
      simp only [subStepAux, ih, List.length_nil, List.length_cons, Nat.zero_max]
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [subStepAux, ih, List.length_nil, List.length_cons, Nat.max_zero]
      omega
    | cons y ys =>
      simp only [subStepAux, ih, List.length_cons, Nat.succ_max_succ]
      omega

private lemma subStepAux_val (xs ys : List Bool) (br : Bool) :
    bitsVal xs + 2 ^ (max xs.length ys.length) * (subStepAux xs ys br []).2.toNat =
      bitsVal ys + br.toNat + bitsVal (subStepAux xs ys br []).1.reverse := by
  induction xs generalizing ys br with
  | nil =>
    induction ys generalizing br with
    | nil => simp [subStepAux, bitsVal]
    | cons y ys ih =>
      simp only [subStepAux, bitsVal, List.length_nil, List.length_cons, Nat.zero_max, pow_succ']
      have hacc := subStepAux_acc [] ys (subBorrow false y br) [subBit false y br]
      rw [hacc.1, hacc.2, List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hih := ih (subBorrow false y br)
      have hbit := subBit_spec false y br
      simp only [bitsVal, List.length_nil, Nat.zero_max, Bool.toNat_false] at hih hbit ⊢
      linarith
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [subStepAux, bitsVal, List.length_nil, List.length_cons, Nat.max_zero, pow_succ']
      have hacc := subStepAux_acc xs [] (subBorrow x false br) [subBit x false br]
      rw [hacc.1, hacc.2, List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hih := ih [] (subBorrow x false br)
      have hbit := subBit_spec x false br
      simp only [bitsVal, List.length_nil, Nat.max_zero, Bool.toNat_false] at hih hbit ⊢
      linarith
    | cons y ys =>
      simp only [subStepAux, bitsVal, List.length_cons, Nat.succ_max_succ, pow_succ']
      have hacc := subStepAux_acc xs ys (subBorrow x y br) [subBit x y br]
      rw [hacc.1, hacc.2, List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hih := ih ys (subBorrow x y br)
      have hbit := subBit_spec x y br
      simp only [bitsVal] at hih ⊢
      linarith

private def pairUp : List Bool → List Bool → List Bool
  | [], acc => acc
  | [b0], acc => false :: b0 :: acc
  | b0 :: b1 :: rest, acc => pairUp rest (b1 :: b0 :: acc)

private def pairStkVal : ℕ → List Bool → ℕ
  | w, b1 :: b0 :: rest => pairStkVal (4 * w + 2 * b1.toNat + b0.toNat) rest
  | w, _ => w

private lemma pairStkVal_append_even :
    ∀ (ps : List Bool) (w : ℕ) (qs : List Bool),
      Even ps.length → pairStkVal w (ps ++ qs) = pairStkVal (pairStkVal w ps) qs
  | [], _, _, _ => rfl
  | [_], _, _, he => by simp at he
  | a :: b :: rest', w, qs, he => by
    have he' : Even rest'.length := by
      rcases he with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      simp at hk
      omega
    exact pairStkVal_append_even rest' (4 * w + 2 * a.toNat + b.toNat) qs he'

private lemma pairUp_append_spec :
    ∀ n : ℕ, ∀ bs : List Bool, bs.length ≤ n →
      (∀ acc, pairUp bs acc = pairUp bs [] ++ acc) ∧
      (pairUp bs []).length = 2 * ((bs.length + 1) / 2) ∧
      (∀ w, pairStkVal w (pairUp bs []) = w * 4 ^ ((bs.length + 1) / 2) + bitsVal bs)
  | 0, bs, hlen => by
    cases bs with
    | nil =>
      refine ⟨fun _ => rfl, rfl, fun w => by simp [pairUp, pairStkVal, bitsVal]⟩
    | cons _ _ => simp at hlen
  | n + 1, bs, hlen => by
    match bs with
    | [] =>
      refine ⟨fun _ => rfl, rfl, fun w => by simp [pairUp, pairStkVal, bitsVal]⟩
    | [b0] =>
      refine ⟨fun _ => rfl, by simp [pairUp], fun w => by simp [pairUp, pairStkVal, bitsVal]; ring⟩
    | b0 :: b1 :: rest =>
      have hrest : rest.length ≤ n := by simp at hlen; omega
      obtain ⟨hacc, hlen_r, hval_r⟩ := pairUp_append_spec n rest hrest
      have hpair_eq : pairUp (b0 :: b1 :: rest) [] = pairUp rest [] ++ [b1, b0] := by
        rw [pairUp, hacc]
      refine ⟨?_, ?_, ?_⟩
      · intro acc
        rw [pairUp, hacc, hpair_eq, List.append_assoc]
        rfl
      · rw [hpair_eq, List.length_append, hlen_r]
        simp only [List.length_cons, List.length_nil]
        omega
      · intro w
        rw [hpair_eq]
        have heven : Even (pairUp rest []).length := ⟨(rest.length + 1) / 2, by omega⟩
        rw [pairStkVal_append_even _ w [b1, b0] heven, hval_r w]
        simp only [pairStkVal, bitsVal, List.length_cons]
        have hdiv : (rest.length + 1 + 1 + 1) / 2 = (rest.length + 1) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        ring

private inductive UnpK
  | inStk
  | pairStk
  | qStk
  | remStk
  | qRev
  | remRev
  | diffRev
  | outStk
  deriving DecidableEq

private def unpKEquiv : UnpK ≃ Fin 8 where
  toFun
    | .inStk => 0
    | .pairStk => 1
    | .qStk => 2
    | .remStk => 3
    | .qRev => 4
    | .remRev => 5
    | .diffRev => 6
    | .outStk => 7
  invFun
    | ⟨0, _⟩ => .inStk
    | ⟨1, _⟩ => .pairStk
    | ⟨2, _⟩ => .qStk
    | ⟨3, _⟩ => .remStk
    | ⟨4, _⟩ => .qRev
    | ⟨5, _⟩ => .remRev
    | ⟨6, _⟩ => .diffRev
    | ⟨7, _⟩ => .outStk
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype UnpK := Fintype.ofEquiv (Fin 8) unpKEquiv.symm

private inductive UnpL
  | readPairs
  | sqrtLoop
  | subLoop
  | restoreQ
  | drainRemRev
  | moveDiffToRem
  | drainDiffRev
  | moveRemToRem
  | finDrainRemRev
  | finDrainDiffRev
  | finMoveQToDiff
  | finMoveRemToQ
  | stripR
  | emitR
  | revX
  | stripX
  | emitX
  deriving DecidableEq

private def unpLEquiv : UnpL ≃ Fin 17 where
  toFun
    | .readPairs => 0
    | .sqrtLoop => 1
    | .subLoop => 2
    | .restoreQ => 3
    | .drainRemRev => 4
    | .moveDiffToRem => 5
    | .drainDiffRev => 6
    | .moveRemToRem => 7
    | .finDrainRemRev => 8
    | .finDrainDiffRev => 9
    | .finMoveQToDiff => 10
    | .finMoveRemToQ => 11
    | .stripR => 12
    | .emitR => 13
    | .revX => 14
    | .stripX => 15
    | .emitX => 16
  invFun
    | ⟨0, _⟩ => .readPairs
    | ⟨1, _⟩ => .sqrtLoop
    | ⟨2, _⟩ => .subLoop
    | ⟨3, _⟩ => .restoreQ
    | ⟨4, _⟩ => .drainRemRev
    | ⟨5, _⟩ => .moveDiffToRem
    | ⟨6, _⟩ => .drainDiffRev
    | ⟨7, _⟩ => .moveRemToRem
    | ⟨8, _⟩ => .finDrainRemRev
    | ⟨9, _⟩ => .finDrainDiffRev
    | ⟨10, _⟩ => .finMoveQToDiff
    | ⟨11, _⟩ => .finMoveRemToQ
    | ⟨12, _⟩ => .stripR
    | ⟨13, _⟩ => .emitR
    | ⟨14, _⟩ => .revX
    | ⟨15, _⟩ => .stripX
    | ⟨16, _⟩ => .emitX
    | ⟨n + 17, h⟩ => absurd h (by omega)
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype UnpL := Fintype.ofEquiv (Fin 17) unpLEquiv.symm

private abbrev UnpS := Option Bool × Option Bool × Bool × Bool

private def unpStmt : UnpL → TM2.Stmt (fun _ : UnpK => Bool) UnpL UnpS
  | .readPairs =>
    .pop .inStk (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.pop .inStk (fun v o => (v.1, o, v.2.2))
          (.push .pairStk (fun v => v.1.getD false)
            (.push .pairStk (fun v => v.2.1.getD false)
              (.goto (fun _ => .readPairs)))))
        (.goto (fun _ => .sqrtLoop)))
  | .sqrtLoop =>
    .pop .pairStk (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.pop .pairStk (fun v o => (v.1, o, false, false))
          (.push .remStk (fun v => v.1.getD false)
            (.push .remStk (fun v => v.2.1.getD false)
              (.push .qStk (fun _ => false)
                (.push .qStk (fun _ => true)
                  (.goto (fun _ => .subLoop)))))))
        (.load (fun _ => (none, none, false, true))
          (.goto (fun _ => .subLoop))))
  | .subLoop =>
    .pop .remStk (fun v o => (o, v.2))
      (.pop .qStk (fun v o => (v.1, o, v.2.2))
        (.branch (fun v => v.1.isSome || v.2.1.isSome)
          (.branch (fun v => v.1.isSome)
            (.push .remRev (fun v => v.1.getD false)
              (.branch (fun v => v.2.1.isSome)
                (.push .qRev (fun v => v.2.1.getD false)
                  (.push .diffRev (fun v => subBit (v.1.getD false) (v.2.1.getD false) v.2.2.1)
                    (.load (fun v => (v.1, v.2.1, subBorrow (v.1.getD false) (v.2.1.getD false) v.2.2.1, v.2.2.2))
                      (.goto (fun _ => .subLoop)))))
                (.push .diffRev (fun v => subBit (v.1.getD false) false v.2.2.1)
                  (.load (fun v => (v.1, v.2.1, subBorrow (v.1.getD false) false v.2.2.1, v.2.2.2))
                    (.goto (fun _ => .subLoop))))))
            (.push .qRev (fun v => v.2.1.getD false)
              (.push .diffRev (fun v => subBit false (v.2.1.getD false) v.2.2.1)
                (.load (fun v => (v.1, v.2.1, subBorrow false (v.2.1.getD false) v.2.2.1, v.2.2.2))
                  (.goto (fun _ => .subLoop))))))
          (.goto (fun _ => .restoreQ))))
  | .restoreQ =>
    .pop .qRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .qStk (fun v => v.1.getD false)
          (.goto (fun _ => .restoreQ)))
        (.branch (fun v => v.2.2.2)
          (.branch (fun v => v.2.2.1)
            (.goto (fun _ => .finDrainDiffRev))
            (.goto (fun _ => .finDrainRemRev)))
          (.pop .qStk (fun v _ => v)
            (.pop .qStk (fun v _ => v)
              (.branch (fun v => v.2.2.1)
                (.push .qStk (fun _ => false)
                  (.goto (fun _ => .drainDiffRev)))
                (.push .qStk (fun _ => true)
                  (.goto (fun _ => .drainRemRev))))))))
  | .drainRemRev =>
    .pop .remRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.goto (fun _ => .drainRemRev))
        (.goto (fun _ => .moveDiffToRem)))
  | .moveDiffToRem =>
    .pop .diffRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .remStk (fun v => v.1.getD false)
          (.goto (fun _ => .moveDiffToRem)))
        (.goto (fun _ => .sqrtLoop)))
  | .drainDiffRev =>
    .pop .diffRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.goto (fun _ => .drainDiffRev))
        (.goto (fun _ => .moveRemToRem)))
  | .moveRemToRem =>
    .pop .remRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .remStk (fun v => v.1.getD false)
          (.goto (fun _ => .moveRemToRem)))
        (.goto (fun _ => .sqrtLoop)))
  | .finDrainRemRev =>
    .pop .remRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.goto (fun _ => .finDrainRemRev))
        (.goto (fun _ => .stripR)))
  | .finDrainDiffRev =>
    .pop .diffRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.goto (fun _ => .finDrainDiffRev))
        (.goto (fun _ => .finMoveQToDiff)))
  | .finMoveQToDiff =>
    .pop .qStk (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .diffRev (fun v => v.1.getD false)
          (.goto (fun _ => .finMoveQToDiff)))
        (.goto (fun _ => .finMoveRemToQ)))
  | .finMoveRemToQ =>
    .pop .remRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .qStk (fun v => v.1.getD false)
          (.goto (fun _ => .finMoveRemToQ)))
        (.goto (fun _ => .stripR)))
  | .stripR =>
    .peek .diffRev (fun v o => (o, v.2))
      (.branch (fun v => v.1 == some false)
        (.pop .diffRev (fun v _ => v)
          (.goto (fun _ => .stripR)))
        (.goto (fun _ => .emitR)))
  | .emitR =>
    .pop .diffRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .outStk (fun v => v.1.getD false)
          (.goto (fun _ => .emitR)))
        (.push .outStk (fun _ => false)
          (.goto (fun _ => .revX))))
  | .revX =>
    .pop .qStk (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .qRev (fun v => v.1.getD false)
          (.goto (fun _ => .revX)))
        (.goto (fun _ => .stripX)))
  | .stripX =>
    .peek .qRev (fun v o => (o, v.2))
      (.branch (fun v => v.1 == some false)
        (.pop .qRev (fun v _ => v)
          (.goto (fun _ => .stripX)))
        (.goto (fun _ => .emitX)))
  | .emitX =>
    .pop .qRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .outStk (fun v => v.1.getD false)
          (.push .outStk (fun _ => true)
            (.goto (fun _ => .emitX))))
        (.load (fun _ => (none, none, false, false)) .halt))

private abbrev unpTM : FinTM2 where
  K := UnpK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inStk
  k₁ := .outStk
  Γ _ := Bool
  Λ := UnpL
  main := .readPairs
  ΛFin := inferInstance
  σ := UnpS
  initialState := (none, none, false, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := unpStmt

private def unpStk (i p q r qr rr dr o : List Bool) : UnpK → List Bool
  | .inStk => i
  | .pairStk => p
  | .qStk => q
  | .remStk => r
  | .qRev => qr
  | .remRev => rr
  | .diffRev => dr
  | .outStk => o

private def unpCfg (l : UnpL) (v : UnpS) (i p q r qr rr dr o : List Bool) : unpTM.Cfg :=
  ⟨some l, v, unpStk i p q r qr rr dr o⟩

private lemma upd_unp_in (i p q r qr rr dr o l : List Bool) :
    Function.update (unpStk i p q r qr rr dr o) .inStk l = unpStk l p q r qr rr dr o := by
  funext k; cases k <;> rfl
private lemma upd_unp_pair (i p q r qr rr dr o l : List Bool) :
    Function.update (unpStk i p q r qr rr dr o) .pairStk l = unpStk i l q r qr rr dr o := by
  funext k; cases k <;> rfl
private lemma upd_unp_q (i p q r qr rr dr o l : List Bool) :
    Function.update (unpStk i p q r qr rr dr o) .qStk l = unpStk i p l r qr rr dr o := by
  funext k; cases k <;> rfl
private lemma upd_unp_rem (i p q r qr rr dr o l : List Bool) :
    Function.update (unpStk i p q r qr rr dr o) .remStk l = unpStk i p q l qr rr dr o := by
  funext k; cases k <;> rfl
private lemma upd_unp_qRev (i p q r qr rr dr o l : List Bool) :
    Function.update (unpStk i p q r qr rr dr o) .qRev l = unpStk i p q r l rr dr o := by
  funext k; cases k <;> rfl
private lemma upd_unp_remRev (i p q r qr rr dr o l : List Bool) :
    Function.update (unpStk i p q r qr rr dr o) .remRev l = unpStk i p q r qr l dr o := by
  funext k; cases k <;> rfl
private lemma upd_unp_diffRev (i p q r qr rr dr o l : List Bool) :
    Function.update (unpStk i p q r qr rr dr o) .diffRev l = unpStk i p q r qr rr l o := by
  funext k; cases k <;> rfl
private lemma upd_unp_out (i p q r qr rr dr o l : List Bool) :
    Function.update (unpStk i p q r qr rr dr o) .outStk l = unpStk i p q r qr rr dr l := by
  funext k; cases k <;> rfl

private lemma unp_run_readPairs :
    ∀ n : ℕ, ∀ (bs acc : List Bool) (v : UnpS), bs.length ≤ n →
      ∃ steps v', steps ≤ bs.length + 1 ∧
        (flip bind unpTM.step)^[steps] (some (unpCfg .readPairs v bs acc [] [] [] [] [] [])) =
          some (unpCfg .sqrtLoop v' [] (pairUp bs acc) [] [] [] [] [] [])
  | 0, bs, acc, v, hlen => by
    cases bs with
    | nil =>
      refine ⟨1, (none, v.2), by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_in, pairUp]
      rfl
    | cons _ _ => simp at hlen
  | n + 1, bs, acc, v, hlen => by
    match bs with
    | [] =>
      refine ⟨1, (none, v.2), by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_in, pairUp]
      rfl
    | [b0] =>
      have h1 : unpTM.step (unpCfg .readPairs v [b0] acc [] [] [] [] [] []) =
          some (unpCfg .readPairs (some b0, none, v.2.2) [] (false :: b0 :: acc) [] [] [] [] [] []) := by
        simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
          List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_some,
          Bool.cond_true, Option.getD_some, Option.getD_none, upd_unp_in, upd_unp_pair]
        rfl
      obtain ⟨s2, v', hs2, hr2⟩ := unp_run_readPairs n [] (false :: b0 :: acc) (some b0, none, v.2.2) (by simp)
      refine ⟨s2 + 1, v', by simp at hs2 ⊢; omega, iterate_succ_of_step h1 hr2⟩
    | b0 :: b1 :: rest =>
      have h1 : unpTM.step (unpCfg .readPairs v (b0 :: b1 :: rest) acc [] [] [] [] [] []) =
          some (unpCfg .readPairs (some b0, some b1, v.2.2) rest (b1 :: b0 :: acc) [] [] [] [] [] []) := by
        simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          upd_unp_in, upd_unp_pair]
        rfl
      have hrest : rest.length ≤ n := by simp at hlen; omega
      obtain ⟨s2, v', hs2, hr2⟩ :=
        unp_run_readPairs n rest (b1 :: b0 :: acc) (some b0, some b1, v.2.2) hrest
      refine ⟨s2 + 1, v', by simp at hs2 ⊢; omega, iterate_succ_of_step h1 hr2⟩

private lemma unp_run_subLoop (ps : List Bool) (fm : Bool) :
    ∀ (rem q qr rr dr : List Bool) (b0 b1 : Option Bool) (br : Bool),
      (flip bind unpTM.step)^[max rem.length q.length + 1]
        (some (unpCfg .subLoop (b0, b1, br, fm) [] ps q rem qr rr dr [])) =
        some (unpCfg .restoreQ (none, none, (subStepAux rem q br dr).2, fm)
          [] ps [] [] (q.reverse ++ qr) (rem.reverse ++ rr) (subStepAux rem q br dr).1 []) := by
  intro rem
  induction rem with
  | nil =>
    intro q
    induction q with
    | nil =>
      intro qr rr dr b0 b1 br
      refine iterate_one ?_
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.or_false, Bool.cond_false,
        upd_unp_rem, upd_unp_q, List.reverse_nil, List.nil_append, subStepAux]
      rfl
    | cons y ys ih =>
      intro qr rr dr b0 b1 br
      have h1 : unpTM.step (unpCfg .subLoop (b0, b1, br, fm) [] ps (y :: ys) [] qr rr dr []) =
          some (unpCfg .subLoop (none, some y, subBorrow false y br, fm)
            [] ps ys [] (y :: qr) rr (subBit false y br :: dr) []) := by
        simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
          Option.isSome_some, Bool.false_or, Bool.cond_true, Bool.cond_false, Option.getD_some,
          upd_unp_rem, upd_unp_q, upd_unp_qRev, upd_unp_diffRev]
        rfl
      have hlen : max ([] : List Bool).length (y :: ys).length + 1 =
          (max ([] : List Bool).length ys.length + 1) + 1 := by simp
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      simpa [subStepAux, List.reverse_cons, List.append_assoc] using
        ih (y :: qr) rr (subBit false y br :: dr) none (some y) (subBorrow false y br)
  | cons x xs ih =>
    intro q qr rr dr b0 b1 br
    cases q with
    | nil =>
      have h1 : unpTM.step (unpCfg .subLoop (b0, b1, br, fm) [] ps [] (x :: xs) qr rr dr []) =
          some (unpCfg .subLoop (some x, none, subBorrow x false br, fm)
            [] ps [] xs qr (x :: rr) (subBit x false br :: dr) []) := by
        simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
          Option.isSome_some, Bool.true_or, Bool.cond_true, Bool.cond_false, Option.getD_some,
          upd_unp_rem, upd_unp_q, upd_unp_remRev, upd_unp_diffRev]
        rfl
      have hlen : max (x :: xs).length ([] : List Bool).length + 1 =
          (max xs.length ([] : List Bool).length + 1) + 1 := by simp
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      simpa [subStepAux, List.reverse_cons, List.append_assoc] using
        ih [] qr (x :: rr) (subBit x false br :: dr) (some x) none (subBorrow x false br)
    | cons y ys =>
      have h1 : unpTM.step (unpCfg .subLoop (b0, b1, br, fm) [] ps (y :: ys) (x :: xs) qr rr dr []) =
          some (unpCfg .subLoop (some x, some y, subBorrow x y br, fm)
            [] ps ys xs (y :: qr) (x :: rr) (subBit x y br :: dr) []) := by
        simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.true_or, Bool.cond_true,
          Option.getD_some, upd_unp_rem, upd_unp_q, upd_unp_qRev, upd_unp_remRev, upd_unp_diffRev]
        rfl
      have hlen : max (x :: xs).length (y :: ys).length + 1 =
          (max xs.length ys.length + 1) + 1 := by simp [Nat.succ_max_succ]
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      simpa [subStepAux, List.reverse_cons, List.append_assoc] using
        ih ys (y :: qr) (x :: rr) (subBit x y br :: dr) (some x) (some y) (subBorrow x y br)

private lemma unp_run_restoreQ_sqrt (ps rr dr : List Bool) (br : Bool)
    (qr q : List Bool) (b0 b1 : Option Bool) :
    (flip bind unpTM.step)^[qr.length + 1]
      (some (unpCfg .restoreQ (b0, b1, br, false) [] ps q [] qr rr dr [])) =
      some (unpCfg (if br then .drainDiffRev else .drainRemRev) (none, b1, br, false)
        [] ps ((!br) :: (qr.reverse ++ q).tail.tail) [] [] rr dr []) := by
  induction qr generalizing q b0 with
  | nil =>
    refine iterate_one ?_
    cases br
    · simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        upd_unp_qRev, upd_unp_q, List.reverse_nil, List.nil_append, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false]
      rfl
    · simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, Bool.cond_true,
        upd_unp_qRev, upd_unp_q, List.reverse_nil, List.nil_append, ↓reduceIte, Bool.not_true]
      rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .restoreQ (b0, b1, br, false) [] ps q [] (x :: xs) rr dr []) =
        some (unpCfg .restoreQ (some x, b1, br, false) [] ps (x :: q) [] xs rr dr []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_unp_qRev, upd_unp_q]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: q) (some x)

private lemma unp_run_restoreQ_fin (rr dr : List Bool) (br : Bool)
    (qr q : List Bool) (b0 b1 : Option Bool) :
    (flip bind unpTM.step)^[qr.length + 1]
      (some (unpCfg .restoreQ (b0, b1, br, true) [] [] q [] qr rr dr [])) =
      some (unpCfg (if br then .finDrainDiffRev else .finDrainRemRev) (none, b1, br, true)
        [] [] (qr.reverse ++ q) [] [] rr dr []) := by
  induction qr generalizing q b0 with
  | nil =>
    refine iterate_one ?_
    cases br <;>
      (simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, Bool.cond_true,
        upd_unp_qRev, List.reverse_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]; rfl)
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .restoreQ (b0, b1, br, true) [] [] q [] (x :: xs) rr dr []) =
        some (unpCfg .restoreQ (some x, b1, br, true) [] [] (x :: q) [] xs rr dr []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_unp_qRev, upd_unp_q]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: q) (some x)

private lemma unp_run_drainRemRev (ps q dr : List Bool) (rr : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[rr.length + 1]
      (some (unpCfg .drainRemRev v [] ps q [] [] rr dr [])) =
      some (unpCfg .moveDiffToRem (none, v.2) [] ps q [] [] [] dr []) := by
  induction rr generalizing v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_remRev]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .drainRemRev v [] ps q [] [] (x :: xs) dr []) =
        some (unpCfg .drainRemRev (some x, v.2) [] ps q [] [] xs dr []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_unp_remRev]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step h1 (ih (some x, v.2))

private lemma unp_run_moveDiffToRem (ps q : List Bool) (dr rem : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[dr.length + 1]
      (some (unpCfg .moveDiffToRem v [] ps q rem [] [] dr [])) =
      some (unpCfg .sqrtLoop (none, v.2) [] ps q (dr.reverse ++ rem) [] [] [] []) := by
  induction dr generalizing rem v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_diffRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .moveDiffToRem v [] ps q rem [] [] (x :: xs) []) =
        some (unpCfg .moveDiffToRem (some x, v.2) [] ps q (x :: rem) [] [] xs []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_unp_diffRev, upd_unp_rem]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: rem) (some x, v.2)

private lemma unp_run_drainDiffRev (ps q rr : List Bool) (dr : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[dr.length + 1]
      (some (unpCfg .drainDiffRev v [] ps q [] [] rr dr [])) =
      some (unpCfg .moveRemToRem (none, v.2) [] ps q [] [] rr [] []) := by
  induction dr generalizing v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_diffRev]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .drainDiffRev v [] ps q [] [] rr (x :: xs) []) =
        some (unpCfg .drainDiffRev (some x, v.2) [] ps q [] [] rr xs []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_unp_diffRev]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step h1 (ih (some x, v.2))

private lemma unp_run_moveRemToRem (ps q : List Bool) (rr rem : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[rr.length + 1]
      (some (unpCfg .moveRemToRem v [] ps q rem [] rr [] [])) =
      some (unpCfg .sqrtLoop (none, v.2) [] ps q (rr.reverse ++ rem) [] [] [] []) := by
  induction rr generalizing rem v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_remRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .moveRemToRem v [] ps q rem [] (x :: xs) [] []) =
        some (unpCfg .moveRemToRem (some x, v.2) [] ps q (x :: rem) [] xs [] []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_unp_remRev, upd_unp_rem]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: rem) (some x, v.2)

private lemma unp_run_sqrtLoop :
    ∀ m : ℕ, ∀ (ps q rem : List Bool) (w : ℕ) (v : UnpS),
      ps.length = 2 * m →
      rem.length = 2 * q.length →
      bitsVal q * bitsVal q + bitsVal rem = w →
      bitsVal rem ≤ 2 * bitsVal q →
      ∃ (steps : ℕ) (q' rem' : List Bool) (v' : UnpS),
        steps ≤ m * (8 * (q.length + m) + 20) ∧
        q'.length = q.length + m ∧
        rem'.length = 2 * q'.length ∧
        bitsVal q' * bitsVal q' + bitsVal rem' = pairStkVal w ps ∧
        bitsVal rem' ≤ 2 * bitsVal q' ∧
        (flip bind unpTM.step)^[steps] (some (unpCfg .sqrtLoop v [] ps q rem [] [] [] [])) =
          some (unpCfg .sqrtLoop v' [] [] q' rem' [] [] [] [])
  | 0, ps, q, rem, w, v, hlen, hrem_eq, hinv, hle => by
    cases ps with
    | nil =>
      exact ⟨0, q, rem, v, by simp, by simp, hrem_eq, hinv, hle, rfl⟩
    | cons _ _ => simp at hlen
  | m + 1, ps, q, rem, w, v, hlen, hrem_eq, hinv, hle => by
    match ps with
    | [] => simp at hlen
    | [_] => simp at hlen; omega
    | b1 :: b0 :: rest =>
      have hrest_len : rest.length = 2 * m := by simp at hlen; omega
      let rem1 := b0 :: b1 :: rem
      let q1 := true :: false :: q
      have h1 : unpTM.step (unpCfg .sqrtLoop v [] (b1 :: b0 :: rest) q rem [] [] [] []) =
          some (unpCfg .subLoop (some b1, some b0, false, false) [] rest q1 rem1 [] [] [] []) := by
        simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          upd_unp_pair, upd_unp_rem, upd_unp_q, rem1, q1]
        rfl
      have hsub := unp_run_subLoop rest false rem1 q1 [] [] [] (some b1) (some b0) false
      simp only [List.append_nil] at hsub
      set res := subStepAux rem1 q1 false [] with hres_def
      have hrem1_len : rem1.length = 2 * q.length + 2 := by simp [rem1, hrem_eq]
      have hq1_len : q1.length = q.length + 2 := by simp [q1]
      have hmax_eq : max rem1.length q1.length = 2 * q.length + 2 := by omega
      have hres_len : res.1.length = 2 * q.length + 2 := by
        have h := subStepAux_length rem1 q1 false []
        rw [← hres_def] at h
        simp only [List.length_nil, add_zero] at h
        omega
      have hres_val := subStepAux_val rem1 q1 false
      rw [← hres_def] at hres_val
      simp only [Bool.toNat_false, add_zero] at hres_val
      have hrestQ := unp_run_restoreQ_sqrt rest rem1.reverse res.1 res.2 q1.reverse [] none none
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrestQ
      have htail2 : q1.tail.tail = q := rfl
      rw [htail2] at hrestQ
      have hrem1_val : bitsVal rem1 = 4 * bitsVal rem + 2 * b1.toNat + b0.toNat := by
        simp only [rem1, bitsVal]; ring
      have hq1_val : bitsVal q1 = 4 * bitsVal q + 1 := by
        simp only [q1, bitsVal, Bool.toNat_true, Bool.toNat_false]; ring
      let w1 := 4 * w + 2 * b1.toNat + b0.toNat
      have hw1 : (2 * bitsVal q) * (2 * bitsVal q) + bitsVal rem1 = w1 := by
        dsimp only [w1]
        rw [hrem1_val]
        nlinarith
      have hrem1_le : bitsVal rem1 ≤ 8 * bitsVal q + 3 := by
        rw [hrem1_val]
        have hb1 : b1.toNat ≤ 1 := by cases b1 <;> decide
        have hb0 : b0.toNat ≤ 1 := by cases b0 <;> decide
        omega
      cases hbr : res.2
      · -- br = false: trial ≤ rem1
        rw [hbr] at hsub hrestQ hres_val
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.toNat_false, mul_zero,
          add_zero] at hrestQ hres_val
        have hd1 := unp_run_drainRemRev rest (true :: q) res.1 rem1.reverse (none, none, false, false)
        have hd2 := unp_run_moveDiffToRem rest (true :: q) res.1 [] (none, none, false, false)
        simp only [List.append_nil, List.length_reverse] at hd1 hd2
        have hstep1 := iterate_succ_of_step h1 (iterate_trans (iterate_trans (iterate_trans hsub hrestQ) hd1) hd2)
        have hq'_val : bitsVal (true :: q) = 2 * bitsVal q + 1 := by
          simp only [bitsVal, Bool.toNat_true]; ring
        have hinv1 : bitsVal (true :: q) * bitsVal (true :: q) + bitsVal res.1.reverse = w1 := by
          rw [hq'_val]; rw [hq1_val] at hres_val; nlinarith
        have hle1 : bitsVal res.1.reverse ≤ 2 * bitsVal (true :: q) := by
          rw [hq'_val]; rw [hq1_val] at hres_val; omega
        have hrem'_eq : res.1.reverse.length = 2 * (true :: q).length := by
          simp [hres_len]; omega
        obtain ⟨srest, q', rem', v', hsrest, hq'len, hrem'len, hinv', hle', hrun'⟩ :=
          unp_run_sqrtLoop m rest (true :: q) res.1.reverse w1 (none, none, false, false)
            hrest_len hrem'_eq hinv1 hle1
        refine ⟨((((max rem1.length q1.length + 1) + (q1.length + 1)) + (rem1.length + 1)) +
          (res.1.length + 1)) + 1 + srest, q', rem', v', ?_, ?_, hrem'len, hinv', hle',
          iterate_trans hstep1 hrun'⟩
        · have h1step : ((((max rem1.length q1.length + 1) + (q1.length + 1)) + (rem1.length + 1)) +
              (res.1.length + 1)) + 1 ≤ 8 * (q.length + (m + 1)) + 20 := by omega
          have hq_rec : (true :: q).length + m = q.length + (m + 1) := by simp; omega
          rw [hq_rec] at hsrest
          have hmul : (m + 1) * (8 * (q.length + (m + 1)) + 20) =
              (8 * (q.length + (m + 1)) + 20) + m * (8 * (q.length + (m + 1)) + 20) := by ring
          omega
        · simp at hq'len; omega
      · -- br = true: rem1 < trial
        rw [hbr] at hsub hrestQ hres_val
        simp only [↓reduceIte, Bool.not_true, Bool.toNat_true, mul_one] at hrestQ hres_val
        have hd1 := unp_run_drainDiffRev rest (false :: q) rem1.reverse res.1 (none, none, true, false)
        have hd2 := unp_run_moveRemToRem rest (false :: q) rem1.reverse [] (none, none, true, false)
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hd1 hd2
        have hstep1 := iterate_succ_of_step h1 (iterate_trans (iterate_trans (iterate_trans hsub hrestQ) hd1) hd2)
        have hq'_val : bitsVal (false :: q) = 2 * bitsVal q := by
          simp only [bitsVal, Bool.toNat_false, zero_add]
        have hinv1 : bitsVal (false :: q) * bitsVal (false :: q) + bitsVal rem1 = w1 := by
          rw [hq'_val]; exact hw1
        have hlt_trial : bitsVal rem1 < bitsVal q1 := by
          have hd_lt : bitsVal res.1.reverse < 2 ^ (max rem1.length q1.length) := by
            have := bitsVal_lt_two_pow res.1.reverse
            rwa [List.length_reverse, hres_len, ← hmax_eq] at this
          omega
        have hle1 : bitsVal rem1 ≤ 2 * bitsVal (false :: q) := by
          rw [hq'_val]; rw [hq1_val] at hlt_trial; omega
        have hrem'_eq : rem1.length = 2 * (false :: q).length := by
          simp [hrem1_len]; omega
        obtain ⟨srest, q', rem', v', hsrest, hq'len, hrem'len, hinv', hle', hrun'⟩ :=
          unp_run_sqrtLoop m rest (false :: q) rem1 w1 (none, none, true, false)
            hrest_len hrem'_eq hinv1 hle1
        refine ⟨((((max rem1.length q1.length + 1) + (q1.length + 1)) + (res.1.length + 1)) +
          (rem1.length + 1)) + 1 + srest, q', rem', v', ?_, ?_, hrem'len, hinv', hle',
          iterate_trans hstep1 hrun'⟩
        · have h1step : ((((max rem1.length q1.length + 1) + (q1.length + 1)) + (res.1.length + 1)) +
              (rem1.length + 1)) + 1 ≤ 8 * (q.length + (m + 1)) + 20 := by omega
          have hq_rec : (false :: q).length + m = q.length + (m + 1) := by simp; omega
          rw [hq_rec] at hsrest
          have hmul : (m + 1) * (8 * (q.length + (m + 1)) + 20) =
              (8 * (q.length + (m + 1)) + 20) + m * (8 * (q.length + (m + 1)) + 20) := by ring
          omega
        · simp at hq'len; omega

private lemma unp_run_finDrainRemRev (q dr : List Bool) (rr : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[rr.length + 1]
      (some (unpCfg .finDrainRemRev v [] [] q [] [] rr dr [])) =
      some (unpCfg .stripR (none, v.2) [] [] q [] [] [] dr []) := by
  induction rr generalizing v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_remRev]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .finDrainRemRev v [] [] q [] [] (x :: xs) dr []) =
        some (unpCfg .finDrainRemRev (some x, v.2) [] [] q [] [] xs dr []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_unp_remRev]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step h1 (ih (some x, v.2))

private lemma unp_run_finDrainDiffRev (q rr : List Bool) (dr : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[dr.length + 1]
      (some (unpCfg .finDrainDiffRev v [] [] q [] [] rr dr [])) =
      some (unpCfg .finMoveQToDiff (none, v.2) [] [] q [] [] rr [] []) := by
  induction dr generalizing v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_diffRev]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .finDrainDiffRev v [] [] q [] [] rr (x :: xs) []) =
        some (unpCfg .finDrainDiffRev (some x, v.2) [] [] q [] [] rr xs []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_unp_diffRev]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step h1 (ih (some x, v.2))

private lemma unp_run_finMoveQToDiff (rr : List Bool) (q dr : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[q.length + 1]
      (some (unpCfg .finMoveQToDiff v [] [] q [] [] rr dr [])) =
      some (unpCfg .finMoveRemToQ (none, v.2) [] [] [] [] [] rr (q.reverse ++ dr) []) := by
  induction q generalizing dr v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_q,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .finMoveQToDiff v [] [] (x :: xs) [] [] rr dr []) =
        some (unpCfg .finMoveQToDiff (some x, v.2) [] [] xs [] [] rr (x :: dr) []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_unp_q, upd_unp_diffRev]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: dr) (some x, v.2)

private lemma unp_run_finMoveRemToQ (dr : List Bool) (rr q : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[rr.length + 1]
      (some (unpCfg .finMoveRemToQ v [] [] q [] [] rr dr [])) =
      some (unpCfg .stripR (none, v.2) [] [] (rr.reverse ++ q) [] [] [] dr []) := by
  induction rr generalizing q v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_remRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .finMoveRemToQ v [] [] q [] [] (x :: xs) dr []) =
        some (unpCfg .finMoveRemToQ (some x, v.2) [] [] (x :: q) [] [] xs dr []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_unp_remRev, upd_unp_q]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: q) (some x, v.2)

private lemma unp_run_stripR (q : List Bool) (dr : List Bool) (v : UnpS) :
    ∃ steps v', steps ≤ dr.length + 1 ∧
      (flip bind unpTM.step)^[steps] (some (unpCfg .stripR v [] [] q [] [] [] dr [])) =
        some (unpCfg .emitR v' [] [] q [] [] [] (stripLeadingFalse dr) []) := by
  induction dr generalizing v with
  | nil =>
    refine ⟨1, (none, v.2), by simp, iterate_one ?_⟩
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, stripLeadingFalse]
    rfl
  | cons b xs ih =>
    cases b
    · have h1 : unpTM.step (unpCfg .stripR v [] [] q [] [] [] (false :: xs) []) =
          some (unpCfg .stripR (some false, v.2) [] [] q [] [] [] xs []) := by
        simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
          List.head?_cons, List.tail_cons, upd_unp_diffRev]
        rfl
      obtain ⟨s, v', hs, hr⟩ := ih (some false, v.2)
      exact ⟨s + 1, v', by simp; omega, iterate_succ_of_step h1 hr⟩
    · refine ⟨1, (some true, v.2), by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, stripLeadingFalse]
      rfl

private lemma unp_run_emitR (q : List Bool) (dr out : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[dr.length + 1]
      (some (unpCfg .emitR v [] [] q [] [] [] dr out)) =
      some (unpCfg .revX (none, v.2) [] [] q [] [] [] [] (false :: (dr.reverse ++ out))) := by
  induction dr generalizing out v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_diffRev,
      upd_unp_out, List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .emitR v [] [] q [] [] [] (x :: xs) out) =
        some (unpCfg .emitR (some x, v.2) [] [] q [] [] [] xs (x :: out)) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_unp_diffRev, upd_unp_out]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: out) (some x, v.2)

private lemma unp_run_revX (out : List Bool) (q qr : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[q.length + 1]
      (some (unpCfg .revX v [] [] q [] qr [] [] out)) =
      some (unpCfg .stripX (none, v.2) [] [] [] [] (q.reverse ++ qr) [] [] out) := by
  induction q generalizing qr v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_q,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .revX v [] [] (x :: xs) [] qr [] [] out) =
        some (unpCfg .revX (some x, v.2) [] [] xs [] (x :: qr) [] [] out) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_unp_q, upd_unp_qRev]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: qr) (some x, v.2)

private lemma unp_run_stripX (out : List Bool) (qr : List Bool) (v : UnpS) :
    ∃ steps v', steps ≤ qr.length + 1 ∧
      (flip bind unpTM.step)^[steps] (some (unpCfg .stripX v [] [] [] [] qr [] [] out)) =
        some (unpCfg .emitX v' [] [] [] [] (stripLeadingFalse qr) [] [] out) := by
  induction qr generalizing v with
  | nil =>
    refine ⟨1, (none, v.2), by simp, iterate_one ?_⟩
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, stripLeadingFalse]
    rfl
  | cons b xs ih =>
    cases b
    · have h1 : unpTM.step (unpCfg .stripX v [] [] [] [] (false :: xs) [] [] out) =
          some (unpCfg .stripX (some false, v.2) [] [] [] [] xs [] [] out) := by
        simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
          List.head?_cons, List.tail_cons, upd_unp_qRev]
        rfl
      obtain ⟨s, v', hs, hr⟩ := ih (some false, v.2)
      exact ⟨s + 1, v', by simp; omega, iterate_succ_of_step h1 hr⟩
    · refine ⟨1, (some true, v.2), by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, stripLeadingFalse]
      rfl

private lemma unp_run_emitX (qr out : List Bool) (v : UnpS) :
    (flip bind unpTM.step)^[qr.length + 1]
      (some (unpCfg .emitX v [] [] [] [] qr [] [] out)) =
      some (haltList unpTM (encPush (id : Bool → Bool) qr out)) := by
  induction qr generalizing out v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_qRev, encPush]
    congr 1
    dsimp only [haltList]
    congr 1
    funext k
    cases k <;> rfl
  | cons x xs ih =>
    have h1 : unpTM.step (unpCfg .emitX v [] [] [] [] (x :: xs) [] [] out) =
        some (unpCfg .emitX (some x, v.2) [] [] [] [] xs [] [] (true :: x :: out)) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_unp_qRev, upd_unp_out]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step h1 (ih (true :: x :: out) (some x, v.2))

private lemma stripLeadingFalse_length_le (rs : List Bool) :
    (stripLeadingFalse rs).length ≤ rs.length := by
  induction rs with
  | nil => simp [stripLeadingFalse]
  | cons b rs ih =>
    cases b
    · simp only [stripLeadingFalse, List.length_cons]; omega
    · simp [stripLeadingFalse]

private lemma unp_run_emitPair (xBits rBits : List Bool) (v : UnpS) :
    ∃ steps, steps ≤ 2 * rBits.length + 3 * xBits.length + 5 ∧
      (flip bind unpTM.step)^[steps] (some (unpCfg .stripR v [] [] xBits [] [] [] rBits.reverse [])) =
        some (haltList unpTM (encodeNatPair (bitsVal xBits, bitsVal rBits))) := by
  obtain ⟨s1, v1, hs1, hr1⟩ := unp_run_stripR xBits rBits.reverse v
  have hr2 := unp_run_emitR xBits (stripLeadingFalse rBits.reverse) [] v1
  simp only [List.append_nil] at hr2
  have hcanR : (stripLeadingFalse rBits.reverse).reverse = encodeNat (bitsVal rBits) :=
    canonicalBits_eq_encodeNat rBits
  rw [hcanR] at hr2
  have hr3 := unp_run_revX (false :: encodeNat (bitsVal rBits)) xBits [] (none, v1.2)
  simp only [List.append_nil] at hr3
  obtain ⟨s4, v4, hs4, hr4⟩ := unp_run_stripX (false :: encodeNat (bitsVal rBits)) xBits.reverse (none, v1.2)
  have hr5 := unp_run_emitX (stripLeadingFalse xBits.reverse) (false :: encodeNat (bitsVal rBits)) v4
  have hcanX : stripLeadingFalse xBits.reverse = (encodeNat (bitsVal xBits)).reverse := by
    have h := canonicalBits_eq_encodeNat xBits
    unfold canonicalBits at h
    rw [← h, List.reverse_reverse]
  have henc : encPush (id : Bool → Bool) (stripLeadingFalse xBits.reverse) (false :: encodeNat (bitsVal rBits)) =
      encodeNatPair (bitsVal xBits, bitsVal rBits) := by
    rw [hcanX]
    simpa [encodeNatPair, List.map_id] using
      encPush_reverse (id : Bool → Bool) (encodeNat (bitsVal xBits)) (encodeNat (bitsVal rBits))
  rw [henc] at hr5
  have hlenR : (stripLeadingFalse rBits.reverse).length ≤ rBits.length := by
    simpa using stripLeadingFalse_length_le rBits.reverse
  have hlenX : (stripLeadingFalse xBits.reverse).length ≤ xBits.length := by
    simpa using stripLeadingFalse_length_le xBits.reverse
  refine ⟨(((s1 + ((stripLeadingFalse rBits.reverse).length + 1)) + (xBits.length + 1)) + s4) +
    ((stripLeadingFalse xBits.reverse).length + 1), ?_,
    iterate_trans (iterate_trans (iterate_trans (iterate_trans hr1 hr2) hr3) hr4) hr5⟩
  simp only [List.length_reverse] at hs1 hs4
  omega

private noncomputable def unpairComp :
    TM2ComputableInPolyTime encodingNatBool.encode encodeNatPair Nat.unpair where
  tm := unpTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 8 * Polynomial.X ^ 2 + 50 * Polynomial.X + 60
  outputsFun := fun w => evalsOfExists <| by
    let bs := encodeNat w
    let L := bs.length
    have hmap_in : List.map (Equiv.refl Bool).invFun (encodingNatBool.encode w) = bs := by
      simp [bs, encodingNatBool]
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeNatPair (Nat.unpair w)) =
        encodeNatPair (Nat.unpair w) := by
      simp
    have hinit : initList unpTM (List.map (Equiv.refl Bool).invFun (encodingNatBool.encode w)) =
        unpCfg .readPairs (none, none, false, false) bs [] [] [] [] [] [] [] := by
      rw [hmap_in]
      simp only [initList, unpCfg]
      congr 1
      funext k
      cases k <;> rfl
    rw [hinit]
    simp only [Option.map_some, hmap_out]
    obtain ⟨sRead, vRead, hsRead, hrRead⟩ :=
      unp_run_readPairs L bs [] (none, none, false, false) le_rfl
    obtain ⟨-, hpair_len, hpair_val⟩ := pairUp_append_spec L bs le_rfl
    have hval0 : pairStkVal 0 (pairUp bs []) = w := by
      have := hpair_val 0
      simp only [zero_mul, zero_add, bs, bitsVal_encodeNat] at this
      exact this
    set m := (L + 1) / 2
    obtain ⟨sSqrt, q', rem', vSqrt, hsSqrt, hq'len, hrem'len, hinv, hle, hrSqrt⟩ :=
      unp_run_sqrtLoop m (pairUp bs []) [] [] 0 vRead hpair_len rfl (by simp [bitsVal]) (by simp [bitsVal])
    rw [hval0] at hinv
    simp only [List.length_nil, zero_add] at hsSqrt hq'len
    have hsqrt_eq : bitsVal q' = Nat.sqrt w := by
      symm
      exact le_antisymm
        (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by nlinarith)))
        (Nat.le_sqrt.mpr (by nlinarith))
    have hrem_eq : bitsVal rem' = w - Nat.sqrt w * Nat.sqrt w := by
      rw [← hsqrt_eq]; omega
    have hfinStep : unpTM.step (unpCfg .sqrtLoop vSqrt [] [] q' rem' [] [] [] []) =
        some (unpCfg .subLoop (none, none, false, true) [] [] q' rem' [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, unpTM, unpCfg, unpStmt, TM2.stepAux, unpStk,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_unp_pair]
      rfl
    have hsubFin := unp_run_subLoop [] true rem' q' [] [] [] none none false
    simp only [List.append_nil] at hsubFin
    set res := subStepAux rem' q' false [] with hres_def
    have hmax_fin : max rem'.length q'.length = 2 * m := by omega
    have hres_len : res.1.length = 2 * m := by
      have h := subStepAux_length rem' q' false []
      rw [← hres_def] at h
      simp only [List.length_nil, add_zero] at h
      omega
    have hres_val := subStepAux_val rem' q' false
    rw [← hres_def] at hres_val
    simp only [Bool.toNat_false, add_zero] at hres_val
    have hrestFin := unp_run_restoreQ_fin rem'.reverse res.1 res.2 q'.reverse [] none none
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrestFin
    have hpre := iterate_trans
      (iterate_trans hrRead hrSqrt)
      (iterate_succ_of_step hfinStep (iterate_trans hsubFin hrestFin))
    cases hbr : res.2
    · rw [hbr] at hpre hres_val
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, mul_zero, add_zero] at hpre hres_val
      have hunp : (bitsVal q', bitsVal res.1.reverse) = Nat.unpair w := by
        unfold Nat.unpair
        have hnotlt : ¬ (w - Nat.sqrt w * Nat.sqrt w < Nat.sqrt w) := by omega
        rw [if_neg hnotlt]
        refine Prod.ext hsqrt_eq ?_
        omega
      have hdr := unp_run_finDrainRemRev q' res.1 rem'.reverse (none, none, false, true)
      simp only [List.length_reverse] at hdr
      obtain ⟨sEmit, hsEmit, hrEmit⟩ := unp_run_emitPair q' res.1.reverse (none, none, false, true)
      simp only [List.reverse_reverse, hunp] at hrEmit
      refine ⟨(((sRead + sSqrt) + (((max rem'.length q'.length + 1) + (q'.length + 1)) + 1)) +
        (rem'.length + 1)) + sEmit, ?_,
        iterate_trans (iterate_trans hpre hdr) hrEmit⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat, encodingNatBool, List.length_reverse] at hsEmit ⊢
      have hL : (encodeNat w).length = L := rfl
      rw [hL]
      have hm_le : m ≤ L := by omega
      have hsq : m * (8 * m + 20) ≤ 8 * L ^ 2 + 20 * L := by
        have : m * m ≤ L * L := Nat.mul_le_mul hm_le hm_le
        nlinarith
      have hread_le : sRead ≤ L + 1 := hsRead
      nlinarith
    · rw [hbr] at hpre hres_val
      simp only [↓reduceIte, Bool.toNat_true, mul_one] at hpre hres_val
      have hlt : bitsVal rem' < bitsVal q' := by
        have hd_lt : bitsVal res.1.reverse < 2 ^ (max rem'.length q'.length) := by
          have := bitsVal_lt_two_pow res.1.reverse
          rwa [List.length_reverse, hres_len, ← hmax_fin] at this
        omega
      have hunp : (bitsVal rem', bitsVal q') = Nat.unpair w := by
        unfold Nat.unpair
        have hlt' : w - Nat.sqrt w * Nat.sqrt w < Nat.sqrt w := by omega
        rw [if_pos hlt']
        exact Prod.ext hrem_eq hsqrt_eq
      have hd1 := unp_run_finDrainDiffRev q' rem'.reverse res.1 (none, none, true, true)
      have hd2 := unp_run_finMoveQToDiff rem'.reverse q' [] (none, none, true, true)
      have hd3 := unp_run_finMoveRemToQ q'.reverse rem'.reverse [] (none, none, true, true)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hd2 hd3
      obtain ⟨sEmit, hsEmit, hrEmit⟩ := unp_run_emitPair rem' q' (none, none, true, true)
      rw [hunp] at hrEmit
      refine ⟨(((((sRead + sSqrt) + (((max rem'.length q'.length + 1) + (q'.length + 1)) + 1)) +
        (res.1.length + 1)) + (q'.length + 1)) + (rem'.length + 1)) + sEmit, ?_,
        iterate_trans (iterate_trans (iterate_trans (iterate_trans hpre hd1) hd2) hd3) hrEmit⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat, encodingNatBool] at hsEmit ⊢
      have hL : (encodeNat w).length = L := rfl
      rw [hL]
      have hm_le : m ≤ L := by omega
      have hsq : m * (8 * m + 20) ≤ 8 * L ^ 2 + 20 * L := by
        have : m * m ≤ L * L := Nat.mul_le_mul hm_le hm_le
        nlinarith
      have hread_le : sRead ≤ L + 1 := hsRead
      nlinarith

/-! ### Section 5: Polynomial-Time Binary `Nat.pair` (`FinTM2`) -/

private def addBit (x y c : Bool) : Bool :=
  xor (xor x y) c

private def addCarry (x y c : Bool) : Bool :=
  (x && y) || (x && c) || (y && c)

private lemma addBit_spec (x y c : Bool) :
    x.toNat + y.toNat + c.toNat = (addBit x y c).toNat + 2 * (addCarry x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

private def addStepAux : List Bool → List Bool → Bool → List Bool → List Bool
  | [], [], c, acc => if c then true :: acc else acc
  | x :: xs, [], c, acc =>
    addStepAux xs [] (addCarry x false c) (addBit x false c :: acc)
  | [], y :: ys, c, acc =>
    addStepAux [] ys (addCarry false y c) (addBit false y c :: acc)
  | x :: xs, y :: ys, c, acc =>
    addStepAux xs ys (addCarry x y c) (addBit x y c :: acc)

private lemma addStepAux_acc (xs ys : List Bool) (c : Bool) (acc : List Bool) :
    addStepAux xs ys c acc = addStepAux xs ys c [] ++ acc := by
  induction xs generalizing ys c acc with
  | nil =>
    induction ys generalizing c acc with
    | nil => cases c <;> simp [addStepAux]
    | cons y ys ih =>
      simp only [addStepAux]
      rw [ih (addCarry false y c) (addBit false y c :: acc),
        ih (addCarry false y c) [addBit false y c], List.append_assoc]
      rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [addStepAux]
      rw [ih [] (addCarry x false c) (addBit x false c :: acc),
        ih [] (addCarry x false c) [addBit x false c], List.append_assoc]
      rfl
    | cons y ys =>
      simp only [addStepAux]
      rw [ih ys (addCarry x y c) (addBit x y c :: acc),
        ih ys (addCarry x y c) [addBit x y c], List.append_assoc]
      rfl

private lemma addStepAux_length (xs ys : List Bool) (c : Bool) (acc : List Bool) :
    (addStepAux xs ys c acc).length ≤ max xs.length ys.length + 1 + acc.length := by
  induction xs generalizing ys c acc with
  | nil =>
    induction ys generalizing c acc with
    | nil => cases c <;> simp [addStepAux]
    | cons y ys ih =>
      simp only [addStepAux, List.length_nil, List.length_cons, Nat.zero_max]
      have := ih (addCarry false y c) (addBit false y c :: acc)
      simp only [List.length_nil, List.length_cons, Nat.zero_max] at this
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [addStepAux, List.length_nil, List.length_cons, Nat.max_zero]
      have := ih [] (addCarry x false c) (addBit x false c :: acc)
      simp only [List.length_nil, List.length_cons, Nat.max_zero] at this
      omega
    | cons y ys =>
      simp only [addStepAux, List.length_cons, Nat.succ_max_succ]
      have := ih ys (addCarry x y c) (addBit x y c :: acc)
      simp only [List.length_cons] at this
      omega

private lemma addStepAux_val (xs ys : List Bool) (c : Bool) :
    bitsVal (addStepAux xs ys c []).reverse = bitsVal xs + bitsVal ys + c.toNat := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addStepAux, bitsVal]
    | cons y ys ih =>
      simp only [addStepAux, bitsVal]
      rw [addStepAux_acc [] ys (addCarry false y c) [addBit false y c],
        List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hih := ih (addCarry false y c)
      have hbit := addBit_spec false y c
      simp only [bitsVal, Bool.toNat_false] at hih hbit ⊢
      linarith
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [addStepAux, bitsVal]
      rw [addStepAux_acc xs [] (addCarry x false c) [addBit x false c],
        List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hih := ih [] (addCarry x false c)
      have hbit := addBit_spec x false c
      simp only [bitsVal, Bool.toNat_false] at hih hbit ⊢
      linarith
    | cons y ys =>
      simp only [addStepAux, bitsVal]
      rw [addStepAux_acc xs ys (addCarry x y c) [addBit x y c],
        List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hih := ih ys (addCarry x y c)
      have hbit := addBit_spec x y c
      simp only [bitsVal] at hih ⊢
      linarith

private inductive PairK
  | inStk
  | accStk
  | mulStk
  | shiftStk
  | aRev
  | bRev
  | outStk
  deriving DecidableEq

private def pairKEquiv : PairK ≃ Fin 7 where
  toFun
    | .inStk => 0
    | .accStk => 1
    | .mulStk => 2
    | .shiftStk => 3
    | .aRev => 4
    | .bRev => 5
    | .outStk => 6
  invFun
    | ⟨0, _⟩ => .inStk
    | ⟨1, _⟩ => .accStk
    | ⟨2, _⟩ => .mulStk
    | ⟨3, _⟩ => .shiftStk
    | ⟨4, _⟩ => .aRev
    | ⟨5, _⟩ => .bRev
    | ⟨6, _⟩ => .outStk
    | ⟨n + 7, h⟩ => absurd h (by omega)
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype PairK := Fintype.ofEquiv (Fin 7) pairKEquiv.symm

private inductive PairL
  | parseA
  | revA
  | cmpAB
  | ltRestoreA
  | ltCopyB
  | geCopyA
  | geRestoreB
  | geAddB
  | geRevAcc
  | mulLoop
  | addShift
  | restoreShift
  | restoreAcc
  | drainShift
  | revOut
  | stripOut
  | emitOut
  deriving DecidableEq

private def pairLEquiv : PairL ≃ Fin 17 where
  toFun
    | .parseA => 0
    | .revA => 1
    | .cmpAB => 2
    | .ltRestoreA => 3
    | .ltCopyB => 4
    | .geCopyA => 5
    | .geRestoreB => 6
    | .geAddB => 7
    | .geRevAcc => 8
    | .mulLoop => 9
    | .addShift => 10
    | .restoreShift => 11
    | .restoreAcc => 12
    | .drainShift => 13
    | .revOut => 14
    | .stripOut => 15
    | .emitOut => 16
  invFun
    | ⟨0, _⟩ => .parseA
    | ⟨1, _⟩ => .revA
    | ⟨2, _⟩ => .cmpAB
    | ⟨3, _⟩ => .ltRestoreA
    | ⟨4, _⟩ => .ltCopyB
    | ⟨5, _⟩ => .geCopyA
    | ⟨6, _⟩ => .geRestoreB
    | ⟨7, _⟩ => .geAddB
    | ⟨8, _⟩ => .geRevAcc
    | ⟨9, _⟩ => .mulLoop
    | ⟨10, _⟩ => .addShift
    | ⟨11, _⟩ => .restoreShift
    | ⟨12, _⟩ => .restoreAcc
    | ⟨13, _⟩ => .drainShift
    | ⟨14, _⟩ => .revOut
    | ⟨15, _⟩ => .stripOut
    | ⟨16, _⟩ => .emitOut
    | ⟨n + 17, h⟩ => absurd h (by omega)
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype PairL := Fintype.ofEquiv (Fin 17) pairLEquiv.symm

private abbrev PairS := Option Bool × Option Bool × Bool

private def pairStmt : PairL → TM2.Stmt (fun _ : PairK => Bool) PairL PairS
  | .parseA =>
    .pop .inStk (fun v o => (o, v.2))
      (.branch (fun v => v.1 == some true)
        (.pop .inStk (fun v o => (v.1, o, v.2.2))
          (.push .aRev (fun v => v.2.1.getD false)
            (.goto (fun _ => .parseA))))
        (.goto (fun _ => .revA)))
  | .revA =>
    .pop .aRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .accStk (fun v => v.1.getD false)
          (.goto (fun _ => .revA)))
        (.load (fun _ => (none, none, false))
          (.goto (fun _ => .cmpAB))))
  | .cmpAB =>
    .pop .accStk (fun v o => (o, v.2))
      (.pop .inStk (fun v o => (v.1, o, v.2.2))
        (.branch (fun v => v.1.isSome || v.2.1.isSome)
          (.branch (fun v => v.1.isSome)
            (.push .aRev (fun v => v.1.getD false)
              (.branch (fun v => v.2.1.isSome)
                (.push .bRev (fun v => v.2.1.getD false)
                  (.load (fun v => (v.1, v.2.1, subBorrow (v.1.getD false) (v.2.1.getD false) v.2.2))
                    (.goto (fun _ => .cmpAB))))
                (.load (fun v => (v.1, v.2.1, subBorrow (v.1.getD false) false v.2.2))
                  (.goto (fun _ => .cmpAB)))))
            (.push .bRev (fun v => v.2.1.getD false)
              (.load (fun v => (v.1, v.2.1, subBorrow false (v.2.1.getD false) v.2.2))
                (.goto (fun _ => .cmpAB)))))
          (.branch (fun v => v.2.2)
            (.goto (fun _ => .ltRestoreA))
            (.goto (fun _ => .geCopyA)))))
  | .ltRestoreA =>
    .pop .aRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .accStk (fun v => v.1.getD false)
          (.goto (fun _ => .ltRestoreA)))
        (.goto (fun _ => .ltCopyB)))
  | .ltCopyB =>
    .pop .bRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .mulStk (fun v => v.1.getD false)
          (.push .shiftStk (fun v => v.1.getD false)
            (.goto (fun _ => .ltCopyB))))
        (.goto (fun _ => .mulLoop)))
  | .geCopyA =>
    .pop .aRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .accStk (fun v => v.1.getD false)
          (.push .mulStk (fun v => v.1.getD false)
            (.push .shiftStk (fun v => v.1.getD false)
              (.goto (fun _ => .geCopyA)))))
        (.goto (fun _ => .geRestoreB)))
  | .geRestoreB =>
    .pop .bRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .inStk (fun v => v.1.getD false)
          (.goto (fun _ => .geRestoreB)))
        (.load (fun _ => (none, none, false))
          (.goto (fun _ => .geAddB))))
  | .geAddB =>
    .pop .accStk (fun v o => (o, v.2))
      (.pop .inStk (fun v o => (v.1, o, v.2.2))
        (.branch (fun v => v.1.isSome || v.2.1.isSome)
          (.push .aRev (fun v => addBit (v.1.getD false) (v.2.1.getD false) v.2.2)
            (.load (fun v => (v.1, v.2.1, addCarry (v.1.getD false) (v.2.1.getD false) v.2.2))
              (.goto (fun _ => .geAddB))))
          (.branch (fun v => v.2.2)
            (.push .aRev (fun _ => true)
              (.load (fun _ => (none, none, false))
                (.goto (fun _ => .geRevAcc))))
            (.goto (fun _ => .geRevAcc)))))
  | .geRevAcc =>
    .pop .aRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .accStk (fun v => v.1.getD false)
          (.goto (fun _ => .geRevAcc)))
        (.goto (fun _ => .mulLoop)))
  | .mulLoop =>
    .pop .mulStk (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.branch (fun v => v.1.getD false)
          (.load (fun _ => (none, none, false))
            (.goto (fun _ => .addShift)))
          (.push .shiftStk (fun _ => false)
            (.goto (fun _ => .mulLoop))))
        (.goto (fun _ => .drainShift)))
  | .addShift =>
    .pop .accStk (fun v o => (o, v.2))
      (.pop .shiftStk (fun v o => (v.1, o, v.2.2))
        (.branch (fun v => v.1.isSome || v.2.1.isSome)
          (.branch (fun v => v.2.1.isSome)
            (.push .bRev (fun v => v.2.1.getD false)
              (.push .aRev (fun v => addBit (v.1.getD false) (v.2.1.getD false) v.2.2)
                (.load (fun v => (v.1, v.2.1, addCarry (v.1.getD false) (v.2.1.getD false) v.2.2))
                  (.goto (fun _ => .addShift)))))
            (.push .aRev (fun v => addBit (v.1.getD false) false v.2.2)
              (.load (fun v => (v.1, v.2.1, addCarry (v.1.getD false) false v.2.2))
                (.goto (fun _ => .addShift)))))
          (.branch (fun v => v.2.2)
            (.push .aRev (fun _ => true)
              (.load (fun _ => (none, none, false))
                (.goto (fun _ => .restoreShift))))
            (.goto (fun _ => .restoreShift)))))
  | .restoreShift =>
    .pop .bRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .shiftStk (fun v => v.1.getD false)
          (.goto (fun _ => .restoreShift)))
        (.push .shiftStk (fun _ => false)
          (.goto (fun _ => .restoreAcc))))
  | .restoreAcc =>
    .pop .aRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .accStk (fun v => v.1.getD false)
          (.goto (fun _ => .restoreAcc)))
        (.goto (fun _ => .mulLoop)))
  | .drainShift =>
    .pop .shiftStk (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.goto (fun _ => .drainShift))
        (.goto (fun _ => .revOut)))
  | .revOut =>
    .pop .accStk (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .aRev (fun v => v.1.getD false)
          (.goto (fun _ => .revOut)))
        (.goto (fun _ => .stripOut)))
  | .stripOut =>
    .peek .aRev (fun v o => (o, v.2))
      (.branch (fun v => v.1 == some false)
        (.pop .aRev (fun v _ => v)
          (.goto (fun _ => .stripOut)))
        (.goto (fun _ => .emitOut)))
  | .emitOut =>
    .pop .aRev (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push .outStk (fun v => v.1.getD false)
          (.goto (fun _ => .emitOut)))
        (.load (fun _ => (none, none, false)) .halt))

private abbrev pairTM : FinTM2 where
  K := PairK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inStk
  k₁ := .outStk
  Γ _ := Bool
  Λ := PairL
  main := .parseA
  ΛFin := inferInstance
  σ := PairS
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := pairStmt

private def pairStk (i a m s ar br o : List Bool) : PairK → List Bool
  | .inStk => i
  | .accStk => a
  | .mulStk => m
  | .shiftStk => s
  | .aRev => ar
  | .bRev => br
  | .outStk => o

private def pairCfg (l : PairL) (v : PairS) (i a m s ar br o : List Bool) : pairTM.Cfg :=
  ⟨some l, v, pairStk i a m s ar br o⟩

private lemma upd_pair_in (i a m s ar br o l : List Bool) :
    Function.update (pairStk i a m s ar br o) .inStk l = pairStk l a m s ar br o := by
  funext k; cases k <;> rfl
private lemma upd_pair_acc (i a m s ar br o l : List Bool) :
    Function.update (pairStk i a m s ar br o) .accStk l = pairStk i l m s ar br o := by
  funext k; cases k <;> rfl
private lemma upd_pair_mul (i a m s ar br o l : List Bool) :
    Function.update (pairStk i a m s ar br o) .mulStk l = pairStk i a l s ar br o := by
  funext k; cases k <;> rfl
private lemma upd_pair_shift (i a m s ar br o l : List Bool) :
    Function.update (pairStk i a m s ar br o) .shiftStk l = pairStk i a m l ar br o := by
  funext k; cases k <;> rfl
private lemma upd_pair_aRev (i a m s ar br o l : List Bool) :
    Function.update (pairStk i a m s ar br o) .aRev l = pairStk i a m s l br o := by
  funext k; cases k <;> rfl
private lemma upd_pair_bRev (i a m s ar br o l : List Bool) :
    Function.update (pairStk i a m s ar br o) .bRev l = pairStk i a m s ar l o := by
  funext k; cases k <;> rfl
private lemma upd_pair_out (i a m s ar br o l : List Bool) :
    Function.update (pairStk i a m s ar br o) .outStk l = pairStk i a m s ar br l := by
  funext k; cases k <;> rfl

private lemma pair_run_parseA (a rest ar : List Bool) (v : PairS) :
    ∃ v',
      (flip bind pairTM.step)^[a.length + 1]
        (some (pairCfg .parseA v (encodeBitsWithEnd a ++ rest) [] [] [] ar [] [])) =
        some (pairCfg .revA v' rest [] [] [] (a.reverse ++ ar) [] []) := by
  induction a generalizing ar v with
  | nil =>
    refine ⟨(some false, v.2), iterate_one ?_⟩
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      encodeBitsWithEnd, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
      upd_pair_in, List.reverse_nil]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .parseA v (encodeBitsWithEnd (x :: xs) ++ rest) [] [] [] ar [] []) =
        some (pairCfg .parseA (some true, some x, v.2.2) (encodeBitsWithEnd xs ++ rest) [] [] [] (x :: ar) [] []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
        upd_pair_in, upd_pair_aRev]
      rfl
    obtain ⟨v', hr⟩ := ih (x :: ar) (some true, some x, v.2.2)
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine ⟨v', iterate_succ_of_step h1 ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using hr

private lemma pair_run_revA (rest ar a : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[ar.length + 1]
      (some (pairCfg .revA v rest a [] [] ar [] [])) =
      some (pairCfg .cmpAB (none, none, false) rest (ar.reverse ++ a) [] [] [] [] []) := by
  induction ar generalizing a v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_aRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .revA v rest a [] [] (x :: xs) [] []) =
        some (pairCfg .revA (some x, v.2) rest (x :: a) [] [] xs [] []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_aRev, upd_pair_acc]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: a) (some x, v.2)

private lemma pair_run_cmpAB :
    ∀ (a b ar br : List Bool) (b0 b1 : Option Bool) (cf : Bool),
      (flip bind pairTM.step)^[max a.length b.length + 1]
        (some (pairCfg .cmpAB (b0, b1, cf) b a [] [] ar br [])) =
        some (pairCfg (if (subStepAux a b cf []).2 then .ltRestoreA else .geCopyA)
          (none, none, (subStepAux a b cf []).2) [] [] [] [] (a.reverse ++ ar) (b.reverse ++ br) []) := by
  intro a
  induction a with
  | nil =>
    intro b
    induction b with
    | nil =>
      intro ar br b0 b1 cf
      refine iterate_one ?_
      cases cf <;>
        (simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_nil, List.tail_nil, Option.isSome_none, Bool.or_false, Bool.cond_false,
          Bool.cond_true, upd_pair_acc, upd_pair_in, List.reverse_nil, List.nil_append, subStepAux,
          Bool.false_eq_true, ↓reduceIte]; rfl)
    | cons y ys ih =>
      intro ar br b0 b1 cf
      have h1 : pairTM.step (pairCfg .cmpAB (b0, b1, cf) (y :: ys) [] [] [] ar br []) =
          some (pairCfg .cmpAB (none, some y, subBorrow false y cf) ys [] [] [] ar (y :: br) []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
          Option.isSome_some, Bool.false_or, Bool.cond_true, Bool.cond_false, Option.getD_some,
          upd_pair_acc, upd_pair_in, upd_pair_bRev]
        rfl
      have hlen : max ([] : List Bool).length (y :: ys).length + 1 =
          (max ([] : List Bool).length ys.length + 1) + 1 := by simp
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      have hacc := (subStepAux_acc [] ys (subBorrow false y cf) [subBit false y cf]).2
      simpa [subStepAux, hacc, List.reverse_cons, List.append_assoc] using
        ih ar (y :: br) none (some y) (subBorrow false y cf)
  | cons x xs ih =>
    intro b ar br b0 b1 cf
    cases b with
    | nil =>
      have h1 : pairTM.step (pairCfg .cmpAB (b0, b1, cf) [] (x :: xs) [] [] ar br []) =
          some (pairCfg .cmpAB (some x, none, subBorrow x false cf) [] xs [] [] (x :: ar) br []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
          Option.isSome_some, Bool.true_or, Bool.cond_true, Bool.cond_false, Option.getD_some,
          upd_pair_acc, upd_pair_in, upd_pair_aRev]
        rfl
      have hlen : max (x :: xs).length ([] : List Bool).length + 1 =
          (max xs.length ([] : List Bool).length + 1) + 1 := by simp
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      have hacc := (subStepAux_acc xs [] (subBorrow x false cf) [subBit x false cf]).2
      simpa [subStepAux, hacc, List.reverse_cons, List.append_assoc] using
        ih [] (x :: ar) br (some x) none (subBorrow x false cf)
    | cons y ys =>
      have h1 : pairTM.step (pairCfg .cmpAB (b0, b1, cf) (y :: ys) (x :: xs) [] [] ar br []) =
          some (pairCfg .cmpAB (some x, some y, subBorrow x y cf) ys xs [] [] (x :: ar) (y :: br) []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.true_or, Bool.cond_true,
          Option.getD_some, upd_pair_acc, upd_pair_in, upd_pair_aRev, upd_pair_bRev]
        rfl
      have hlen : max (x :: xs).length (y :: ys).length + 1 =
          (max xs.length ys.length + 1) + 1 := by simp [Nat.succ_max_succ]
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      have hacc := (subStepAux_acc xs ys (subBorrow x y cf) [subBit x y cf]).2
      simpa [subStepAux, hacc, List.reverse_cons, List.append_assoc] using
        ih ys (x :: ar) (y :: br) (some x) (some y) (subBorrow x y cf)

private lemma pair_run_ltRestoreA (br ar a : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[ar.length + 1]
      (some (pairCfg .ltRestoreA v [] a [] [] ar br [])) =
      some (pairCfg .ltCopyB (none, v.2) [] (ar.reverse ++ a) [] [] [] br []) := by
  induction ar generalizing a v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_aRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .ltRestoreA v [] a [] [] (x :: xs) br []) =
        some (pairCfg .ltRestoreA (some x, v.2) [] (x :: a) [] [] xs br []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_aRev, upd_pair_acc]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: a) (some x, v.2)

private lemma pair_run_ltCopyB (a br m s : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[br.length + 1]
      (some (pairCfg .ltCopyB v [] a m s [] br [])) =
      some (pairCfg .mulLoop (none, v.2) [] a (br.reverse ++ m) (br.reverse ++ s) [] [] []) := by
  induction br generalizing m s v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_bRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .ltCopyB v [] a m s [] (x :: xs) []) =
        some (pairCfg .ltCopyB (some x, v.2) [] a (x :: m) (x :: s) [] xs []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_bRev, upd_pair_mul, upd_pair_shift]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: m) (x :: s) (some x, v.2)

private lemma pair_run_geCopyA (br ar a m s : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[ar.length + 1]
      (some (pairCfg .geCopyA v [] a m s ar br [])) =
      some (pairCfg .geRestoreB (none, v.2) [] (ar.reverse ++ a) (ar.reverse ++ m) (ar.reverse ++ s) [] br []) := by
  induction ar generalizing a m s v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_aRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .geCopyA v [] a m s (x :: xs) br []) =
        some (pairCfg .geCopyA (some x, v.2) [] (x :: a) (x :: m) (x :: s) xs br []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_aRev, upd_pair_acc, upd_pair_mul, upd_pair_shift]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: a) (x :: m) (x :: s) (some x, v.2)

private lemma pair_run_geRestoreB (a m s br b : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[br.length + 1]
      (some (pairCfg .geRestoreB v b a m s [] br [])) =
      some (pairCfg .geAddB (none, none, false) (br.reverse ++ b) a m s [] [] []) := by
  induction br generalizing b v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_bRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .geRestoreB v b a m s [] (x :: xs) []) =
        some (pairCfg .geRestoreB (some x, v.2) (x :: b) a m s [] xs []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_bRev, upd_pair_in]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: b) (some x, v.2)

private lemma pair_run_geAddB (m s : List Bool) :
    ∀ (a b ar : List Bool) (b0 b1 : Option Bool) (cf : Bool),
      (flip bind pairTM.step)^[max a.length b.length + 1]
        (some (pairCfg .geAddB (b0, b1, cf) b a m s ar [] [])) =
        some (pairCfg .geRevAcc (none, none, false) [] [] m s (addStepAux a b cf ar) [] []) := by
  intro a
  induction a with
  | nil =>
    intro b
    induction b with
    | nil =>
      intro ar b0 b1 cf
      refine iterate_one ?_
      cases cf <;>
        (simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_nil, List.tail_nil, Option.isSome_none, Bool.or_false, Bool.cond_false,
          Bool.cond_true, upd_pair_acc, upd_pair_in, upd_pair_aRev, addStepAux,
          Bool.false_eq_true, ↓reduceIte]; rfl)
    | cons y ys ih =>
      intro ar b0 b1 cf
      have h1 : pairTM.step (pairCfg .geAddB (b0, b1, cf) (y :: ys) [] m s ar [] []) =
          some (pairCfg .geAddB (none, some y, addCarry false y cf) ys [] m s (addBit false y cf :: ar) [] []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
          Option.isSome_some, Bool.false_or, Bool.cond_true, Option.getD_none, Option.getD_some,
          upd_pair_acc, upd_pair_in, upd_pair_aRev]
        rfl
      have hlen : max ([] : List Bool).length (y :: ys).length + 1 =
          (max ([] : List Bool).length ys.length + 1) + 1 := by simp
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      simpa [addStepAux] using ih (addBit false y cf :: ar) none (some y) (addCarry false y cf)
  | cons x xs ih =>
    intro b ar b0 b1 cf
    cases b with
    | nil =>
      have h1 : pairTM.step (pairCfg .geAddB (b0, b1, cf) [] (x :: xs) m s ar [] []) =
          some (pairCfg .geAddB (some x, none, addCarry x false cf) [] xs m s (addBit x false cf :: ar) [] []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
          Option.isSome_some, Bool.true_or, Bool.cond_true, Option.getD_none, Option.getD_some,
          upd_pair_acc, upd_pair_in, upd_pair_aRev]
        rfl
      have hlen : max (x :: xs).length ([] : List Bool).length + 1 =
          (max xs.length ([] : List Bool).length + 1) + 1 := by simp
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      simpa [addStepAux] using ih [] (addBit x false cf :: ar) (some x) none (addCarry x false cf)
    | cons y ys =>
      have h1 : pairTM.step (pairCfg .geAddB (b0, b1, cf) (y :: ys) (x :: xs) m s ar [] []) =
          some (pairCfg .geAddB (some x, some y, addCarry x y cf) ys xs m s (addBit x y cf :: ar) [] []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.true_or, Bool.cond_true,
          Option.getD_some, upd_pair_acc, upd_pair_in, upd_pair_aRev]
        rfl
      have hlen : max (x :: xs).length (y :: ys).length + 1 =
          (max xs.length ys.length + 1) + 1 := by simp [Nat.succ_max_succ]
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      simpa [addStepAux] using ih ys (addBit x y cf :: ar) (some x) (some y) (addCarry x y cf)

private lemma pair_run_geRevAcc (m s ar a : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[ar.length + 1]
      (some (pairCfg .geRevAcc v [] a m s ar [] [])) =
      some (pairCfg .mulLoop (none, v.2) [] (ar.reverse ++ a) m s [] [] []) := by
  induction ar generalizing a v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_aRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .geRevAcc v [] a m s (x :: xs) [] []) =
        some (pairCfg .geRevAcc (some x, v.2) [] (x :: a) m s xs [] []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_aRev, upd_pair_acc]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: a) (some x, v.2)

private lemma pair_run_addShift (m : List Bool) :
    ∀ (a s ar br : List Bool) (b0 b1 : Option Bool) (cf : Bool),
      (flip bind pairTM.step)^[max a.length s.length + 1]
        (some (pairCfg .addShift (b0, b1, cf) [] a m s ar br [])) =
        some (pairCfg .restoreShift (none, none, false) [] [] m [] (addStepAux a s cf ar) (s.reverse ++ br) []) := by
  intro a
  induction a with
  | nil =>
    intro s
    induction s with
    | nil =>
      intro ar br b0 b1 cf
      refine iterate_one ?_
      cases cf <;>
        (simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_nil, List.tail_nil, Option.isSome_none, Bool.or_false, Bool.cond_false,
          Bool.cond_true, upd_pair_acc, upd_pair_shift, upd_pair_aRev, List.reverse_nil,
          List.nil_append, addStepAux, Bool.false_eq_true, ↓reduceIte]; rfl)
    | cons y ys ih =>
      intro ar br b0 b1 cf
      have h1 : pairTM.step (pairCfg .addShift (b0, b1, cf) [] [] m (y :: ys) ar br []) =
          some (pairCfg .addShift (none, some y, addCarry false y cf) [] [] m ys (addBit false y cf :: ar) (y :: br) []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
          Option.isSome_some, Bool.false_or, Bool.cond_true, Option.getD_none, Option.getD_some,
          upd_pair_acc, upd_pair_shift, upd_pair_bRev, upd_pair_aRev]
        rfl
      have hlen : max ([] : List Bool).length (y :: ys).length + 1 =
          (max ([] : List Bool).length ys.length + 1) + 1 := by simp
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      simpa [addStepAux, List.reverse_cons, List.append_assoc] using
        ih (addBit false y cf :: ar) (y :: br) none (some y) (addCarry false y cf)
  | cons x xs ih =>
    intro s ar br b0 b1 cf
    cases s with
    | nil =>
      have h1 : pairTM.step (pairCfg .addShift (b0, b1, cf) [] (x :: xs) m [] ar br []) =
          some (pairCfg .addShift (some x, none, addCarry x false cf) [] xs m [] (addBit x false cf :: ar) br []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
          Option.isSome_some, Bool.true_or, Bool.cond_true, Bool.cond_false, Option.getD_some,
          upd_pair_acc, upd_pair_shift, upd_pair_aRev]
        rfl
      have hlen : max (x :: xs).length ([] : List Bool).length + 1 =
          (max xs.length ([] : List Bool).length + 1) + 1 := by simp
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      simpa [addStepAux] using
        ih [] (addBit x false cf :: ar) br (some x) none (addCarry x false cf)
    | cons y ys =>
      have h1 : pairTM.step (pairCfg .addShift (b0, b1, cf) [] (x :: xs) m (y :: ys) ar br []) =
          some (pairCfg .addShift (some x, some y, addCarry x y cf) [] xs m ys (addBit x y cf :: ar) (y :: br) []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.true_or, Bool.cond_true,
          Option.getD_some, upd_pair_acc, upd_pair_shift, upd_pair_bRev, upd_pair_aRev]
        rfl
      have hlen : max (x :: xs).length (y :: ys).length + 1 =
          (max xs.length ys.length + 1) + 1 := by simp [Nat.succ_max_succ]
      rw [hlen]
      refine iterate_succ_of_step h1 ?_
      simpa [addStepAux, List.reverse_cons, List.append_assoc] using
        ih ys (addBit x y cf :: ar) (y :: br) (some x) (some y) (addCarry x y cf)

private lemma pair_run_restoreShift (m ar br s : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[br.length + 1]
      (some (pairCfg .restoreShift v [] [] m s ar br [])) =
      some (pairCfg .restoreAcc (none, v.2) [] [] m (false :: (br.reverse ++ s)) ar [] []) := by
  induction br generalizing s v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_bRev,
      upd_pair_shift, List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .restoreShift v [] [] m s ar (x :: xs) []) =
        some (pairCfg .restoreShift (some x, v.2) [] [] m (x :: s) ar xs []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_bRev, upd_pair_shift]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: s) (some x, v.2)

private lemma pair_run_restoreAcc (m s ar a : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[ar.length + 1]
      (some (pairCfg .restoreAcc v [] a m s ar [] [])) =
      some (pairCfg .mulLoop (none, v.2) [] (ar.reverse ++ a) m s [] [] []) := by
  induction ar generalizing a v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_aRev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .restoreAcc v [] a m s (x :: xs) [] []) =
        some (pairCfg .restoreAcc (some x, v.2) [] (x :: a) m s xs [] []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_aRev, upd_pair_acc]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: a) (some x, v.2)

private lemma pair_run_mulLoop (m : List Bool) :
    ∀ (a s : List Bool) (B : ℕ) (v : PairS),
      s.length ≤ B →
      a.length ≤ B + 1 →
      ∃ (steps : ℕ) (a' s' : List Bool) (v' : PairS),
        steps ≤ m.length * (4 * (B + m.length) + 10) + 1 ∧
        a'.length ≤ B + m.length + 1 ∧
        s'.length ≤ B + m.length ∧
        bitsVal a' = bitsVal a + bitsVal m * bitsVal s ∧
        (flip bind pairTM.step)^[steps] (some (pairCfg .mulLoop v [] a m s [] [] [])) =
          some (pairCfg .drainShift v' [] a' [] s' [] [] []) := by
  induction m with
  | nil =>
    intro a s B v hs ha
    refine ⟨1, a, s, (none, v.2), by simp, by omega, by omega, by simp [bitsVal], iterate_one ?_⟩
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_mul]
    rfl
  | cons b ms ih =>
    intro a s B v hs ha
    cases b
    · have h1 : pairTM.step (pairCfg .mulLoop v [] a (false :: ms) s [] [] []) =
          some (pairCfg .mulLoop (some false, v.2) [] a ms (false :: s) [] [] []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          Bool.cond_false, upd_pair_mul, upd_pair_shift]
        rfl
      obtain ⟨srest, a', s', v', hsrest, ha', hs', hval', hrun'⟩ :=
        ih a (false :: s) (B + 1) (some false, v.2) (by simp; omega) (by omega)
      refine ⟨srest + 1, a', s', v', ?_, ?_, ?_, ?_, iterate_succ_of_step h1 hrun'⟩
      · simp only [List.length_cons] at hsrest ⊢
        have hrew : B + 1 + ms.length = B + (ms.length + 1) := by omega
        rw [hrew] at hsrest
        have hmul : (ms.length + 1) * (4 * (B + (ms.length + 1)) + 10) =
            (4 * (B + (ms.length + 1)) + 10) + ms.length * (4 * (B + (ms.length + 1)) + 10) := by ring
        omega
      · simp; omega
      · simp; omega
      · rw [hval']; simp only [bitsVal, Bool.toNat_false, zero_add]; ring
    · have h1 : pairTM.step (pairCfg .mulLoop v [] a (true :: ms) s [] [] []) =
          some (pairCfg .addShift (none, none, false) [] a ms s [] [] []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          upd_pair_mul]
        rfl
      have hadd := pair_run_addShift ms a s [] [] none none false
      simp only [List.append_nil] at hadd
      let ar := addStepAux a s false []
      have har_len : ar.length ≤ B + 2 := by
        have h := addStepAux_length a s false []
        change ar.length ≤ max a.length s.length + 1 + ([] : List Bool).length at h
        simp only [List.length_nil, add_zero] at h
        omega
      have har_val : bitsVal ar.reverse = bitsVal a + bitsVal s := by
        simpa [ar, Bool.toNat_false] using addStepAux_val a s false
      have hresS := pair_run_restoreShift ms ar s.reverse [] (none, none, false)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hresS
      have hresA := pair_run_restoreAcc ms (false :: s) ar [] (none, none, false)
      simp only [List.append_nil] at hresA
      have hstep1 := iterate_succ_of_step h1 (iterate_trans (iterate_trans hadd hresS) hresA)
      obtain ⟨srest, a', s', v', hsrest, ha', hs', hval', hrun'⟩ :=
        ih ar.reverse (false :: s) (B + 1) (none, none, false)
          (by simp; omega) (by rw [List.length_reverse]; omega)
      refine ⟨(((max a.length s.length + 1) + (s.length + 1)) + (ar.length + 1)) + 1 + srest,
        a', s', v', ?_, ?_, ?_, ?_, iterate_trans hstep1 hrun'⟩
      · simp only [List.length_cons] at hsrest ⊢
        have hrew : B + 1 + ms.length = B + (ms.length + 1) := by omega
        rw [hrew] at hsrest
        have h1step : (((max a.length s.length + 1) + (s.length + 1)) + (ar.length + 1)) + 1 ≤
            4 * (B + (ms.length + 1)) + 10 := by omega
        have hmul : (ms.length + 1) * (4 * (B + (ms.length + 1)) + 10) =
            (4 * (B + (ms.length + 1)) + 10) + ms.length * (4 * (B + (ms.length + 1)) + 10) := by ring
        omega
      · simp; omega
      · simp; omega
      · rw [hval', har_val]; simp only [bitsVal, Bool.toNat_true, Bool.toNat_false, zero_add]; ring

private lemma pair_run_drainShift (a s : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[s.length + 1]
      (some (pairCfg .drainShift v [] a [] s [] [] [])) =
      some (pairCfg .revOut (none, v.2) [] a [] [] [] [] []) := by
  induction s generalizing v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_shift]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .drainShift v [] a [] (x :: xs) [] [] []) =
        some (pairCfg .drainShift (some x, v.2) [] a [] xs [] [] []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_pair_shift]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step h1 (ih (some x, v.2))

private lemma pair_run_revOut (a ar : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[a.length + 1]
      (some (pairCfg .revOut v [] a [] [] ar [] [])) =
      some (pairCfg .stripOut (none, v.2) [] [] [] [] (a.reverse ++ ar) [] []) := by
  induction a generalizing ar v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_acc,
      List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .revOut v [] (x :: xs) [] [] ar [] []) =
        some (pairCfg .revOut (some x, v.2) [] xs [] [] (x :: ar) [] []) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_acc, upd_pair_aRev]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: ar) (some x, v.2)

private lemma pair_run_stripOut (ar : List Bool) (v : PairS) :
    ∃ steps v', steps ≤ ar.length + 1 ∧
      (flip bind pairTM.step)^[steps] (some (pairCfg .stripOut v [] [] [] [] ar [] [])) =
        some (pairCfg .emitOut v' [] [] [] [] (stripLeadingFalse ar) [] []) := by
  induction ar generalizing v with
  | nil =>
    refine ⟨1, (none, v.2), by simp, iterate_one ?_⟩
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, stripLeadingFalse]
    rfl
  | cons b xs ih =>
    cases b
    · have h1 : pairTM.step (pairCfg .stripOut v [] [] [] [] (false :: xs) [] []) =
          some (pairCfg .stripOut (some false, v.2) [] [] [] [] xs [] []) := by
        simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
          List.head?_cons, List.tail_cons, upd_pair_aRev]
        rfl
      obtain ⟨s, v', hs, hr⟩ := ih (some false, v.2)
      exact ⟨s + 1, v', by simp; omega, iterate_succ_of_step h1 hr⟩
    · refine ⟨1, (some true, v.2), by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, stripLeadingFalse]
      rfl

private lemma pair_run_emitOut (ar out : List Bool) (v : PairS) :
    (flip bind pairTM.step)^[ar.length + 1]
      (some (pairCfg .emitOut v [] [] [] [] ar [] out)) =
      some (haltList pairTM (ar.reverse ++ out)) := by
  induction ar generalizing out v with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_pair_aRev,
      List.reverse_nil, List.nil_append]
    congr 1
    dsimp only [haltList]
    congr 1
    funext k
    cases k <;> rfl
  | cons x xs ih =>
    have h1 : pairTM.step (pairCfg .emitOut v [] [] [] [] (x :: xs) [] out) =
        some (pairCfg .emitOut (some x, v.2) [] [] [] [] xs [] (x :: out)) := by
      simp only [FinTM2.step, TM2.step, pairTM, pairCfg, pairStmt, TM2.stepAux, pairStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_pair_aRev, upd_pair_out]
      rfl
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: out) (some x, v.2)

private noncomputable def pairComp :
    TM2ComputableInPolyTime encodeNatPair encodingNatBool.encode (fun p : ℕ × ℕ => Nat.pair p.1 p.2) where
  tm := pairTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 8 * Polynomial.X ^ 2 + 40 * Polynomial.X + 40
  outputsFun := fun ⟨a, b⟩ => evalsOfExists <| by
    let as := encodeNat a
    let bs := encodeNat b
    let M := (encodeNatPair (a, b)).length
    have hM : M = 2 * as.length + 1 + bs.length := length_encodeNatPair (a, b)
    have hmap_in : List.map (Equiv.refl Bool).invFun (encodeNatPair (a, b)) =
        encodeBitsWithEnd as ++ bs := by
      simp [encodeNatPair, as, bs]
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodingNatBool.encode (Nat.pair a b)) =
        encodeNat (Nat.pair a b) := by
      simp [encodingNatBool]
    have hinit : initList pairTM (List.map (Equiv.refl Bool).invFun (encodeNatPair (a, b))) =
        pairCfg .parseA (none, none, false) (encodeBitsWithEnd as ++ bs) [] [] [] [] [] [] := by
      rw [hmap_in]
      simp only [initList, pairCfg]
      congr 1
      funext k
      cases k <;> rfl
    rw [hinit]
    simp only [Option.map_some, hmap_out]
    obtain ⟨v1, hp1⟩ := pair_run_parseA as bs [] (none, none, false)
    simp only [List.append_nil] at hp1
    have hp2 := pair_run_revA bs as.reverse [] v1
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
    have hp3 := pair_run_cmpAB as bs [] [] none none false
    simp only [List.append_nil] at hp3
    have hsub_val := subStepAux_val as bs false
    have hsub_len := subStepAux_length as bs false []
    simp only [Bool.toNat_false, add_zero, List.length_nil] at hsub_val hsub_len
    have hpre := iterate_trans (iterate_trans hp1 hp2) hp3
    have hfin_emit : ∀ (accOut shiftOut : List Bool) (v : PairS),
        bitsVal accOut = Nat.pair a b →
        accOut.length ≤ 2 * M + 1 →
        shiftOut.length ≤ 2 * M →
        ∃ steps, steps ≤ 8 * M + 10 ∧
          (flip bind pairTM.step)^[steps] (some (pairCfg .drainShift v [] accOut [] shiftOut [] [] [])) =
            some (haltList pairTM (encodeNat (Nat.pair a b))) := by
      intro accOut shiftOut v hval hacc_le hsh_le
      have hd1 := pair_run_drainShift accOut shiftOut v
      have hd2 := pair_run_revOut accOut [] (none, v.2)
      simp only [List.append_nil] at hd2
      obtain ⟨s3, v3, hs3, hd3⟩ := pair_run_stripOut accOut.reverse (none, v.2)
      have hd4 := pair_run_emitOut (stripLeadingFalse accOut.reverse) [] v3
      simp only [List.append_nil] at hd4
      have hcan : (stripLeadingFalse accOut.reverse).reverse = encodeNat (Nat.pair a b) := by
        rw [← hval]
        exact canonicalBits_eq_encodeNat accOut
      rw [hcan] at hd4
      have hstrip_le : (stripLeadingFalse accOut.reverse).length ≤ accOut.length := by
        simpa using stripLeadingFalse_length_le accOut.reverse
      refine ⟨(((shiftOut.length + 1) + (accOut.length + 1)) + s3) +
        ((stripLeadingFalse accOut.reverse).length + 1), ?_,
        iterate_trans (iterate_trans (iterate_trans hd1 hd2) hd3) hd4⟩
      simp only [List.length_reverse] at hs3
      omega
    cases hbr : (subStepAux as bs false []).2
    · -- br = false: b ≤ a, so Nat.pair a b = (a + b) + a * a
      rw [hbr] at hpre hsub_val
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, mul_zero, add_zero] at hpre hsub_val
      have hle_ba : b ≤ a := by
        rw [← bitsVal_encodeNat a, ← bitsVal_encodeNat b]
        change bitsVal bs ≤ bitsVal as
        omega
      have hpair_eq : Nat.pair a b = (a + b) + a * a := by
        unfold Nat.pair
        rw [if_neg (by omega)]
        ring
      have hge1 := pair_run_geCopyA bs.reverse as.reverse [] [] [] (none, none, false)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hge1
      have hge2 := pair_run_geRestoreB as as as bs.reverse [] (none, none, false)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hge2
      have hge3 := pair_run_geAddB as as as bs [] none none false
      let sumRev := addStepAux as bs false []
      have hsum_val : bitsVal sumRev.reverse = a + b := by
        have h := addStepAux_val as bs false
        simp only [Bool.toNat_false, add_zero, as, bs, bitsVal_encodeNat] at h
        exact h
      have hsum_len : sumRev.length ≤ M + 1 := by
        have h := addStepAux_length as bs false []
        change sumRev.length ≤ max as.length bs.length + 1 + ([] : List Bool).length at h
        simp only [List.length_nil, add_zero] at h
        omega
      have hge4 := pair_run_geRevAcc as as sumRev [] (none, none, false)
      simp only [List.append_nil] at hge4
      obtain ⟨sMul, a', s', v', hsMul, ha'len, hs'len, hval', hrunMul⟩ :=
        pair_run_mulLoop as sumRev.reverse as M (none, none, false) (by omega) (by simp; omega)
      have ha'_val : bitsVal a' = Nat.pair a b := by
        rw [hval', hsum_val, bitsVal_encodeNat, hpair_eq]
      obtain ⟨sFin, hsFin, hrunFin⟩ :=
        hfin_emit a' s' v' ha'_val (by omega) (by omega)
      have htot := iterate_trans
        (iterate_trans (iterate_trans (iterate_trans (iterate_trans (iterate_trans hpre hge1) hge2) hge3) hge4) hrunMul)
        hrunFin
      refine ⟨((((((as.length + 1 + (as.length + 1)) + (max as.length bs.length + 1)) +
        (as.length + 1)) + (bs.length + 1)) + (max as.length bs.length + 1)) +
        (sumRev.length + 1)) + sMul + sFin, ?_, htot⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      have hM_eq : (encodeNatPair (a, b)).length = M := rfl
      rw [hM_eq]
      have has_le : as.length ≤ M := by omega
      have hmax_le : max as.length bs.length ≤ M := by omega
      have hmul_le : as.length * (4 * (M + as.length) + 10) ≤ 8 * M ^ 2 + 10 * M := by
        have : as.length * (M + as.length) ≤ M * (2 * M) :=
          Nat.mul_le_mul has_le (by omega)
        nlinarith
      nlinarith
    · -- br = true: a < b, so Nat.pair a b = a + b * b
      rw [hbr] at hpre hsub_val
      simp only [↓reduceIte, Bool.toNat_true, mul_one] at hpre hsub_val
      have hlt_ab : a < b := by
        have hd_lt : bitsVal (subStepAux as bs false []).1.reverse < 2 ^ max as.length bs.length := by
          have := bitsVal_lt_two_pow (subStepAux as bs false []).1.reverse
          rwa [List.length_reverse, hsub_len] at this
        rw [← bitsVal_encodeNat a, ← bitsVal_encodeNat b]
        change bitsVal as < bitsVal bs
        omega
      have hpair_eq : Nat.pair a b = a + b * b := by
        unfold Nat.pair
        rw [if_pos hlt_ab]
        ring
      have hlt1 := pair_run_ltRestoreA bs.reverse as.reverse [] (none, none, true)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hlt1
      have hlt2 := pair_run_ltCopyB as bs.reverse [] [] (none, none, true)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hlt2
      obtain ⟨sMul, a', s', v', hsMul, ha'len, hs'len, hval', hrunMul⟩ :=
        pair_run_mulLoop bs as bs M (none, none, true) (by omega) (by omega)
      have ha'_val : bitsVal a' = Nat.pair a b := by
        rw [hval', bitsVal_encodeNat, bitsVal_encodeNat, hpair_eq]
      obtain ⟨sFin, hsFin, hrunFin⟩ :=
        hfin_emit a' s' v' ha'_val (by omega) (by omega)
      have htot := iterate_trans
        (iterate_trans (iterate_trans (iterate_trans hpre hlt1) hlt2) hrunMul)
        hrunFin
      refine ⟨((((as.length + 1 + (as.length + 1)) + (max as.length bs.length + 1)) +
        (as.length + 1)) + (bs.length + 1)) + sMul + sFin, ?_, htot⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      have hM_eq : (encodeNatPair (a, b)).length = M := rfl
      rw [hM_eq]
      have hbs_le : bs.length ≤ M := by omega
      have hmax_le : max as.length bs.length ≤ M := by omega
      have hmul_le : bs.length * (4 * (M + bs.length) + 10) ≤ 8 * M ^ 2 + 10 * M := by
        have : bs.length * (M + bs.length) ≤ M * (2 * M) :=
          Nat.mul_le_mul hbs_le (by omega)
        nlinarith
      nlinarith

/-! ### Section 6: Polynomial-Time Amplification Loop (`FinTM2`) -/

private def hornerVal (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerVal p n k * n + p.coeff (p.natDegree - k)

private lemma hornerVal_eq_sum (p : Polynomial ℕ) (n : ℕ) :
    ∀ m : ℕ, m ≤ p.natDegree + 1 →
      hornerVal p n m = ∑ i ∈ Finset.range m, p.coeff (p.natDegree + 1 - m + i) * n ^ i
  | 0, _ => by simp [hornerVal]
  | m + 1, hm => by
    have ih := hornerVal_eq_sum p n m (by omega)
    dsimp only [hornerVal]
    rw [ih, Finset.sum_mul]
    symm
    rw [Finset.sum_range_succ']
    have h0 : p.natDegree + 1 - (m + 1) + 0 = p.natDegree - m := by omega
    rw [h0, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : p.natDegree + 1 - m + i = p.natDegree + 1 - (m + 1) + (i + 1) := by omega
    rw [hi, pow_succ]
    ring

private lemma hornerVal_full (p : Polynomial ℕ) (n : ℕ) :
    hornerVal p n (p.natDegree + 1) = p.eval n := by
  rw [hornerVal_eq_sum p n (p.natDegree + 1) le_rfl, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma hornerVal_le_eval_succ (p : Polynomial ℕ) (n m : ℕ) (hm : m ≤ p.natDegree + 1) :
    hornerVal p n m ≤ p.eval (n + 1) := by
  rw [hornerVal_eq_sum p n m hm, Polynomial.eval_eq_sum_range]
  let D := p.natDegree + 1 - m
  have h1 : ∑ i ∈ Finset.range m, p.coeff (D + i) * n ^ i ≤
      ∑ i ∈ Finset.range m, p.coeff (D + i) * (n + 1) ^ (D + i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine Nat.mul_le_mul_left _ ?_
    exact le_trans (Nat.pow_le_pow_left (Nat.le_succ n) i)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left i D))
  have h2 : ∑ i ∈ Finset.range m, p.coeff (D + i) * (n + 1) ^ (D + i) =
      ∑ j ∈ (Finset.range m).image (fun i => D + i), p.coeff j * (n + 1) ^ j := by
    symm
    exact Finset.sum_image (fun a _ b _ h => by omega)
  have hsub : (Finset.range m).image (fun i => D + i) ⊆ Finset.range (p.natDegree + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢
    omega
  exact le_trans h1 (by rw [h2]; exact Finset.sum_le_sum_of_subset hsub)

private inductive AmpK
  | inStk
  | xRev
  | xTmp
  | nStk
  | nTmp
  | dStk
  | dTmp
  | tStk
  | sliceRev
  | yesStk
  | noStk
  | outStk
  deriving DecidableEq

private def ampKEquiv : AmpK ≃ Fin 12 where
  toFun
    | .inStk => 0
    | .xRev => 1
    | .xTmp => 2
    | .nStk => 3
    | .nTmp => 4
    | .dStk => 5
    | .dTmp => 6
    | .tStk => 7
    | .sliceRev => 8
    | .yesStk => 9
    | .noStk => 10
    | .outStk => 11
  invFun
    | ⟨0, _⟩ => .inStk
    | ⟨1, _⟩ => .xRev
    | ⟨2, _⟩ => .xTmp
    | ⟨3, _⟩ => .nStk
    | ⟨4, _⟩ => .nTmp
    | ⟨5, _⟩ => .dStk
    | ⟨6, _⟩ => .dTmp
    | ⟨7, _⟩ => .tStk
    | ⟨8, _⟩ => .sliceRev
    | ⟨9, _⟩ => .yesStk
    | ⟨10, _⟩ => .noStk
    | ⟨11, _⟩ => .outStk
    | ⟨n + 12, h⟩ => absurd h (by omega)
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype AmpK := Fintype.ofEquiv (Fin 12) ampKEquiv.symm

private inductive AmpL (K : ℕ)
  | parseX
  | hMulPop (j : Fin K)
  | hMulAdd (j : Fin K)
  | hMulRestore (j : Fin K)
  | hMulMove (j : Fin K)
  | drainN
  | buildT
  | restoreDAfterT
  | mainLoop
  | sliceBits
  | restoreD
  | stripSlice
  | emitSlice
  | emitX
  | restoreX
  | postV
  | cmpYesNo
  | drainYes
  | drainNo
  | drainD
  | drainX
  | drainIn

private def ampLEquiv (K : ℕ) : AmpL K ≃ Fin 18 ⊕ (Fin 4 × Fin K) where
  toFun
    | .parseX => Sum.inl 0
    | .drainN => Sum.inl 1
    | .buildT => Sum.inl 2
    | .restoreDAfterT => Sum.inl 3
    | .mainLoop => Sum.inl 4
    | .sliceBits => Sum.inl 5
    | .restoreD => Sum.inl 6
    | .stripSlice => Sum.inl 7
    | .emitSlice => Sum.inl 8
    | .emitX => Sum.inl 9
    | .restoreX => Sum.inl 10
    | .postV => Sum.inl 11
    | .cmpYesNo => Sum.inl 12
    | .drainYes => Sum.inl 13
    | .drainNo => Sum.inl 14
    | .drainD => Sum.inl 15
    | .drainX => Sum.inl 16
    | .drainIn => Sum.inl 17
    | .hMulPop j => Sum.inr (0, j)
    | .hMulAdd j => Sum.inr (1, j)
    | .hMulRestore j => Sum.inr (2, j)
    | .hMulMove j => Sum.inr (3, j)
  invFun
    | Sum.inl ⟨0, _⟩ => .parseX
    | Sum.inl ⟨1, _⟩ => .drainN
    | Sum.inl ⟨2, _⟩ => .buildT
    | Sum.inl ⟨3, _⟩ => .restoreDAfterT
    | Sum.inl ⟨4, _⟩ => .mainLoop
    | Sum.inl ⟨5, _⟩ => .sliceBits
    | Sum.inl ⟨6, _⟩ => .restoreD
    | Sum.inl ⟨7, _⟩ => .stripSlice
    | Sum.inl ⟨8, _⟩ => .emitSlice
    | Sum.inl ⟨9, _⟩ => .emitX
    | Sum.inl ⟨10, _⟩ => .restoreX
    | Sum.inl ⟨11, _⟩ => .postV
    | Sum.inl ⟨12, _⟩ => .cmpYesNo
    | Sum.inl ⟨13, _⟩ => .drainYes
    | Sum.inl ⟨14, _⟩ => .drainNo
    | Sum.inl ⟨15, _⟩ => .drainD
    | Sum.inl ⟨16, _⟩ => .drainX
    | Sum.inl ⟨17, _⟩ => .drainIn
    | Sum.inl ⟨n + 18, h⟩ => absurd h (by omega)
    | Sum.inr (⟨0, _⟩, j) => .hMulPop j
    | Sum.inr (⟨1, _⟩, j) => .hMulAdd j
    | Sum.inr (⟨2, _⟩, j) => .hMulRestore j
    | Sum.inr (⟨3, _⟩, j) => .hMulMove j
    | Sum.inr (⟨n + 4, h⟩, _) => absurd h (by omega)
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with i | ⟨i, j⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

private instance (K : ℕ) : Fintype (AmpL K) := Fintype.ofEquiv _ (ampLEquiv K).symm

private def hornerStart (K : ℕ) (j : ℕ) : AmpL K :=
  if h : j < K then .hMulPop ⟨j, h⟩ else .drainN

private abbrev ampΓ (tm : FinTM2) : tm.K ⊕ AmpK → Type :=
  Sum.rec tm.Γ (fun _ => Bool)

private def ampLiftStmt (tm : FinTM2) (K : ℕ) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (ampΓ tm) (tm.Λ ⊕ AmpL K) (tm.σ × Option Bool × Bool)
  | .push s f q => .push (.inl s) (fun v => f v.1) (ampLiftStmt tm K q)
  | .peek s f q => .peek (.inl s) (fun v o => (f v.1 o, v.2)) (ampLiftStmt tm K q)
  | .pop s f q => .pop (.inl s) (fun v o => (f v.1 o, v.2)) (ampLiftStmt tm K q)
  | .load a q => .load (fun v => (a v.1, v.2)) (ampLiftStmt tm K q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (ampLiftStmt tm K q₁) (ampLiftStmt tm K q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .postV)

private def ampAuxStmt {V : ℕ → Bool}
    (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2))) :
    AmpL (p.natDegree + 1) →
      TM2.Stmt (ampΓ cVP.tm) (cVP.tm.Λ ⊕ AmpL (p.natDegree + 1)) (cVP.tm.σ × Option Bool × Bool)
  | .parseX =>
    .pop (.inr .inStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1 == some true)
        (.pop (.inr .inStk) (fun v o => (v.1, o, v.2.2))
          (.push (.inr .xRev) (fun v => v.2.1.getD false)
            (.push (.inr .nStk) (fun _ => false)
              (.goto (fun _ => .inr .parseX)))))
        (.goto (fun _ => .inr (hornerStart (p.natDegree + 1) 0))))
  | .hMulPop j =>
    .pop (.inr .dStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr (.hMulAdd j)))
        (.goto (fun _ => .inr (.hMulMove j))))
  | .hMulAdd j =>
    .pop (.inr .nStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .nTmp) (fun _ => false)
          (.push (.inr .dTmp) (fun _ => false)
            (.goto (fun _ => .inr (.hMulAdd j)))))
        (.goto (fun _ => .inr (.hMulRestore j))))
  | .hMulRestore j =>
    .pop (.inr .nTmp) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .nStk) (fun _ => false)
          (.goto (fun _ => .inr (.hMulRestore j))))
        (.goto (fun _ => .inr (.hMulPop j))))
  | .hMulMove j =>
    .pop (.inr .dTmp) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .dStk) (fun _ => false)
          (.goto (fun _ => .inr (.hMulMove j))))
        (pushList (.inr .dStk) (List.replicate (p.coeff (p.natDegree - j.val)) false)
          (.goto (fun _ => .inr (hornerStart (p.natDegree + 1) (j.val + 1))))))
  | .drainN =>
    .pop (.inr .nStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainN))
        (pushList (.inr .tStk) (List.replicate C false)
          (.goto (fun _ => .inr .buildT))))
  | .buildT =>
    .pop (.inr .dStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .dTmp) (fun _ => false)
          (pushList (.inr .tStk) (List.replicate C false)
            (.goto (fun _ => .inr .buildT))))
        (.goto (fun _ => .inr .restoreDAfterT)))
  | .restoreDAfterT =>
    .pop (.inr .dTmp) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .dStk) (fun _ => false)
          (.goto (fun _ => .inr .restoreDAfterT)))
        (.goto (fun _ => .inr .mainLoop)))
  | .mainLoop =>
    .pop (.inr .tStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .sliceBits))
        (.goto (fun _ => .inr .cmpYesNo)))
  | .sliceBits =>
    .pop (.inr .dStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .dTmp) (fun _ => false)
          (.pop (.inr .inStk) (fun v o => (v.1, o, v.2.2))
            (.branch (fun v => v.2.1.isSome)
              (.push (.inr .sliceRev) (fun v => v.2.1.getD false)
                (.goto (fun _ => .inr .sliceBits)))
              (.goto (fun _ => .inr .sliceBits)))))
        (.goto (fun _ => .inr .restoreD)))
  | .restoreD =>
    .pop (.inr .dTmp) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .dStk) (fun _ => false)
          (.goto (fun _ => .inr .restoreD)))
        (.goto (fun _ => .inr .stripSlice)))
  | .stripSlice =>
    .peek (.inr .sliceRev) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1 == some false)
        (.pop (.inr .sliceRev) (fun v _ => v)
          (.goto (fun _ => .inr .stripSlice)))
        (.goto (fun _ => .inr .emitSlice)))
  | .emitSlice =>
    .pop (.inr .sliceRev) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inl cVP.tm.k₀) (fun v => cVP.inputAlphabet.invFun (v.2.1.getD false))
          (.goto (fun _ => .inr .emitSlice)))
        (.push (.inl cVP.tm.k₀) (fun _ => cVP.inputAlphabet.invFun false)
          (.goto (fun _ => .inr .emitX))))
  | .emitX =>
    .pop (.inr .xRev) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .xTmp) (fun v => v.2.1.getD false)
          (.push (.inl cVP.tm.k₀) (fun v => cVP.inputAlphabet.invFun (v.2.1.getD false))
            (.push (.inl cVP.tm.k₀) (fun _ => cVP.inputAlphabet.invFun true)
              (.goto (fun _ => .inr .emitX)))))
        (.goto (fun _ => .inr .restoreX)))
  | .restoreX =>
    .pop (.inr .xTmp) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .xRev) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .restoreX)))
        (.load (fun _ => (cVP.tm.initialState, none, false))
          (.goto (fun _ => .inl cVP.tm.main))))
  | .postV =>
    .pop (.inl cVP.tm.k₁) (fun v o => (v.1, o.map cVP.outputAlphabet, v.2.2))
      (.branch (fun v => v.2.1 == some true)
        (.push (.inr .yesStk) (fun _ => false)
          (.load (fun _ => (cVP.tm.initialState, none, false))
            (.goto (fun _ => .inr .mainLoop))))
        (.push (.inr .noStk) (fun _ => false)
          (.load (fun _ => (cVP.tm.initialState, none, false))
            (.goto (fun _ => .inr .mainLoop)))))
  | .cmpYesNo =>
    .pop (.inr .yesStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.pop (.inr .noStk) (fun v o => (v.1, o, v.2.2))
          (.branch (fun v => v.2.1.isSome)
            (.goto (fun _ => .inr .cmpYesNo))
            (.load (fun _ => (cVP.tm.initialState, none, true))
              (.goto (fun _ => .inr .drainYes)))))
        (.load (fun _ => (cVP.tm.initialState, none, false))
          (.goto (fun _ => .inr .drainNo))))
  | .drainYes =>
    .pop (.inr .yesStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainYes))
        (.goto (fun _ => .inr .drainNo)))
  | .drainNo =>
    .pop (.inr .noStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainNo))
        (.goto (fun _ => .inr .drainD)))
  | .drainD =>
    .pop (.inr .dStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainD))
        (.goto (fun _ => .inr .drainX)))
  | .drainX =>
    .pop (.inr .xRev) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainX))
        (.goto (fun _ => .inr .drainIn)))
  | .drainIn =>
    .pop (.inr .inStk) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainIn))
        (.push (.inr .outStk) (fun v => v.2.2)
          (.load (fun _ => (cVP.tm.initialState, none, false)) .halt)))

private abbrev ampTM {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2))) :
    FinTM2 where
  K := cVP.tm.K ⊕ AmpK
  kDecidableEq := @instDecidableEqSum _ _ cVP.tm.kDecidableEq inferInstance
  kFin := @instFintypeSum _ _ cVP.tm.kFin inferInstance
  k₀ := .inr .inStk
  k₁ := .inr .outStk
  Γ := ampΓ cVP.tm
  Λ := cVP.tm.Λ ⊕ AmpL (p.natDegree + 1)
  main := .inr .parseX
  ΛFin := @instFintypeSum _ _ cVP.tm.ΛFin inferInstance
  σ := cVP.tm.σ × Option Bool × Bool
  initialState := (cVP.tm.initialState, none, false)
  σFin := @instFintypeProd _ _ cVP.tm.σFin inferInstance
  Γk₀Fin := inferInstance
  m
    | .inl l => ampLiftStmt cVP.tm (p.natDegree + 1) (cVP.tm.m l)
    | .inr l => ampAuxStmt p C cVP l

private def ampMkStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS : List Bool) : ∀ s', List (ampΓ tm s')
  | .inl s => S s
  | .inr .inStk => inS
  | .inr .xRev => xR
  | .inr .xTmp => xT
  | .inr .nStk => nS
  | .inr .nTmp => nT
  | .inr .dStk => dS
  | .inr .dTmp => dT
  | .inr .tStk => tS
  | .inr .sliceRev => slR
  | .inr .yesStk => yS
  | .inr .noStk => noS
  | .inr .outStk => oS

private def ampJoinStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) (A : AmpK → List Bool) :
    ∀ s', List (ampΓ tm s')
  | .inl s => S s
  | .inr k => A k

private lemma upd_ampJoin_inl (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) (A : AmpK → List Bool)
    (s : tm.K) (xs : List (tm.Γ s)) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampJoinStk tm S A) (.inl s) xs =
      ampJoinStk tm (@Function.update _ _ tm.kDecidableEq S s xs) A := by
  funext s'
  rcases s' with j | b
  · by_cases h : j = s
    · subst h; simp only [Function.update, ↓reduceDIte, ampJoinStk]
    · have hne : ((Sum.inl j : tm.K ⊕ AmpK) ≠ .inl s) := by simp [h]
      simp only [Function.update, hne, ↓reduceDIte, h, ampJoinStk]
  · simp [Function.update, ampJoinStk]

private lemma upd_amp_inl (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS : List Bool) (s : tm.K) (xs : List (tm.Γ s)) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inl s) xs =
      ampMkStk tm (@Function.update _ _ tm.kDecidableEq S s xs) inS xR xT nS nT dS dT tS slR yS noS oS := by
  funext s'
  rcases s' with j | b
  · by_cases h : j = s
    · subst h; simp only [Function.update, ↓reduceDIte, ampMkStk]
    · have hne : ((Sum.inl j : tm.K ⊕ AmpK) ≠ .inl s) := by simp [h]
      simp only [Function.update, hne, ↓reduceDIte, h, ampMkStk]
  · rw [Function.update_of_ne (by simp)]; cases b <;> rfl

private lemma upd_amp_in (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .inStk) l =
      ampMkStk tm S l xR xT nS nT dS dT tS slR yS noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_xRev (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .xRev) l =
      ampMkStk tm S inS l xT nS nT dS dT tS slR yS noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_xTmp (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .xTmp) l =
      ampMkStk tm S inS xR l nS nT dS dT tS slR yS noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_nStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .nStk) l =
      ampMkStk tm S inS xR xT l nT dS dT tS slR yS noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_nTmp (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .nTmp) l =
      ampMkStk tm S inS xR xT nS l dS dT tS slR yS noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_dStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .dStk) l =
      ampMkStk tm S inS xR xT nS nT l dT tS slR yS noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_dTmp (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .dTmp) l =
      ampMkStk tm S inS xR xT nS nT dS l tS slR yS noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_tStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .tStk) l =
      ampMkStk tm S inS xR xT nS nT dS dT l slR yS noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_sliceRev (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .sliceRev) l =
      ampMkStk tm S inS xR xT nS nT dS dT tS l yS noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_yesStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .yesStk) l =
      ampMkStk tm S inS xR xT nS nT dS dT tS slR l noS oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_noStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .noStk) l =
      ampMkStk tm S inS xR xT nS nT dS dT tS slR yS l oS := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private lemma upd_amp_outStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS l : List Bool) :
    @Function.update (tm.K ⊕ AmpK) (fun s' => List (ampΓ tm s'))
      (@instDecidableEqSum _ _ tm.kDecidableEq inferInstance)
      (ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS oS) (.inr .outStk) l =
      ampMkStk tm S inS xR xT nS nT dS dT tS slR yS noS l := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [Function.update, ampMkStk]

private def ampCfg {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (l : AmpL (p.natDegree + 1)) (ob : Option Bool) (ans : Bool)
    (S : ∀ s, List (cVP.tm.Γ s))
    (inS xR xT nS nT dS dT tS slR yS noS oS : List Bool) : (ampTM p C cVP).Cfg where
  l := some (.inr l)
  var := (cVP.tm.initialState, ob, ans)
  stk := ampMkStk cVP.tm S inS xR xT nS nT dS dT tS slR yS noS oS

private def ampLiftCfg {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (A : AmpK → List Bool) (cfg : cVP.tm.Cfg) : (ampTM p C cVP).Cfg where
  l := match cfg.l with
    | some l => some (.inl l)
    | none => some (.inr .postV)
  var := (cfg.var, none, false)
  stk := ampJoinStk cVP.tm cfg.stk A

private lemma amp_stepAux_lift {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (A : AmpK → List Bool) (q : TM2.Stmt cVP.tm.Γ cVP.tm.Λ cVP.tm.σ)
    (v : cVP.tm.σ) (S : ∀ s, List (cVP.tm.Γ s)) :
    TM2.stepAux (K := (ampTM p C cVP).K) (ampLiftStmt cVP.tm (p.natDegree + 1) q)
      (v, none, false) (ampJoinStk cVP.tm S A) =
      ampLiftCfg p C cVP A (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push s fn q ih =>
    simp only [ampLiftStmt, TM2.stepAux, ampJoinStk]
    rw [upd_ampJoin_inl]
    exact ih v (@Function.update _ _ cVP.tm.kDecidableEq S s (fn v :: S s))
  | peek s fn q ih =>
    simp only [ampLiftStmt, TM2.stepAux, ampJoinStk]
    exact ih (fn v (S s).head?) S
  | pop s fn q ih =>
    simp only [ampLiftStmt, TM2.stepAux, ampJoinStk]
    rw [upd_ampJoin_inl]
    exact ih (fn v (S s).head?) (@Function.update _ _ cVP.tm.kDecidableEq S s (S s).tail)
  | load fn q ih =>
    simp only [ampLiftStmt, TM2.stepAux]
    exact ih (fn v) S
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [ampLiftStmt, TM2.stepAux]
    cases fn v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto fn => rfl
  | halt => rfl

private lemma amp_iterate_lift {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (A : AmpK → List Bool) (n : ℕ) {cfg cfg' : cVP.tm.Cfg}
    (h : (flip bind cVP.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (ampTM p C cVP).step)^[n] (some (ampLiftCfg p C cVP A cfg)) =
      some (ampLiftCfg p C cVP A cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind cVP.tm.step)^[n] (cVP.tm.step cfg) = some cfg' at h
    cases hstep : cVP.tm.step cfg with
    | none => rw [hstep, iterate_flip_bind_none] at h; cases h
    | some cfg₁ =>
      rw [hstep] at h
      have hs : (ampTM p C cVP).step (ampLiftCfg p C cVP A cfg) =
          some (ampLiftCfg p C cVP A cfg₁) := by
        cases cfg with
        | mk l v S =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at hstep
          | some l =>
            simp only [FinTM2.step, TM2.step] at hstep
            cases hstep
            exact congrArg some (amp_stepAux_lift p C cVP A (cVP.tm.m l) v S)
      change (flip bind (ampTM p C cVP).step)^[n] ((ampTM p C cVP).step _) = _
      rw [hs]
      exact ih h

private lemma amp_run_parseX {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (x rest xR : List Bool) (m : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[x.length + 1]
      (some (ampCfg p C cVP .parseX ob false (fun _ => [])
        (encodeBitsWithEnd x ++ rest) xR [] (List.replicate m false) [] [] [] [] [] [] [] [])) =
      some (ampCfg p C cVP (hornerStart (p.natDegree + 1) 0) (some false) false (fun _ => [])
        rest (x.reverse ++ xR) [] (List.replicate (x.length + m) false) [] [] [] [] [] [] [] []) := by
  induction x generalizing xR m ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      encodeBitsWithEnd, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
      upd_amp_in, List.reverse_nil, List.length_nil, Nat.zero_add]
    rfl
  | cons b xs ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .parseX ob false (fun _ => [])
          (encodeBitsWithEnd (b :: xs) ++ rest) xR [] (List.replicate m false) [] [] [] [] [] [] [] []) =
        some (ampCfg p C cVP .parseX (some b) false (fun _ => [])
          (encodeBitsWithEnd xs ++ rest) (b :: xR) [] (List.replicate (m + 1) false) [] [] [] [] [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
        upd_amp_in, upd_amp_xRev, upd_amp_nStk, List.replicate_succ]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    have hadd : xs.length + (m + 1) = (b :: xs).length + m := by simp; omega
    simpa [List.reverse_cons, List.append_assoc, hadd] using ih (b :: xR) (m + 1) (some b)

private lemma amp_run_hMulAdd {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (j : Fin (p.natDegree + 1)) (inS xR : List Bool) (n nt a dt : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[n + 1]
      (some (ampCfg p C cVP (.hMulAdd j) ob false (fun _ => [])
        inS xR [] (List.replicate n false) (List.replicate nt false)
        (List.replicate a false) (List.replicate dt false) [] [] [] [] [])) =
      some (ampCfg p C cVP (.hMulRestore j) none false (fun _ => [])
        inS xR [] [] (List.replicate (n + nt) false)
        (List.replicate a false) (List.replicate (n + dt) false) [] [] [] [] []) := by
  induction n generalizing nt dt ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_nStk, Nat.zero_add]
    rfl
  | succ n ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP (.hMulAdd j) ob false (fun _ => [])
          inS xR [] (List.replicate (n + 1) false) (List.replicate nt false)
          (List.replicate a false) (List.replicate dt false) [] [] [] [] []) =
        some (ampCfg p C cVP (.hMulAdd j) (some false) false (fun _ => [])
          inS xR [] (List.replicate n false) (List.replicate (nt + 1) false)
          (List.replicate a false) (List.replicate (dt + 1) false) [] [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_nStk, upd_amp_nTmp, upd_amp_dTmp]
      rfl
    refine iterate_succ_of_step h1 ?_
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (nt + 1) (dt + 1) (some false)

private lemma amp_run_hMulRestore {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (j : Fin (p.natDegree + 1)) (inS xR : List Bool) (n nt a dt : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[nt + 1]
      (some (ampCfg p C cVP (.hMulRestore j) ob false (fun _ => [])
        inS xR [] (List.replicate n false) (List.replicate nt false)
        (List.replicate a false) (List.replicate dt false) [] [] [] [] [])) =
      some (ampCfg p C cVP (.hMulPop j) none false (fun _ => [])
        inS xR [] (List.replicate (nt + n) false) []
        (List.replicate a false) (List.replicate dt false) [] [] [] [] []) := by
  induction nt generalizing n ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_nTmp, Nat.zero_add]
    rfl
  | succ nt ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP (.hMulRestore j) ob false (fun _ => [])
          inS xR [] (List.replicate n false) (List.replicate (nt + 1) false)
          (List.replicate a false) (List.replicate dt false) [] [] [] [] []) =
        some (ampCfg p C cVP (.hMulRestore j) (some false) false (fun _ => [])
          inS xR [] (List.replicate (n + 1) false) (List.replicate nt false)
          (List.replicate a false) (List.replicate dt false) [] [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_nTmp, upd_amp_nStk]
      rfl
    refine iterate_succ_of_step h1 ?_
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n + 1) (some false)

private lemma amp_run_hMulPop {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (j : Fin (p.natDegree + 1)) (inS xR : List Bool) (n a dt : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[a * (2 * n + 3) + 1]
      (some (ampCfg p C cVP (.hMulPop j) ob false (fun _ => [])
        inS xR [] (List.replicate n false) []
        (List.replicate a false) (List.replicate dt false) [] [] [] [] [])) =
      some (ampCfg p C cVP (.hMulMove j) none false (fun _ => [])
        inS xR [] (List.replicate n false) []
        [] (List.replicate (a * n + dt) false) [] [] [] [] []) := by
  induction a generalizing dt ob with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_dStk]
    rfl
  | succ a ih =>
    have hpop : (ampTM p C cVP).step
        (ampCfg p C cVP (.hMulPop j) ob false (fun _ => [])
          inS xR [] (List.replicate n false) []
          (List.replicate (a + 1) false) (List.replicate dt false) [] [] [] [] []) =
        some (ampCfg p C cVP (.hMulAdd j) (some false) false (fun _ => [])
          inS xR [] (List.replicate n false) []
          (List.replicate a false) (List.replicate dt false) [] [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_dStk]
      rfl
    have hadd := amp_run_hMulAdd p C cVP j inS xR n 0 a dt (some false)
    have hres := amp_run_hMulRestore p C cVP j inS xR 0 n a (n + dt) none
    simp only [List.replicate_zero, Nat.add_zero] at hadd hres
    have hrest := ih (n + dt) none
    have hfin := iterate_succ_of_step hpop (iterate_trans (iterate_trans hadd hres) hrest)
    have hs : (n + 1 + (n + 1) + (a * (2 * n + 3) + 1)) + 1 = (a + 1) * (2 * n + 3) + 1 := by ring
    have hl : a * n + (n + dt) = (a + 1) * n + dt := by ring
    rw [hs, hl] at hfin
    exact hfin

private lemma amp_run_hMulMove {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (j : Fin (p.natDegree + 1)) (inS xR : List Bool) (n a dt : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[dt + 1]
      (some (ampCfg p C cVP (.hMulMove j) ob false (fun _ => [])
        inS xR [] (List.replicate n false) []
        (List.replicate a false) (List.replicate dt false) [] [] [] [] [])) =
      some (ampCfg p C cVP (hornerStart (p.natDegree + 1) (j.val + 1)) none false (fun _ => [])
        inS xR [] (List.replicate n false) []
        (List.replicate (p.coeff (p.natDegree - j.val) + (dt + a)) false) [] [] [] [] [] []) := by
  induction dt generalizing a ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_dTmp, stepAux_pushList, List.reverse_replicate, upd_amp_dStk, Nat.zero_add]
    rw [← List.replicate_add]
    rfl
  | succ dt ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP (.hMulMove j) ob false (fun _ => [])
          inS xR [] (List.replicate n false) []
          (List.replicate a false) (List.replicate (dt + 1) false) [] [] [] [] []) =
        some (ampCfg p C cVP (.hMulMove j) (some false) false (fun _ => [])
          inS xR [] (List.replicate n false) []
          (List.replicate (a + 1) false) (List.replicate dt false) [] [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_dTmp, upd_amp_dStk]
      rfl
    refine iterate_succ_of_step h1 ?_
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (a + 1) (some false)

private lemma amp_run_horner {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR : List Bool) (n : ℕ) :
    ∀ (rem j : ℕ) (ob : Option Bool),
      j + rem = p.natDegree + 1 →
      ∃ steps ob',
        steps ≤ rem * (p.eval (n + 1) * (3 * n + 3) + 2) ∧
        (flip bind (ampTM p C cVP).step)^[steps]
          (some (ampCfg p C cVP (hornerStart (p.natDegree + 1) j) ob false (fun _ => [])
            inS xR [] (List.replicate n false) []
            (List.replicate (hornerVal p n j) false) [] [] [] [] [] [])) =
          some (ampCfg p C cVP .drainN ob' false (fun _ => [])
            inS xR [] (List.replicate n false) []
            (List.replicate (p.eval n) false) [] [] [] [] [] [])
  | 0, j, ob, hj => by
    have hjeq : j = p.natDegree + 1 := by omega
    subst hjeq
    refine ⟨0, ob, by simp, ?_⟩
    simp [hornerStart, hornerVal_full]
  | rem + 1, j, ob, hj => by
    have hlt : j < p.natDegree + 1 := by omega
    have hstart : hornerStart (p.natDegree + 1) j = .hMulPop ⟨j, hlt⟩ := by simp [hornerStart, hlt]
    rw [hstart]
    have hpop := amp_run_hMulPop p C cVP ⟨j, hlt⟩ inS xR n (hornerVal p n j) 0 ob
    have hmov := amp_run_hMulMove p C cVP ⟨j, hlt⟩ inS xR n 0 (hornerVal p n j * n) none
    simp only [List.replicate_zero, Nat.add_zero] at hpop hmov
    have hphase := iterate_trans hpop hmov
    have hnext_val : p.coeff (p.natDegree - j) + hornerVal p n j * n = hornerVal p n (j + 1) := by
      simp [hornerVal, Nat.add_comm]
    rw [hnext_val] at hphase
    obtain ⟨srest, ob', hsrest, hrun⟩ := amp_run_horner p C cVP inS xR n rem (j + 1) none (by omega)
    refine ⟨(hornerVal p n j * (2 * n + 3) + 1 + (hornerVal p n j * n + 1)) + srest, ob', ?_,
      iterate_trans hphase hrun⟩
    have hle : hornerVal p n j ≤ p.eval (n + 1) := hornerVal_le_eval_succ p n j (by omega)
    have h1step : hornerVal p n j * (2 * n + 3) + 1 + (hornerVal p n j * n + 1) ≤
        p.eval (n + 1) * (3 * n + 3) + 2 := by
      have : hornerVal p n j * (2 * n + 3) + 1 + (hornerVal p n j * n + 1) =
          hornerVal p n j * (3 * n + 3) + 2 := by ring
      rw [this]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 2
    have hmul : (rem + 1) * (p.eval (n + 1) * (3 * n + 3) + 2) =
        (p.eval (n + 1) * (3 * n + 3) + 2) + rem * (p.eval (n + 1) * (3 * n + 3) + 2) := by ring
    omega

private lemma amp_run_drainN {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR dS : List Bool) (n : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[n + 1]
      (some (ampCfg p C cVP .drainN ob false (fun _ => [])
        inS xR [] (List.replicate n false) [] dS [] [] [] [] [] [])) =
      some (ampCfg p C cVP .buildT none false (fun _ => [])
        inS xR [] [] [] dS [] (List.replicate C false) [] [] [] []) := by
  induction n generalizing ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_nStk, stepAux_pushList, List.reverse_replicate, List.append_nil, upd_amp_tStk]
    rfl
  | succ n ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .drainN ob false (fun _ => [])
          inS xR [] (List.replicate (n + 1) false) [] dS [] [] [] [] [] []) =
        some (ampCfg p C cVP .drainN (some false) false (fun _ => [])
          inS xR [] (List.replicate n false) [] dS [] [] [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_nStk]
      rfl
    exact iterate_succ_of_step h1 (ih (some false))

private lemma amp_run_buildT {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR : List Bool) (d dt t : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[d + 1]
      (some (ampCfg p C cVP .buildT ob false (fun _ => [])
        inS xR [] [] [] (List.replicate d false) (List.replicate dt false)
        (List.replicate t false) [] [] [] [])) =
      some (ampCfg p C cVP .restoreDAfterT none false (fun _ => [])
        inS xR [] [] [] [] (List.replicate (d + dt) false)
        (List.replicate (d * C + t) false) [] [] [] []) := by
  induction d generalizing dt t ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_dStk, Nat.zero_add, Nat.zero_mul]
    rfl
  | succ d ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .buildT ob false (fun _ => [])
          inS xR [] [] [] (List.replicate (d + 1) false) (List.replicate dt false)
          (List.replicate t false) [] [] [] []) =
        some (ampCfg p C cVP .buildT (some false) false (fun _ => [])
          inS xR [] [] [] (List.replicate d false) (List.replicate (dt + 1) false)
          (List.replicate (C + t) false) [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_dStk, upd_amp_dTmp, stepAux_pushList, List.reverse_replicate, upd_amp_tStk]
      rw [← List.replicate_add]
      rfl
    refine iterate_succ_of_step h1 ?_
    have h1' : d + (dt + 1) = d + 1 + dt := by omega
    have h2' : d * C + (C + t) = (d + 1) * C + t := by ring
    simpa [h1', h2'] using ih (dt + 1) (C + t) (some false)

private lemma amp_run_restoreDAfterT {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR tS : List Bool) (d dt : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[dt + 1]
      (some (ampCfg p C cVP .restoreDAfterT ob false (fun _ => [])
        inS xR [] [] [] (List.replicate d false) (List.replicate dt false) tS [] [] [] [])) =
      some (ampCfg p C cVP .mainLoop none false (fun _ => [])
        inS xR [] [] [] (List.replicate (dt + d) false) [] tS [] [] [] []) := by
  induction dt generalizing d ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_dTmp, Nat.zero_add]
    rfl
  | succ dt ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .restoreDAfterT ob false (fun _ => [])
          inS xR [] [] [] (List.replicate d false) (List.replicate (dt + 1) false) tS [] [] [] []) =
        some (ampCfg p C cVP .restoreDAfterT (some false) false (fun _ => [])
          inS xR [] [] [] (List.replicate (d + 1) false) (List.replicate dt false) tS [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_dTmp, upd_amp_dStk]
      rfl
    refine iterate_succ_of_step h1 ?_
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (d + 1) (some false)

private lemma amp_run_sliceBits {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (xR tS yS noS : List Bool) (d : ℕ) :
    ∀ (inS slR : List Bool) (dt : ℕ) (ob : Option Bool),
      (flip bind (ampTM p C cVP).step)^[d + 1]
        (some (ampCfg p C cVP .sliceBits ob false (fun _ => [])
          inS xR [] [] [] (List.replicate d false) (List.replicate dt false) tS slR yS noS [])) =
        some (ampCfg p C cVP .restoreD none false (fun _ => [])
          (inS.drop d) xR [] [] [] [] (List.replicate (d + dt) false) tS
          ((inS.take d).reverse ++ slR) yS noS []) := by
  induction d with
  | zero =>
    intro inS slR dt ob
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_dStk, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append, Nat.zero_add]
    rfl
  | succ d ih =>
    intro inS slR dt ob
    cases inS with
    | nil =>
      have h1 : (ampTM p C cVP).step
          (ampCfg p C cVP .sliceBits ob false (fun _ => [])
            [] xR [] [] [] (List.replicate (d + 1) false) (List.replicate dt false) tS slR yS noS []) =
          some (ampCfg p C cVP .sliceBits none false (fun _ => [])
            [] xR [] [] [] (List.replicate d false) (List.replicate (dt + 1) false) tS slR yS noS []) := by
        simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
          List.replicate_succ, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
          Option.isSome_some, Option.isSome_none, Bool.cond_true, Bool.cond_false,
          upd_amp_dStk, upd_amp_dTmp, upd_amp_in]
        rfl
      refine iterate_succ_of_step h1 ?_
      have hadd : d + (dt + 1) = d + 1 + dt := by omega
      simpa [hadd] using ih [] slR (dt + 1) none
    | cons b bs =>
      have h1 : (ampTM p C cVP).step
          (ampCfg p C cVP .sliceBits ob false (fun _ => [])
            (b :: bs) xR [] [] [] (List.replicate (d + 1) false) (List.replicate dt false) tS slR yS noS []) =
          some (ampCfg p C cVP .sliceBits (some b) false (fun _ => [])
            bs xR [] [] [] (List.replicate d false) (List.replicate (dt + 1) false) tS (b :: slR) yS noS []) := by
        simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
          List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
          Option.getD_some, upd_amp_dStk, upd_amp_dTmp, upd_amp_in, upd_amp_sliceRev]
        rfl
      refine iterate_succ_of_step h1 ?_
      have hadd : d + (dt + 1) = d + 1 + dt := by omega
      simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc, hadd] using
        ih bs (b :: slR) (dt + 1) (some b)

private lemma amp_run_restoreD {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR tS slR yS noS : List Bool) (d dt : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[dt + 1]
      (some (ampCfg p C cVP .restoreD ob false (fun _ => [])
        inS xR [] [] [] (List.replicate d false) (List.replicate dt false) tS slR yS noS [])) =
      some (ampCfg p C cVP .stripSlice none false (fun _ => [])
        inS xR [] [] [] (List.replicate (dt + d) false) [] tS slR yS noS []) := by
  induction dt generalizing d ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_dTmp, Nat.zero_add]
    rfl
  | succ dt ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .restoreD ob false (fun _ => [])
          inS xR [] [] [] (List.replicate d false) (List.replicate (dt + 1) false) tS slR yS noS []) =
        some (ampCfg p C cVP .restoreD (some false) false (fun _ => [])
          inS xR [] [] [] (List.replicate (d + 1) false) (List.replicate dt false) tS slR yS noS []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_dTmp, upd_amp_dStk]
      rfl
    refine iterate_succ_of_step h1 ?_
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (d + 1) (some false)

private lemma amp_run_stripSlice {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR dS tS yS noS : List Bool) (slR : List Bool) (ob : Option Bool) :
    ∃ steps ob', steps ≤ slR.length + 1 ∧
      (flip bind (ampTM p C cVP).step)^[steps]
        (some (ampCfg p C cVP .stripSlice ob false (fun _ => [])
          inS xR [] [] [] dS [] tS slR yS noS [])) =
        some (ampCfg p C cVP .emitSlice ob' false (fun _ => [])
          inS xR [] [] [] dS [] tS (stripLeadingFalse slR) yS noS []) := by
  induction slR generalizing ob with
  | nil =>
    refine ⟨1, none, by simp, iterate_one ?_⟩
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.head?_nil, stripLeadingFalse]
    rfl
  | cons b xs ih =>
    cases b
    · have h1 : (ampTM p C cVP).step
          (ampCfg p C cVP .stripSlice ob false (fun _ => [])
            inS xR [] [] [] dS [] tS (false :: xs) yS noS []) =
          some (ampCfg p C cVP .stripSlice (some false) false (fun _ => [])
            inS xR [] [] [] dS [] tS xs yS noS []) := by
        simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
          List.head?_cons, List.tail_cons, upd_amp_sliceRev]
        rfl
      obtain ⟨s, ob', hs, hr⟩ := ih (some false)
      exact ⟨s + 1, ob', by simp; omega, iterate_succ_of_step h1 hr⟩
    · refine ⟨1, some true, by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.head?_cons, stripLeadingFalse]
      rfl

private lemma amp_run_emitSlice {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR dS tS yS noS : List Bool) (slR : List Bool) (w : List (cVP.tm.Γ cVP.tm.k₀)) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[slR.length + 1]
      (some (ampCfg p C cVP .emitSlice ob false (singleK₀ cVP.tm w)
        inS xR [] [] [] dS [] tS slR yS noS [])) =
      some (ampCfg p C cVP .emitX none false
        (singleK₀ cVP.tm (cVP.inputAlphabet.invFun false :: (slR.map cVP.inputAlphabet.invFun).reverse ++ w))
        inS xR [] [] [] dS [] tS [] yS noS []) := by
  induction slR generalizing w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_amp_sliceRev,
      singleK₀_self, upd_amp_inl, update_singleK₀, List.map_nil, List.reverse_nil]
    rfl
  | cons b xs ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .emitSlice ob false (singleK₀ cVP.tm w)
          inS xR [] [] [] dS [] tS (b :: xs) yS noS []) =
        some (ampCfg p C cVP .emitSlice (some b) false
          (singleK₀ cVP.tm (cVP.inputAlphabet.invFun b :: w))
          inS xR [] [] [] dS [] tS xs yS noS []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_amp_sliceRev, singleK₀_self, upd_amp_inl, update_singleK₀]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (cVP.inputAlphabet.invFun b :: w) (some b)

private lemma amp_run_emitX {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS dS tS yS noS : List Bool) (xR xT : List Bool) (w : List (cVP.tm.Γ cVP.tm.k₀)) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[xR.length + 1]
      (some (ampCfg p C cVP .emitX ob false (singleK₀ cVP.tm w)
        inS xR xT [] [] dS [] tS [] yS noS [])) =
      some (ampCfg p C cVP .restoreX none false (singleK₀ cVP.tm (encPush cVP.inputAlphabet.invFun xR w))
        inS [] (xR.reverse ++ xT) [] [] dS [] tS [] yS noS []) := by
  induction xR generalizing xT w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_amp_xRev,
      encPush, List.reverse_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .emitX ob false (singleK₀ cVP.tm w)
          inS (b :: xs) xT [] [] dS [] tS [] yS noS []) =
        some (ampCfg p C cVP .emitX (some b) false
          (singleK₀ cVP.tm (cVP.inputAlphabet.invFun true :: cVP.inputAlphabet.invFun b :: w))
          inS xs (b :: xT) [] [] dS [] tS [] yS noS []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_amp_xRev, upd_amp_xTmp, singleK₀_self, upd_amp_inl, update_singleK₀]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [encPush, List.reverse_cons, List.append_assoc] using
      ih (b :: xT) (cVP.inputAlphabet.invFun true :: cVP.inputAlphabet.invFun b :: w) (some b)

private lemma amp_run_restoreX {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS dS tS yS noS : List Bool) (w : List (cVP.tm.Γ cVP.tm.k₀)) (xT xR : List Bool) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[xT.length + 1]
      (some (ampCfg p C cVP .restoreX ob false (singleK₀ cVP.tm w)
        inS xR xT [] [] dS [] tS [] yS noS [])) =
      some (ampLiftCfg p C cVP
        (fun k => ampMkStk cVP.tm (fun _ => []) inS (xT.reverse ++ xR) [] [] [] dS [] tS [] yS noS [] (.inr k))
        (initList cVP.tm w)) := by
  induction xT generalizing xR ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_amp_xTmp,
      List.reverse_nil, List.nil_append, ampLiftCfg, initList]
    congr 2
    funext s'
    rcases s' with j | b
    · dsimp only [ampMkStk, ampJoinStk]
      rw [singleK₀_eq_initList_stk]
      rfl
    · cases b <;> rfl
  | cons b xs ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .restoreX ob false (singleK₀ cVP.tm w)
          inS xR (b :: xs) [] [] dS [] tS [] yS noS []) =
        some (ampCfg p C cVP .restoreX (some b) false (singleK₀ cVP.tm w)
          inS (b :: xR) xs [] [] dS [] tS [] yS noS []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        upd_amp_xTmp, upd_amp_xRev]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step h1 ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: xR) (some b)

private lemma amp_step_postV {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR dS tS : List Bool) (y no : ℕ) (res : Bool) :
    (ampTM p C cVP).step
      (ampLiftCfg p C cVP
        (fun k => ampMkStk cVP.tm (fun _ => []) inS xR [] [] [] dS [] tS []
          (List.replicate y false) (List.replicate no false) [] (.inr k))
        (haltList cVP.tm (List.map cVP.outputAlphabet.invFun (encodingBoolBool.encode res)))) =
      some (ampCfg p C cVP .mainLoop none false (fun _ => [])
        inS xR [] [] [] dS [] tS []
        (List.replicate (if res then y + 1 else y) false)
        (List.replicate (if res then no else no + 1) false) []) := by
  have hjoin : ampJoinStk cVP.tm (haltList cVP.tm [cVP.outputAlphabet.invFun res]).stk
      (fun k => ampMkStk cVP.tm (fun _ => []) inS xR [] [] [] dS [] tS []
        (List.replicate y false) (List.replicate no false) [] (.inr k)) =
      ampMkStk cVP.tm (haltList cVP.tm [cVP.outputAlphabet.invFun res]).stk inS xR [] [] [] dS [] tS []
        (List.replicate y false) (List.replicate no false) [] := by
    funext s'; rcases s' with j | b
    · rfl
    · cases b <;> rfl
  have hclear : @Function.update _ _ cVP.tm.kDecidableEq
      (haltList cVP.tm [cVP.outputAlphabet.invFun res]).stk cVP.tm.k₁ [] = fun _ => [] := by
    funext s
    by_cases hs : s = cVP.tm.k₁
    · subst hs; simp [Function.update]
    · simp [Function.update, hs, haltList_stk_ne _ _ hs]
  have henc_res : List.map cVP.outputAlphabet.invFun (encodingBoolBool.encode res) =
      [cVP.outputAlphabet.invFun res] := rfl
  rw [henc_res]
  change some (TM2.stepAux (K := (ampTM p C cVP).K) (ampAuxStmt p C cVP .postV)
    (cVP.tm.initialState, none, false)
    (ampJoinStk cVP.tm (haltList cVP.tm [cVP.outputAlphabet.invFun res]).stk
      (fun k => ampMkStk cVP.tm (fun _ => []) inS xR [] [] [] dS [] tS []
        (List.replicate y false) (List.replicate no false) [] (.inr k)))) = _
  rw [hjoin]
  have hinv : ∀ b : Bool, cVP.outputAlphabet (cVP.outputAlphabet.invFun b) = b :=
    cVP.outputAlphabet.right_inv
  cases res
  · simp only [ampAuxStmt, TM2.stepAux, ampMkStk, haltList_stk_self, List.head?_cons,
      List.tail_cons, Option.map_some, hinv, upd_amp_inl, hclear,
      upd_amp_noStk, Bool.false_eq_true, ↓reduceIte, List.replicate_succ, ampCfg]
    rfl
  · simp only [ampAuxStmt, TM2.stepAux, ampMkStk, haltList_stk_self, List.head?_cons,
      List.tail_cons, Option.map_some, hinv, upd_amp_inl, hclear,
      upd_amp_yesStk, ↓reduceIte, List.replicate_succ, ampCfg]
    rfl

private lemma amp_run_mainLoop {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (x R : ℕ) :
    let d := p.eval (encodeNat x).length
    ∀ (rem done y no : ℕ) (ob : Option Bool),
      y + no = done →
      y = ((List.range done).filter (fun i => V (Nat.pair x ((R / (2 ^ d) ^ i) % 2 ^ d)))).length →
      ∃ (steps : ℕ) (y' no' : ℕ),
        steps ≤ rem * (4 * d + 2 * (encodeNat x).length + 8 +
          cVP.time.eval (2 * (encodeNat x).length + 1 + d)) + 1 ∧
        y' + no' = done + rem ∧
        y' = ((List.range (done + rem)).filter
          (fun i => V (Nat.pair x ((R / (2 ^ d) ^ i) % 2 ^ d)))).length ∧
        (flip bind (ampTM p C cVP).step)^[steps]
          (some (ampCfg p C cVP .mainLoop ob false (fun _ => [])
            ((encodeNat R).drop (d * done)) (encodeNat x).reverse [] [] []
            (List.replicate d false) [] (List.replicate rem false) []
            (List.replicate y false) (List.replicate no false) [])) =
          some (ampCfg p C cVP .cmpYesNo none false (fun _ => [])
            ((encodeNat R).drop (d * (done + rem))) (encodeNat x).reverse [] [] []
            (List.replicate d false) [] [] []
            (List.replicate y' false) (List.replicate no' false) []) := by
  intro d rem
  induction rem with
  | zero =>
    intro done y no ob hyno hy
    refine ⟨1, y, no, by simp, by omega, by simpa using hy, iterate_one ?_⟩
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_tStk, Nat.add_zero]
    rfl
  | succ rem ih =>
    intro done y no ob hyno hy
    let Rcur := (encodeNat R).drop (d * done)
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .mainLoop ob false (fun _ => [])
          Rcur (encodeNat x).reverse [] [] []
          (List.replicate d false) [] (List.replicate (rem + 1) false) []
          (List.replicate y false) (List.replicate no false) []) =
        some (ampCfg p C cVP .sliceBits (some false) false (fun _ => [])
          Rcur (encodeNat x).reverse [] [] []
          (List.replicate d false) [] (List.replicate rem false) []
          (List.replicate y false) (List.replicate no false) []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_tStk]
      rfl
    have h2 := amp_run_sliceBits p C cVP (encodeNat x).reverse (List.replicate rem false)
      (List.replicate y false) (List.replicate no false) d Rcur [] 0 (some false)
    simp only [List.replicate_zero, Nat.add_zero, List.append_nil] at h2
    have hdrop : Rcur.drop d = (encodeNat R).drop (d * (done + 1)) := by
      simp only [Rcur, List.drop_drop, Nat.mul_add, Nat.mul_one]
    rw [hdrop] at h2
    have h3 := amp_run_restoreD p C cVP ((encodeNat R).drop (d * (done + 1))) (encodeNat x).reverse
      (List.replicate rem false) (Rcur.take d).reverse (List.replicate y false) (List.replicate no false)
      0 d none
    simp only [List.replicate_zero, Nat.add_zero] at h3
    obtain ⟨s4, ob4, hs4, h4⟩ := amp_run_stripSlice p C cVP ((encodeNat R).drop (d * (done + 1)))
      (encodeNat x).reverse (List.replicate d false) (List.replicate rem false)
      (List.replicate y false) (List.replicate no false) (Rcur.take d).reverse none
    have hsk0 : singleK₀ cVP.tm [] = fun _ => [] := by
      funext s; dsimp only [singleK₀]; by_cases h : s = cVP.tm.k₀
      · subst h; simp
      · rw [Function.update_of_ne h]
    have h5 := amp_run_emitSlice p C cVP ((encodeNat R).drop (d * (done + 1)))
      (encodeNat x).reverse (List.replicate d false) (List.replicate rem false)
      (List.replicate y false) (List.replicate no false) (stripLeadingFalse (Rcur.take d).reverse) [] ob4
    rw [hsk0] at h5
    simp only [List.append_nil] at h5
    let r_i := (R / (2 ^ d) ^ done) % 2 ^ d
    have hr_val : bitsVal (Rcur.take d) = r_i := by
      rw [bitsVal_take, bitsVal_drop, bitsVal_encodeNat, pow_mul]
    have hslice_eq : ((stripLeadingFalse (Rcur.take d).reverse).map cVP.inputAlphabet.invFun).reverse =
        List.map cVP.inputAlphabet.invFun (encodeNat r_i) := by
      rw [← List.map_reverse]
      congr 1
      rw [← hr_val]
      exact canonicalBits_eq_encodeNat (Rcur.take d)
    rw [hslice_eq] at h5
    have h6 := amp_run_emitX p C cVP ((encodeNat R).drop (d * (done + 1)))
      (List.replicate d false) (List.replicate rem false)
      (List.replicate y false) (List.replicate no false)
      (encodeNat x).reverse []
      (cVP.inputAlphabet.invFun false :: List.map cVP.inputAlphabet.invFun (encodeNat r_i)) none
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h6
    have henc : encPush cVP.inputAlphabet.invFun (encodeNat x).reverse
        (cVP.inputAlphabet.invFun false :: List.map cVP.inputAlphabet.invFun (encodeNat r_i)) =
        List.map cVP.inputAlphabet.invFun (encodeNatPair (x, r_i)) :=
      encPush_reverse cVP.inputAlphabet.invFun (encodeNat x) (encodeNat r_i)
    rw [henc] at h6
    have h7 := amp_run_restoreX p C cVP ((encodeNat R).drop (d * (done + 1)))
      (List.replicate d false) (List.replicate rem false)
      (List.replicate y false) (List.replicate no false)
      (List.map cVP.inputAlphabet.invFun (encodeNatPair (x, r_i)))
      (encodeNat x) [] none
    simp only [List.append_nil] at h7
    have hrunV := cVP.outputsFun (x, r_i)
    have h8 := amp_iterate_lift p C cVP
      (fun k => ampMkStk cVP.tm (fun _ => []) ((encodeNat R).drop (d * (done + 1)))
        (encodeNat x).reverse [] [] [] (List.replicate d false) [] (List.replicate rem false) []
        (List.replicate y false) (List.replicate no false) [] (.inr k))
      hrunV.steps hrunV.evals_in_steps
    have h9 := iterate_one (amp_step_postV p C cVP ((encodeNat R).drop (d * (done + 1)))
      (encodeNat x).reverse (List.replicate d false) (List.replicate rem false)
      y no (V (Nat.pair x r_i)))
    have hiter1 := iterate_succ_of_step h1
      (iterate_trans (iterate_trans (iterate_trans (iterate_trans (iterate_trans
        (iterate_trans (iterate_trans h2 h3) h4) h5) h6) h7) h8) h9)
    let y1 := if V (Nat.pair x r_i) then y + 1 else y
    let no1 := if V (Nat.pair x r_i) then no else no + 1
    have hyno1 : y1 + no1 = done + 1 := by
      dsimp only [y1, no1]; cases V (Nat.pair x r_i) <;> simp <;> omega
    have hy1 : y1 = ((List.range (done + 1)).filter
        (fun i => V (Nat.pair x ((R / (2 ^ d) ^ i) % 2 ^ d)))).length := by
      rw [List.range_succ, List.filter_append, List.length_append, ← hy]
      dsimp only [y1, r_i]
      cases hV : V (Nat.pair x ((R / (2 ^ d) ^ done) % 2 ^ d)) <;> simp [hV]
    obtain ⟨srest, y', no', hsrest, hyno', hy', hrunRest⟩ :=
      ih (done + 1) y1 no1 none hyno1 hy1
    have hcomb := iterate_trans hiter1 hrunRest
    have hadd_eq : done + 1 + rem = done + (rem + 1) := by omega
    rw [hadd_eq] at hcomb hyno' hy'
    refine ⟨(((((((d + 1 + (d + 1)) + s4) +
        ((stripLeadingFalse (Rcur.take d).reverse).length + 1)) +
        ((encodeNat x).length + 1)) + ((encodeNat x).length + 1)) +
        hrunV.steps) + 1) + 1 + srest, y', no', ?_, hyno', hy', hcomb⟩
    have htake_le : (Rcur.take d).length ≤ d := List.length_take_le d Rcur
    have hstrip_le : (stripLeadingFalse (Rcur.take d).reverse).length ≤ d := by
      have := stripLeadingFalse_length_le (Rcur.take d).reverse
      simp only [List.length_reverse] at this
      omega
    have hr_len_le : (encodeNat r_i).length ≤ d := by
      apply length_encodeNat_le_of_lt_pow
      exact Nat.mod_lt _ (by positivity)
    have hV_le : hrunV.steps ≤ cVP.time.eval (2 * (encodeNat x).length + 1 + d) := by
      refine le_trans hrunV.steps_le_m ?_
      apply eval_mono_nat cVP.time
      simp only [length_encodeNatPair]
      omega
    have hs4_le : s4 ≤ d + 1 := by simp only [List.length_reverse] at hs4; omega
    have h1step : (((((((d + 1 + (d + 1)) + s4) +
        ((stripLeadingFalse (Rcur.take d).reverse).length + 1)) +
        ((encodeNat x).length + 1)) + ((encodeNat x).length + 1)) +
        hrunV.steps) + 1) + 1 ≤
        4 * d + 2 * (encodeNat x).length + 8 + cVP.time.eval (2 * (encodeNat x).length + 1 + d) := by
      omega
    have hmul : (rem + 1) * (4 * d + 2 * (encodeNat x).length + 8 +
        cVP.time.eval (2 * (encodeNat x).length + 1 + d)) =
        (4 * d + 2 * (encodeNat x).length + 8 +
          cVP.time.eval (2 * (encodeNat x).length + 1 + d)) +
        rem * (4 * d + 2 * (encodeNat x).length + 8 +
          cVP.time.eval (2 * (encodeNat x).length + 1 + d)) := by ring
    omega

private lemma amp_run_drainYes {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR dS noS : List Bool) (ans : Bool) (y : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[y + 1]
      (some (ampCfg p C cVP .drainYes ob ans (fun _ => [])
        inS xR [] [] [] dS [] [] [] (List.replicate y false) noS [])) =
      some (ampCfg p C cVP .drainNo none ans (fun _ => [])
        inS xR [] [] [] dS [] [] [] [] noS []) := by
  induction y generalizing ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_yesStk]
    rfl
  | succ y ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .drainYes ob ans (fun _ => [])
          inS xR [] [] [] dS [] [] [] (List.replicate (y + 1) false) noS []) =
        some (ampCfg p C cVP .drainYes (some false) ans (fun _ => [])
          inS xR [] [] [] dS [] [] [] (List.replicate y false) noS []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_yesStk]
      rfl
    exact iterate_succ_of_step h1 (ih (some false))

private lemma amp_run_drainNo {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR dS : List Bool) (ans : Bool) (no : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[no + 1]
      (some (ampCfg p C cVP .drainNo ob ans (fun _ => [])
        inS xR [] [] [] dS [] [] [] [] (List.replicate no false) [])) =
      some (ampCfg p C cVP .drainD none ans (fun _ => [])
        inS xR [] [] [] dS [] [] [] [] [] []) := by
  induction no generalizing ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_noStk]
    rfl
  | succ no ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .drainNo ob ans (fun _ => [])
          inS xR [] [] [] dS [] [] [] [] (List.replicate (no + 1) false) []) =
        some (ampCfg p C cVP .drainNo (some false) ans (fun _ => [])
          inS xR [] [] [] dS [] [] [] [] (List.replicate no false) []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_noStk]
      rfl
    exact iterate_succ_of_step h1 (ih (some false))

private lemma amp_run_drainD {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR : List Bool) (ans : Bool) (d : ℕ) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[d + 1]
      (some (ampCfg p C cVP .drainD ob ans (fun _ => [])
        inS xR [] [] [] (List.replicate d false) [] [] [] [] [] [])) =
      some (ampCfg p C cVP .drainX none ans (fun _ => [])
        inS xR [] [] [] [] [] [] [] [] [] []) := by
  induction d generalizing ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_amp_dStk]
    rfl
  | succ d ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .drainD ob ans (fun _ => [])
          inS xR [] [] [] (List.replicate (d + 1) false) [] [] [] [] [] []) =
        some (ampCfg p C cVP .drainD (some false) ans (fun _ => [])
          inS xR [] [] [] (List.replicate d false) [] [] [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        upd_amp_dStk]
      rfl
    exact iterate_succ_of_step h1 (ih (some false))

private lemma amp_run_drainX {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS : List Bool) (ans : Bool) (xR : List Bool) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[xR.length + 1]
      (some (ampCfg p C cVP .drainX ob ans (fun _ => [])
        inS xR [] [] [] [] [] [] [] [] [] [])) =
      some (ampCfg p C cVP .drainIn none ans (fun _ => [])
        inS [] [] [] [] [] [] [] [] [] [] []) := by
  induction xR generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_amp_xRev]
    rfl
  | cons b xs ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .drainX ob ans (fun _ => [])
          inS (b :: xs) [] [] [] [] [] [] [] [] [] []) =
        some (ampCfg p C cVP .drainX (some b) ans (fun _ => [])
          inS xs [] [] [] [] [] [] [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_amp_xRev]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step h1 (ih (some b))

private lemma amp_run_drainIn {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (ans : Bool) (inS : List Bool) (ob : Option Bool) :
    (flip bind (ampTM p C cVP).step)^[inS.length + 1]
      (some (ampCfg p C cVP .drainIn ob ans (fun _ => [])
        inS [] [] [] [] [] [] [] [] [] [] [])) =
      some (haltList (ampTM p C cVP) [ans]) := by
  induction inS generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_amp_in, upd_amp_outStk]
    congr 1
    dsimp only [haltList]
    congr 1
    funext s'
    rcases s' with j | b
    · rw [dif_neg (by simp)]; rfl
    · cases b <;> simp [ampMkStk]
  | cons b xs ih =>
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .drainIn ob ans (fun _ => [])
          (b :: xs) [] [] [] [] [] [] [] [] [] [] []) =
        some (ampCfg p C cVP .drainIn (some b) ans (fun _ => [])
          xs [] [] [] [] [] [] [] [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_amp_in]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step h1 (ih (some b))

private lemma amp_run_cmpYesNo {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2)))
    (inS xR dS : List Bool) :
    ∀ (y no : ℕ) (ob : Option Bool),
      ∃ steps, steps ≤ y + no + 3 ∧
        (flip bind (ampTM p C cVP).step)^[steps]
          (some (ampCfg p C cVP .cmpYesNo ob false (fun _ => [])
            inS xR [] [] [] dS [] [] [] (List.replicate y false) (List.replicate no false) [])) =
          some (ampCfg p C cVP .drainD none (decide (no < y)) (fun _ => [])
            inS xR [] [] [] dS [] [] [] [] [] []) := by
  intro y
  induction y with
  | zero =>
    intro no ob
    have h1 : (ampTM p C cVP).step
        (ampCfg p C cVP .cmpYesNo ob false (fun _ => [])
          inS xR [] [] [] dS [] [] [] [] (List.replicate no false) []) =
        some (ampCfg p C cVP .drainNo none false (fun _ => [])
          inS xR [] [] [] dS [] [] [] [] (List.replicate no false) []) := by
      simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_amp_yesStk]
      rfl
    have h2 := amp_run_drainNo p C cVP inS xR dS false no none
    refine ⟨(no + 1) + 1, by omega, ?_⟩
    simpa [Nat.not_lt_zero] using iterate_succ_of_step h1 h2
  | succ y ih =>
    intro no ob
    cases no with
    | zero =>
      have h1 : (ampTM p C cVP).step
          (ampCfg p C cVP .cmpYesNo ob false (fun _ => [])
            inS xR [] [] [] dS [] [] [] (List.replicate (y + 1) false) [] []) =
          some (ampCfg p C cVP .drainYes none true (fun _ => [])
            inS xR [] [] [] dS [] [] [] (List.replicate y false) [] []) := by
        simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
          List.replicate_succ, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
          Option.isSome_some, Option.isSome_none, Bool.cond_true, Bool.cond_false,
          upd_amp_yesStk, upd_amp_noStk]
        rfl
      have h2 := amp_run_drainYes p C cVP inS xR dS [] true y none
      have h3 := amp_run_drainNo p C cVP inS xR dS true 0 none
      simp only [List.replicate_zero] at h3
      refine ⟨((y + 1) + (0 + 1)) + 1, by omega, ?_⟩
      simpa [Nat.zero_lt_succ] using iterate_succ_of_step h1 (iterate_trans h2 h3)
    | succ no =>
      have h1 : (ampTM p C cVP).step
          (ampCfg p C cVP .cmpYesNo ob false (fun _ => [])
            inS xR [] [] [] dS [] [] [] (List.replicate (y + 1) false) (List.replicate (no + 1) false) []) =
          some (ampCfg p C cVP .cmpYesNo (some false) false (fun _ => [])
            inS xR [] [] [] dS [] [] [] (List.replicate y false) (List.replicate no false) []) := by
        simp only [FinTM2.step, TM2.step, ampTM, ampCfg, ampAuxStmt, TM2.stepAux, ampMkStk,
          List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
          upd_amp_yesStk, upd_amp_noStk]
        rfl
      obtain ⟨s, hs, hr⟩ := ih no (some false)
      refine ⟨s + 1, by omega, ?_⟩
      have hlt_iff : decide (no + 1 < y + 1) = decide (no < y) := by simp
      rw [hlt_iff]
      exact iterate_succ_of_step h1 hr

private noncomputable def ampTimePoly {V : ℕ → Bool} (p : Polynomial ℕ) (C : ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2))) :
    Polynomial ℕ :=
  (4 * Polynomial.X + 12) +
  Polynomial.C (p.natDegree + 1) * (p.comp (Polynomial.X + 1) * (3 * Polynomial.X + 3) + 2) +
  3 * p +
  Polynomial.C C * (p + 1) * (4 * p + 2 * Polynomial.X + 10 + cVP.time.comp (2 * Polynomial.X + 1 + p))

private noncomputable def ampLoopComp {V : ℕ → Bool} (p : Polynomial ℕ)
    (cVP : TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode (fun q : ℕ × ℕ => V (Nat.pair q.1 q.2))) :
    TM2ComputableInPolyTime encodeNatPair encodingBoolBool.encode
      (fun q : ℕ × ℕ => ampV p V (Nat.pair q.1 q.2)) where
  tm := ampTM p 16000 cVP
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := ampTimePoly p 16000 cVP
  outputsFun := fun ⟨x, R⟩ => evalsOfExists <| by
    let xs := encodeNat x
    let Rs := encodeNat R
    let n := xs.length
    let d := p.eval n
    let t := 16000 * (d + 1)
    let M := (encodeNatPair (x, R)).length
    have hM : M = 2 * n + 1 + Rs.length := length_encodeNatPair (x, R)
    have hmap_in : List.map (Equiv.refl Bool).invFun (encodeNatPair (x, R)) =
        encodeBitsWithEnd xs ++ Rs := by
      simp [encodeNatPair, xs, Rs]
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodingBoolBool.encode (ampV p V (Nat.pair x R))) =
        [ampV p V (Nat.pair x R)] := by
      simp [encodingBoolBool, encodeBool]
    have hinit : initList (ampTM p 16000 cVP) (List.map (Equiv.refl Bool).invFun (encodeNatPair (x, R))) =
        ampCfg p 16000 cVP .parseX none false (fun _ => [])
          (encodeBitsWithEnd xs ++ Rs) [] [] [] [] [] [] [] [] [] [] [] := by
      rw [hmap_in]
      simp only [initList, ampCfg]
      congr 1
      funext s'
      rcases s' with j | b
      · rw [dif_neg (by simp)]; rfl
      · cases b <;> simp [ampMkStk]
    rw [hinit]
    simp only [Option.map_some, hmap_out]
    have h1 := amp_run_parseX p 16000 cVP xs Rs [] 0 none
    simp only [List.append_nil, Nat.add_zero, List.replicate_zero] at h1
    obtain ⟨s2, ob2, hs2, h2⟩ := amp_run_horner p 16000 cVP Rs xs.reverse n (p.natDegree + 1) 0 (some false) (by omega)
    simp only [hornerVal, List.replicate_zero] at h2
    have h3 := amp_run_drainN p 16000 cVP Rs xs.reverse (List.replicate d false) n ob2
    have h4 := amp_run_buildT p 16000 cVP Rs xs.reverse d 0 16000 none
    simp only [List.replicate_zero, Nat.add_zero] at h4
    have ht_eq : d * 16000 + 16000 = t := by dsimp only [t]; ring
    rw [ht_eq] at h4
    have h5 := amp_run_restoreDAfterT p 16000 cVP Rs xs.reverse (List.replicate t false) 0 d none
    simp only [List.replicate_zero, Nat.add_zero] at h5
    obtain ⟨s6, y', no', hs6, hyno', hy', h6⟩ :=
      amp_run_mainLoop p 16000 cVP x R t 0 0 0 none rfl (by simp)
    simp only [Nat.mul_zero, List.drop_zero, Nat.zero_add, List.replicate_zero] at h6 hyno' hy'
    have h7_ans : decide (no' < y') = ampV p V (Nat.pair x R) := by
      simp only [ampV, Nat.unpair_pair, decide_eq_decide]
      change no' < y' ↔ t < 2 * ((List.range t).filter
        (fun i => V (Nat.pair x ((R / (2 ^ d) ^ i) % 2 ^ d)))).length
      rw [← hy']
      omega
    obtain ⟨s7, hs7, h7⟩ := amp_run_cmpYesNo p 16000 cVP (Rs.drop (d * t)) xs.reverse
      (List.replicate d false) y' no' none
    rw [h7_ans] at h7
    have h8 := amp_run_drainD p 16000 cVP (Rs.drop (d * t)) xs.reverse (ampV p V (Nat.pair x R)) d none
    have h9 := amp_run_drainX p 16000 cVP (Rs.drop (d * t)) (ampV p V (Nat.pair x R)) xs.reverse none
    simp only [List.length_reverse] at h9
    have h10 := amp_run_drainIn p 16000 cVP (ampV p V (Nat.pair x R)) (Rs.drop (d * t)) none
    have hall := iterate_trans
      (iterate_trans (iterate_trans (iterate_trans (iterate_trans
        (iterate_trans (iterate_trans (iterate_trans (iterate_trans h1 h2) h3) h4) h5) h6) h7) h8) h9) h10
    refine ⟨((((((((n + 1 + s2) + (n + 1)) + (d + 1)) + (d + 1)) + s6) + s7) + (d + 1)) +
      (n + 1)) + ((Rs.drop (d * t)).length + 1), ?_, hall⟩
    have hM_eq : (encodeNatPair (x, R)).length = M := rfl
    rw [hM_eq]
    have hn_le : n ≤ M := by omega
    have hRs_le : (Rs.drop (d * t)).length ≤ M := by
      rw [List.length_drop]
      omega
    have hd_le : d ≤ p.eval M := eval_mono_nat p hn_le
    have hps_le : p.eval (n + 1) ≤ (p.comp (Polynomial.X + 1)).eval M := by
      rw [Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact eval_mono_nat p (by omega)
    have hV_le : cVP.time.eval (2 * n + 1 + d) ≤
        (cVP.time.comp (2 * Polynomial.X + 1 + p)).eval M := by
      rw [Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      exact eval_mono_nat cVP.time (by omega)
    have ht_le : t ≤ 16000 * (p.eval M + 1) := by dsimp only [t]; omega
    have hs2_le : s2 ≤ (p.natDegree + 1) * ((p.comp (Polynomial.X + 1)).eval M * (3 * M + 3) + 2) := by
      refine le_trans hs2 ?_
      apply Nat.mul_le_mul_left
      exact Nat.add_le_add_right (Nat.mul_le_mul hps_le (by omega)) 2
    have hs67_le : s6 + s7 ≤ 16000 * (p.eval M + 1) *
        (4 * p.eval M + 2 * M + 10 + (cVP.time.comp (2 * Polynomial.X + 1 + p)).eval M) + 4 := by
      have hbody : 4 * d + 2 * n + 8 + cVP.time.eval (2 * n + 1 + d) ≤
          4 * p.eval M + 2 * M + 8 + (cVP.time.comp (2 * Polynomial.X + 1 + p)).eval M := by omega
      have hs6' : s6 ≤ 16000 * (p.eval M + 1) *
          (4 * p.eval M + 2 * M + 8 + (cVP.time.comp (2 * Polynomial.X + 1 + p)).eval M) + 1 := by
        refine le_trans hs6 ?_
        exact Nat.add_le_add_right (Nat.mul_le_mul ht_le hbody) 1
      have hs7' : s7 ≤ 16000 * (p.eval M + 1) + 3 := by omega
      have hmul_split : 16000 * (p.eval M + 1) *
          (4 * p.eval M + 2 * M + 10 + (cVP.time.comp (2 * Polynomial.X + 1 + p)).eval M) =
          16000 * (p.eval M + 1) *
            (4 * p.eval M + 2 * M + 8 + (cVP.time.comp (2 * Polynomial.X + 1 + p)).eval M) +
          2 * (16000 * (p.eval M + 1)) := by ring
      omega
    have hpoly : (ampTimePoly p 16000 cVP).eval M =
        (4 * M + 12) +
        (p.natDegree + 1) * ((p.comp (Polynomial.X + 1)).eval M * (3 * M + 3) + 2) +
        3 * p.eval M +
        16000 * (p.eval M + 1) *
          (4 * p.eval M + 2 * M + 10 + (cVP.time.comp (2 * Polynomial.X + 1 + p)).eval M) := by
      simp [ampTimePoly]
    rw [hpoly]
    omega

end OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof

/-! ### Section 7: Final Assembly -/

theorem OMA.solution : OMA.R_opg_p_vs_bpp_R1_H2_R1.H1 := by
  intro p V ⟨cV⟩
  refine ⟨OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.ampPoly p, OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.ampV p V, ?_,
    fun x => OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.ampV_error_bounds p V x⟩
  have hneV : Nonempty (cV.tm.Γ cV.tm.k₀) := ⟨cV.inputAlphabet.invFun false⟩
  let cVP := OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.tmComp
    OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.pairComp cV hneV (2 * Polynomial.X) (fun ⟨a, b⟩ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, encodingNatBool]
      have h1 := OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.length_encodeNat_pair_le a b
      have h2 := OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.length_encodeNatPair (a, b)
      dsimp only at h2
      omega)
  let cAmpPair := OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.ampLoopComp p cVP
  have hneAmp : Nonempty (cAmpPair.tm.Γ cAmpPair.tm.k₀) := ⟨false⟩
  let cV' := OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.tmComp
    OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.unpairComp cAmpPair hneAmp (3 * Polynomial.X + 1) (fun w => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one, encodingNatBool]
      have h1 : (encodeNat w.unpair.1).length ≤ (encodeNat w).length :=
        OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono (Nat.unpair_left_le w)
      have h2 : (encodeNat w.unpair.2).length ≤ (encodeNat w).length :=
        OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono (Nat.unpair_right_le w)
      have h3 := OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.length_encodeNatPair w.unpair
      omega)
  have hfn : (fun q : ℕ × ℕ => OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.ampV p V (Nat.pair q.1 q.2)) ∘ Nat.unpair =
      OMA.R_opg_p_vs_bpp_R1_H2_R1.H1Proof.ampV p V := by
    funext w
    simp
  rw [hfn] at cV'
  exact ⟨cV'⟩
