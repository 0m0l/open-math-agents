import OMAStatements.S_mo_144020
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_144020

namespace OMA.P_mo_144020

section KoszulSigns

lemma koszulSign_mul_self {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i s * koszulSign i s = 1 := by
  simp only [koszulSign, ← pow_add, ← two_mul, pow_mul]
  have h : (-1 : ℤ) ^ 2 = 1 := rfl
  rw [h, one_pow]

lemma koszulSign_erase_self {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i (s.erase i) = koszulSign i s := by
  simp only [koszulSign]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase, and_congr_left_iff]
  intro hki
  exact ⟨fun h => h.2, fun hk => ⟨ne_of_lt hki, hk⟩⟩

lemma koszulSign_insert_self {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i (insert i s) = koszulSign i s := by
  simp only [koszulSign]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert, and_congr_left_iff]
  intro hki
  exact ⟨fun h => h.elim (fun h' => absurd (h' ▸ hki) (lt_irrefl i)) id, Or.inr⟩

lemma koszulSign_insert_of_lt {c : ℕ} {i j : Fin c} {s : Finset (Fin c)}
    (hi : i ∉ s) (hij : i < j) :
    koszulSign j (insert i s) = - koszulSign j s := by
  simp only [koszulSign]
  have hflt : (insert i s).filter (· < j) = insert i (s.filter (· < j)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hk, hkj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hk, hkj⟩
    · rintro (rfl | ⟨hk, hkj⟩)
      · exact ⟨Or.inl rfl, hij⟩
      · exact ⟨Or.inr hk, hkj⟩
  have hnot : i ∉ s.filter (· < j) := fun h => hi (Finset.mem_filter.mp h).1
  rw [hflt, Finset.card_insert_of_notMem hnot, pow_succ]
  ring

lemma koszulSign_insert_of_gt {c : ℕ} {i j : Fin c} {s : Finset (Fin c)}
    (hij : j < i) :
    koszulSign j (insert i s) = koszulSign j s := by
  simp only [koszulSign]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert, and_congr_left_iff]
  intro hkj
  exact ⟨fun h => h.elim (fun h' => absurd (h' ▸ hkj) (not_lt_of_gt hij)) id, Or.inr⟩

lemma koszulSign_erase_of_lt {c : ℕ} {i j : Fin c} {s : Finset (Fin c)}
    (hj : j ∈ s) (hji : j < i) :
    koszulSign i (s.erase j) = - koszulSign i s := by
  simp only [koszulSign]
  have hflt : s.filter (· < i) = insert j ((s.erase j).filter (· < i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hk, hki⟩
      by_cases hkj : k = j
      · exact Or.inl hkj
      · exact Or.inr ⟨⟨hkj, hk⟩, hki⟩
    · rintro (rfl | ⟨⟨_, hk⟩, hki⟩)
      · exact ⟨hj, hji⟩
      · exact ⟨hk, hki⟩
  have hnot : j ∉ (s.erase j).filter (· < i) := by
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
      not_false_eq_true]
  rw [hflt, Finset.card_insert_of_notMem hnot, pow_succ]
  ring

lemma koszulSign_erase_of_gt {c : ℕ} {i j : Fin c} {s : Finset (Fin c)}
    (hij : i < j) :
    koszulSign i (s.erase j) = koszulSign i s := by
  simp only [koszulSign]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase, and_congr_left_iff]
  intro hki
  exact ⟨fun h => h.2, fun hk => ⟨ne_of_lt (lt_trans hki hij), hk⟩⟩

lemma koszulSign_eq_one_of_forall_le {c : ℕ} {i : Fin c} {s : Finset (Fin c)}
    (h : ∀ j ∈ s, i ≤ j) :
    koszulSign i s = 1 := by
  simp only [koszulSign]
  have hflt : s.filter (· < i) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hk
    exact not_lt_of_ge (h k hk)
  rw [hflt, Finset.card_empty, pow_zero]

end KoszulSigns

section KoszulOperators

lemma zsmul_smul_comm {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (z : ℤ) (r : D) (m : M) :
    z • (r • m) = r • (z • m) :=
  ((DistribMulAction.toAddMonoidHom M r).map_zsmul z m).symm

lemma koszulContr_add {c : ℕ} {M : Type*} [AddCommGroup M]
    (i : Fin c) (ω₁ ω₂ : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (fun s' => ω₁ s' + ω₂ s') s =
      koszulContr i ω₁ s + koszulContr i ω₂ s := by
  by_cases hi : i ∈ s
  · simp [koszulContr, hi]
  · simp [koszulContr, hi, smul_add]

lemma koszulContr_sum {c : ℕ} {M ι : Type*} [AddCommGroup M]
    (i : Fin c) (t : Finset ι) (f : ι → KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (fun s' => ∑ a ∈ t, f a s') s =
      ∑ a ∈ t, koszulContr i (f a) s := by
  by_cases hi : i ∈ s
  · simp [koszulContr, hi]
  · simp [koszulContr, hi, Finset.smul_sum]

lemma koszulContr_smul_left {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (i : Fin c) (r : D) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (fun s' => r • ω s') s = r • koszulContr i ω s := by
  by_cases hi : i ∈ s
  · simp [koszulContr, hi]
  · simp [koszulContr, hi, zsmul_smul_comm]

lemma koszulWedge_add {c : ℕ} {M : Type*} [AddCommGroup M]
    (i : Fin c) (ω₁ ω₂ : KoszulChain c M) (s : Finset (Fin c)) :
    koszulWedge i (fun s' => ω₁ s' + ω₂ s') s =
      koszulWedge i ω₁ s + koszulWedge i ω₂ s := by
  by_cases hi : i ∈ s
  · simp [koszulWedge, hi, smul_add]
  · simp [koszulWedge, hi]

lemma koszulWedge_sum {c : ℕ} {M ι : Type*} [AddCommGroup M]
    (i : Fin c) (t : Finset ι) (f : ι → KoszulChain c M) (s : Finset (Fin c)) :
    koszulWedge i (fun s' => ∑ a ∈ t, f a s') s =
      ∑ a ∈ t, koszulWedge i (f a) s := by
  by_cases hi : i ∈ s
  · simp [koszulWedge, hi, Finset.smul_sum]
  · simp [koszulWedge, hi]

lemma koszulWedge_smul_left {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (i : Fin c) (r : D) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulWedge i (fun s' => r • ω s') s = r • koszulWedge i ω s := by
  by_cases hi : i ∈ s
  · simp [koszulWedge, hi, zsmul_smul_comm]
  · simp [koszulWedge, hi]

lemma koszulContr_sum_fun {c : ℕ} {M ι : Type*} [AddCommGroup M]
    (i : Fin c) (t : Finset ι) (f : ι → KoszulChain c M) :
    koszulContr i (fun s' => ∑ a ∈ t, f a s') =
      fun s' => ∑ a ∈ t, koszulContr i (f a) s' :=
  funext fun s' => koszulContr_sum i t f s'

lemma koszulContr_smul_left_fun {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (i : Fin c) (r : D) (ω : KoszulChain c M) :
    koszulContr i (fun s' => r • ω s') = fun s' => r • koszulContr i ω s' :=
  funext fun s' => koszulContr_smul_left i r ω s'

lemma koszulWedge_smul_left_fun {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (i : Fin c) (r : D) (ω : KoszulChain c M) :
    koszulWedge i (fun s' => r • ω s') = fun s' => r • koszulWedge i ω s' :=
  funext fun s' => koszulWedge_smul_left i r ω s'

lemma koszulContr_self {c : ℕ} {M : Type*} [AddCommGroup M]
    (i : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulContr i ω) s = 0 := by
  by_cases hi : i ∈ s
  · simp [koszulContr, hi]
  · simp [koszulContr, hi]

lemma koszulContr_add_comm {c : ℕ} {M : Type*} [AddCommGroup M]
    (i j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulContr j ω) s + koszulContr j (koszulContr i ω) s = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [koszulContr_self, add_zero]
  · by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp [koszulContr, hi, hj]
      · have hi' : i ∈ insert j s := Finset.mem_insert_of_mem hi
        simp [koszulContr, hi, hj, hi']
    · by_cases hj : j ∈ s
      · have hj' : j ∈ insert i s := Finset.mem_insert_of_mem hj
        simp [koszulContr, hi, hj, hj']
      · have hi' : i ∉ insert j s := by
          simp [Finset.mem_insert, hij, hi]
        have hj' : j ∉ insert i s := by
          simp [Finset.mem_insert, Ne.symm hij, hj]
        simp only [koszulContr, hi, hj, hi', hj', ↓reduceIte]
        rw [smul_smul, smul_smul, Finset.insert_comm j i s, ← add_smul]
        rcases lt_trichotomy i j with hlt | heq | hgt
        · rw [koszulSign_insert_of_lt hi hlt, koszulSign_insert_of_gt hlt]
          have hsgn : koszulSign i s * (-koszulSign j s) + koszulSign j s * koszulSign i s = 0 := by
            ring
          rw [hsgn, zero_smul]
        · exact absurd heq hij
        · rw [koszulSign_insert_of_gt hgt, koszulSign_insert_of_lt hj hgt]
          have hsgn : koszulSign i s * koszulSign j s + koszulSign j s * (-koszulSign i s) = 0 := by
            ring
          rw [hsgn, zero_smul]

lemma koszulContr_koszulWedge {c : ℕ} {M : Type*} [AddCommGroup M]
    (i j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulWedge j ω) s + koszulWedge j (koszulContr i ω) s =
      if i = j then ω s else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hi : i ∈ s
    · simp only [koszulContr, koszulWedge, hi, ↓reduceIte, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, Finset.insert_erase hi, zero_add]
      rw [smul_smul, koszulSign_erase_self, koszulSign_mul_self, one_smul]
    · simp only [koszulContr, koszulWedge, hi, ↓reduceIte, Finset.mem_insert, true_or,
        Finset.erase_insert hi, add_zero]
      rw [smul_smul, koszulSign_insert_self, koszulSign_mul_self, one_smul]
  · simp only [hij, ↓reduceIte]
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
        simp [koszulContr, koszulWedge, hi, hj, hi']
      · simp [koszulContr, koszulWedge, hi, hj]
    · by_cases hj : j ∈ s
      · have hj' : j ∈ insert i s := Finset.mem_insert_of_mem hj
        have hi'' : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
        simp only [koszulContr, koszulWedge, hi, hj, hj', hi'', ↓reduceIte]
        have heq : (insert i s).erase j = insert i (s.erase j) := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hkj, rfl | hk⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hkj, hk⟩
          · rintro (rfl | ⟨hkj, hk⟩)
            · exact ⟨hij, Or.inl rfl⟩
            · exact ⟨hkj, Or.inr hk⟩
        rw [heq, smul_smul, smul_smul, ← add_smul]
        rcases lt_trichotomy i j with hlt | heq' | hgt
        · rw [koszulSign_insert_of_lt hi hlt, koszulSign_erase_of_gt hlt]
          have hsgn : koszulSign i s * (-koszulSign j s) + koszulSign j s * koszulSign i s = 0 := by
            ring
          rw [hsgn, zero_smul]
        · exact absurd heq' hij
        · rw [koszulSign_insert_of_gt hgt, koszulSign_erase_of_lt hj hgt]
          have hsgn : koszulSign i s * koszulSign j s + koszulSign j s * (-koszulSign i s) = 0 := by
            ring
          rw [hsgn, zero_smul]
      · have hj' : j ∉ insert i s := by
          simp [Finset.mem_insert, Ne.symm hij, hj]
        simp [koszulContr, koszulWedge, hi, hj, hj']

end KoszulOperators

section Pillar1

lemma koszulDiff_comp_self {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (x : Fin c → D) (hx : ∀ i j : Fin c, x i * x j = x j * x i) (ω : KoszulChain c M) :
    koszulDiff x (koszulDiff x ω) = 0 := by
  funext s
  have hdiff : koszulDiff x ω = fun s' => ∑ j : Fin c, x j • koszulContr j ω s' := rfl
  simp only [koszulDiff, Pi.zero_apply]
  rw [hdiff]
  have hexpand : ∀ i : Fin c,
      x i • koszulContr i (fun s' => ∑ j : Fin c, x j • koszulContr j ω s') s =
        ∑ j : Fin c, (x i * x j) • koszulContr i (koszulContr j ω) s := by
    intro i
    rw [koszulContr_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [koszulContr_smul_left, smul_smul]
  rw [Finset.sum_congr rfl fun i _ => hexpand i]
  let f : Fin c → Fin c → M := fun i j => (x i * x j) • koszulContr i (koszulContr j ω) s
  change ∑ i : Fin c, ∑ j : Fin c, f i j = 0
  have hdiag : ∀ i : Fin c, f i i = 0 := fun i => by
    simp [f, koszulContr_self]
  have hpair : ∀ i j : Fin c, f i j + f j i = 0 := fun i j => by
    dsimp [f]
    rw [hx j i, ← smul_add, koszulContr_add_comm, smul_zero]
  have hsplit : ∀ i j : Fin c,
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag i]
    · simp [h, not_lt_of_gt h]
  calc
    ∑ i : Fin c, ∑ j : Fin c, f i j
      = ∑ i : Fin c, ∑ j : Fin c,
          ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i : Fin c, ∑ j : Fin c, (if i < j then f i j else 0)) +
          (∑ i : Fin c, ∑ j : Fin c, (if j < i then f i j else 0)) := by
        simp [Finset.sum_add_distrib]
    _ = (∑ i : Fin c, ∑ j : Fin c, (if i < j then f i j else 0)) +
          (∑ j : Fin c, ∑ i : Fin c, (if j < i then f i j else 0)) := by
        congr 1
        exact Finset.sum_comm
    _ = ∑ i : Fin c, ∑ j : Fin c,
          ((if i < j then f i j else 0) + (if i < j then f j i else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i < j
        · simp [hij, hpair i j]
        · simp [hij]

lemma koszulDiff_isHomog {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (x : Fin c → D) (q : ℕ) (ω : KoszulChain c M) (hω : IsHomog (q + 1) ω) :
    IsHomog q (koszulDiff x ω) := by
  intro s hs
  simp only [koszulDiff]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [koszulContr, hi]
  · have hcard : (insert i s).card ≠ q + 1 := by
      rw [Finset.card_insert_of_notMem hi]
      omega
    simp [koszulContr, hi, hω (insert i s) hcard]

lemma koszulDiff_wedge_homotopy {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (x : Fin c → D) (j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulDiff x (koszulWedge j ω) s + koszulWedge j (koszulDiff x ω) s = x j • ω s := by
  have hdiff : koszulDiff x ω = fun s' => ∑ i : Fin c, x i • koszulContr i ω s' := rfl
  simp only [koszulDiff]
  rw [hdiff, koszulWedge_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin c,
      x i • koszulContr i (koszulWedge j ω) s +
        koszulWedge j (fun s' => x i • koszulContr i ω s') s =
      if i = j then x j • ω s else 0 := by
    intro i
    rw [koszulWedge_smul_left, ← smul_add, koszulContr_koszulWedge]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  calc
    ∑ i : Fin c,
        (x i • koszulContr i (koszulWedge j ω) s +
          koszulWedge j (fun s' => x i • koszulContr i ω s') s)
      = ∑ i : Fin c, (if i = j then x j • ω s else 0) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = x j • ω s := by simp

lemma koszulLieLift_isHomog {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (θ : D) (A : Fin c → Fin c → D) (q : ℕ) (ω : KoszulChain c M) (hω : IsHomog q ω) :
    IsHomog q (koszulLieLift θ A ω) := by
  intro s hs
  simp only [koszulLieLift, hω s hs, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ s
  · by_cases hj : j ∈ s.erase k
    · simp [koszulWedge, koszulContr, hk, hj]
    · have hcard : (insert j (s.erase k)).card ≠ q := by
        rw [Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hk]
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨k, hk⟩
        omega
      simp [koszulWedge, koszulContr, hk, hj, hω _ hcard]
  · simp [koszulWedge, hk]

lemma koszulDiff_koszulLieLift {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (x : Fin c → D) (θ : D) (A : Fin c → Fin c → D)
    (hcomm : ∀ j : Fin c, θ * x j - x j * θ = ∑ k : Fin c, x k * A j k)
    (hA : ∀ i j k : Fin c, x i * A j k = A j k * x i)
    (ω : KoszulChain c M) :
    koszulDiff x (koszulLieLift θ A ω) = koszulLieLift θ A (koszulDiff x ω) := by
  funext s
  have hL : koszulDiff x (koszulLieLift θ A ω) s =
      (∑ i : Fin c, (x i * θ) • koszulContr i ω s) +
        ∑ i : Fin c, ∑ j : Fin c, ∑ k : Fin c,
          (x i * A j k) • koszulContr i (koszulWedge k (koszulContr j ω)) s := by
    have hlie : koszulLieLift θ A ω = fun s' => θ • ω s' +
        ∑ j : Fin c, ∑ k : Fin c, A j k • koszulWedge k (koszulContr j ω) s' := rfl
    simp only [koszulDiff]
    rw [hlie]
    have h1 : ∀ i : Fin c,
        x i • koszulContr i
            (fun s' => θ • ω s' +
              ∑ j : Fin c, ∑ k : Fin c, A j k • koszulWedge k (koszulContr j ω) s') s =
          (x i * θ) • koszulContr i ω s +
            ∑ j : Fin c, ∑ k : Fin c,
              (x i * A j k) • koszulContr i (koszulWedge k (koszulContr j ω)) s := by
      intro i
      rw [koszulContr_add, koszulContr_smul_left, koszulContr_sum, smul_add, smul_smul,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [koszulContr_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [koszulContr_smul_left, smul_smul]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
  have hR : koszulLieLift θ A (koszulDiff x ω) s =
      (∑ i : Fin c, (θ * x i) • koszulContr i ω s) +
        ∑ j : Fin c, ∑ k : Fin c, ∑ i : Fin c,
          (A j k * x i) • koszulWedge k (koszulContr j (koszulContr i ω)) s := by
    have hdiff : koszulDiff x ω = fun s' => ∑ i : Fin c, x i • koszulContr i ω s' := rfl
    simp only [koszulLieLift]
    rw [hdiff, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [koszulContr_sum_fun, koszulWedge_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [koszulContr_smul_left_fun, koszulWedge_smul_left, smul_smul]
  have hθ : ∑ i : Fin c, (θ * x i) • koszulContr i ω s =
      (∑ i : Fin c, (x i * θ) • koszulContr i ω s) +
        ∑ i : Fin c, ∑ k : Fin c, (x k * A i k) • koszulContr i ω s := by
    have hsplit : ∀ i : Fin c,
        (θ * x i) • koszulContr i ω s =
          (x i * θ) • koszulContr i ω s +
            ∑ k : Fin c, (x k * A i k) • koszulContr i ω s := by
      intro i
      have hmul : θ * x i = x i * θ + ∑ k : Fin c, x k * A i k := by
        rw [← hcomm i]
        abel
      rw [hmul, add_smul, Finset.sum_smul]
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hCW : ∀ i j k : Fin c,
      koszulContr i (koszulWedge k (koszulContr j ω)) s =
        (if i = k then koszulContr j ω s else 0) +
          koszulWedge k (koszulContr j (koszulContr i ω)) s := by
    intro i j k
    have h1 := koszulContr_koszulWedge i k (koszulContr j ω) s
    have h2 : koszulWedge k (koszulContr i (koszulContr j ω)) s +
        koszulWedge k (koszulContr j (koszulContr i ω)) s = 0 := by
      rw [← koszulWedge_add]
      have hz : (fun s' => koszulContr i (koszulContr j ω) s' +
          koszulContr j (koszulContr i ω) s') = 0 := by
        funext s'
        exact koszulContr_add_comm i j ω s'
      rw [hz]
      simp [koszulWedge]
    have h3 : koszulContr i (koszulWedge k (koszulContr j ω)) s -
        koszulWedge k (koszulContr j (koszulContr i ω)) s =
        if i = k then koszulContr j ω s else 0 := by
      rw [← h1]
      have h4 : koszulWedge k (koszulContr i (koszulContr j ω)) s =
          - koszulWedge k (koszulContr j (koszulContr i ω)) s :=
        eq_neg_of_add_eq_zero_left h2
      rw [h4]
      abel
    exact eq_add_of_sub_eq h3
  have hL_CW : ∑ i : Fin c, ∑ j : Fin c, ∑ k : Fin c,
        (x i * A j k) • koszulContr i (koszulWedge k (koszulContr j ω)) s =
      (∑ i : Fin c, ∑ k : Fin c, (x k * A i k) • koszulContr i ω s) +
        ∑ j : Fin c, ∑ k : Fin c, ∑ i : Fin c,
          (A j k * x i) • koszulWedge k (koszulContr j (koszulContr i ω)) s := by
    have hterm : ∀ i j k : Fin c,
        (x i * A j k) • koszulContr i (koszulWedge k (koszulContr j ω)) s =
          (if i = k then (x k * A j k) • koszulContr j ω s else 0) +
            (A j k * x i) • koszulWedge k (koszulContr j (koszulContr i ω)) s := by
      intro i j k
      rw [hCW i j k, smul_add, hA i j k]
      congr 1
      by_cases hik : i = k
      · subst hik; simp [hA]
      · simp [hik]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hL, hR, hθ, hL_CW]
  abel

lemma koszulLieLift_leibniz {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (θ : D) (A : Fin c → Fin c → D) (f : D) (ω : KoszulChain c M) (s : Finset (Fin c))
    (hf : ∀ j k : Fin c, A j k * f = f * A j k) :
    koszulLieLift θ A (koszulMap (fun m => f • m) ω) s =
      f • koszulLieLift θ A ω s + (θ * f - f * θ) • ω s := by
  have hmap : koszulMap (fun m => f • m) ω = fun s' => f • ω s' := rfl
  simp only [koszulLieLift]
  rw [hmap]
  have hterm : ∀ j k : Fin c,
      A j k • koszulWedge k (koszulContr j (fun s' => f • ω s')) s =
        f • (A j k • koszulWedge k (koszulContr j ω) s) := by
    intro j k
    rw [koszulContr_smul_left_fun, koszulWedge_smul_left, smul_smul, smul_smul, hf j k]
  have hsum_eq : ∑ j : Fin c, ∑ k : Fin c,
        A j k • koszulWedge k (koszulContr j (fun s' => f • ω s')) s =
      f • ∑ j : Fin c, ∑ k : Fin c, A j k • koszulWedge k (koszulContr j ω) s := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => hterm j k
  rw [hsum_eq, smul_add]
  have hθ : θ • (f • ω s) = f • (θ • ω s) + (θ * f - f * θ) • ω s := by
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    abel
  rw [hθ]
  abel

lemma koszulLieLift_scaling {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (θ : D) (A : Fin c → Fin c → D) (f : D) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulLieLift (f * θ) (fun j k => f * A j k) ω s = f • koszulLieLift θ A ω s := by
  simp only [koszulLieLift, smul_add, Finset.smul_sum, smul_smul]

lemma koszulDiff_nullHomotopy {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (x ξ : Fin c → D) (B : Fin c → Fin c → D)
    (hB : ∀ j k : Fin c, ξ k * x j - x j * ξ k = B j k)
    (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulDiff x (koszulNullHomotopy ξ ω) s +
      koszulNullHomotopy ξ (koszulDiff x ω) s =
    koszulLieLift (∑ k : Fin c, x k * ξ k) B ω s := by
  have hL1 : koszulDiff x (koszulNullHomotopy ξ ω) s =
      ∑ j : Fin c, ∑ k : Fin c, (x j * ξ k) • koszulContr j (koszulWedge k ω) s := by
    have hnull : koszulNullHomotopy ξ ω =
        fun s' => ∑ k : Fin c, ξ k • koszulWedge k ω s' := by
      funext s'
      simp only [koszulNullHomotopy]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmap : koszulMap (fun m => ξ k • m) ω = fun s'' => ξ k • ω s'' := rfl
      rw [hmap, koszulWedge_smul_left]
    simp only [koszulDiff]
    rw [hnull]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [koszulContr_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [koszulContr_smul_left, smul_smul]
  have hL2 : koszulNullHomotopy ξ (koszulDiff x ω) s =
      ∑ j : Fin c, ∑ k : Fin c, (ξ k * x j) • koszulWedge k (koszulContr j ω) s := by
    simp only [koszulNullHomotopy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmap : koszulMap (fun m => ξ k • m) (koszulDiff x ω) =
        fun s' => ∑ j : Fin c, (ξ k * x j) • koszulContr j ω s' := by
      funext s'
      simp only [koszulMap, koszulDiff, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
    rw [hmap, koszulWedge_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [koszulWedge_smul_left]
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  have hpair : ∀ j k : Fin c,
      (x j * ξ k) • koszulContr j (koszulWedge k ω) s +
        (ξ k * x j) • koszulWedge k (koszulContr j ω) s =
      (if k = j then (x j * ξ j) • ω s else 0) +
        B j k • koszulWedge k (koszulContr j ω) s := by
    intro j k
    have hmul : ξ k * x j = x j * ξ k + B j k := by
      rw [← hB j k]
      abel
    rw [hmul, add_smul]
    have hsum : (x j * ξ k) • koszulContr j (koszulWedge k ω) s +
          (x j * ξ k) • koszulWedge k (koszulContr j ω) s =
        if k = j then (x j * ξ j) • ω s else 0 := by
      rw [← smul_add, koszulContr_koszulWedge]
      by_cases hjk : k = j
      · subst hjk; simp
      · have hne : j ≠ k := Ne.symm hjk
        simp [hjk, hne]
    calc
      (x j * ξ k) • koszulContr j (koszulWedge k ω) s +
          ((x j * ξ k) • koszulWedge k (koszulContr j ω) s +
            B j k • koszulWedge k (koszulContr j ω) s)
        = ((x j * ξ k) • koszulContr j (koszulWedge k ω) s +
            (x j * ξ k) • koszulWedge k (koszulContr j ω) s) +
            B j k • koszulWedge k (koszulContr j ω) s := by abel
      _ = (if k = j then (x j * ξ j) • ω s else 0) +
            B j k • koszulWedge k (koszulContr j ω) s := by rw [hsum]
  have hcomb : ∑ j : Fin c,
        (∑ k : Fin c, (x j * ξ k) • koszulContr j (koszulWedge k ω) s +
          ∑ k : Fin c, (ξ k * x j) • koszulWedge k (koszulContr j ω) s) =
      ∑ j : Fin c, ∑ k : Fin c,
        ((if k = j then (x j * ξ j) • ω s else 0) +
          B j k • koszulWedge k (koszulContr j ω) s) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hpair j k
  rw [hcomb]
  simp_rw [Finset.sum_add_distrib]
  simp only [koszulLieLift, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

end Pillar1

section Pillar2PBW

lemma update_sub_add_one {c : ℕ} (β : Fin c → ℕ) (i : Fin c) (hi : 0 < β i) :
    Function.update (Function.update β i (β i - 1)) i (Function.update β i (β i - 1) i + 1) = β := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self]
    omega
  · simp [Function.update_of_ne hk]

lemma update_add_sub_one {c : ℕ} (β : Fin c → ℕ) (i : Fin c) :
    Function.update (Function.update β i (β i + 1)) i (β i + 1 - 1) = β := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self]
    omega
  · simp [Function.update_of_ne hk]

lemma exists_min_pos {c : ℕ} (β : Fin c → ℕ) (h : ∃ i : Fin c, 0 < β i) :
    ∃ i₀ : Fin c, 0 < β i₀ ∧ ∀ j : Fin c, j < i₀ → β j = 0 := by
  let t : Finset (Fin c) := Finset.univ.filter (fun i => 0 < β i)
  have ht : t.Nonempty := by
    rcases h with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨t.min' ht, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem t ht)).2
  · intro j hj
    by_contra hne
    have hpos : 0 < β j := Nat.pos_of_ne_zero hne
    have hjmem : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
    exact not_le_of_gt hj (Finset.min'_le t j hjmem)

lemma pbwHomotopy_diff_eq {c : ℕ} {B : Type*} [AddCommGroup B]
    (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c → ℕ)
    (h : s.Nonempty ∨ ∃ i : Fin c, 0 < β i) :
    pbwKoszulDiff (pbwHomotopy ω) s β + pbwHomotopy (pbwKoszulDiff ω) s β = ω s β := by
  have hterm1 : ∀ i : Fin c,
      pbwShift i (koszulContr i (pbwHomotopy ω) s) β =
        if hi : i ∉ s ∧ 0 < β i then
          let β' := Function.update β i (β i - 1)
          let m := (insert i s).min' (Finset.insert_nonempty i s)
          if hm : m = i then
            if ∀ j : Fin c, j < i → β j = 0 then ω s β else 0
          else
            if hs : s.Nonempty then
              let m₀ := s.min' hs
              if ∀ j : Fin c, j < m₀ → β j = 0 then
                - (koszulSign i (s.erase m₀) •
                    ω (insert i (s.erase m₀))
                      (Function.update (Function.update β m₀ (β m₀ + 1)) i (β i - 1)))
              else 0
            else 0
        else 0 := by
    intro i
    by_cases hcond : i ∉ s ∧ 0 < β i
    · rcases hcond with ⟨his, hbi⟩
      simp only [his, hbi, not_false_eq_true, and_self, ↓reduceDIte]
      simp only [pbwShift, hbi, ↓reduceIte, koszulContr, his, Pi.smul_apply]
      dsimp only [pbwHomotopy]
      simp only [Finset.insert_nonempty, ↓reduceDIte]
      set m := (insert i s).min' (Finset.insert_nonempty i s)
      set β' := Function.update β i (β i - 1)
      have hm_le_i : m ≤ i := Finset.min'_le _ i (Finset.mem_insert_self i s)
      have hguard : (∀ j : Fin c, j < m → β' j = 0) ↔ (∀ j : Fin c, j < m → β j = 0) := by
        refine forall₂_congr fun j hj => ?_
        have hji : j ≠ i := ne_of_lt (lt_of_lt_of_le hj hm_le_i)
        simp [β', Function.update_of_ne hji]
      by_cases hm : m = i
      · simp only [hm, ↓reduceDIte]
        have hforall : ∀ x ∈ s, i ≤ x := by
          intro x hx
          rw [← hm]
          exact Finset.min'_le (insert i s) x (Finset.mem_insert_of_mem hx)
        rw [koszulSign_eq_one_of_forall_le hforall, one_smul]
        have hguard_i : (∀ j : Fin c, j < i → β' j = 0) ↔ (∀ j : Fin c, j < i → β j = 0) := by
          simpa [hm] using hguard
        by_cases hzero : ∀ j : Fin c, j < i → β j = 0
        · have hzero' : ∀ j : Fin c, j < i → β' j = 0 := hguard_i.mpr hzero
          rw [if_pos hzero', if_pos hzero, Finset.erase_insert his, update_sub_add_one β i hbi]
        · have hzero' : ¬ (∀ j : Fin c, j < i → β' j = 0) := fun hh => hzero (hguard_i.mp hh)
          rw [if_neg hzero', if_neg hzero]
      · simp only [hm, ↓reduceDIte]
        have hm_mem : m ∈ s := by
          have := Finset.min'_mem (insert i s) (Finset.insert_nonempty i s)
          exact (Finset.mem_insert.mp this).resolve_left hm
        have hs : s.Nonempty := ⟨m, hm_mem⟩
        simp only [hs, ↓reduceDIte]
        have hm_eq : m = s.min' hs := by
          apply le_antisymm
          · exact Finset.min'_le (insert i s) _ (Finset.mem_insert_of_mem (Finset.min'_mem s hs))
          · exact Finset.min'_le s m hm_mem
        have hm₀_lt_i : s.min' hs < i := by
          rw [← hm_eq]
          exact lt_of_le_of_ne hm_le_i hm
        by_cases hzero : ∀ j : Fin c, j < s.min' hs → β j = 0
        · have hzero' : ∀ j : Fin c, j < m → β' j = 0 := by
            rw [hguard, hm_eq]
            exact hzero
          rw [if_pos hzero', if_pos hzero]
          have herase : (insert i s).erase m = insert i (s.erase (s.min' hs)) := by
            rw [hm_eq]
            ext k
            simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hk1, rfl | hk2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hk1, hk2⟩
            · rintro (rfl | ⟨hk1, hk2⟩)
              · exact ⟨ne_of_gt hm₀_lt_i, Or.inl rfl⟩
              · exact ⟨hk1, Or.inr hk2⟩
          have hupd : Function.update β' m (β' m + 1) =
              Function.update (Function.update β (s.min' hs) (β (s.min' hs) + 1)) i (β i - 1) := by
            rw [hm_eq]
            have hne : i ≠ s.min' hs := ne_of_gt hm₀_lt_i
            dsimp [β']
            rw [Function.update_of_ne (Ne.symm hne), Function.update_comm hne]
          rw [herase, hupd, koszulSign_erase_of_lt (Finset.min'_mem s hs) hm₀_lt_i, neg_smul, neg_neg]
        · have hzero' : ¬ (∀ j : Fin c, j < m → β' j = 0) := by
            rw [hguard, hm_eq]
            exact hzero
          rw [if_neg hzero', if_neg hzero, smul_zero]
    · simp only [hcond, ↓reduceDIte]
      by_cases hbi : 0 < β i
      · have his : i ∈ s := by
          by_contra hnot
          exact hcond ⟨hnot, hbi⟩
        simp [pbwShift, koszulContr, his]
      · simp [pbwShift, hbi]
  by_cases hs : s.Nonempty
  · set m₀ := s.min' hs
    by_cases hzero : ∀ j : Fin c, j < m₀ → β j = 0
    · have hterm1_sub : ∀ i : Fin c,
          pbwShift i (koszulContr i (pbwHomotopy ω) s) β =
            if i ∉ s ∧ 0 < β i then
              - (koszulSign i (s.erase m₀) •
                  ω (insert i (s.erase m₀))
                    (Function.update (Function.update β m₀ (β m₀ + 1)) i (β i - 1)))
            else 0 := by
        intro i
        rw [hterm1 i]
        by_cases hcond : i ∉ s ∧ 0 < β i
        · rcases hcond with ⟨his, hbi⟩
          simp only [his, hbi, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte]
          have hm₀_lt_i : m₀ < i := by
            by_contra hle
            have hlt : i < m₀ := lt_of_le_of_ne (not_lt.mp hle) (fun heq => his (heq ▸ Finset.min'_mem s hs))
            exact Nat.ne_of_gt hbi (hzero i hlt)
          have hm_ne : (insert i s).min' (Finset.insert_nonempty i s) ≠ i := by
            intro heq
            have hm_le : (insert i s).min' (Finset.insert_nonempty i s) ≤ m₀ :=
              Finset.min'_le (insert i s) m₀ (Finset.mem_insert_of_mem (Finset.min'_mem s hs))
            rw [heq] at hm_le
            exact not_lt_of_ge hm_le hm₀_lt_i
          rw [dif_neg hm_ne, dif_pos hs, if_pos hzero]
        · simp [hcond]
      have hterm2 : pbwHomotopy (pbwKoszulDiff ω) s β =
          ∑ i : Fin c,
            pbwShift i (koszulContr i ω (s.erase m₀)) (Function.update β m₀ (β m₀ + 1)) := by
        simp only [pbwHomotopy, hs, ↓reduceDIte, pbwKoszulDiff]
        rw [if_pos hzero]
      have hterm2_sub : ∀ i : Fin c,
          pbwShift i (koszulContr i ω (s.erase m₀)) (Function.update β m₀ (β m₀ + 1)) =
            if i = m₀ then ω s β
            else if i ∉ s ∧ 0 < β i then
              koszulSign i (s.erase m₀) •
                ω (insert i (s.erase m₀))
                  (Function.update (Function.update β m₀ (β m₀ + 1)) i (β i - 1))
            else 0 := by
        intro i
        by_cases him : i = m₀
        · subst him
          simp only [↓reduceIte, pbwShift, Function.update_self, Nat.succ_pos', koszulContr,
            Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Pi.smul_apply]
          have hm_mem : m₀ ∈ s := Finset.min'_mem s hs
          rw [Finset.insert_erase hm_mem, update_add_sub_one β m₀]
          have hforall : ∀ j ∈ s.erase m₀, m₀ ≤ j := by
            intro j hj
            exact Finset.min'_le s j (Finset.mem_of_mem_erase hj)
          rw [koszulSign_eq_one_of_forall_le hforall, one_smul]
        · simp only [him, ↓reduceIte]
          have hupd_i : Function.update β m₀ (β m₀ + 1) i = β i :=
            Function.update_of_ne him (β m₀ + 1) β
          have him_erase : i ∈ s.erase m₀ ↔ i ∈ s := by
            simp [Finset.mem_erase, him]
          by_cases hcond : i ∉ s ∧ 0 < β i
          · rcases hcond with ⟨his, hbi⟩
            have his' : i ∉ s.erase m₀ := fun hmem => his (him_erase.mp hmem)
            simp [pbwShift, koszulContr, his, hbi, hupd_i, his']
          · simp only [hcond, ↓reduceIte]
            by_cases hbi : 0 < β i
            · have his : i ∈ s := by
                by_contra hnot
                exact hcond ⟨hnot, hbi⟩
              have his' : i ∈ s.erase m₀ := him_erase.mpr his
              simp [pbwShift, koszulContr, his']
            · simp [pbwShift, hupd_i, hbi]
      simp only [pbwKoszulDiff, hterm2]
      simp_rw [hterm1_sub, hterm2_sub]
      rw [← Finset.sum_add_distrib]
      have hsum : ∀ i : Fin c,
          (if i ∉ s ∧ 0 < β i then
            -(koszulSign i (s.erase m₀) •
              ω (insert i (s.erase m₀))
                (Function.update (Function.update β m₀ (β m₀ + 1)) i (β i - 1)))
          else 0) +
          (if i = m₀ then ω s β
          else if i ∉ s ∧ 0 < β i then
            koszulSign i (s.erase m₀) •
              ω (insert i (s.erase m₀))
                (Function.update (Function.update β m₀ (β m₀ + 1)) i (β i - 1))
          else 0) = if i = m₀ then ω s β else 0 := by
        intro i
        by_cases him : i = m₀
        · have hm_mem : m₀ ∈ s := Finset.min'_mem s hs
          simp [him, hm_mem]
        · by_cases hcond : i ∉ s ∧ 0 < β i
          · simp [him, hcond]
          · simp [him, hcond]
      simp_rw [hsum]
      simp
    · push_neg at hzero
      rcases hzero with ⟨j₀, hj₀_lt, hj₀_ne⟩
      have hex : ∃ i : Fin c, 0 < β i := ⟨j₀, Nat.pos_of_ne_zero hj₀_ne⟩
      rcases exists_min_pos β hex with ⟨i₀, hi₀_pos, hi₀_min⟩
      have hi₀_lt : i₀ < m₀ := by
        by_contra hle
        have hj₀_lt_i₀ : j₀ < i₀ := lt_of_lt_of_le hj₀_lt (not_lt.mp hle)
        exact hj₀_ne (hi₀_min j₀ hj₀_lt_i₀)
      have hterm2 : pbwHomotopy (pbwKoszulDiff ω) s β = 0 := by
        simp only [pbwHomotopy, hs, ↓reduceDIte]
        have hnot : ¬ (∀ j : Fin c, j < s.min' hs → β j = 0) := by
          intro hh
          exact hj₀_ne (hh j₀ hj₀_lt)
        rw [if_neg hnot]
      rw [hterm2, add_zero]
      simp only [pbwKoszulDiff]
      have hterm1_sub : ∀ i : Fin c,
          pbwShift i (koszulContr i (pbwHomotopy ω) s) β =
            if i = i₀ then ω s β else 0 := by
        intro i
        rw [hterm1 i]
        by_cases him : i = i₀
        · subst him
          have his : i ∉ s := fun hmem => not_lt_of_ge (Finset.min'_le s i hmem) hi₀_lt
          have hm_eq : (insert i s).min' (Finset.insert_nonempty i s) = i := by
            apply le_antisymm
            · exact Finset.min'_le (insert i s) i (Finset.mem_insert_self i s)
            · exact Finset.le_min' (insert i s) (Finset.insert_nonempty i s) i fun y hy => by
                rcases Finset.mem_insert.mp hy with rfl | hy
                · exact le_rfl
                · exact le_of_lt (lt_of_lt_of_le hi₀_lt (Finset.min'_le s y hy))
          simp only [his, hi₀_pos, not_false_eq_true, and_self, ↓reduceDIte, hm_eq, ↓reduceIte]
          rw [if_pos hi₀_min]
        · simp only [him, ↓reduceIte]
          by_cases hcond : i ∉ s ∧ 0 < β i
          · rcases hcond with ⟨his, hbi⟩
            simp only [his, hbi, and_self, ↓reduceDIte]
            by_cases hm : (insert i s).min' (Finset.insert_nonempty i s) = i
            · simp only [hm, ↓reduceDIte]
              have hnot : ¬ (∀ j : Fin c, j < i → β j = 0) := by
                intro hh
                rcases lt_trichotomy i i₀ with hlt | heq | hgt
                · exact Nat.ne_of_gt hi₀_pos (by
                    have : i < i₀ := hlt
                    exact absurd (hi₀_min i this) (Nat.ne_of_gt hbi))
                · exact him heq
                · exact Nat.ne_of_gt hi₀_pos (hh i₀ hgt)
              simp [hnot]
            · simp only [hm, ↓reduceDIte, hs]
              have hnot : ¬ (∀ j : Fin c, j < m₀ → β j = 0) := by
                intro hh
                exact hj₀_ne (hh j₀ hj₀_lt)
              rw [if_neg hnot]
              simp
          · simp [hcond]
      simp_rw [hterm1_sub]
      simp
  · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst hs_empty
    have hex : ∃ i : Fin c, 0 < β i := h.resolve_left hs
    rcases exists_min_pos β hex with ⟨i₀, hi₀_pos, hi₀_min⟩
    have hterm2 : pbwHomotopy (pbwKoszulDiff ω) ∅ β = 0 := by
      simp [pbwHomotopy]
    rw [hterm2, add_zero]
    simp only [pbwKoszulDiff]
    have hterm1_sub : ∀ i : Fin c,
        pbwShift i (koszulContr i (pbwHomotopy ω) ∅) β =
          if i = i₀ then ω ∅ β else 0 := by
      intro i
      rw [hterm1 i]
      have hm_eq : (insert i (∅ : Finset (Fin c))).min' (Finset.insert_nonempty i ∅) = i := by
        simp
      by_cases him : i = i₀
      · subst him
        simp only [Finset.notMem_empty, not_false_eq_true, hi₀_pos, and_self, ↓reduceDIte,
          hm_eq, ↓reduceIte]
        rw [if_pos hi₀_min]
      · simp only [him, ↓reduceIte]
        by_cases hbi : 0 < β i
        · have hnot : ¬ (∀ j : Fin c, j < i → β j = 0) := by
            intro hh
            rcases lt_trichotomy i i₀ with hlt | heq | hgt
            · exact Nat.ne_of_gt hbi (hi₀_min i hlt)
            · exact him heq
            · exact Nat.ne_of_gt hi₀_pos (hh i₀ hgt)
          simp [hbi, hm_eq, hnot]
        · simp [hbi]
    simp_rw [hterm1_sub]
    simp

lemma pbwHomotopy_isHomog {c : ℕ} {B : Type*} [Zero B]
    (q : ℕ) (ω : KoszulChain c ((Fin c → ℕ) → B)) (hω : IsHomog q ω) :
    IsHomog (q + 1) (pbwHomotopy ω) := by
  intro s hs
  funext β
  by_cases hne : s.Nonempty
  · have hcard : (s.erase (s.min' hne)).card ≠ q := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem s hne)]
      have hpos : 0 < s.card := Finset.card_pos.mpr hne
      omega
    simp only [pbwHomotopy, hne, ↓reduceDIte, Pi.zero_apply]
    split_ifs
    · rw [hω _ hcard]; rfl
    · rfl
  · simp [pbwHomotopy, hne]

lemma pbwKoszulDiff_zero_of_isHomog_zero {c : ℕ} {B : Type*} [AddCommGroup B]
    (ω : KoszulChain c ((Fin c → ℕ) → B)) (hω : IsHomog 0 ω) :
    pbwKoszulDiff ω = 0 := by
  funext s β
  simp only [pbwKoszulDiff, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases his : i ∈ s
  · simp [pbwShift, koszulContr, his]
  · have hcard : (insert i s).card ≠ 0 := by
      rw [Finset.card_insert_of_notMem his]
      omega
    simp [pbwShift, koszulContr, his, hω (insert i s) hcard]

lemma pbwKoszulDiff_at_empty_zero {c : ℕ} {B : Type*} [AddCommGroup B]
    (ω : KoszulChain c ((Fin c → ℕ) → B)) :
    pbwKoszulDiff ω ∅ 0 = 0 := by
  simp [pbwKoszulDiff, pbwShift]

end Pillar2PBW

section Pillar2Bimodule

lemma koszulDiff_bimodule {c : ℕ} {D_Y D_X : Type*} [Ring D_Y] [Ring D_X]
    (ι : D_Y →+* D_X) (x : Fin c → D_X)
    (hcomm : ∀ (q : D_Y) (j : Fin c), ι q * x j = x j * ι q)
    (q : D_Y) (r : D_X) (ω : KoszulChain c D_X) (s : Finset (Fin c)) :
    koszulDiff x (koszulMap (fun p => ι q * p * r) ω) s =
      ι q * koszulDiff x ω s * r := by
  simp only [koszulDiff, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [koszulContr, hi]
  · simp only [koszulContr, koszulMap, hi, ↓reduceIte]
    rw [mul_smul_comm (koszulSign i s) (x i), mul_smul_comm (koszulSign i s) (x i),
      mul_smul_comm (koszulSign i s) (ι q), smul_mul_assoc]
    congr 1
    simp only [← mul_assoc, hcomm q i]

lemma koszulContr_smul_right_module {c : ℕ} {D_X M : Type*} [Ring D_X] [AddCommGroup M]
    [Module D_X M] (i : Fin c) (ω : KoszulChain c D_X) (m : M) (s : Finset (Fin c)) :
    koszulContr i (koszulMap (fun p => p • m) ω) s = koszulContr i ω s • m := by
  by_cases hi : i ∈ s
  · simp [koszulContr, hi]
  · simp only [koszulContr, koszulMap, hi, ↓reduceIte]
    let φ : D_X →+ M :=
      { toFun := fun d => d • m
        map_zero' := zero_smul D_X m
        map_add' := fun d₁ d₂ => add_smul d₁ d₂ m }
    exact (φ.map_zsmul (koszulSign i s) (ω (insert i s))).symm

end Pillar2Bimodule

section Pillar3

lemma polyEuler_noncomm :
    ∃ ω : KoszulChain 1 (Polynomial ℤ),
      IsHomog 1 ω ∧
      polyKoszulDiff (koszulMap polyEuler ω) ≠ koszulMap polyEuler (polyKoszulDiff ω) := by
  let ω : KoszulChain 1 (Polynomial ℤ) := fun s => if s = {0} then 1 else 0
  refine ⟨ω, ?_, ?_⟩
  · intro s hs
    have hne : s ≠ {0} := by
      intro heq
      subst heq
      exact hs rfl
    simp [ω, hne]
  · intro heq
    have h0 := congrFun heq ∅
    have hL : polyKoszulDiff (koszulMap polyEuler ω) ∅ = 0 := by
      simp [polyKoszulDiff, koszulContr, koszulMap, ω, polyEuler, Polynomial.derivative_one]
    have hR : koszulMap polyEuler (polyKoszulDiff ω) ∅ = Polynomial.X := by
      simp [koszulMap, polyKoszulDiff, koszulContr, koszulSign, ω, polyEuler,
        Polynomial.derivative_X]
    rw [hL, hR] at h0
    exact Polynomial.X_ne_zero h0.symm

lemma fin1_subset_cases (s : Finset (Fin 1)) : s = ∅ ∨ s = {0} := by
  by_cases h : (0 : Fin 1) ∈ s
  · right
    ext i
    fin_cases i
    simp [h]
  · left
    ext i
    fin_cases i
    simp [h]

lemma polyEulerLift_comm (ω : KoszulChain 1 (Polynomial ℤ)) :
    polyKoszulDiff (polyEulerLift ω) = polyEulerLift (polyKoszulDiff ω) := by
  funext s
  rcases fin1_subset_cases s with rfl | rfl
  · simp [polyKoszulDiff, polyEulerLift, koszulContr, koszulWedge, koszulSign, polyEuler,
      Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  · simp [polyKoszulDiff, polyEulerLift, koszulContr, koszulWedge, koszulSign, polyEuler,
      Polynomial.derivative_zero]

lemma polyEulerLift_homotopy (ω : KoszulChain 1 (Polynomial ℤ)) (s : Finset (Fin 1)) :
    polyKoszulDiff (koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative ω)) s +
      koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative (polyKoszulDiff ω)) s =
    polyEulerLift ω s := by
  rcases fin1_subset_cases s with rfl | rfl
  · simp [polyKoszulDiff, koszulWedge, koszulContr, koszulMap, koszulSign, polyEulerLift,
      polyEuler]
  · simp [polyKoszulDiff, koszulWedge, koszulContr, koszulMap, koszulSign, polyEulerLift,
      polyEuler, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

end Pillar3

end OMA.P_mo_144020

theorem OMA.solution : type_of% @OMA.S_mo_144020.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c D M _ _ _ x hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_144020.koszulDiff_comp_self x hx
    · exact OMA.P_mo_144020.koszulDiff_isHomog x
    · exact OMA.P_mo_144020.koszulDiff_wedge_homotopy x
    · intro θ A hcomm hA
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact OMA.P_mo_144020.koszulLieLift_isHomog θ A
      · exact OMA.P_mo_144020.koszulDiff_koszulLieLift x θ A hcomm hA
      · exact fun f ω s hf => OMA.P_mo_144020.koszulLieLift_leibniz θ A f ω s hf
      · exact fun f ω s => OMA.P_mo_144020.koszulLieLift_scaling θ A f ω s
    · exact fun ξ B hB ω s => OMA.P_mo_144020.koszulDiff_nullHomotopy x ξ B hB ω s
  · intro c B _
    refine ⟨?_, ?_, ?_⟩
    · intro ω s β h
      apply OMA.P_mo_144020.pbwHomotopy_diff_eq ω s β
      rcases h with hs | hβ
      · exact Or.inl (Finset.nonempty_iff_ne_empty.mpr hs)
      · right
        have hcoe : (β : Fin c → ℕ) ≠ 0 := by
          rwa [ne_eq, Finsupp.coe_eq_zero]
        rcases Function.ne_iff.mp hcoe with ⟨i, hi⟩
        exact ⟨i, Nat.pos_of_ne_zero hi⟩
    · intro q ω hω hdiff
      refine ⟨OMA.P_mo_144020.pbwHomotopy_isHomog (q + 1) ω hω, ?_⟩
      funext s β
      by_cases h : s.Nonempty ∨ ∃ i : Fin c, 0 < β i
      · have heq := OMA.P_mo_144020.pbwHomotopy_diff_eq ω s β h
        rw [hdiff] at heq
        have hz : pbwHomotopy (0 : KoszulChain c ((Fin c → ℕ) → B)) s β = 0 := by
          simp [pbwHomotopy]
        rw [hz, add_zero] at heq
        exact heq
      · push Not at h
        have hs : s = ∅ := h.1
        have hβ : β = 0 := by
          funext i
          exact Nat.eq_zero_of_le_zero (h.2 i)
        subst hs hβ
        rw [OMA.P_mo_144020.pbwKoszulDiff_at_empty_zero]
        have hcard : (∅ : Finset (Fin c)).card ≠ q + 1 := by simp
        exact (congrFun (hω ∅ hcard) 0).symm
    · intro ω hω
      constructor
      · intro h0
        refine ⟨pbwHomotopy ω, OMA.P_mo_144020.pbwHomotopy_isHomog 0 ω hω, ?_⟩
        funext s β
        by_cases h : s.Nonempty ∨ ∃ i : Fin c, 0 < β i
        · have heq := OMA.P_mo_144020.pbwHomotopy_diff_eq ω s β h
          rw [OMA.P_mo_144020.pbwKoszulDiff_zero_of_isHomog_zero ω hω] at heq
          have hz : pbwHomotopy (0 : KoszulChain c ((Fin c → ℕ) → B)) s β = 0 := by
            simp [pbwHomotopy]
          rw [hz, add_zero] at heq
          exact heq
        · push Not at h
          have hs : s = ∅ := h.1
          have hβ : β = 0 := by
            funext i
            exact Nat.eq_zero_of_le_zero (h.2 i)
          subst hs hβ
          rw [OMA.P_mo_144020.pbwKoszulDiff_at_empty_zero, h0]
      · rintro ⟨τ, _, hτ⟩
        rw [← hτ]
        exact OMA.P_mo_144020.pbwKoszulDiff_at_empty_zero τ
  · intro c D_Y D_X M _ _ _ _ ι x hcomm
    refine ⟨?_, ?_⟩
    · exact OMA.P_mo_144020.koszulDiff_bimodule ι x hcomm
    · intro q r ω m s
      refine ⟨?_, ?_, ?_⟩
      · simp [koszulMap, mul_smul]
      · simp [koszulMap, mul_smul]
      · simp only [koszulDiff, koszulMap, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [OMA.P_mo_144020.koszulContr_smul_right_module, smul_smul, smul_eq_mul]
  · exact ⟨OMA.P_mo_144020.polyEuler_noncomm,
      OMA.P_mo_144020.polyEulerLift_comm,
      OMA.P_mo_144020.polyEulerLift_homotopy⟩
