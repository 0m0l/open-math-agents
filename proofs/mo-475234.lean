import OMAStatements.S_mo_475234


namespace OMA.P_mo_475234

open Finset

/-! ## Counting Gale-even sets -/

def kR {n : ℕ} (S : Finset (Fin n)) (j : Fin n) : ℕ := (S.filter (fun i => j < i)).card

def G (n d q : ℕ) : ℕ :=
  (univ.filter (fun S : Finset (Fin n) => S.card = d ∧ ∀ j ∉ S, kR S j % 2 = q)).card

def A {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) := S.map (Fin.succEmb n)

def B {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) := insert 0 (A S)

def pre {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) := univ.filter (fun i => i.succ ∈ S)

lemma succ_mem_A {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : i.succ ∈ A S ↔ i ∈ S := by
  simp [A]

lemma zero_notMem_A {n : ℕ} (S : Finset (Fin n)) : (0 : Fin (n + 1)) ∉ A S := by
  simp [A, Fin.succ_ne_zero]

lemma succ_mem_B {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : i.succ ∈ B S ↔ i ∈ S := by
  simp [B, A, Fin.succ_ne_zero]

lemma zero_mem_B {n : ℕ} (S : Finset (Fin n)) : (0 : Fin (n + 1)) ∈ B S := by
  simp [B]

lemma pre_A {n : ℕ} (S : Finset (Fin n)) : pre (A S) = S := by
  ext i; simp [pre, succ_mem_A]

lemma pre_B {n : ℕ} (S : Finset (Fin n)) : pre (B S) = S := by
  ext i; simp [pre, succ_mem_B]

lemma A_pre {n : ℕ} {S : Finset (Fin (n + 1))} (h : (0 : Fin (n + 1)) ∉ S) : A (pre S) = S := by
  ext x
  refine Fin.cases ?_ (fun i => ?_) x
  · simp [zero_notMem_A, h]
  · simp [succ_mem_A, pre]

lemma B_pre {n : ℕ} {S : Finset (Fin (n + 1))} (h : (0 : Fin (n + 1)) ∈ S) : B (pre S) = S := by
  ext x
  refine Fin.cases ?_ (fun i => ?_) x
  · simp [zero_mem_B, h]
  · simp [succ_mem_B, pre]

lemma card_A {n : ℕ} (S : Finset (Fin n)) : (A S).card = S.card := by
  simp [A]

lemma card_B {n : ℕ} (S : Finset (Fin n)) : (B S).card = S.card + 1 := by
  rw [B, card_insert_of_notMem (zero_notMem_A S), card_A]

lemma kR_A_succ {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : kR (A S) i.succ = kR S i := by
  unfold kR A
  rw [Finset.filter_map, card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp [Fin.succ_lt_succ_iff]

lemma kR_B_succ {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : kR (B S) i.succ = kR S i := by
  have h : (B S).filter (fun x => i.succ < x) = (A S).filter (fun x => i.succ < x) := by
    rw [B, Finset.filter_insert]
    simp
  unfold kR
  rw [h]
  exact kR_A_succ S i

lemma kR_A_zero {n : ℕ} (S : Finset (Fin n)) : kR (A S) 0 = S.card := by
  unfold kR
  rw [Finset.filter_true_of_mem, card_A]
  intro x hx
  simp only [A, mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact Fin.succ_pos y

lemma G_split (n d q : ℕ) : G (n + 1) d q =
    (univ.filter (fun S : Finset (Fin n) => S.card + 1 = d ∧ ∀ j ∉ S, kR S j % 2 = q)).card +
    (univ.filter (fun S : Finset (Fin n) =>
      (S.card = d ∧ ∀ j ∉ S, kR S j % 2 = q) ∧ d % 2 = q)).card := by
  unfold G
  rw [← Finset.card_filter_add_card_filter_not (p := fun S : Finset (Fin (n + 1)) =>
    (0 : Fin (n + 1)) ∈ S)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 1
  · apply Finset.card_nbij' pre B
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      obtain ⟨⟨hc, hp⟩, h0⟩ := hS
      have hB := B_pre h0
      refine ⟨by rw [← card_B, hB, hc], ?_⟩
      intro j hj
      have : j.succ ∉ S := by
        rw [← hB, succ_mem_B]; exact hj
      have := hp _ this
      rw [← hB, kR_B_succ] at this
      exact this
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      obtain ⟨hc, hp⟩ := hS
      refine ⟨⟨by rw [card_B, hc], ?_⟩, zero_mem_B S⟩
      intro x hx
      revert hx
      refine Fin.cases ?_ (fun i => ?_) x
      · intro hx; exact absurd (zero_mem_B S) hx
      · intro hx
        rw [succ_mem_B] at hx
        rw [kR_B_succ]
        exact hp i hx
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS
      exact B_pre hS.2
    · intro S _
      exact pre_B S
  · apply Finset.card_nbij' pre A
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      obtain ⟨⟨hc, hp⟩, h0⟩ := hS
      have hA := A_pre h0
      refine ⟨⟨by rw [← card_A, hA, hc], ?_⟩, ?_⟩
      · intro j hj
        have : j.succ ∉ S := by
          rw [← hA, succ_mem_A]; exact hj
        have := hp _ this
        rw [← hA, kR_A_succ] at this
        exact this
      · have := hp 0 h0
        rw [← hA, kR_A_zero] at this
        rw [← hc, ← hA, card_A]; exact this
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      obtain ⟨⟨hc, hp⟩, hq⟩ := hS
      refine ⟨⟨by rw [card_A, hc], ?_⟩, zero_notMem_A S⟩
      intro x hx
      revert hx
      refine Fin.cases ?_ (fun i => ?_) x
      · intro _
        rw [kR_A_zero, hc, hq]
      · intro hx
        rw [succ_mem_A] at hx
        rw [kR_A_succ]
        exact hp i hx
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS
      exact A_pre hS.2
    · intro S _
      exact pre_A S

lemma G_succ_succ (n d q : ℕ) :
    G (n + 1) (d + 1) q = G n d q + (if (d + 1) % 2 = q then G n (d + 1) q else 0) := by
  rw [G_split]
  congr 1
  · unfold G
    congr 1
    apply Finset.filter_congr
    intro S _
    simp
  · split_ifs with h
    · unfold G
      congr 1
      apply Finset.filter_congr
      intro S _
      simp [h]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ hS
      exact h hS.2

lemma G_succ_zero (n q : ℕ) : G (n + 1) 0 q = if 0 % 2 = q then G n 0 q else 0 := by
  rw [G_split]
  have h1 : (univ.filter (fun S : Finset (Fin n) =>
      S.card + 1 = 0 ∧ ∀ j ∉ S, kR S j % 2 = q)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ hS
    omega
  rw [h1, zero_add]
  split_ifs with h
  · unfold G
    congr 1
    apply Finset.filter_congr
    intro S _
    simp [h]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ hS
    exact h hS.2

lemma G_zero_len (d q : ℕ) : G 0 d q = if d = 0 then 1 else 0 := by
  unfold G
  have hu : (univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S
    simp only [mem_univ, mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty S
  rw [hu, Finset.filter_singleton]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.1.symm (by simpa using h2)
  · exfalso
    apply h1
    subst h2
    refine ⟨rfl, fun j => Fin.elim0 j⟩
  · rfl

lemma G_gt {n d : ℕ} (h : n < d) (q : ℕ) : G n d q = 0 := by
  unfold G
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ hS
  have := Finset.card_le_univ S
  simp at this
  omega

lemma G_const_zero (r : ℕ) : G r 0 0 = 1 := by
  induction r with
  | zero => rw [G_zero_len]; rfl
  | succ r ih => rw [G_succ_zero, if_pos rfl, ih]

lemma G_one_zero_succ (r : ℕ) : G (r + 1) 0 1 = 0 := by
  rw [G_succ_zero, if_neg (by decide)]

theorem closed : ∀ m : ℕ,
    (∀ r, G (2 * m + r) (2 * m) 0 = (m + r).choose m) ∧
    (∀ r q, q < 2 → G (2 * m + 1 + r) (2 * m + 1) q = (m + r).choose m) ∧
    (∀ r, G (2 * m + 2 + r) (2 * m + 2) 1 = (m + r).choose m)
  | 0 => by
    have hE0 : ∀ r, G (2 * 0 + r) (2 * 0) 0 = (0 + r).choose 0 := by
      intro r; simp [G_const_zero]
    have hO : ∀ r q, q < 2 → G (2 * 0 + 1 + r) (2 * 0 + 1) q = (0 + r).choose 0 := by
      intro r q hq
      induction r with
      | zero =>
        have h := G_succ_succ 0 0 q
        rw [G_gt (by norm_num : 0 < 0 + 1)] at h
        simp only [ite_self, add_zero] at h
        rw [show 2 * 0 + 1 + 0 = 0 + 1 by rfl, show 2 * 0 + 1 = 0 + 1 by rfl, h, G_zero_len]
        simp
      | succ r ih =>
        have h := G_succ_succ (r + 1) 0 q
        rw [show 2 * 0 + 1 + (r + 1) = r + 1 + 1 by ring, show 2 * 0 + 1 = 0 + 1 by rfl, h]
        rw [show 2 * 0 + 1 + r = r + 1 by ring, show 2 * 0 + 1 = 0 + 1 by rfl] at ih
        interval_cases q
        · rw [if_neg (by decide), G_const_zero]; simp
        · rw [if_pos (by decide), ih, G_one_zero_succ]; simp
    refine ⟨hE0, hO, ?_⟩
    intro r
    induction r with
    | zero =>
      have h := G_succ_succ 1 1 1
      rw [if_neg (by decide)] at h
      rw [show 2 * 0 + 2 + 0 = 1 + 1 by rfl, show 2 * 0 + 2 = 1 + 1 by rfl, h, add_zero]
      have := hO 0 1 (by norm_num)
      simpa using this
    | succ r _ =>
      have h := G_succ_succ (r + 2) 1 1
      rw [if_neg (by decide)] at h
      rw [show 2 * 0 + 2 + (r + 1) = r + 2 + 1 by ring, show 2 * 0 + 2 = 1 + 1 by rfl, h,
        add_zero]
      have := hO (r + 1) 1 (by norm_num)
      rw [show 2 * 0 + 1 + (r + 1) = r + 2 by ring, show 2 * 0 + 1 = 1 by rfl] at this
      rw [this]
  | m + 1 => by
    obtain ⟨_, ihO, ihE1⟩ := closed m
    have hE0 : ∀ r, G (2 * (m + 1) + r) (2 * (m + 1)) 0 = (m + 1 + r).choose (m + 1) := by
      intro r
      induction r with
      | zero =>
        have h := G_succ_succ (2 * m + 1) (2 * m + 1) 0
        rw [G_gt (by omega : 2 * m + 1 < 2 * m + 1 + 1)] at h
        simp only [ite_self, add_zero] at h
        rw [show 2 * (m + 1) + 0 = 2 * m + 1 + 1 by ring, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
          h]
        have := ihO 0 0 (by norm_num)
        rw [add_zero] at this
        rw [this]
        simp
      | succ r ih =>
        have h := G_succ_succ (2 * m + 2 + r) (2 * m + 1) 0
        rw [if_pos (by omega)] at h
        rw [show 2 * (m + 1) + (r + 1) = 2 * m + 2 + r + 1 by ring,
          show 2 * (m + 1) = 2 * m + 1 + 1 by ring, h]
        have h1 := ihO (r + 1) 0 (by norm_num)
        rw [show 2 * m + 1 + (r + 1) = 2 * m + 2 + r by ring] at h1
        rw [h1]
        rw [show 2 * (m + 1) + r = 2 * m + 2 + r by ring,
          show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at ih
        rw [ih, show m + 1 + (r + 1) = (m + r + 1) + 1 by ring, Nat.choose_succ_succ,
          show m + 1 + r = m + r + 1 by ring, show m + (r + 1) = m + r + 1 by ring]
    have hO : ∀ r q, q < 2 →
        G (2 * (m + 1) + 1 + r) (2 * (m + 1) + 1) q = (m + 1 + r).choose (m + 1) := by
      intro r q hq
      induction r with
      | zero =>
        have h := G_succ_succ (2 * (m + 1)) (2 * (m + 1)) q
        rw [G_gt (by omega : 2 * (m + 1) < 2 * (m + 1) + 1)] at h
        simp only [ite_self, add_zero] at h
        rw [add_zero, h]
        interval_cases q
        · have := hE0 0
          simp only [add_zero] at this
          rw [this]
        · have := ihE1 0
          simp only [show 2 * m + 2 + 0 = 2 * (m + 1) by ring, add_zero] at this
          rw [this]; simp
      | succ r ih =>
        have h := G_succ_succ (2 * (m + 1) + 1 + r) (2 * (m + 1)) q
        rw [show 2 * (m + 1) + 1 + (r + 1) = 2 * (m + 1) + 1 + r + 1 by ring, h]
        interval_cases q
        · rw [if_neg (by omega), add_zero, show 2 * (m + 1) + 1 + r = 2 * (m + 1) + (r + 1) by ring,
            hE0 (r + 1)]
        · rw [if_pos (by omega), ih]
          have := ihE1 (r + 1)
          rw [show 2 * m + 2 + (r + 1) = 2 * (m + 1) + 1 + r by ring,
            show 2 * m + 2 = 2 * (m + 1) by ring] at this
          rw [this, show m + 1 + (r + 1) = (m + r + 1) + 1 by ring, Nat.choose_succ_succ,
            show m + 1 + r = m + r + 1 by ring, show m + (r + 1) = m + r + 1 by ring]
    refine ⟨hE0, hO, ?_⟩
    intro r
    induction r with
    | zero =>
      have h := G_succ_succ (2 * (m + 1) + 1) (2 * (m + 1) + 1) 1
      rw [G_gt (by omega : 2 * (m + 1) + 1 < 2 * (m + 1) + 1 + 1)] at h
      simp only [ite_self, add_zero] at h
      rw [show 2 * (m + 1) + 2 + 0 = 2 * (m + 1) + 1 + 1 by ring,
        show 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + 1 by ring, h]
      have := hO 0 1 (by norm_num)
      rw [add_zero] at this
      rw [this]
    | succ r _ =>
      have h := G_succ_succ (2 * (m + 1) + 2 + r) (2 * (m + 1) + 1) 1
      rw [if_neg (by omega), add_zero] at h
      rw [show 2 * (m + 1) + 2 + (r + 1) = 2 * (m + 1) + 2 + r + 1 by ring,
        show 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + 1 by ring, h]
      have := hO (r + 1) 1 (by norm_num)
      rw [show 2 * (m + 1) + 1 + (r + 1) = 2 * (m + 1) + 2 + r by ring] at this
      rw [this]

theorem G_total {n d : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    G n d 0 + G n d 1 =
      if Even d then (n - d / 2).choose (d / 2) + (n - d / 2 - 1).choose (d / 2 - 1)
      else 2 * (n - d / 2 - 1).choose (d / 2) := by
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · rw [if_pos (by exact ⟨m, by ring⟩)]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, n = 2 * (m' + 1) + s := ⟨n - 2 * (m' + 1), by omega⟩
    have h1 := (closed (m' + 1)).1 s
    have h2 := (closed m').2.2 s
    rw [show 2 * m' + 2 + s = 2 * (m' + 1) + s by ring, show 2 * m' + 2 = 2 * (m' + 1) by ring]
      at h2
    rw [h1, h2]
    have e1 : 2 * (m' + 1) / 2 = m' + 1 := by omega
    rw [e1, show 2 * (m' + 1) + s - (m' + 1) = m' + 1 + s by omega,
      show m' + 1 + s - 1 = m' + s by omega, show m' + 1 - 1 = m' by omega]
  · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩)]
    obtain ⟨s, rfl⟩ : ∃ s, n = 2 * m + 1 + s := ⟨n - (2 * m + 1), by omega⟩
    rw [(closed m).2.1 s 0 (by norm_num), (closed m).2.1 s 1 (by norm_num)]
    have e1 : (2 * m + 1) / 2 = m := by omega
    rw [e1, show 2 * m + 1 + s - m - 1 = m + s by omega]
    ring

end OMA.P_mo_475234

namespace OMA.P_mo_475234

open Finset

def Gale {n : ℕ} (t : Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ j ∉ S, ∀ j' ∉ S, 0 < (∏ i ∈ S, (t j - t i)) * (∏ i ∈ S, (t j' - t i))

noncomputable instance galeDec {n : ℕ} (t : Fin n → ℝ) : DecidablePred (Gale t) := fun S => by
  unfold Gale; infer_instance

lemma kR_insert {n : ℕ} (S : Finset (Fin n)) (a j : Fin n) (ha : a ∉ S) :
    kR (insert a S) j = kR S j + if j < a then 1 else 0 := by
  unfold kR
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]
    simp [ha]
  · simp

lemma sign_prod {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (j : Fin n) :
    ∀ S : Finset (Fin n), j ∉ S → 0 < (-1 : ℝ) ^ (kR S j) * ∏ i ∈ S, (t j - t i) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp [kR]
  | insert a S ha ih =>
    intro hj
    rw [mem_insert, not_or] at hj
    have h1 := ih hj.2
    rw [kR_insert S a j ha, prod_insert ha]
    split_ifs with hlt
    · have : t j - t a < 0 := sub_neg.mpr (ht hlt)
      have e : (-1 : ℝ) ^ (kR S j + 1) * ((t j - t a) * ∏ i ∈ S, (t j - t i)) =
          (-(t j - t a)) * ((-1 : ℝ) ^ (kR S j) * ∏ i ∈ S, (t j - t i)) := by ring
      rw [e]
      exact mul_pos (by linarith) h1
    · have hgt : a < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hj.1)
      have : 0 < t j - t a := sub_pos.mpr (ht hgt)
      have e : (-1 : ℝ) ^ (kR S j + 0) * ((t j - t a) * ∏ i ∈ S, (t j - t i)) =
          (t j - t a) * ((-1 : ℝ) ^ (kR S j) * ∏ i ∈ S, (t j - t i)) := by ring
      rw [e]
      exact mul_pos this h1

lemma neg_one_pow_mod (k : ℕ) : (-1 : ℝ) ^ k = (-1) ^ (k % 2) := by
  rw [← Nat.mod_add_div k 2, pow_add, pow_mul]; simp

lemma gale_iff {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (S : Finset (Fin n)) :
    Gale t S ↔ ∀ j ∉ S, ∀ j' ∉ S, kR S j % 2 = kR S j' % 2 := by
  constructor
  · intro h j hj j' hj'
    have a := sign_prod ht j S hj
    have b := sign_prod ht j' S hj'
    have c := h j hj j' hj'
    rw [neg_one_pow_mod] at a b
    by_contra hne
    have hk : (kR S j % 2 = 0 ∧ kR S j' % 2 = 1) ∨ (kR S j % 2 = 1 ∧ kR S j' % 2 = 0) := by
      omega
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at a; rw [h2] at b
      simp at a b
      nlinarith
    · rw [h1] at a; rw [h2] at b
      simp at a b
      nlinarith
  · intro h j hj j' hj'
    have a := sign_prod ht j S hj
    have b := sign_prod ht j' S hj'
    rw [neg_one_pow_mod] at a b
    rw [h j hj j' hj'] at a
    have hk := Nat.mod_two_eq_zero_or_one (kR S j')
    rcases hk with h1 | h1
    · rw [h1] at a b; simp at a b; exact mul_pos a b
    · rw [h1] at a b; simp at a b; nlinarith

lemma card_gale_mono {n d : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (hn : d < n) :
    (univ.filter (fun S : Finset (Fin n) => S.card = d ∧ Gale t S)).card = G n d 0 + G n d 1 := by
  unfold G
  rw [← card_union_of_disjoint]
  · congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_union, gale_iff ht]
    constructor
    · rintro ⟨hc, hg⟩
      obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ S := by
        by_contra hall
        push Not at hall
        have : S = univ := eq_univ_of_forall hall
        rw [this, card_univ, Fintype.card_fin] at hc
        omega
      rcases Nat.mod_two_eq_zero_or_one (kR S j0) with h0 | h0
      · left; exact ⟨hc, fun j hj => (hg j hj j0 hj0).trans h0⟩
      · right; exact ⟨hc, fun j hj => (hg j hj j0 hj0).trans h0⟩
    · rintro (⟨hc, hg⟩ | ⟨hc, hg⟩)
      · exact ⟨hc, fun j hj j' hj' => (hg j hj).trans (hg j' hj').symm⟩
      · exact ⟨hc, fun j hj j' hj' => (hg j hj).trans (hg j' hj').symm⟩
  · rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ S := by
      by_contra hall
      push Not at hall
      have : S = univ := eq_univ_of_forall hall
      rw [this, card_univ, Fintype.card_fin] at h1
      omega
    have := (h1.2 j0 hj0).symm.trans (h2.2 j0 hj0)
    omega

lemma gale_perm {n : ℕ} (t : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Gale (t ∘ σ) S ↔ Gale t (S.map σ.toEmbedding) := by
  have hp : ∀ x, ∏ i ∈ S.map σ.toEmbedding, (x - t i) = ∏ i ∈ S, (x - (t ∘ σ) i) := by
    intro x; rw [prod_map]; rfl
  have hm : ∀ j, j ∈ S.map σ.toEmbedding ↔ σ.symm j ∈ S := by
    intro j
    simp [mem_map_equiv]
  constructor
  · intro h j hj j' hj'
    rw [hp, hp]
    have := h (σ.symm j) ((hm j).not.mp hj) (σ.symm j') ((hm j').not.mp hj')
    simpa using this
  · intro h j hj j' hj'
    have h1 : σ j ∉ S.map σ.toEmbedding := by rw [hm]; simpa using hj
    have h2 : σ j' ∉ S.map σ.toEmbedding := by rw [hm]; simpa using hj'
    have := h (σ j) h1 (σ j') h2
    rw [hp, hp] at this
    simpa using this

lemma card_gale {n d : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) (hn : d < n) :
    (univ.filter (fun S : Finset (Fin n) => S.card = d ∧ Gale t S)).card = G n d 0 + G n d 1 := by
  set σ := Tuple.sort t
  have hmono : StrictMono (t ∘ σ) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht.comp σ.injective)
  rw [← card_gale_mono hmono hn]
  apply Finset.card_nbij' (fun S => S.map σ.symm.toEmbedding) (fun S => S.map σ.toEmbedding)
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
    refine ⟨by rw [card_map, hS.1], ?_⟩
    rw [gale_perm, map_map]
    convert hS.2
    ext x; simp
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
    refine ⟨by rw [card_map, hS.1], ?_⟩
    rw [← gale_perm]; exact hS.2
  · intro S _; ext x; simp
  · intro S _; ext x; simp

end OMA.P_mo_475234

namespace OMA.P_mo_475234

open Finset Polynomial
open OMA.S_mo_475234

section geom
variable {d n : ℕ}

noncomputable def coefL (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (k : Fin d) : ℝ :=
  ℓ (fun j => if k = j then 1 else 0)

lemma ell_apply (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) : ℓ x = ∑ k, x k * coefL ℓ k := by
  rw [LinearMap.pi_apply_eq_sum_univ ℓ x]
  simp only [smul_eq_mul, coefL]

noncomputable def polyL (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ k : Fin d, C (coefL ℓ k) * X ^ (k.val + 1)

lemma eval_polyL (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) :
    (polyL ℓ).eval s = ℓ (momentCurve d s) := by
  rw [ell_apply, polyL, eval_finsetSum]
  apply sum_congr rfl
  intro k _
  simp only [eval_mul, eval_C, eval_pow, eval_X, momentCurve]
  ring

lemma natDegree_polyL (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) : (polyL ℓ).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := k.isLt; omega)

lemma coeff_polyL (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (k : Fin d) :
    (polyL ℓ).coeff (k.val + 1) = coefL ℓ k := by
  rw [polyL, finsetSum_coeff, sum_eq_single k]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro b _ hb
    rw [coeff_C_mul_X_pow, if_neg]
    intro h; apply hb; ext; omega
  · intro h; exact absurd (mem_univ k) h

lemma card_le_of_roots {Q : ℝ[X]} (hQ : Q ≠ 0) {t : Fin n → ℝ} (ht : Function.Injective t)
    (T : Finset (Fin n)) (hT : ∀ i ∈ T, Q.eval (t i) = 0) : T.card ≤ Q.natDegree := by
  have h : (T.image t).card ≤ Q.natDegree := by
    apply card_le_degree_of_subset_roots
    intro a ha
    rw [Finset.mem_val, Finset.mem_image] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [mem_roots hQ]; exact hT i hi
  rwa [card_image_of_injective _ ht] at h

lemma eval_expand {Q : ℝ[X]} (hQ : Q.natDegree ≤ d) (s : ℝ) :
    Q.eval s = Q.coeff 0 + ∑ k : Fin d, Q.coeff (k.val + 1) * s ^ (k.val + 1) := by
  rw [eval_eq_sum_range' (n := d + 1) (by omega), sum_range_succ', pow_zero, mul_one, add_comm,
    Fin.sum_univ_eq_sum_range (fun k => Q.coeff (k + 1) * s ^ (k + 1)) d]

noncomputable def ellQ (Q : ℝ[X]) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k : Fin d, Q.coeff (k.val + 1) • LinearMap.proj k

lemma ellQ_apply (Q : ℝ[X]) (x : Fin d → ℝ) :
    ellQ Q x = ∑ k : Fin d, Q.coeff (k.val + 1) * x k := by
  simp [ellQ]

lemma ellQ_moment {Q : ℝ[X]} (hQ : Q.natDegree ≤ d) (s : ℝ) :
    ellQ Q (momentCurve d s) = Q.eval s - Q.coeff 0 := by
  rw [ellQ_apply, eval_expand hQ]
  simp only [momentCurve]
  ring

lemma hull_sub_le (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (A : Set (Fin d → ℝ))
    (h : ∀ x ∈ A, ℓ x ≤ c) : ∀ x ∈ convexHull ℝ A, ℓ x ≤ c := by
  intro x hx
  have : convexHull ℝ A ⊆ ℓ ⁻¹' Set.Iic c :=
    convexHull_min (fun y hy => h y hy) ((convex_Iic c).linear_preimage ℓ)
  exact this hx

lemma hull_sub_eq (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (A : Set (Fin d → ℝ))
    (h : ∀ x ∈ A, ℓ x = c) : ∀ x ∈ convexHull ℝ A, ℓ x = c := by
  intro x hx
  have : convexHull ℝ A ⊆ ℓ ⁻¹' {c} :=
    convexHull_min (fun y hy => h y hy) ((convex_singleton c).linear_preimage ℓ)
  exact this hx

lemma face_eq (v : Fin n → (Fin d → ℝ)) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hle : ∀ i, ℓ (v i) ≤ c) :
    convexHull ℝ (Set.range v) ∩ {x | ℓ x = c} = convexHull ℝ (v '' {i | ℓ (v i) = c}) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxc⟩
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
    rw [affineCombination_eq_linear_combination _ _ _ hw1] at hxc ⊢
    simp only [Set.mem_ofPred_eq, map_sum, map_smul, smul_eq_mul] at hxc
    have hz : ∑ i ∈ s, w i * (c - ℓ (v i)) = 0 := by
      have : ∑ i ∈ s, w i * (c - ℓ (v i)) = c * ∑ i ∈ s, w i - ∑ i ∈ s, w i * ℓ (v i) := by
        rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
      rw [this, hw1, hxc]; ring
    have hzero := (sum_eq_zero_iff_of_nonneg
      (fun i hi => mul_nonneg (hw0 i hi) (sub_nonneg.mpr (hle i)))).1 hz
    have hsum : ∑ i ∈ s.filter (fun i => ℓ (v i) = c), w i • v i = ∑ i ∈ s, w i • v i := by
      apply sum_filter_of_ne
      intro i hi hne
      by_contra h
      apply hne
      rcases mul_eq_zero.1 (hzero i hi) with h1 | h1
      · rw [h1, zero_smul]
      · exact absurd (by linarith : ℓ (v i) = c) h
    have hw1' : ∑ i ∈ s.filter (fun i => ℓ (v i) = c), w i = 1 := by
      rw [← hw1]
      apply sum_filter_of_ne
      intro i hi hne
      by_contra h
      apply hne
      rcases mul_eq_zero.1 (hzero i hi) with h1 | h1
      · exact h1
      · exact absurd (by linarith : ℓ (v i) = c) h
    rw [← hsum, ← Finset.centerMass_eq_of_sum_1 (hw := hw1')]
    apply Finset.centerMass_mem_convexHull
    · intro i hi; exact hw0 i (mem_filter.1 hi).1
    · rw [hw1']; norm_num
    · intro i hi; exact ⟨i, (mem_filter.1 hi).2, rfl⟩
  · apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, hi⟩
    · exact (convex_convexHull ℝ _).inter ((convex_singleton c).linear_preimage ℓ)

lemma affInd {t : Fin n → ℝ} (ht : Function.Injective t) (T : Finset (Fin n))
    (hT : T.card ≤ d + 1) : AffineIndependent ℝ (fun i : T => momentCurve d (t i)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hws i0
  rw [weightedVSub_eq_linear_combination _ hw0] at hws
  have hmom : ∀ e ≤ d, ∑ i : T, w i * t i ^ e = 0 := by
    intro e he
    rcases e with _ | k
    · simpa using hw0
    · have := congrFun hws ⟨k, by omega⟩
      simpa [Finset.sum_apply, momentCurve] using this
  have hpoly : ∀ p : ℝ[X], p.natDegree ≤ d → ∑ i : T, w i * p.eval (t i) = 0 := by
    intro p hp
    simp_rw [eval_eq_sum_range' (n := d + 1) (by omega : p.natDegree < d + 1), mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro e he
    have := hmom e (by simp at he; omega)
    calc ∑ i : T, w i * (p.coeff e * t i ^ e) = p.coeff e * ∑ i : T, w i * t i ^ e := by
          rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      _ = 0 := by rw [this, mul_zero]
  set p : ℝ[X] := ∏ j ∈ univ.erase i0, (X - C (t j)) with hp
  have hdeg : p.natDegree ≤ d := by
    rw [hp, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe]
    omega
  have h := hpoly p hdeg
  rw [sum_eq_single i0] at h
  · have hne : p.eval (t i0) ≠ 0 := by
      rw [hp, eval_prod, prod_ne_zero_iff]
      intro j hj
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro h'
      exact (ne_of_mem_erase hj) (Subtype.ext (ht h').symm)
    exact (mul_eq_zero.1 h).resolve_right hne
  · intro j _ hj
    rw [hp, eval_prod, prod_eq_zero (mem_erase.2 ⟨hj, mem_univ j⟩)]
    · ring
    · simp
  · intro h; exact absurd (mem_univ i0) h

lemma finrank_hull {t : Fin n → ℝ} (ht : Function.Injective t) (T : Finset (Fin n))
    (hT : T.card ≤ d + 1) (hne : T.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ
      (convexHull ℝ ((fun i => momentCurve d (t i)) '' (T : Set (Fin n))))) = T.card - 1 := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, Set.image_eq_range]
  exact (affInd ht T hT).finrank_vectorSpan (by simp; have := hne.card_pos; omega)

lemma exists_notMem {S : Finset (Fin n)} (hn : d + 1 ≤ n) (hS : S.card = d) : ∃ j, j ∉ S := by
  by_contra hall
  push Not at hall
  have : S = univ := eq_univ_of_forall hall
  rw [this, card_univ, Fintype.card_fin] at hS
  omega

lemma gale_functional {t : Fin n → ℝ} (ht : Function.Injective t) {S : Finset (Fin n)}
    (hS : S.card = d) (hg : Gale t S) {j0 : Fin n} (hj0 : j0 ∉ S) (hSne : S.Nonempty) :
    ∃ (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), ℓ ≠ 0 ∧ (∀ i, ℓ (momentCurve d (t i)) ≤ c) ∧
      ∀ i, (ℓ (momentCurve d (t i)) = c ↔ i ∈ S) := by
  set pS : ℝ[X] := ∏ i ∈ S, (X - C (t i)) with hpS
  have hev : ∀ s, pS.eval s = ∏ i ∈ S, (s - t i) := by
    intro s; rw [hpS, eval_prod]; simp
  have hdeg : pS.natDegree = d := by
    rw [hpS, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp [hS]
  set Q : ℝ[X] := C (-(∏ k ∈ S, (t j0 - t k))) * pS with hQ
  have hQd : Q.natDegree ≤ d := (natDegree_C_mul_le _ _).trans hdeg.le
  have key : ∀ i, ellQ Q (momentCurve d (t i)) - (-Q.coeff 0) =
      -((∏ k ∈ S, (t j0 - t k)) * ∏ k ∈ S, (t i - t k)) := by
    intro i
    rw [ellQ_moment hQd, hQ, eval_mul, eval_C, hev]; ring
  have hzero : ∀ i ∈ S, ∏ k ∈ S, (t i - t k) = 0 := fun i hi => prod_eq_zero hi (sub_self _)
  have hle : ∀ i, ellQ Q (momentCurve d (t i)) ≤ -Q.coeff 0 := by
    intro i
    have := key i
    by_cases hi : i ∈ S
    · rw [hzero i hi, mul_zero, neg_zero] at this; linarith
    · have := hg j0 hj0 i hi; linarith
  have hiff : ∀ i, (ellQ Q (momentCurve d (t i)) = -Q.coeff 0 ↔ i ∈ S) := by
    intro i
    constructor
    · intro h
      by_contra hi
      have h1 := key i
      have h2 := hg j0 hj0 i hi
      rw [h, sub_self] at h1
      linarith
    · intro hi
      have := key i
      rw [hzero i hi, mul_zero, neg_zero] at this
      linarith
  refine ⟨ellQ Q, -Q.coeff 0, ?_, hle, hiff⟩
  intro h
  obtain ⟨s0, hs0⟩ := hSne
  have h1 := (hiff s0).2 hs0
  apply hj0
  apply (hiff j0).1
  simp only [h, LinearMap.zero_apply] at h1 ⊢
  exact h1

lemma isFacet_of_gale (hd : 1 ≤ d) {t : Fin n → ℝ} (ht : Function.Injective t)
    {S : Finset (Fin n)} (hS : S.card = d) (hg : Gale t S) {j0 : Fin n} (hj0 : j0 ∉ S) :
    IsFacet d (cyclicPolytope d n t)
      (convexHull ℝ ((fun i => momentCurve d (t i)) '' (S : Set (Fin n)))) := by
  have hSne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨ℓ, c, hℓ, hle, hiff⟩ := gale_functional ht hS hg hj0 hSne
  refine ⟨⟨ℓ, c, hℓ, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    exact hull_sub_le ℓ c _ (by rintro _ ⟨i, rfl⟩; exact hle i) x hx
  · rw [cyclicPolytope, face_eq _ ℓ c hle]
    congr 2
    ext i
    simp [hiff]
  · rw [convexHull_nonempty_iff]
    exact (Finset.coe_nonempty.2 hSne).image _
  · rw [finrank_hull ht S (by omega) hSne, hS]

lemma gale_of_isFacet (hd : 1 ≤ d) {t : Fin n → ℝ} (ht : Function.Injective t)
    {F : Set (Fin d → ℝ)} (hF : IsFacet d (cyclicPolytope d n t) F) :
    ∃ S : Finset (Fin n), (S.card = d ∧ Gale t S) ∧
      convexHull ℝ ((fun i => momentCurve d (t i)) '' (S : Set (Fin n))) = F := by
  obtain ⟨⟨ℓ, c, hℓ, hle, rfl⟩, hne, hrank⟩ := hF
  have hle' : ∀ i, ℓ (momentCurve d (t i)) ≤ c :=
    fun i => hle _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  set T := univ.filter (fun i => ℓ (momentCurve d (t i)) = c) with hTdef
  have hface : cyclicPolytope d n t ∩ {x | ℓ x = c} =
      convexHull ℝ ((fun i => momentCurve d (t i)) '' (T : Set (Fin n))) := by
    rw [cyclicPolytope, face_eq _ ℓ c hle', hTdef, coe_filter]
    simp
  set Q := polyL ℓ - C c with hQ
  have hQne : Q ≠ 0 := by
    intro h
    apply hℓ
    apply LinearMap.ext; intro x
    rw [ell_apply, LinearMap.zero_apply]
    apply sum_eq_zero; intro k _
    have := congrArg (fun p => p.coeff (k.val + 1)) h
    simp only [hQ, coeff_sub, coeff_C, coeff_polyL, coeff_zero] at this
    simp at this
    rw [this, mul_zero]
  have hQeval : ∀ s, Q.eval s = ℓ (momentCurve d s) - c := by
    intro s; rw [hQ, eval_sub, eval_C, eval_polyL]
  have hQdeg : Q.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_polyL ℓ) (by simp))
  have hTle : T.card ≤ d := (card_le_of_roots hQne ht T (fun i hi => by
    rw [hQeval, (mem_filter.1 hi).2, sub_self])).trans hQdeg
  have hTne : T.Nonempty := by
    rw [hface, convexHull_nonempty_iff, Set.image_nonempty] at hne
    exact Finset.coe_nonempty.1 hne
  have hTcard : T.card = d := by
    rw [hface, finrank_hull ht T (by omega) hTne] at hrank
    have := hTne.card_pos
    omega
  set pT : ℝ[X] := ∏ i ∈ T, (X - C (t i)) with hpT
  have hmon : pT.Monic := monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have hdegT : pT.natDegree = d := by
    rw [hpT, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp [hTcard]
  set R := Q - C (Q.coeff d) * pT with hR
  have hR0 : R = 0 := by
    by_contra hRne
    have h1 : T.card ≤ R.natDegree := card_le_of_roots hRne ht T (fun i hi => by
      rw [hR, eval_sub, eval_mul, eval_C, hpT, eval_prod, prod_eq_zero hi (by simp), hQeval,
        (mem_filter.1 hi).2]
      ring)
    have h2 : R.natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le hQdeg ((natDegree_C_mul_le _ _).trans hdegT.le))
    have h3 : R.coeff d = 0 := by
      rw [hR, coeff_sub, coeff_C_mul, ← hdegT, hmon.coeff_natDegree, mul_one, sub_self]
    have h4 : R.natDegree < d := by
      rcases lt_or_eq_of_le h2 with h | h
      · exact h
      · exfalso; apply hRne; rw [← leadingCoeff_eq_zero, leadingCoeff, h, h3]
    omega
  have hQfac : ∀ s, Q.eval s = Q.coeff d * ∏ i ∈ T, (s - t i) := by
    intro s
    have := congrArg (eval s) hR0
    rw [hR, eval_sub, eval_mul, eval_C, eval_zero, sub_eq_zero, hpT, eval_prod] at this
    rw [this]
    simp
  refine ⟨T, ⟨hTcard, ?_⟩, hface.symm⟩
  intro j hj j' hj'
  have hlt : ∀ i ∉ T, Q.eval (t i) < 0 := by
    intro i hi
    rw [hQeval]
    have h1 := hle' i
    have h2 : ℓ (momentCurve d (t i)) ≠ c := fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
    have := lt_of_le_of_ne h1 h2
    linarith
  have a := hlt j hj
  have b := hlt j' hj'
  rw [hQfac] at a b
  nlinarith [mul_pos_of_neg_of_neg a b, sq_nonneg (Q.coeff d)]

lemma hull_sub_of_gale (hn : d + 1 ≤ n) {t : Fin n → ℝ} (ht : Function.Injective t)
    {A B : Finset (Fin n)} (hB : B.card = d ∧ Gale t B) (hBne : B.Nonempty)
    (hAB : convexHull ℝ ((fun i => momentCurve d (t i)) '' (A : Set (Fin n))) =
      convexHull ℝ ((fun i => momentCurve d (t i)) '' (B : Set (Fin n)))) : A ⊆ B := by
  intro i hi
  obtain ⟨j0, hj0⟩ := exists_notMem hn hB.1
  obtain ⟨ℓ, c, -, -, hiff⟩ := gale_functional ht hB.1 hB.2 hj0 hBne
  have hmem : momentCurve d (t i) ∈
      convexHull ℝ ((fun i => momentCurve d (t i)) '' (B : Set (Fin n))) := by
    rw [← hAB]; exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have := hull_sub_eq ℓ c _ (by rintro _ ⟨k, hk, rfl⟩; exact (hiff k).2 hk) _ hmem
  exact (hiff i).1 this

theorem facets_count (d n : ℕ) (t : Fin n → ℝ) (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (ht : Function.Injective t) :
    {F : Set (Fin d → ℝ) | IsFacet d (cyclicPolytope d n t) F}.ncard = G n d 0 + G n d 1 := by
  have hset : {F : Set (Fin d → ℝ) | IsFacet d (cyclicPolytope d n t) F} =
      (fun S : Finset (Fin n) =>
        convexHull ℝ ((fun i => momentCurve d (t i)) '' (S : Set (Fin n)))) ''
        {S | S.card = d ∧ Gale t S} := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hF; exact gale_of_isFacet hd ht hF
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨j0, hj0⟩ := exists_notMem hn hS.1
      exact isFacet_of_gale hd ht hS.1 hS.2 hj0
  rw [hset, Set.InjOn.ncard_image]
  · rw [← card_gale ht (by omega), ← Set.ncard_coe_finset]
    congr 1
    ext S
    simp
  · intro S hS S' hS' h
    have hS1 : S.card = d ∧ Gale t S := hS
    have hS2 : S'.card = d ∧ Gale t S' := hS'
    exact eq_of_subset_of_card_le
      (hull_sub_of_gale hn ht hS2 (card_pos.1 (by omega)) h)
      (by rw [hS1.1, hS2.1])

end geom

end OMA.P_mo_475234

theorem OMA.solution : type_of% @OMA.S_mo_475234.main := by
  intro d n t hd hn ht
  rw [OMA.P_mo_475234.facets_count d n t hd hn ht]
  exact OMA.P_mo_475234.G_total hd hn
