import OMAReductions.R_wpc_log_rank_conjecture_R6
import Mathlib

namespace OMA.WpcLogRankH2Proof

open Classical
open OMA.S_wpc_log_rank_conjecture

private noncomputable def aliceSend {X Y α : Type} :
    (k : ℕ) → (L : List α) → (X → Option α) → (α → Protocol X Y) → Protocol X Y → Protocol X Y
  | 0, L, _, cont, dflt =>
      match L with
      | a :: _ => cont a
      | [] => dflt
  | k + 1, L, pick, cont, dflt =>
      let L0 := L.take (2 ^ k)
      let L1 := L.drop (2 ^ k)
      Protocol.alice
        (fun x => match pick x with
          | some a => decide (a ∈ L1)
          | none => false)
        (aliceSend k L0 pick cont dflt)
        (aliceSend k L1 pick cont dflt)

private lemma aliceSend_depth {X Y α : Type} (k : ℕ) (L : List α)
    (pick : X → Option α) (cont : α → Protocol X Y) (dflt : Protocol X Y) (D : ℕ)
    (hdflt : dflt.depth ≤ D) (hcont : ∀ a ∈ L, (cont a).depth ≤ D) :
    (aliceSend k L pick cont dflt).depth ≤ k + D := by
  induction k generalizing L with
  | zero =>
      cases L with
      | nil => simpa [aliceSend] using hdflt
      | cons a tl =>
          simpa [aliceSend] using hcont a (List.mem_cons_self)
  | succ k ih =>
      simp only [aliceSend, Protocol.depth]
      have h0 : (aliceSend k (L.take (2 ^ k)) pick cont dflt).depth ≤ k + D :=
        ih (L.take (2 ^ k)) (fun a ha => hcont a (List.mem_of_mem_take ha))
      have h1 : (aliceSend k (L.drop (2 ^ k)) pick cont dflt).depth ≤ k + D :=
        ih (L.drop (2 ^ k)) (fun a ha => hcont a (List.mem_of_mem_drop ha))
      omega

private lemma aliceSend_eval {X Y α : Type} (k : ℕ) (L : List α)
    (pick : X → Option α) (cont : α → Protocol X Y) (dflt : Protocol X Y)
    (x : X) (y : Y) (a : α)
    (hlen : L.length ≤ 2 ^ k) (hpick : pick x = some a) (hmem : a ∈ L) :
    (aliceSend k L pick cont dflt).eval x y = (cont a).eval x y := by
  induction k generalizing L with
  | zero =>
      cases L with
      | nil => cases hmem
      | cons b tl =>
          have htl : tl = [] := by
            cases tl with
            | nil => rfl
            | cons _ _ => simp at hlen
          subst htl
          have hab : a = b := by simpa using hmem
          subst hab
          rfl
  | succ k ih =>
      simp only [aliceSend, Protocol.eval, hpick]
      by_cases h1 : a ∈ L.drop (2 ^ k)
      · simp only [decide_eq_true h1, ↓reduceIte]
        have hlen1 : (L.drop (2 ^ k)).length ≤ 2 ^ k := by
          rw [List.length_drop]
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
        exact ih (L.drop (2 ^ k)) hlen1 h1
      · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
        have hlen0 : (L.take (2 ^ k)).length ≤ 2 ^ k := by
          rw [List.length_take]
          exact Nat.min_le_left _ _
        have h0 : a ∈ L.take (2 ^ k) := by
          have hcat : a ∈ L.take (2 ^ k) ++ L.drop (2 ^ k) := by
            rwa [List.take_append_drop]
          rcases List.mem_append.mp hcat with ha0 | ha1
          · exact ha0
          · exact False.elim (h1 ha1)
        exact ih (L.take (2 ^ k)) hlen0 h0

private noncomputable def bobSend {X Y α : Type} :
    (k : ℕ) → (L : List α) → (Y → Option α) → (α → Protocol X Y) → Protocol X Y → Protocol X Y
  | 0, L, _, cont, dflt =>
      match L with
      | a :: _ => cont a
      | [] => dflt
  | k + 1, L, pick, cont, dflt =>
      let L0 := L.take (2 ^ k)
      let L1 := L.drop (2 ^ k)
      Protocol.bob
        (fun y => match pick y with
          | some a => decide (a ∈ L1)
          | none => false)
        (bobSend k L0 pick cont dflt)
        (bobSend k L1 pick cont dflt)

private lemma bobSend_depth {X Y α : Type} (k : ℕ) (L : List α)
    (pick : Y → Option α) (cont : α → Protocol X Y) (dflt : Protocol X Y) (D : ℕ)
    (hdflt : dflt.depth ≤ D) (hcont : ∀ a ∈ L, (cont a).depth ≤ D) :
    (bobSend k L pick cont dflt).depth ≤ k + D := by
  induction k generalizing L with
  | zero =>
      cases L with
      | nil => simpa [bobSend] using hdflt
      | cons a tl =>
          simpa [bobSend] using hcont a (List.mem_cons_self)
  | succ k ih =>
      simp only [bobSend, Protocol.depth]
      have h0 : (bobSend k (L.take (2 ^ k)) pick cont dflt).depth ≤ k + D :=
        ih (L.take (2 ^ k)) (fun a ha => hcont a (List.mem_of_mem_take ha))
      have h1 : (bobSend k (L.drop (2 ^ k)) pick cont dflt).depth ≤ k + D :=
        ih (L.drop (2 ^ k)) (fun a ha => hcont a (List.mem_of_mem_drop ha))
      omega

private lemma bobSend_eval {X Y α : Type} (k : ℕ) (L : List α)
    (pick : Y → Option α) (cont : α → Protocol X Y) (dflt : Protocol X Y)
    (x : X) (y : Y) (a : α)
    (hlen : L.length ≤ 2 ^ k) (hpick : pick y = some a) (hmem : a ∈ L) :
    (bobSend k L pick cont dflt).eval x y = (cont a).eval x y := by
  induction k generalizing L with
  | zero =>
      cases L with
      | nil => cases hmem
      | cons b tl =>
          have htl : tl = [] := by
            cases tl with
            | nil => rfl
            | cons _ _ => simp at hlen
          subst htl
          have hab : a = b := by simpa using hmem
          subst hab
          rfl
  | succ k ih =>
      simp only [bobSend, Protocol.eval, hpick]
      by_cases h1 : a ∈ L.drop (2 ^ k)
      · simp only [decide_eq_true h1, ↓reduceIte]
        have hlen1 : (L.drop (2 ^ k)).length ≤ 2 ^ k := by
          rw [List.length_drop]
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
        exact ih (L.drop (2 ^ k)) hlen1 h1
      · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
        have hlen0 : (L.take (2 ^ k)).length ≤ 2 ^ k := by
          rw [List.length_take]
          exact Nat.min_le_left _ _
        have h0 : a ∈ L.take (2 ^ k) := by
          have hcat : a ∈ L.take (2 ^ k) ++ L.drop (2 ^ k) := by
            rwa [List.take_append_drop]
          rcases List.mem_append.mp hcat with ha0 | ha1
          · exact ha0
          · exact False.elim (h1 ha1)
        exact ih (L.take (2 ^ k)) hlen0 h0

private def shrinkSteps : ℕ → ℕ
  | 0 => 0
  | n + 1 => shrinkSteps (3 * (n + 1) / 4) + 1
termination_by n => n
decreasing_by omega

private lemma shrinkSteps_mono {m n : ℕ} (h : m ≤ n) : shrinkSteps m ≤ shrinkSteps n := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
      cases m with
      | zero =>
          simp [shrinkSteps]
      | succ m' =>
          cases n with
          | zero => omega
          | succ n' =>
              rw [shrinkSteps, shrinkSteps]
              have hstep : 3 * (m' + 1) / 4 ≤ 3 * (n' + 1) / 4 := by omega
              have hlt : 3 * (n' + 1) / 4 < n' + 1 := by omega
              have := ih (3 * (n' + 1) / 4) hlt hstep
              omega

private lemma shrinkSteps_step {m n : ℕ} (hn : 0 < n) (hm : m ≤ 3 * n / 4) :
    shrinkSteps m + 1 ≤ shrinkSteps n := by
  cases n with
  | zero => omega
  | succ n' =>
      rw [shrinkSteps]
      have := shrinkSteps_mono hm
      omega

private lemma shrinkSteps_le_succ_step (n : ℕ) :
    shrinkSteps n ≤ shrinkSteps (3 * n / 4) + 1 := by
  cases n with
  | zero => simp [shrinkSteps]
  | succ n' =>
      rw [shrinkSteps]

private lemma shrinkSteps_le_pow (b : ℕ) : ∀ n, n ≤ 2 ^ b → shrinkSteps n ≤ 3 * b + 1 := by
  induction b with
  | zero =>
      intro n hn
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp [shrinkSteps]
  | succ b ih =>
      intro n hn
      have hn3 : 3 * (3 * (3 * n / 4) / 4) / 4 ≤ 2 ^ b := by
        have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
        omega
      have h1 := shrinkSteps_le_succ_step n
      have h2 := shrinkSteps_le_succ_step (3 * n / 4)
      have h3 := shrinkSteps_le_succ_step (3 * (3 * n / 4) / 4)
      have h4 := ih (3 * (3 * (3 * n / 4) / 4) / 4) hn3
      omega

private lemma rect_disjoint {X Y : Type} {f : X → Y → Bool}
    {S R : Finset X × Finset Y}
    (hS : ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true)
    (hR : ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = false) :
    Disjoint S.1 R.1 ∨ Disjoint S.2 R.2 := by
  by_contra h
  rw [not_or] at h
  rcases Finset.not_disjoint_iff.mp h.1 with ⟨x, hxS, hxR⟩
  rcases Finset.not_disjoint_iff.mp h.2 with ⟨y, hyS, hyR⟩
  have ht := hS x hxS y hyS
  have hf := hR x hxR y hyR
  rw [ht] at hf
  cases hf

private lemma zBad_card_le {X Y : Type} {f : X → Y → Bool}
    (W' Z' : Finset (Finset X × Finset Y))
    (hW1 : ∀ S ∈ W', ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true)
    (hZ1 : ∀ R ∈ Z', ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = false) :
    let Wgood := W'.filter (fun S => 2 * (Z'.filter (fun R => ¬ Disjoint S.1 R.1)).card ≤ Z'.card)
    let Wrem := W' \ Wgood
    let Zgood := Z'.filter (fun R =>
      4 * (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card ≤ 3 * Wrem.card)
    let Zbad := Z' \ Zgood
    Wrem.Nonempty → Zbad.card ≤ 3 * Z'.card / 4 := by
  intro Wgood Wrem Zgood Zbad hWrem
  have hS_bound : ∀ S ∈ Wrem,
      2 * (Z'.filter (fun R => ¬ Disjoint S.2 R.2)).card ≤ Z'.card := by
    intro S hS
    have hSin : S ∈ W' := (Finset.mem_sdiff.mp hS).1
    have hSnot : S ∉ Wgood := (Finset.mem_sdiff.mp hS).2
    have hgt : Z'.card < 2 * (Z'.filter (fun R => ¬ Disjoint S.1 R.1)).card := by
      simp only [Wgood, Finset.mem_filter, hSin, true_and, not_le] at hSnot
      exact hSnot
    have hsub : Z'.filter (fun R => ¬ Disjoint S.2 R.2) ⊆
        Z'.filter (fun R => Disjoint S.1 R.1) := by
      intro R hR
      rw [Finset.mem_filter] at hR ⊢
      refine ⟨hR.1, ?_⟩
      rcases rect_disjoint (hW1 S hSin) (hZ1 R hR.1) with hd1 | hd2
      · exact hd1
      · exact False.elim (hR.2 hd2)
    have hcard_le := Finset.card_le_card hsub
    have hpart : (Z'.filter (fun R => Disjoint S.1 R.1)).card +
        (Z'.filter (fun R => ¬ Disjoint S.1 R.1)).card = Z'.card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ R ∈ Z', (if Disjoint S.1 R.1 then 1 else 0) +
          (if ¬ Disjoint S.1 R.1 then 1 else 0) = 1 := by
        intro R _
        by_cases hD : Disjoint S.1 R.1 <;> simp [hD]
      rw [Finset.sum_congr rfl h1]
      simp
    omega
  have hR_bound : ∀ R ∈ Zbad,
      3 * Wrem.card ≤ 4 * (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card := by
    intro R hR
    have hRin : R ∈ Z' := (Finset.mem_sdiff.mp hR).1
    have hRnot : R ∉ Zgood := (Finset.mem_sdiff.mp hR).2
    simp only [Zgood, Finset.mem_filter, hRin, true_and, not_le] at hRnot
    omega
  have hdouble :
      ∑ R ∈ Z', (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card =
      ∑ S ∈ Wrem, (Z'.filter (fun R => ¬ Disjoint S.2 R.2)).card := by
    calc ∑ R ∈ Z', (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card
        = ∑ R ∈ Z', ∑ S ∈ Wrem, if ¬ Disjoint S.2 R.2 then 1 else 0 := by
            simp [Finset.card_filter]
      _ = ∑ S ∈ Wrem, ∑ R ∈ Z', if ¬ Disjoint S.2 R.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ Wrem, (Z'.filter (fun R => ¬ Disjoint S.2 R.2)).card := by
            simp [Finset.card_filter]
  have hlow :
      Zbad.card * (3 * Wrem.card) ≤
      4 * ∑ R ∈ Z', (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card := by
    calc Zbad.card * (3 * Wrem.card)
        = ∑ _R ∈ Zbad, (3 * Wrem.card) := by simp
      _ ≤ ∑ R ∈ Zbad, 4 * (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card :=
            Finset.sum_le_sum hR_bound
      _ = 4 * ∑ R ∈ Zbad, (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card := by
            rw [Finset.mul_sum]
      _ ≤ 4 * ∑ R ∈ Z', (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card := by
            exact Nat.mul_le_mul_left 4
              (Finset.sum_le_sum_of_subset (Finset.sdiff_subset : Zbad ⊆ Z'))
  have hhigh :
      2 * ∑ S ∈ Wrem, (Z'.filter (fun R => ¬ Disjoint S.2 R.2)).card ≤
      Wrem.card * Z'.card := by
    calc 2 * ∑ S ∈ Wrem, (Z'.filter (fun R => ¬ Disjoint S.2 R.2)).card
        = ∑ S ∈ Wrem, 2 * (Z'.filter (fun R => ¬ Disjoint S.2 R.2)).card := by
            rw [Finset.mul_sum]
      _ ≤ ∑ _S ∈ Wrem, Z'.card := Finset.sum_le_sum hS_bound
      _ = Wrem.card * Z'.card := by simp
  have hmul : 3 * Zbad.card * Wrem.card ≤ 2 * Z'.card * Wrem.card := by
    have h1 : Zbad.card * (3 * Wrem.card) ≤ 2 * (Wrem.card * Z'.card) := by
      rw [hdouble] at hlow
      omega
    linarith
  have hpos : 0 < Wrem.card := Finset.card_pos.mpr hWrem
  have h32 : 3 * Zbad.card ≤ 2 * Z'.card := Nat.le_of_mul_le_mul_right hmul hpos
  omega

private noncomputable def buildProto {X Y : Type} (b : ℕ) :
    ℕ → Finset (Finset X × Finset Y) → Finset (Finset X × Finset Y) → Protocol X Y
  | 0, W', _ =>
      if W' = ∅ then Protocol.leaf false else Protocol.leaf true
  | fuel + 1, W', Z' =>
      if W' = ∅ then Protocol.leaf false
      else if Z' = ∅ then Protocol.leaf true
      else
        let Wgood := W'.filter (fun S =>
          2 * (Z'.filter (fun R => ¬ Disjoint S.1 R.1)).card ≤ Z'.card)
        let Wrem := W' \ Wgood
        let Zgood := Z'.filter (fun R =>
          4 * (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card ≤ 3 * Wrem.card)
        let Zbad := Z' \ Zgood
        let pA : X → Bool := fun x => decide (∃ S ∈ Wgood, x ∈ S.1)
        let pickA : X → Option (Finset X × Finset Y) := fun x =>
          if h : ∃ S ∈ Wgood, x ∈ S.1 then some h.choose else none
        let q1 : Protocol X Y :=
          aliceSend b Wgood.toList pickA
            (fun S => buildProto b fuel W' (Z'.filter (fun R => ¬ Disjoint S.1 R.1)))
            (Protocol.leaf false)
        let q0 : Protocol X Y :=
          if Wrem = ∅ then Protocol.leaf false
          else
            let pB : Y → Bool := fun y => decide (∃ R ∈ Zgood, y ∈ R.2)
            let pickB : Y → Option (Finset X × Finset Y) := fun y =>
              if h : ∃ R ∈ Zgood, y ∈ R.2 then some h.choose else none
            let r1 : Protocol X Y :=
              bobSend b Zgood.toList pickB
                (fun R => buildProto b fuel (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)) Z')
                (Protocol.leaf false)
            let r0 : Protocol X Y := buildProto b fuel Wrem Zbad
            Protocol.bob pB r0 r1
        Protocol.alice pA q0 q1

private lemma buildProto_depth {X Y : Type} (b fuel : ℕ) :
    ∀ W' Z' : Finset (Finset X × Finset Y),
      (buildProto b fuel W' Z').depth ≤ fuel * (b + 2) := by
  induction fuel with
  | zero =>
      intro W' Z'
      unfold buildProto
      split_ifs <;> simp [Protocol.depth]
  | succ fuel ih =>
      intro W' Z'
      unfold buildProto
      split_ifs with hW hZ
      · simp [Protocol.depth]
      · simp [Protocol.depth]
      · dsimp only
        simp only [Protocol.depth]
        have hstep : b + fuel * (b + 2) + 1 + 1 ≤ (fuel + 1) * (b + 2) := by
          have : (fuel + 1) * (b + 2) = b + fuel * (b + 2) + 2 := by ring
          omega
        refine le_trans (Nat.add_le_add_right (max_le ?_ ?_) 1) hstep
        · split_ifs
          · simp [Protocol.depth]
          · simp only [Protocol.depth]
            refine Nat.add_le_add_right (max_le ?_ ?_) 1
            · exact (ih _ _).trans (by omega)
            · apply bobSend_depth
              · simp [Protocol.depth]
              · intro R _
                exact ih _ Z'
        · refine (aliceSend_depth _ _ _ _ _ (fuel * (b + 2)) ?_ ?_).trans (by omega)
          · simp [Protocol.depth]
          · intro S _
            exact ih W' _

private lemma buildProto_eval {X Y : Type} {f : X → Y → Bool} (b fuel : ℕ) :
    ∀ (W' Z' : Finset (Finset X × Finset Y)) (x : X) (y : Y),
      (∀ S ∈ W', ∀ x' ∈ S.1, ∀ y' ∈ S.2, f x' y' = true) →
      (∀ R ∈ Z', ∀ x' ∈ R.1, ∀ y' ∈ R.2, f x' y' = false) →
      (f x y = true → ∃ S ∈ W', x ∈ S.1 ∧ y ∈ S.2) →
      (f x y = false → ∃ R ∈ Z', x ∈ R.1 ∧ y ∈ R.2) →
      W'.card ≤ 2 ^ b →
      Z'.card ≤ 2 ^ b →
      shrinkSteps W'.card + shrinkSteps Z'.card ≤ fuel →
      (buildProto b fuel W' Z').eval x y = f x y := by
  induction fuel with
  | zero =>
      intro W' Z' x y _ _ hcov1 hcov0 _ _ hpot
      have hW0 : shrinkSteps W'.card = 0 := by omega
      have hZ0 : shrinkSteps Z'.card = 0 := by omega
      have hWe : W' = ∅ := by
        rw [← Finset.card_eq_zero]
        cases hc : W'.card with
        | zero => rfl
        | succ k =>
            rw [hc, shrinkSteps] at hW0
            omega
      have hZe : Z' = ∅ := by
        rw [← Finset.card_eq_zero]
        cases hc : Z'.card with
        | zero => rfl
        | succ k =>
            rw [hc, shrinkSteps] at hZ0
            omega
      cases hf : f x y with
      | false =>
          rcases hcov0 hf with ⟨R, hR, _⟩
          simp [hZe] at hR
      | true =>
          rcases hcov1 hf with ⟨S, hS, _⟩
          simp [hWe] at hS
  | succ fuel ih =>
      intro W' Z' x y hW1 hZ1 hcov1 hcov0 hWcard hZcard hpot
      unfold buildProto
      split_ifs with hWe hZe
      · simp only [Protocol.eval]
        cases hf : f x y with
        | false => rfl
        | true =>
            rcases hcov1 hf with ⟨S, hS, _⟩
            simp [hWe] at hS
      · simp only [Protocol.eval]
        cases hf : f x y with
        | true => rfl
        | false =>
            rcases hcov0 hf with ⟨R, hR, _⟩
            simp [hZe] at hR
      · dsimp only
        set Wgood := W'.filter (fun S =>
          2 * (Z'.filter (fun R => ¬ Disjoint S.1 R.1)).card ≤ Z'.card)
        set Wrem := W' \ Wgood
        set Zgood := Z'.filter (fun R =>
          4 * (Wrem.filter (fun S => ¬ Disjoint S.2 R.2)).card ≤ 3 * Wrem.card)
        set Zbad := Z' \ Zgood
        have hWpos : 0 < W'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hWe)
        have hZpos : 0 < Z'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hZe)
        simp only [Protocol.eval]
        by_cases hA : ∃ S ∈ Wgood, x ∈ S.1
        · simp only [decide_eq_true hA, ↓reduceIte]
          set S0 := hA.choose
          have hS0_mem : S0 ∈ Wgood := hA.choose_spec.1
          have hS0_x : x ∈ S0.1 := hA.choose_spec.2
          have hlenA : Wgood.toList.length ≤ 2 ^ b := by
            rw [Finset.length_toList]
            exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hWcard
          have hpickA : (if h : ∃ S ∈ Wgood, x ∈ S.1 then some h.choose else none) = some S0 := by
            simp [hA, S0]
          rw [aliceSend_eval b Wgood.toList _ _ _ x y S0 hlenA hpickA
            (Finset.mem_toList.mpr hS0_mem)]
          set Znext := Z'.filter (fun R => ¬ Disjoint S0.1 R.1)
          have hZnext_sub : Znext ⊆ Z' := Finset.filter_subset _ _
          have hZnext_card : Znext.card ≤ 3 * Z'.card / 4 := by
            have hhalf : 2 * Znext.card ≤ Z'.card := (Finset.mem_filter.mp hS0_mem).2
            omega
          have hZstep : shrinkSteps Znext.card + 1 ≤ shrinkSteps Z'.card :=
            shrinkSteps_step hZpos hZnext_card
          apply ih W' Znext x y hW1
          · intro R hR
            exact hZ1 R (hZnext_sub hR)
          · exact hcov1
          · intro hf
            rcases hcov0 hf with ⟨R, hR, hxR, hyR⟩
            refine ⟨R, Finset.mem_filter.mpr ⟨hR, ?_⟩, hxR, hyR⟩
            exact Finset.not_disjoint_iff.mpr ⟨x, hS0_x, hxR⟩
          · exact hWcard
          · exact (Finset.card_le_card hZnext_sub).trans hZcard
          · omega
        · simp only [decide_eq_false hA, Bool.false_eq_true, ↓reduceIte]
          by_cases hWrem_e : Wrem = ∅
          · simp only [hWrem_e, ↓reduceIte, Protocol.eval]
            cases hf : f x y with
            | false => rfl
            | true =>
                rcases hcov1 hf with ⟨S, hS, hxS, _⟩
                have hSin : S ∈ Wgood := by
                  by_contra hnot
                  have : S ∈ Wrem := Finset.mem_sdiff.mpr ⟨hS, hnot⟩
                  simp [hWrem_e] at this
                exact False.elim (hA ⟨S, hSin, hxS⟩)
          · simp only [hWrem_e, ↓reduceIte, Protocol.eval]
            have hWrem_ne : Wrem.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWrem_e
            have hWrem_sub : Wrem ⊆ W' := Finset.sdiff_subset
            have hcov1_rem : f x y = true → ∃ S ∈ Wrem, x ∈ S.1 ∧ y ∈ S.2 := by
              intro hf
              rcases hcov1 hf with ⟨S, hS, hxS, hyS⟩
              have hSnot : S ∉ Wgood := fun hgood => hA ⟨S, hgood, hxS⟩
              exact ⟨S, Finset.mem_sdiff.mpr ⟨hS, hSnot⟩, hxS, hyS⟩
            by_cases hB : ∃ R ∈ Zgood, y ∈ R.2
            · simp only [decide_eq_true hB, ↓reduceIte]
              set R0 := hB.choose
              have hR0_mem : R0 ∈ Zgood := hB.choose_spec.1
              have hR0_y : y ∈ R0.2 := hB.choose_spec.2
              have hlenB : Zgood.toList.length ≤ 2 ^ b := by
                rw [Finset.length_toList]
                exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hZcard
              have hpickB :
                  (if h : ∃ R ∈ Zgood, y ∈ R.2 then some h.choose else none) = some R0 := by
                simp [hB, R0]
              rw [bobSend_eval b Zgood.toList _ _ _ x y R0 hlenB hpickB
                (Finset.mem_toList.mpr hR0_mem)]
              set Wnext := Wrem.filter (fun S => ¬ Disjoint S.2 R0.2)
              have hWnext_sub : Wnext ⊆ W' := (Finset.filter_subset _ _).trans hWrem_sub
              have hWnext_card : Wnext.card ≤ 3 * W'.card / 4 := by
                have h34 : 4 * Wnext.card ≤ 3 * Wrem.card := (Finset.mem_filter.mp hR0_mem).2
                have hle : Wrem.card ≤ W'.card := Finset.card_le_card hWrem_sub
                omega
              have hWstep : shrinkSteps Wnext.card + 1 ≤ shrinkSteps W'.card :=
                shrinkSteps_step hWpos hWnext_card
              apply ih Wnext Z' x y
              · intro S hS
                exact hW1 S (hWnext_sub hS)
              · exact hZ1
              · intro hf
                rcases hcov1_rem hf with ⟨S, hS, hxS, hyS⟩
                refine ⟨S, Finset.mem_filter.mpr ⟨hS, ?_⟩, hxS, hyS⟩
                exact Finset.not_disjoint_iff.mpr ⟨y, hyS, hR0_y⟩
              · exact hcov0
              · exact (Finset.card_le_card hWnext_sub).trans hWcard
              · exact hZcard
              · omega
            · simp only [decide_eq_false hB, Bool.false_eq_true, ↓reduceIte]
              have hZbad_sub : Zbad ⊆ Z' := Finset.sdiff_subset
              have hZbad_card : Zbad.card ≤ 3 * Z'.card / 4 :=
                zBad_card_le W' Z' hW1 hZ1 hWrem_ne
              have hZstep : shrinkSteps Zbad.card + 1 ≤ shrinkSteps Z'.card :=
                shrinkSteps_step hZpos hZbad_card
              have hWmono : shrinkSteps Wrem.card ≤ shrinkSteps W'.card :=
                shrinkSteps_mono (Finset.card_le_card hWrem_sub)
              apply ih Wrem Zbad x y
              · intro S hS
                exact hW1 S (hWrem_sub hS)
              · intro R hR
                exact hZ1 R (hZbad_sub hR)
              · exact hcov1_rem
              · intro hf
                rcases hcov0 hf with ⟨R, hR, hxR, hyR⟩
                have hRnot : R ∉ Zgood := fun hgood => hB ⟨R, hgood, hyR⟩
                exact ⟨R, Finset.mem_sdiff.mpr ⟨hR, hRnot⟩, hxR, hyR⟩
              · exact (Finset.card_le_card hWrem_sub).trans hWcard
              · exact (Finset.card_le_card hZbad_sub).trans hZcard
              · omega

end OMA.WpcLogRankH2Proof

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R6.H2 := by
  intro X Y _ _ _ _ f b W Z hW1 hWc hZ1 hZc hWcard hZcard
  let P := OMA.WpcLogRankH2Proof.buildProto b (6 * b + 2) W Z
  have hPeval : ∀ x y, P.eval x y = f x y := by
    intro x y
    apply OMA.WpcLogRankH2Proof.buildProto_eval b (6 * b + 2) W Z x y hW1 hZ1
      (hWc x y) (hZc x y) hWcard hZcard
    have h1 := OMA.WpcLogRankH2Proof.shrinkSteps_le_pow b W.card hWcard
    have h2 := OMA.WpcLogRankH2Proof.shrinkSteps_le_pow b Z.card hZcard
    omega
  have hPdepth : P.depth ≤ 9 * (b + 2) ^ 2 := by
    have hd := OMA.WpcLogRankH2Proof.buildProto_depth b (6 * b + 2) W Z
    nlinarith
  have hle : OMA.S_wpc_log_rank_conjecture.commComplexity f ≤ P.depth :=
    Nat.sInf_le ⟨P, rfl, hPeval⟩
  exact hle.trans hPdepth
