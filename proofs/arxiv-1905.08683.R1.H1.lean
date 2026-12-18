import OMAReductions.R_arxiv_1905_08683_R1

-- Step arxiv-1905.08683.R1.H1: hypothesis H1 of reduction arxiv-1905.08683.R1
-- Credit: @green-notes
-- Proof of Moews (1992) / Snevily-Foster (2000): pi(G box H) <= pi(G) * pi(H)
-- for connected G with the 2-pebbling property and any finite tree H.

namespace OMA.Proof_arxiv_1905_08683_R1_H1

open OMA.S_arxiv_1905_08683

section PebblingHelpers

private def SolvableK {V : Type} (G : SimpleGraph V) (D : V → ℕ) (r : V) (k : ℕ) : Prop :=
  ∃ D' : V → ℕ, Relation.ReflTransGen (Move G) D D' ∧ k ≤ D' r

open Classical in
private def HasTwoPebblingProperty {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (D : V → ℕ) (r : V),
    2 * pebblingNumber G + 1 ≤
      (∑ v : V, D v) + (Finset.univ.filter (fun v : V => 0 < D v)).card →
    SolvableK G D r 2

private lemma move_add_right {V : Type} {G : SimpleGraph V} {D D' E : V → ℕ}
    (h : Move G D D') : Move G (fun v => D v + E v) (fun v => D' v + E v) := by
  rcases h with ⟨u, v, huv, h2, hupd⟩
  refine ⟨u, v, huv, by dsimp only; omega, fun w => ?_⟩
  have hw := hupd w
  dsimp only
  omega

private lemma moves_add_right {V : Type} {G : SimpleGraph V} {D D' E : V → ℕ}
    (h : Relation.ReflTransGen (Move G) D D') :
    Relation.ReflTransGen (Move G) (fun v => D v + E v) (fun v => D' v + E v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (move_add_right hstep)

private lemma moves_add {V : Type} {G : SimpleGraph V} {D₁ D₁' D₂ D₂' : V → ℕ}
    (h₁ : Relation.ReflTransGen (Move G) D₁ D₁')
    (h₂ : Relation.ReflTransGen (Move G) D₂ D₂') :
    Relation.ReflTransGen (Move G) (fun v => D₁ v + D₂ v) (fun v => D₁' v + D₂' v) := by
  have ha := moves_add_right (E := D₂) h₁
  have hb := moves_add_right (E := D₁') h₂
  have hcomm1 : (fun v => D₁' v + D₂ v) = (fun v => D₂ v + D₁' v) := by
    funext v; exact Nat.add_comm _ _
  have hcomm2 : (fun v => D₂' v + D₁' v) = (fun v => D₁' v + D₂' v) := by
    funext v; exact Nat.add_comm _ _
  rw [hcomm1] at ha
  rw [hcomm2] at hb
  exact ha.trans hb

private lemma solvableK_mono {V : Type} {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {r : V} {k : ℕ}
    (hle : ∀ v, D₁ v ≤ D₂ v) (h : SolvableK G D₁ r k) : SolvableK G D₂ r k := by
  rcases h with ⟨D₁', hm, hk⟩
  let E : V → ℕ := fun v => D₂ v - D₁ v
  have hsum : (fun v => D₁ v + E v) = D₂ := by
    funext v; dsimp only [E]; exact Nat.add_sub_of_le (hle v)
  refine ⟨fun v => D₁' v + E v, ?_, by dsimp only; omega⟩
  rw [← hsum]
  exact moves_add_right hm

private lemma solvable_mono {V : Type} {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {r : V}
    (hle : ∀ v, D₁ v ≤ D₂ v) (h : Solvable G D₁ r) : Solvable G D₂ r :=
  solvableK_mono hle h

private lemma solvableK_add {V : Type} {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {r : V} {k₁ k₂ : ℕ}
    (h₁ : SolvableK G D₁ r k₁) (h₂ : SolvableK G D₂ r k₂) :
    SolvableK G (fun v => D₁ v + D₂ v) r (k₁ + k₂) := by
  rcases h₁ with ⟨D₁', hm₁, hk₁⟩
  rcases h₂ with ⟨D₂', hm₂, hk₂⟩
  exact ⟨fun v => D₁' v + D₂' v, moves_add hm₁ hm₂, by dsimp only; omega⟩

private lemma exists_sub_dist_sum {V : Type} [Fintype V] (E : V → ℕ) (m : ℕ)
    (hm : m ≤ ∑ v : V, E v) :
    ∃ F : V → ℕ, (∀ v, F v ≤ E v) ∧ ∑ v : V, F v = m := by
  classical
  suffices h : ∀ (S : Finset V) (k : ℕ), k ≤ ∑ v ∈ S, E v →
      ∃ F : V → ℕ, (∀ v ∈ S, F v ≤ E v) ∧ (∀ v ∉ S, F v = 0) ∧ ∑ v ∈ S, F v = k by
    obtain ⟨F, hle, _, hsum⟩ := h Finset.univ m hm
    exact ⟨F, fun v => hle v (Finset.mem_univ v), hsum⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [Finset.sum_empty, Nat.le_zero] at hk
    refine ⟨fun _ => 0, by simp, by simp, by simp [hk]⟩
  | @insert a s ha ih =>
    intro k hk
    rw [Finset.sum_insert ha] at hk
    let t := min k (E a)
    have hrem : k - t ≤ ∑ v ∈ s, E v := by omega
    obtain ⟨F, hle, hzero, hsum⟩ := ih (k - t) hrem
    refine ⟨fun v => if v = a then t else F v, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · simp [t]
      · have hne : v ≠ a := fun h => ha (h ▸ hvs)
        simp [hne, hle v hvs]
    · intro v hv
      have hne : v ≠ a := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
      have hns : v ∉ s := fun h => hv (Finset.mem_insert.mpr (Or.inr h))
      simp [hne, hzero v hns]
    · rw [Finset.sum_insert ha]
      simp only [ite_true]
      have hsub : ∑ v ∈ s, (if v = a then t else F v) = ∑ v ∈ s, F v := by
        apply Finset.sum_congr rfl
        intro v hv
        have hne : v ≠ a := fun h => ha (h ▸ hv)
        simp [hne]
      rw [hsub, hsum]
      omega

private lemma move_single_step {V : Type} {G : SimpleGraph V} (u v : V) (huv : G.Adj u v)
    (D : V → ℕ) (h2 : 2 ≤ D u) :
    ∃ D' : V → ℕ, Move G D D' ∧
      D' u = D u - 2 ∧ D' v = D v + 1 ∧ ∀ w, w ≠ u → w ≠ v → D' w = D w := by
  classical
  have hne : u ≠ v := huv.ne
  let D' : V → ℕ := fun w =>
    if w = u then D u - 2 else if w = v then D v + 1 else D w
  refine ⟨D', ⟨u, v, huv, h2, fun w => ?_⟩, ?_, ?_, ?_⟩
  · by_cases hwu : w = u
    · subst hwu; simp [D', hne]; omega
    · by_cases hwv : w = v
      · subst hwv; simp [D', hwu]
      · simp [D', hwu, hwv]
  · simp [D']
  · simp [D', hne.symm]
  · intro w hwu hwv; simp [D', hwu, hwv]

private lemma move_k_steps {V : Type} {G : SimpleGraph V} (u v : V) (huv : G.Adj u v) :
    ∀ (k : ℕ) (D : V → ℕ), 2 * k ≤ D u →
      ∃ D' : V → ℕ, Relation.ReflTransGen (Move G) D D' ∧
        D' u = D u - 2 * k ∧ D' v = D v + k ∧ ∀ w, w ≠ u → w ≠ v → D' w = D w := by
  intro k
  induction k with
  | zero =>
    intro D _
    exact ⟨D, Relation.ReflTransGen.refl, by simp, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro D hk
    obtain ⟨D1, hm1, hu1, hv1, ho1⟩ := move_single_step u v huv D (by omega)
    obtain ⟨D2, hm2, hu2, hv2, ho2⟩ := ih D1 (by omega)
    refine ⟨D2, hm2.head hm1, by omega, by omega, fun w hwu hwv => ?_⟩
    rw [ho2 w hwu hwv, ho1 w hwu hwv]

private lemma solvableK_along_walk {V : Type} {G : SimpleGraph V} {u r : V}
    (w : G.Walk u r) : ∀ (k : ℕ) (D : V → ℕ), k * 2 ^ w.length ≤ D u → SolvableK G D r k := by
  induction w with
  | nil =>
    intro k D hk
    simp only [SimpleGraph.Walk.length_nil, pow_zero, mul_one] at hk
    exact ⟨D, Relation.ReflTransGen.refl, hk⟩
  | @cons x y z hxy w' ih =>
    intro k D hk
    simp only [SimpleGraph.Walk.length_cons, pow_succ] at hk
    obtain ⟨D1, hm1, _, hy1, _⟩ := move_k_steps x y hxy (k * 2 ^ w'.length) D (by linarith)
    obtain ⟨D2, hm2, hz2⟩ := ih k D1 (by omega)
    exact ⟨D2, hm1.trans hm2, hz2⟩

private lemma pebbling_set_nonempty {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ({n : ℕ | ∀ D : V → ℕ, ∑ v : V, D v = n → ∀ r : V, Solvable G D r}).Nonempty := by
  classical
  let N := Fintype.card V
  refine ⟨N * 2 ^ N, fun D hsum r => ?_⟩
  have hex : ∃ u : V, 2 ^ N ≤ D u := by
    by_contra h
    push Not at h
    have hlt : ∑ v : V, D v < ∑ _v : V, 2 ^ N := by
      apply Finset.sum_lt_sum_of_nonempty
      · have : Nonempty V := hG.nonempty
        exact Finset.univ_nonempty
      · intro v _; exact h v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    dsimp only [N] at hsum hlt
    omega
  obtain ⟨u, hu⟩ := hex
  obtain ⟨w, _⟩ := hG.exists_walk_length_eq_dist u r
  let p := w.bypass
  have hp_nodup : p.support.Nodup := w.bypass_isPath.support_nodup
  have hp_len : p.length ≤ N := by
    have h1 := List.Nodup.length_le_card hp_nodup
    have h2 := p.length_support
    omega
  have hpow : 1 * 2 ^ p.length ≤ D u := by
    rw [one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) hp_len) hu
  exact solvableK_along_walk p 1 D hpow

private lemma pebblingNumber_spec {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∀ D : V → ℕ, ∑ v : V, D v = pebblingNumber G → ∀ r : V, Solvable G D r :=
  Nat.sInf_mem (pebbling_set_nonempty hG)

private lemma pebblingNumber_solvable_of_ge {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {D : V → ℕ} (hge : pebblingNumber G ≤ ∑ v : V, D v) (r : V) :
    Solvable G D r := by
  obtain ⟨F, hle, hsum⟩ := exists_sub_dist_sum D (pebblingNumber G) hge
  exact solvable_mono hle (pebblingNumber_spec hG F hsum r)

private lemma pebblingNumber_le_of_solvable {V : Type} [Fintype V] {G : SimpleGraph V}
    (n : ℕ) (h : ∀ D : V → ℕ, ∑ v : V, D v = n → ∀ r : V, Solvable G D r) :
    pebblingNumber G ≤ n :=
  Nat.sInf_le h

private lemma card_le_pebblingNumber {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : Fintype.card V ≤ pebblingNumber G := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨r⟩ := hG.nonempty
  by_contra hlt
  push Not at hlt
  let D : V → ℕ := fun v => if v = r then 0 else 1
  have hsum : ∑ v : V, D v = Fintype.card V - 1 := by
    have hr : D r = 0 := by simp [D]
    have h2 := Finset.add_sum_erase Finset.univ D (Finset.mem_univ r)
    have hrest : ∑ v ∈ Finset.univ.erase r, D v = Fintype.card V - 1 := by
      have : ∑ v ∈ Finset.univ.erase r, D v = ∑ _v ∈ Finset.univ.erase r, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [D, (Finset.mem_erase.mp hv).1]
      rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, smul_eq_mul, mul_one]
    rw [hr, zero_add, hrest] at h2
    exact h2.symm
  have hsol : Solvable G D r := pebblingNumber_solvable_of_ge hG (by omega) r
  rcases hsol with ⟨D', hm, h1⟩
  have hno : ∀ E, ¬ Move G D E := by
    rintro E ⟨u, v, _, h2, _⟩
    have hle1 : D u ≤ 1 := by by_cases h : u = r <;> simp [D, h]
    omega
  rcases Relation.ReflTransGen.cases_head hm with rfl | ⟨y, hy, _⟩
  · simp [D] at h1
  · exact hno y hy

private lemma pebblingNumber_pos {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ pebblingNumber G := by
  have : Nonempty V := hG.nonempty
  exact le_trans Fintype.card_pos (card_le_pebblingNumber hG)

open Classical in
private lemma twoPebbling_implies_evenPebbling {V : Type} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (h2p : HasTwoPebblingProperty G) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (D : V → ℕ) (r : V),
      2 * k * pebblingNumber G + 1 ≤
        (∑ v : V, D v) + (Finset.univ.filter (fun v : V => 0 < D v)).card →
      SolvableK G D r (2 * k) := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ D r hcond
    by_cases hk0 : k = 0
    · subst hk0
      simpa using h2p D r (by simpa using hcond)
    · have hk1 : 1 ≤ k := by omega
      let q := (Finset.univ.filter (fun v : V => 0 < D v)).card
      have hq_le_card : q ≤ Fintype.card V := by
        simpa [q] using Finset.card_filter_le Finset.univ (fun v : V => 0 < D v)
      have hcard_le : Fintype.card V ≤ pebblingNumber G := card_le_pebblingNumber hG
      have hq_le_pi : q ≤ pebblingNumber G := le_trans hq_le_card hcard_le
      have hpi_pos : 1 ≤ pebblingNumber G := pebblingNumber_pos hG
      let A0 : V → ℕ := fun v => if 0 < D v then 1 else 0
      have hA0_le : ∀ v, A0 v ≤ D v := by
        intro v; dsimp only [A0]; split_ifs with h <;> omega
      have hA0_sum : ∑ v : V, A0 v = q := by
        dsimp only [A0, q]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      let E : V → ℕ := fun v => D v - A0 v
      have hE_sum : ∑ v : V, E v + q = ∑ v : V, D v := by
        rw [← hA0_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        dsimp only [E]
        exact Nat.sub_add_cancel (hA0_le v)
      have hneed : 2 * pebblingNumber G + 1 - 2 * q ≤ ∑ v : V, E v := by
        have h1 : 2 * (k + 1) * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := hcond
        have h2 : 2 * k * pebblingNumber G + 2 * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := by
          linarith
        omega
      obtain ⟨F, hF_le, hF_sum⟩ := exists_sub_dist_sum E (2 * pebblingNumber G + 1 - 2 * q) hneed
      let A : V → ℕ := fun v => A0 v + F v
      let B : V → ℕ := fun v => D v - A v
      have hA_le : ∀ v, A v ≤ D v := by
        intro v; have := hA0_le v; have := hF_le v; dsimp only [A, E] at *; omega
      have hAB : (fun v => A v + B v) = D := by
        funext v; dsimp only [B]; exact Nat.add_sub_of_le (hA_le v)
      have hA_sum : ∑ v : V, A v = 2 * pebblingNumber G + 1 - q := by
        dsimp only [A]
        rw [Finset.sum_add_distrib, hA0_sum, hF_sum]
        omega
      have hA_q : q ≤ (Finset.univ.filter (fun v : V => 0 < A v)).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have : A0 v = 1 := by simp [A0, hv]
        dsimp only [A]; omega
      have hA_sol : SolvableK G A r 2 := by
        apply h2p A r
        omega
      have hB_sum : ∑ v : V, B v + ∑ v : V, A v = ∑ v : V, D v := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        dsimp only [B]
        exact Nat.sub_add_cancel (hA_le v)
      have hB_ge : 2 * k * pebblingNumber G ≤ ∑ v : V, B v := by
        have h1 : 2 * (k + 1) * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := hcond
        have h2 : 2 * k * pebblingNumber G + 2 * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := by
          linarith
        omega
      have hB_pos : 0 < ∑ v : V, B v := by
        have : 2 ≤ 2 * k * pebblingNumber G := by nlinarith
        omega
      have hB_q : 1 ≤ (Finset.univ.filter (fun v : V => 0 < B v)).card := by
        obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ v : V, B v ≠ 0)
        exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by omega⟩⟩
      have hB_sol : SolvableK G B r (2 * k) := ih hk1 B r (by omega)
      have htot := solvableK_add hA_sol hB_sol
      rw [hAB] at htot
      have heq : 2 + 2 * k = 2 * (k + 1) := by omega
      rwa [heq] at htot

open Classical in
private lemma slice_sum_le_half_plus_half_q {V : Type} [Fintype V] (d : V → ℕ) :
    2 * ∑ v : V, d v ≤
      ((∑ v : V, d v) + (Finset.univ.filter (fun v : V => 0 < d v)).card) +
        2 * ∑ v : V, d v / 2 := by
  have hpoint : ∀ v : V,
      2 * d v ≤ (d v + if 0 < d v then 1 else 0) + 2 * (d v / 2) := by
    intro v
    split_ifs with h <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpoint v)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hq : ∑ v : V, (if 0 < d v then 1 else 0) =
      (Finset.univ.filter (fun v : V => 0 < d v)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  omega

end PebblingHelpers

section MoveInHelpers

open Classical in
private def MoveIn {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset W) (D D' : V × W → ℕ) : Prop :=
  ∃ u v : V × W, u.2 ∈ S ∧ v.2 ∈ S ∧ (G □ H).Adj u v ∧ 2 ≤ D u ∧
    ∀ w : V × W, D' w + (if w = u then 2 else 0) = D w + (if w = v then 1 else 0)

private def SolvableInK {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset W) (D : V × W → ℕ) (r : V × W) (k : ℕ) : Prop :=
  ∃ D' : V × W → ℕ, Relation.ReflTransGen (MoveIn G H S) D D' ∧ k ≤ D' r

private lemma moveIn_to_move {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset W} {D D' : V × W → ℕ} (h : MoveIn G H S D D') : Move (G □ H) D D' := by
  rcases h with ⟨u, v, _, _, hadj, h2, hupd⟩
  refine ⟨u, v, hadj, h2, fun w => ?_⟩
  have hw := hupd w
  by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp_all

private lemma movesIn_to_moves {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset W} {D D' : V × W → ℕ} (h : Relation.ReflTransGen (MoveIn G H S) D D') :
    Relation.ReflTransGen (Move (G □ H)) D D' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (moveIn_to_move hstep)

private lemma moveIn_mono {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S₁ S₂ : Finset W} (hsub : S₁ ⊆ S₂) {D D' : V × W → ℕ}
    (h : MoveIn G H S₁ D D') : MoveIn G H S₂ D D' := by
  rcases h with ⟨u, v, hu, hv, hadj, h2, hupd⟩
  exact ⟨u, v, hsub hu, hsub hv, hadj, h2, hupd⟩

private lemma movesIn_mono {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S₁ S₂ : Finset W} (hsub : S₁ ⊆ S₂) {D D' : V × W → ℕ}
    (h : Relation.ReflTransGen (MoveIn G H S₁) D D') :
    Relation.ReflTransGen (MoveIn G H S₂) D D' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (moveIn_mono hsub hstep)

open Classical in
private lemma moveIn_frame {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset W} {D₁ D₁' : V × W → ℕ} (h : MoveIn G H S D₁ D₁')
    (E : V × W → ℕ) (hmatch : ∀ p, p.2 ∈ S → E p = D₁ p) :
    MoveIn G H S E (fun p => if p.2 ∈ S then D₁' p else E p) := by
  rcases h with ⟨u, v, hu, hv, hadj, h2, hupd⟩
  refine ⟨u, v, hu, hv, hadj, ?_, fun w => ?_⟩
  · rw [hmatch u hu]; exact h2
  · by_cases hw : w.2 ∈ S
    · simp only [hw, ite_true, hmatch w hw]
      exact hupd w
    · have hwu : w ≠ u := fun h => hw (h ▸ hu)
      have hwv : w ≠ v := fun h => hw (h ▸ hv)
      simp [hw, hwu, hwv]

open Classical in
private lemma movesIn_frame {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset W} {D₁ D₁' : V × W → ℕ}
    (h : Relation.ReflTransGen (MoveIn G H S) D₁ D₁') :
    ∀ E : V × W → ℕ, (∀ p, p.2 ∈ S → E p = D₁ p) →
      Relation.ReflTransGen (MoveIn G H S) E (fun p => if p.2 ∈ S then D₁' p else E p) := by
  induction h with
  | refl =>
    intro E hmatch
    have heq : (fun p : V × W => if p.2 ∈ S then D₁ p else E p) = E := by
      funext p
      by_cases hp : p.2 ∈ S
      · simp [hp, hmatch p hp]
      · simp [hp]
    rw [heq]
  | @tail b c _ hstep ih =>
    intro E hmatch
    have hfirst := ih E hmatch
    let E1 : V × W → ℕ := fun p => if p.2 ∈ S then b p else E p
    have hstep' := moveIn_frame hstep E1 (fun p hp => by simp [E1, hp])
    have heq : (fun p : V × W => if p.2 ∈ S then c p else E1 p) =
        (fun p : V × W => if p.2 ∈ S then c p else E p) := by
      funext p
      by_cases hp : p.2 ∈ S <;> simp [E1, hp]
    rw [heq] at hstep'
    exact hfirst.tail hstep'

open Classical in
private lemma moveIn_box_left {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset W} (w₀ : W) (hw₀ : w₀ ∈ S) {d d' : V → ℕ} (E : V × W → ℕ)
    (hmatch : ∀ v, E (v, w₀) = d v) (h : Move G d d') :
    MoveIn G H S E (fun p => if p.2 = w₀ then d' p.1 else E p) := by
  rcases h with ⟨u, v, huv, h2, hupd⟩
  refine ⟨(u, w₀), (v, w₀), hw₀, hw₀, SimpleGraph.boxProd_adj.mpr (Or.inl ⟨huv, rfl⟩), ?_,
    fun p => ?_⟩
  · rw [hmatch u]; exact h2
  · rcases p with ⟨x, y⟩
    by_cases hy : y = w₀
    · subst hy
      simp only [ite_true, Prod.mk.injEq, and_true, hmatch x]
      exact hupd x
    · simp only [hy, ite_false, Prod.mk.injEq, and_false, add_zero]

open Classical in
private lemma movesIn_box_left {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset W} (w₀ : W) (hw₀ : w₀ ∈ S) {d d' : V → ℕ}
    (h : Relation.ReflTransGen (Move G) d d') :
    ∀ (E : V × W → ℕ), (∀ v, E (v, w₀) = d v) →
      Relation.ReflTransGen (MoveIn G H S) E (fun p => if p.2 = w₀ then d' p.1 else E p) := by
  induction h with
  | refl =>
    intro E hmatch
    have heq : (fun p : V × W => if p.2 = w₀ then d p.1 else E p) = E := by
      funext ⟨x, y⟩
      by_cases hy : y = w₀
      · subst hy; simp [hmatch x]
      · simp [hy]
    rw [heq]
  | @tail b c _ hstep ih =>
    intro E hmatch
    have hfirst := ih E hmatch
    let E1 : V × W → ℕ := fun p => if p.2 = w₀ then b p.1 else E p
    have hstep' := moveIn_box_left (H := H) w₀ hw₀ E1 (fun v => by simp [E1]) hstep
    have heq : (fun p : V × W => if p.2 = w₀ then c p.1 else E1 p) =
        (fun p : V × W => if p.2 = w₀ then c p.1 else E p) := by
      funext ⟨x, y⟩
      by_cases hy : y = w₀ <;> simp [E1, hy]
    rw [heq] at hstep'
    exact hfirst.tail hstep'

open Classical in
private lemma move_box_left {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (w₀ : W) {d d' : V → ℕ} (E : V × W → ℕ)
    (hmatch : ∀ v, E (v, w₀) = d v) (h : Move G d d') :
    Move (G □ H) E (fun p => if p.2 = w₀ then d' p.1 else E p) := by
  rcases h with ⟨u, v, huv, h2, hupd⟩
  refine ⟨(u, w₀), (v, w₀), SimpleGraph.boxProd_adj.mpr (Or.inl ⟨huv, rfl⟩), ?_, fun p => ?_⟩
  · rw [hmatch u]; exact h2
  · rcases p with ⟨x, y⟩
    by_cases hy : y = w₀
    · subst hy
      simp only [ite_true, Prod.mk.injEq, and_true, hmatch x]
      exact hupd x
    · simp only [hy, ite_false, Prod.mk.injEq, and_false, add_zero]

open Classical in
private lemma moves_box_left {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (w₀ : W) {d d' : V → ℕ} (h : Relation.ReflTransGen (Move G) d d')
    (E : V × W → ℕ) (hmatch : ∀ v, E (v, w₀) = d v) :
    Relation.ReflTransGen (Move (G □ H)) E (fun p => if p.2 = w₀ then d' p.1 else E p) := by
  have h1 : ∀ F : V × W → ℕ, (∀ v, F (v, w₀) = d v) →
      Relation.ReflTransGen (Move (G □ H)) F (fun p => if p.2 = w₀ then d' p.1 else F p) := by
    induction h with
    | refl =>
      intro F hm
      have heq : (fun p : V × W => if p.2 = w₀ then d p.1 else F p) = F := by
        funext ⟨x, y⟩
        by_cases hy : y = w₀
        · subst hy; simp [hm x]
        · simp [hy]
      rw [heq]
    | @tail b c _ hstep ih =>
      intro F hm
      have hfirst := ih F hm
      let F1 : V × W → ℕ := fun p => if p.2 = w₀ then b p.1 else F p
      have hstep' := move_box_left (H := H) w₀ F1 (fun v => by simp [F1]) hstep
      have heq : (fun p : V × W => if p.2 = w₀ then c p.1 else F1 p) =
          (fun p : V × W => if p.2 = w₀ then c p.1 else F p) := by
        funext ⟨x, y⟩
        by_cases hy : y = w₀ <;> simp [F1, hy]
      rw [heq] at hstep'
      exact hfirst.tail hstep'
  exact h1 E hmatch

private lemma moveIn_single_step {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset W} (u v : V × W) (hu : u.2 ∈ S) (hv : v.2 ∈ S)
    (huv : (G □ H).Adj u v) (D : V × W → ℕ) (h2 : 2 ≤ D u) :
    ∃ D' : V × W → ℕ, MoveIn G H S D D' ∧
      D' u = D u - 2 ∧ D' v = D v + 1 ∧ ∀ w, w ≠ u → w ≠ v → D' w = D w := by
  classical
  have hne : u ≠ v := huv.ne
  let D' : V × W → ℕ := fun w =>
    if w = u then D u - 2 else if w = v then D v + 1 else D w
  refine ⟨D', ⟨u, v, hu, hv, huv, h2, fun w => ?_⟩, ?_, ?_, ?_⟩
  · by_cases hwu : w = u
    · subst hwu; simp [D', hne]; omega
    · by_cases hwv : w = v
      · subst hwv; simp [D', hwu]
      · simp [D', hwu, hwv]
  · simp [D']
  · simp [D', hne.symm]
  · intro w hwu hwv; simp [D', hwu, hwv]

private lemma moveIn_k_steps {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset W} (u v : V × W) (hu : u.2 ∈ S) (hv : v.2 ∈ S)
    (huv : (G □ H).Adj u v) :
    ∀ (k : ℕ) (D : V × W → ℕ), 2 * k ≤ D u →
      ∃ D' : V × W → ℕ, Relation.ReflTransGen (MoveIn G H S) D D' ∧
        D' u = D u - 2 * k ∧ D' v = D v + k ∧ ∀ w, w ≠ u → w ≠ v → D' w = D w := by
  intro k
  induction k with
  | zero =>
    intro D _
    exact ⟨D, Relation.ReflTransGen.refl, by simp, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro D hk
    obtain ⟨D1, hm1, hu1, hv1, ho1⟩ := moveIn_single_step u v hu hv huv D (by omega)
    obtain ⟨D2, hm2, hu2, hv2, ho2⟩ := ih D1 (by omega)
    refine ⟨D2, hm2.head hm1, by omega, by omega, fun w hwu hwv => ?_⟩
    rw [ho2 w hwu hwv, ho1 w hwu hwv]

private lemma transfer_slice_pairs_in {V W : Type} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset W}
    {w₁ w₂ : W} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) (hadj : H.Adj w₁ w₂)
    (D : V × W → ℕ) :
    ∃ D' : V × W → ℕ, Relation.ReflTransGen (MoveIn G H S) D D' ∧
      (∀ v, D' (v, w₂) = D (v, w₂) + D (v, w₁) / 2) ∧
      (∀ v, D' (v, w₁) = D (v, w₁) % 2) ∧
      (∀ v w, w ≠ w₁ → w ≠ w₂ → D' (v, w) = D (v, w)) := by
  classical
  have hne : w₁ ≠ w₂ := hadj.ne
  suffices h : ∀ (T : Finset V),
      ∃ D' : V × W → ℕ, Relation.ReflTransGen (MoveIn G H S) D D' ∧
        (∀ v ∈ T, D' (v, w₂) = D (v, w₂) + D (v, w₁) / 2) ∧
        (∀ v ∈ T, D' (v, w₁) = D (v, w₁) % 2) ∧
        (∀ v ∉ T, D' (v, w₂) = D (v, w₂) ∧ D' (v, w₁) = D (v, w₁)) ∧
        (∀ v w, w ≠ w₁ → w ≠ w₂ → D' (v, w) = D (v, w)) by
    obtain ⟨D', hm, h2, h1, _, ho⟩ := h Finset.univ
    exact ⟨D', hm, fun v => h2 v (Finset.mem_univ v), fun v => h1 v (Finset.mem_univ v), ho⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨D, Relation.ReflTransGen.refl, by simp, by simp, by simp, fun _ _ _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨D1, hm1, h2_1, h1_1, hout1, ho1⟩ := ih
    have ha_eq := hout1 a ha
    obtain ⟨D2, hm2, ha1, ha2, ho2⟩ := moveIn_k_steps (G := G) (H := H) (S := S)
      (a, w₁) (a, w₂) hw₁ hw₂
      (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hadj, rfl⟩)) (D (a, w₁) / 2) D1 (by omega)
    refine ⟨D2, hm1.trans hm2, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · omega
      · have hnev : v ≠ a := fun h => ha (h ▸ hvs)
        rw [ho2 (v, w₂) (by simp [hnev]) (by simp [hnev]), h2_1 v hvs]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · omega
      · have hnev : v ≠ a := fun h => ha (h ▸ hvs)
        rw [ho2 (v, w₁) (by simp [hnev]) (by simp [hnev]), h1_1 v hvs]
    · intro v hv
      have hnev : v ≠ a := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
      have hns : v ∉ s := fun h => hv (Finset.mem_insert.mpr (Or.inr h))
      constructor
      · rw [ho2 (v, w₂) (by simp [hnev]) (by simp [hnev])]
        exact (hout1 v hns).1
      · rw [ho2 (v, w₁) (by simp [hnev]) (by simp [hnev])]
        exact (hout1 v hns).2
    · intro v w hw1 hw2
      rw [ho2 (v, w) (by simp [hw1]) (by simp [hw2]), ho1 v w hw1 hw2]

open Classical in
private lemma compose_disjoint_movesIn {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (S : Finset W) (sub : W → Finset W) (D : V × W → ℕ) (Dsub : W → V × W → ℕ)
    (C : Finset W)
    (hsub : ∀ c ∈ C, sub c ⊆ S)
    (hdisj : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint (sub c₁) (sub c₂))
    (hmoves : ∀ c ∈ C, Relation.ReflTransGen (MoveIn G H (sub c)) D (Dsub c)) :
    ∃ D' : V × W → ℕ, Relation.ReflTransGen (MoveIn G H S) D D' ∧
      (∀ c ∈ C, ∀ p, p.2 ∈ sub c → D' p = Dsub c p) ∧
      (∀ p, (∀ c ∈ C, p.2 ∉ sub c) → D' p = D p) := by
  induction C using Finset.induction_on with
  | empty =>
    exact ⟨D, Relation.ReflTransGen.refl, by simp, fun _ _ => rfl⟩
  | @insert a s ha ih =>
    have hsub_s : ∀ c ∈ s, sub c ⊆ S := fun c hc => hsub c (Finset.mem_insert_of_mem hc)
    have hdisj_s : ∀ c₁ ∈ s, ∀ c₂ ∈ s, c₁ ≠ c₂ → Disjoint (sub c₁) (sub c₂) :=
      fun c₁ hc₁ c₂ hc₂ hne =>
        hdisj c₁ (Finset.mem_insert_of_mem hc₁) c₂ (Finset.mem_insert_of_mem hc₂) hne
    have hmoves_s : ∀ c ∈ s, Relation.ReflTransGen (MoveIn G H (sub c)) D (Dsub c) :=
      fun c hc => hmoves c (Finset.mem_insert_of_mem hc)
    obtain ⟨D1, hm1, hagree1, hout1⟩ := ih hsub_s hdisj_s hmoves_s
    have ha_match : ∀ p : V × W, p.2 ∈ sub a → D1 p = D p := by
      intro p hpa
      apply hout1
      intro c hcs hpc
      have hne : a ≠ c := fun h => ha (h ▸ hcs)
      have hd := hdisj a (Finset.mem_insert_self a s) c (Finset.mem_insert_of_mem hcs) hne
      exact Finset.disjoint_left.mp hd hpa hpc
    have ha_moves := hmoves a (Finset.mem_insert_self a s)
    have hframe := movesIn_frame ha_moves D1 ha_match
    have hstep := movesIn_mono (hsub a (Finset.mem_insert_self a s)) hframe
    let D2 : V × W → ℕ := fun p => if p.2 ∈ sub a then Dsub a p else D1 p
    refine ⟨D2, hm1.trans hstep, ?_, ?_⟩
    · intro c hc p hpc
      rcases Finset.mem_insert.mp hc with rfl | hcs
      · simp [D2, hpc]
      · have hne : a ≠ c := fun h => ha (h ▸ hcs)
        have hd := hdisj a (Finset.mem_insert_self a s) c (Finset.mem_insert_of_mem hcs) hne
        have hna : p.2 ∉ sub a := fun hpa => Finset.disjoint_left.mp hd hpa hpc
        simp only [D2, hna, ite_false]
        exact hagree1 c hcs p hpc
    · intro p hp
      have hna : p.2 ∉ sub a := hp a (Finset.mem_insert_self a s)
      simp only [D2, hna, ite_false]
      exact hout1 p (fun c hc => hp c (Finset.mem_insert_of_mem hc))

end MoveInHelpers

section TreeStructure

open Classical in
private noncomputable def uniquePath {W : Type} {H : SimpleGraph W}
    (hH : H.IsTree) (r w : W) : H.Walk r w :=
  Classical.choose (hH.existsUnique_path r w)

private lemma uniquePath_isPath {W : Type} {H : SimpleGraph W}
    (hH : H.IsTree) (r w : W) : (uniquePath hH r w).IsPath :=
  (Classical.choose_spec (hH.existsUnique_path r w)).1

private lemma uniquePath_unique {W : Type} {H : SimpleGraph W}
    (hH : H.IsTree) {r w : W} (q : H.Walk r w) (hq : q.IsPath) :
    q = uniquePath hH r w :=
  (Classical.choose_spec (hH.existsUnique_path r w)).2 q hq

private lemma uniquePath_length {W : Type} {H : SimpleGraph W}
    (hH : H.IsTree) (r w : W) : (uniquePath hH r w).length = H.dist r w := by
  obtain ⟨q, hq, hlen⟩ := (hH.connected r w).exists_path_of_dist
  rw [← uniquePath_unique hH q hq, hlen]

private lemma dist_lt_card {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r w : W) : H.dist r w < Fintype.card W := by
  rw [← uniquePath_length hH r w]
  have hnodup := (uniquePath_isPath hH r w).support_nodup
  have h1 := List.Nodup.length_le_card hnodup
  have h2 := (uniquePath hH r w).length_support
  omega

private lemma mem_uniquePath_dist_le {W : Type} {H : SimpleGraph W}
    (hH : H.IsTree) {r w u : W} (hu : u ∈ (uniquePath hH r w).support) :
    H.dist r u ≤ H.dist r w := by
  classical
  let p := uniquePath hH r w
  have hp := uniquePath_isPath hH r w
  have htu : (p.takeUntil u hu).IsPath := hp.takeUntil hu
  have heq : p.takeUntil u hu = uniquePath hH r u := uniquePath_unique hH _ htu
  rw [← uniquePath_length hH r u, ← uniquePath_length hH r w, ← heq]
  exact p.length_takeUntil_le_length hu

private lemma uniquePath_concat {W : Type} {H : SimpleGraph W}
    (hH : H.IsTree) {r v c : W} (hadj : H.Adj v c) (hdist : H.dist r c = H.dist r v + 1) :
    ∃ _hnot : c ∉ (uniquePath hH r v).support,
      uniquePath hH r c = (uniquePath hH r v).concat hadj := by
  have hnot : c ∉ (uniquePath hH r v).support := by
    intro hmem
    have hle := mem_uniquePath_dist_le hH hmem
    omega
  refine ⟨hnot, ?_⟩
  have hpath : ((uniquePath hH r v).concat hadj).IsPath :=
    (uniquePath_isPath hH r v).concat hnot hadj
  exact (uniquePath_unique hH _ hpath).symm

open Classical in
private noncomputable def children {W : Type} [Fintype W] (H : SimpleGraph W)
    (r v : W) : Finset W :=
  Finset.univ.filter (fun c => H.Adj v c ∧ H.dist r c = H.dist r v + 1)

open Classical in
private noncomputable def subtree {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) : Finset W :=
  Finset.univ.filter (fun u => v ∈ (uniquePath hH r u).support)

private lemma mem_subtree_self {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) : v ∈ subtree hH r v := by
  simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (uniquePath hH r v).end_mem_support

private lemma subtree_root {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) : subtree hH r r = Finset.univ := by
  ext u
  simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact (uniquePath hH r u).start_mem_support

private lemma child_adj {W : Type} [Fintype W] {H : SimpleGraph W}
    {r v c : W} (hc : c ∈ children H r v) : H.Adj v c := by
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact hc.1

private lemma child_dist {W : Type} [Fintype W] {H : SimpleGraph W}
    {r v c : W} (hc : c ∈ children H r v) : H.dist r c = H.dist r v + 1 := by
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact hc.2

private lemma child_ne_root {W : Type} [Fintype W] {H : SimpleGraph W}
    {r v c : W} (hc : c ∈ children H r v) : c ≠ r := by
  intro heq
  have h := child_dist hc
  rw [heq, SimpleGraph.dist_self] at h
  omega

private lemma child_ne_self {W : Type} [Fintype W] {H : SimpleGraph W}
    {r v c : W} (hc : c ∈ children H r v) : c ≠ v :=
  (child_adj hc).ne.symm

private lemma child_subtree_subset {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v c : W} (hc : c ∈ children H r v) :
    subtree hH r c ⊆ subtree hH r v := by
  classical
  intro u hu
  simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  let p := uniquePath hH r u
  have hp := uniquePath_isPath hH r u
  have htu : p.takeUntil c hu = uniquePath hH r c :=
    uniquePath_unique hH _ (hp.takeUntil hu)
  obtain ⟨_, hcat⟩ := uniquePath_concat hH (child_adj hc) (child_dist hc)
  have hv_in_cat : v ∈ ((uniquePath hH r v).concat (child_adj hc)).support :=
    SimpleGraph.Walk.support_subset_support_concat _ _ (uniquePath hH r v).end_mem_support
  rw [← hcat, ← htu] at hv_in_cat
  exact p.support_takeUntil_subset_support hu hv_in_cat

private lemma self_notMem_child_subtree {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v c : W} (hc : c ∈ children H r v) :
    v ∉ subtree hH r c := by
  simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and]
  intro hmem
  have hle := mem_uniquePath_dist_le hH hmem
  have hdist := child_dist hc
  omega

private lemma children_subtree_disjoint {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v c₁ c₂ : W}
    (hc₁ : c₁ ∈ children H r v) (hc₂ : c₂ ∈ children H r v) (hne : c₁ ≠ c₂) :
    Disjoint (subtree hH r c₁) (subtree hH r c₂) := by
  classical
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  have huv : u ∈ subtree hH r v := child_subtree_subset hH hc₁ hu₁
  simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂ huv
  let p := uniquePath hH r u
  have hp := uniquePath_isPath hH r u
  let q := p.dropUntil v huv
  have hq : q.IsPath := hp.dropUntil huv
  have hc₁_q : c₁ ∈ q.support := by
    have hspec := p.take_spec huv
    have hmem : c₁ ∈ (p.takeUntil v huv).support ∨ c₁ ∈ q.support := by
      have hsup := SimpleGraph.Walk.support_append (p.takeUntil v huv) q
      rw [hspec] at hsup
      have := hsup ▸ hu₁
      rcases List.mem_append.mp this with hL | hR
      · exact Or.inl hL
      · exact Or.inr (List.mem_of_mem_tail hR)
    rcases hmem with hL | hR
    · exfalso
      have htu : p.takeUntil v huv = uniquePath hH r v :=
        uniquePath_unique hH _ (hp.takeUntil huv)
      rw [htu] at hL
      have hle := mem_uniquePath_dist_le hH hL
      have hdist := child_dist hc₁
      omega
    · exact hR
  have hc₂_q : c₂ ∈ q.support := by
    have hspec := p.take_spec huv
    have hmem : c₂ ∈ (p.takeUntil v huv).support ∨ c₂ ∈ q.support := by
      have hsup := SimpleGraph.Walk.support_append (p.takeUntil v huv) q
      rw [hspec] at hsup
      have := hsup ▸ hu₂
      rcases List.mem_append.mp this with hL | hR
      · exact Or.inl hL
      · exact Or.inr (List.mem_of_mem_tail hR)
    rcases hmem with hL | hR
    · exfalso
      have htu : p.takeUntil v huv = uniquePath hH r v :=
        uniquePath_unique hH _ (hp.takeUntil huv)
      rw [htu] at hL
      have hle := mem_uniquePath_dist_le hH hL
      have hdist := child_dist hc₂
      omega
    · exact hR
  have h1 := hH.isAcyclic.eq_snd_of_adj_start hq (child_adj hc₁) hc₁_q
  have h2 := hH.isAcyclic.eq_snd_of_adj_start hq (child_adj hc₂) hc₂_q
  exact hne (h1.trans h2.symm)

private lemma mem_subtree_iff {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v u : W} :
    u ∈ subtree hH r v ↔ u = v ∨ ∃ c ∈ children H r v, u ∈ subtree hH r c := by
  classical
  constructor
  · intro huv
    by_cases heq : u = v
    · exact Or.inl heq
    · right
      simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      let p := uniquePath hH r u
      have hp := uniquePath_isPath hH r u
      let q := p.dropUntil v huv
      have hq_not_nil : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm heq)
      let c := q.snd
      have hadj : H.Adj v c := q.adj_snd hq_not_nil
      have hc_q : c ∈ q.support := List.mem_of_mem_tail (q.snd_mem_tail_support hq_not_nil)
      have hc_p : c ∈ p.support := p.support_dropUntil_subset_support huv hc_q
      have htu_eq : p.takeUntil v huv = uniquePath hH r v :=
        uniquePath_unique hH _ (hp.takeUntil huv)
      have hc_not_take : c ∉ (p.takeUntil v huv).support := by
        intro hmem
        have hnodup := hp.support_nodup
        have hspec := p.take_spec huv
        have hsup := SimpleGraph.Walk.support_append (p.takeUntil v huv) q
        rw [hspec] at hsup
        rw [hsup] at hnodup
        have hc_tail : c ∈ q.support.tail := q.snd_mem_tail_support hq_not_nil
        exact (List.nodup_append.mp hnodup).2.2 c hmem c hc_tail rfl
      have hdist : H.dist r c = H.dist r v + 1 := by
        rcases hH.dist_eq_dist_add_one_of_adj r hadj with hgt | hlt
        · exfalso
          have hv_not : v ∉ (uniquePath hH r c).support := by
            intro hmem
            have hle := mem_uniquePath_dist_le hH hmem
            omega
          have hcat : ((uniquePath hH r c).concat hadj.symm).IsPath :=
            (uniquePath_isPath hH r c).concat hv_not hadj.symm
          have heq_p := uniquePath_unique hH _ hcat
          rw [← htu_eq] at heq_p
          have hc_in : c ∈ ((uniquePath hH r c).concat hadj.symm).support :=
            SimpleGraph.Walk.support_subset_support_concat _ _
              (uniquePath hH r c).end_mem_support
          rw [heq_p] at hc_in
          exact hc_not_take hc_in
        · exact hlt
      refine ⟨c, ?_, ?_⟩
      · simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hadj, hdist⟩
      · simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc_p
  · rintro (rfl | ⟨c, hc, huc⟩)
    · exact mem_subtree_self hH r u
    · exact child_subtree_subset hH hc huc

private lemma sum_subtree {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) (φ : W → ℕ) :
    ∑ u ∈ subtree hH r v, φ u =
      φ v + ∑ c ∈ children H r v, ∑ u ∈ subtree hH r c, φ u := by
  classical
  have hsub_eq : subtree hH r v =
      insert v ((children H r v).biUnion (subtree hH r)) := by
    ext u
    rw [Finset.mem_insert, Finset.mem_biUnion, mem_subtree_iff hH]
  have hv_not : v ∉ (children H r v).biUnion (subtree hH r) := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hvc⟩
    exact self_notMem_child_subtree hH hc hvc
  rw [hsub_eq, Finset.sum_insert hv_not, Finset.sum_biUnion]
  intro c₁ hc₁ c₂ hc₂ hne
  exact children_subtree_disjoint hH hc₁ hc₂ hne

private lemma parent_of_ne_root {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v : W} (hne : v ≠ r) :
    ∃ p : W, v ∈ children H r p ∧ H.dist r v = H.dist r p + 1 := by
  let w := (uniquePath hH r v).reverse
  have hw_path : w.IsPath := (uniquePath_isPath hH r v).reverse
  have hw_nil : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  let p := w.snd
  have hadj : H.Adj p v := (w.adj_snd hw_nil).symm
  have hw_tail : w.tail.IsPath := hw_path.tail
  have hrev_tail : w.tail.reverse.IsPath := hw_tail.reverse
  have hlen : w.tail.reverse.length + 1 = (uniquePath hH r v).length := by
    have h1 := w.length_tail_add_one hw_nil
    dsimp only [w] at h1
    simp only [SimpleGraph.Walk.length_reverse] at h1 ⊢
    exact h1
  have hp_eq : w.tail.reverse = uniquePath hH r p := uniquePath_unique hH _ hrev_tail
  have hdist : H.dist r v = H.dist r p + 1 := by
    rw [← uniquePath_length hH r v, ← uniquePath_length hH r p, ← hp_eq]
    omega
  refine ⟨p, ?_, hdist⟩
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hadj, hdist⟩

private lemma parent_unique {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v p₁ p₂ : W}
    (h₁ : v ∈ children H r p₁) (h₂ : v ∈ children H r p₂) : p₁ = p₂ := by
  obtain ⟨_, hcat1⟩ := uniquePath_concat hH (child_adj h₁) (child_dist h₁)
  obtain ⟨_, hcat2⟩ := uniquePath_concat hH (child_adj h₂) (child_dist h₂)
  have heq : (uniquePath hH r p₁).concat (child_adj h₁) =
      (uniquePath hH r p₂).concat (child_adj h₂) := hcat1.symm.trans hcat2
  have hpen := congrArg SimpleGraph.Walk.penultimate heq
  have hp1 : ((uniquePath hH r p₁).concat (child_adj h₁)).penultimate = p₁ := by
    simp [SimpleGraph.Walk.penultimate_concat]
  have hp2 : ((uniquePath hH r p₂).concat (child_adj h₂)).penultimate = p₂ := by
    simp [SimpleGraph.Walk.penultimate_concat]
  rw [hp1, hp2] at hpen
  exact hpen

end TreeStructure

section TreeInvariants

open Classical in
private noncomputable def treeHeightAux {W : Type} [Fintype W] (H : SimpleGraph W)
    (r : W) : ℕ → W → ℕ
  | 0, _ => 0
  | n + 1, v =>
    if (children H r v).Nonempty then 1 + (children H r v).sup (treeHeightAux H r n) else 0

open Classical in
private noncomputable def treeHeight {W : Type} [Fintype W] (H : SimpleGraph W)
    (r v : W) : ℕ :=
  treeHeightAux H r (Fintype.card W - H.dist r v) v

private lemma treeHeight_eq {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) :
    treeHeight H r v =
      if (children H r v).Nonempty then 1 + (children H r v).sup (treeHeight H r) else 0 := by
  classical
  have hlt := dist_lt_card hH r v
  let m := Fintype.card W - (H.dist r v + 1)
  have hm : Fintype.card W - H.dist r v = m + 1 := by omega
  dsimp only [treeHeight]
  rw [hm, treeHeightAux]
  split_ifs with hne
  · congr 1
    apply Finset.sup_congr rfl
    intro c hc
    have hdc := child_dist hc
    have hmc : Fintype.card W - H.dist r c = m := by omega
    dsimp only [treeHeight]
    rw [hmc]
  · rfl

open Classical in
private noncomputable def treeBAux {W : Type} [Fintype W] (H : SimpleGraph W)
    (r : W) : ℕ → W → ℕ
  | 0, _ => 1
  | n + 1, v => 1 + ∑ c ∈ children H r v, (treeBAux H r n c + 2 ^ treeHeight H r c - 1)

open Classical in
private noncomputable def treeB {W : Type} [Fintype W] (H : SimpleGraph W)
    (r v : W) : ℕ :=
  treeBAux H r (Fintype.card W - H.dist r v) v

private lemma treeB_eq {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) :
    treeB H r v = 1 + ∑ c ∈ children H r v, (treeB H r c + 2 ^ treeHeight H r c - 1) := by
  classical
  have hlt := dist_lt_card hH r v
  let m := Fintype.card W - (H.dist r v + 1)
  have hm : Fintype.card W - H.dist r v = m + 1 := by omega
  dsimp only [treeB]
  rw [hm, treeBAux]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hdc := child_dist hc
  have hmc : Fintype.card W - H.dist r c = m := by omega
  rw [hmc]

private lemma two_pow_treeHeight_le_treeB {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) :
    ∀ (n : ℕ) (v : W), Fintype.card W - H.dist r v ≤ n →
      2 ^ treeHeight H r v ≤ treeB H r v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have := dist_lt_card hH r v
    omega
  | succ n ih =>
    intro v hv
    rw [treeHeight_eq hH, treeB_eq hH]
    by_cases hne : (children H r v).Nonempty
    · obtain ⟨c₁, hc₁, hsup⟩ := Finset.exists_mem_eq_sup (children H r v) hne (treeHeight H r)
      rw [if_pos hne, hsup]
      have hc₁_le : Fintype.card W - H.dist r c₁ ≤ n := by
        have := child_dist hc₁
        omega
      have hih := ih c₁ hc₁_le
      have h1 : 1 ≤ 2 ^ treeHeight H r c₁ := Nat.one_le_pow _ 2 (by omega)
      have hterm : 2 ^ (1 + treeHeight H r c₁) - 1 ≤
          treeB H r c₁ + 2 ^ treeHeight H r c₁ - 1 := by
        rw [Nat.add_comm 1, pow_succ, mul_two]
        omega
      have hsingle := Finset.single_le_sum
        (f := fun c => treeB H r c + 2 ^ treeHeight H r c - 1)
        (fun _ _ => Nat.zero_le _) hc₁
      omega
    · rw [if_neg hne, pow_zero]
      omega

private lemma pow_treeHeight_le_treeB {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) : 2 ^ treeHeight H r v ≤ treeB H r v :=
  two_pow_treeHeight_le_treeB hH r (Fintype.card W - H.dist r v) v le_rfl

private noncomputable def treeL {W : Type} [Fintype W] (H : SimpleGraph W) (r v : W) : ℕ :=
  treeB H r v - 2 ^ treeHeight H r v

private noncomputable def treeGVal {W : Type} [Fintype W] (H : SimpleGraph W)
    (r v : W) (k : ℕ) : ℕ :=
  k * (2 ^ (treeHeight H r v + 1) - 1) + treeL H r v

private lemma treeGVal_one {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) :
    treeGVal H r v 1 = treeB H r v + 2 ^ treeHeight H r v - 1 := by
  dsimp only [treeGVal, treeL]
  rw [one_mul, pow_succ, mul_two]
  have hle := pow_treeHeight_le_treeB hH r v
  have h1 : 1 ≤ 2 ^ treeHeight H r v := Nat.one_le_pow _ 2 (by omega)
  omega

private lemma treeB_eq_treeGVal {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) :
    treeB H r v = 1 + ∑ c ∈ children H r v, treeGVal H r c 1 := by
  rw [treeB_eq hH]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact (treeGVal_one hH r c).symm

private lemma treeGVal_step {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) (hne : (children H r v).Nonempty)
    (k : ℕ) (hk : 1 ≤ k) (a : W → ℕ) (ha : ∑ c ∈ children H r v, a c ≤ 2 * k - 1) :
    k + ∑ c ∈ children H r v, treeGVal H r c (a c + 1) ≤ treeGVal H r v k := by
  classical
  obtain ⟨c₁, hc₁, hsup⟩ := Finset.exists_mem_eq_sup (children H r v) hne (treeHeight H r)
  have hv_h : treeHeight H r v = treeHeight H r c₁ + 1 := by
    rw [treeHeight_eq hH, if_pos hne, ← hsup]
    omega
  have hc_le : ∀ c ∈ children H r v, treeHeight H r c ≤ treeHeight H r c₁ := by
    intro c hc
    rw [← hsup]
    exact Finset.le_sup hc
  have hL_eq : treeL H r v =
      treeL H r c₁ +
        ∑ c ∈ (children H r v).erase c₁, (treeL H r c + (2 ^ (treeHeight H r c + 1) - 1)) := by
    have hB : treeB H r v =
        1 + (treeB H r c₁ + 2 ^ treeHeight H r c₁ - 1) +
          ∑ c ∈ (children H r v).erase c₁, (treeB H r c + 2 ^ treeHeight H r c - 1) := by
      rw [treeB_eq hH, ← Finset.add_sum_erase _ _ hc₁]
      omega
    have hc₁_B : treeB H r c₁ + 2 ^ treeHeight H r c₁ - 1 =
        treeL H r c₁ + 2 ^ treeHeight H r v - 1 := by
      have h1 := pow_treeHeight_le_treeB hH r c₁
      have hpos : 1 ≤ 2 ^ treeHeight H r c₁ := Nat.one_le_pow _ 2 (by omega)
      dsimp only [treeL]
      rw [hv_h, pow_succ, mul_two]
      omega
    have hrest : ∑ c ∈ (children H r v).erase c₁, (treeB H r c + 2 ^ treeHeight H r c - 1) =
        ∑ c ∈ (children H r v).erase c₁, (treeL H r c + (2 ^ (treeHeight H r c + 1) - 1)) := by
      apply Finset.sum_congr rfl
      intro c _
      have h1 := pow_treeHeight_le_treeB hH r c
      have hpos : 1 ≤ 2 ^ treeHeight H r c := Nat.one_le_pow _ 2 (by omega)
      dsimp only [treeL]
      rw [pow_succ, mul_two]
      omega
    have hv_B := pow_treeHeight_le_treeB hH r v
    have hv_pos : 1 ≤ 2 ^ treeHeight H r v := Nat.one_le_pow _ 2 (by omega)
    dsimp only [treeL] at hB hc₁_B hrest ⊢
    rw [hc₁_B, hrest] at hB
    omega
  have hsum_split : ∑ c ∈ children H r v, treeGVal H r c (a c + 1) =
      (∑ c ∈ children H r v, a c * (2 ^ (treeHeight H r c + 1) - 1)) +
        (∑ c ∈ children H r v, (2 ^ (treeHeight H r c + 1) - 1)) +
        ∑ c ∈ children H r v, treeL H r c := by
    have hterm : ∀ c, treeGVal H r c (a c + 1) =
        a c * (2 ^ (treeHeight H r c + 1) - 1) + (2 ^ (treeHeight H r c + 1) - 1) +
          treeL H r c := by
      intro c
      dsimp only [treeGVal]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
  have hbound_a : ∑ c ∈ children H r v, a c * (2 ^ (treeHeight H r c + 1) - 1) ≤
      (2 * k - 1) * (2 ^ (treeHeight H r c₁ + 1) - 1) := by
    calc ∑ c ∈ children H r v, a c * (2 ^ (treeHeight H r c + 1) - 1)
        ≤ ∑ c ∈ children H r v, a c * (2 ^ (treeHeight H r c₁ + 1) - 1) := by
          apply Finset.sum_le_sum
          intro c hc
          apply Nat.mul_le_mul_left
          have h1 := hc_le c hc
          have hpow : 2 ^ (treeHeight H r c + 1) ≤ 2 ^ (treeHeight H r c₁ + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
      _ = (∑ c ∈ children H r v, a c) * (2 ^ (treeHeight H r c₁ + 1) - 1) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 * k - 1) * (2 ^ (treeHeight H r c₁ + 1) - 1) :=
          Nat.mul_le_mul_right _ ha
  have hpow_erase : ∑ c ∈ children H r v, (2 ^ (treeHeight H r c + 1) - 1) =
      (2 ^ (treeHeight H r c₁ + 1) - 1) +
        ∑ c ∈ (children H r v).erase c₁, (2 ^ (treeHeight H r c + 1) - 1) :=
    (Finset.add_sum_erase _ _ hc₁).symm
  have hL_erase : ∑ c ∈ children H r v, treeL H r c =
      treeL H r c₁ + ∑ c ∈ (children H r v).erase c₁, treeL H r c :=
    (Finset.add_sum_erase _ _ hc₁).symm
  have h2k_eq : k + (2 * k - 1) * (2 ^ (treeHeight H r c₁ + 1) - 1) +
      (2 ^ (treeHeight H r c₁ + 1) - 1) = k * (2 ^ (treeHeight H r v + 1) - 1) := by
    have hp1 : 1 ≤ 2 ^ (treeHeight H r c₁ + 1) := Nat.one_le_pow _ 2 (by omega)
    have hmul : (2 * k - 1) * (2 ^ (treeHeight H r c₁ + 1) - 1) +
        (2 ^ (treeHeight H r c₁ + 1) - 1) =
        (2 * k) * (2 ^ (treeHeight H r c₁ + 1) - 1) := by
      have : 2 * k - 1 + 1 = 2 * k := by omega
      calc (2 * k - 1) * (2 ^ (treeHeight H r c₁ + 1) - 1) + (2 ^ (treeHeight H r c₁ + 1) - 1)
          = (2 * k - 1 + 1) * (2 ^ (treeHeight H r c₁ + 1) - 1) := by ring
        _ = (2 * k) * (2 ^ (treeHeight H r c₁ + 1) - 1) := by rw [this]
    rw [add_assoc, hmul, hv_h]
    have hp2 : (2 : ℤ) ^ (treeHeight H r c₁ + 1 + 1) =
        2 * (2 : ℤ) ^ (treeHeight H r c₁ + 1) := by
      rw [pow_succ, mul_comm]
    zify [hp1, show 1 ≤ 2 ^ (treeHeight H r c₁ + 1 + 1) from Nat.one_le_pow _ 2 (by omega)]
    rw [hp2]
    ring
  have hL_split : ∑ c ∈ (children H r v).erase c₁, (treeL H r c + (2 ^ (treeHeight H r c + 1) - 1)) =
      (∑ c ∈ (children H r v).erase c₁, (2 ^ (treeHeight H r c + 1) - 1)) +
        ∑ c ∈ (children H r v).erase c₁, treeL H r c := by
    rw [Finset.sum_add_distrib, add_comm]
  rw [hsum_split]
  dsimp only [treeGVal]
  rw [hL_eq, hL_split]
  calc k + ((∑ c ∈ children H r v, a c * (2 ^ (treeHeight H r c + 1) - 1)) +
          (∑ c ∈ children H r v, (2 ^ (treeHeight H r c + 1) - 1)) +
          ∑ c ∈ children H r v, treeL H r c)
      ≤ k + ((2 * k - 1) * (2 ^ (treeHeight H r c₁ + 1) - 1) +
          (∑ c ∈ children H r v, (2 ^ (treeHeight H r c + 1) - 1)) +
          ∑ c ∈ children H r v, treeL H r c) := by gcongr
    _ = (k + (2 * k - 1) * (2 ^ (treeHeight H r c₁ + 1) - 1) +
            (2 ^ (treeHeight H r c₁ + 1) - 1)) +
          ((∑ c ∈ (children H r v).erase c₁, (2 ^ (treeHeight H r c + 1) - 1)) +
            (treeL H r c₁ + ∑ c ∈ (children H r v).erase c₁, treeL H r c)) := by
          rw [hpow_erase, hL_erase]; ring
    _ = k * (2 ^ (treeHeight H r v + 1) - 1) +
          (treeL H r c₁ +
            ((∑ c ∈ (children H r v).erase c₁, (2 ^ (treeHeight H r c + 1) - 1)) +
              ∑ c ∈ (children H r v).erase c₁, treeL H r c)) := by
          rw [h2k_eq]; ring

end TreeInvariants

section TreeLowerBound

open Classical in
private noncomputable def heavyChild {W : Type} [Fintype W] (H : SimpleGraph W)
    (r v : W) : W :=
  if h : (children H r v).Nonempty then
    Classical.choose (Finset.exists_mem_eq_sup (children H r v) h (treeHeight H r))
  else v

private lemma heavyChild_mem {W : Type} [Fintype W] {H : SimpleGraph W}
    (r v : W) (h : (children H r v).Nonempty) : heavyChild H r v ∈ children H r v := by
  classical
  dsimp only [heavyChild]
  rw [dif_pos h]
  exact (Classical.choose_spec (Finset.exists_mem_eq_sup (children H r v) h (treeHeight H r))).1

private lemma heavyChild_height {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) (h : (children H r v).Nonempty) :
    treeHeight H r v = treeHeight H r (heavyChild H r v) + 1 := by
  classical
  dsimp only [heavyChild]
  rw [dif_pos h, treeHeight_eq hH, if_pos h]
  have hspec :=
    (Classical.choose_spec (Finset.exists_mem_eq_sup (children H r v) h (treeHeight H r))).2
  omega

open Classical in
private noncomputable def treeParent {W : Type} (H : SimpleGraph W)
    (hH : H.IsTree) (r v : W) : W :=
  (uniquePath hH r v).reverse.snd

private lemma treeParent_spec {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v : W} (hne : v ≠ r) :
    v ∈ children H r (treeParent H hH r v) := by
  obtain ⟨p, hp, _⟩ := parent_of_ne_root hH hne
  have hrev_eq : (uniquePath hH r v).reverse =
      ((uniquePath hH r p).concat (child_adj hp)).reverse := by
    obtain ⟨_, hcat⟩ := uniquePath_concat hH (child_adj hp) (child_dist hp)
    rw [hcat]
  have hsnd : treeParent H hH r v = p := by
    dsimp only [treeParent]
    rw [hrev_eq]
    simp
  rwa [hsnd]

private lemma treeParent_of_child {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v c : W} (hc : c ∈ children H r v) :
    treeParent H hH r c = v :=
  parent_unique hH (treeParent_spec hH (child_ne_root hc)) hc

open Classical in
private noncomputable def topDistAux {W : Type} [Fintype W] (H : SimpleGraph W)
    (hH : H.IsTree) (r : W) : ℕ → W → ℕ
  | 0, _ => 0
  | d + 1, v =>
    if v = r then 0
    else if v = heavyChild H r (treeParent H hH r v) then
      topDistAux H hH r d (treeParent H hH r v) + 1
    else 1

open Classical in
private noncomputable def topDist {W : Type} [Fintype W] (H : SimpleGraph W)
    (hH : H.IsTree) (r v : W) : ℕ :=
  topDistAux H hH r (H.dist r v) v

private lemma topDist_root {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) : topDist H hH r r = 0 := by
  dsimp only [topDist]
  rw [SimpleGraph.dist_self, topDistAux]

private lemma topDist_heavy {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r v : W) (hne : (children H r v).Nonempty) :
    topDist H hH r (heavyChild H r v) = topDist H hH r v + 1 := by
  classical
  have hc := heavyChild_mem r v hne
  have hdist := child_dist hc
  have hpar := treeParent_of_child hH hc
  have hner := child_ne_root hc
  dsimp only [topDist]
  rw [hdist, topDistAux, if_neg hner, hpar, if_pos rfl]

private lemma topDist_light {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v c : W} (hc : c ∈ children H r v) (hnl : c ≠ heavyChild H r v) :
    topDist H hH r c = 1 := by
  classical
  have hdist := child_dist hc
  have hpar := treeParent_of_child hH hc
  have hner := child_ne_root hc
  dsimp only [topDist]
  rw [hdist, topDistAux, if_neg hner, hpar, if_neg hnl]

private lemma topDist_pos_of_ne {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {r v : W} (hne : v ≠ r) : 1 ≤ topDist H hH r v := by
  obtain ⟨p, hp, _⟩ := parent_of_ne_root hH hne
  by_cases hhv : v = heavyChild H r p
  · have hnon : (children H r p).Nonempty := ⟨v, hp⟩
    rw [hhv, topDist_heavy hH r p hnon]
    omega
  · rw [topDist_light hH hp hhv]

open Classical in
private noncomputable def badDist {W : Type} [Fintype W] (H : SimpleGraph W)
    (hH : H.IsTree) (r w : W) : ℕ :=
  if children H r w = ∅ ∧ w ≠ r then 2 ^ topDist H hH r w - 1 else 0

open Classical in
private noncomputable def potEAux {W : Type} [Fintype W] (H : SimpleGraph W)
    (r : W) : ℕ → (W → ℕ) → W → ℕ
  | 0, D, v => D v
  | n + 1, D, v => D v + ∑ c ∈ children H r v, potEAux H r n D c / 2

open Classical in
private noncomputable def potE {W : Type} [Fintype W] (H : SimpleGraph W)
    (r : W) (D : W → ℕ) (v : W) : ℕ :=
  potEAux H r (Fintype.card W - H.dist r v) D v

private lemma potE_eq {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) (D : W → ℕ) (v : W) :
    potE H r D v = D v + ∑ c ∈ children H r v, potE H r D c / 2 := by
  classical
  have hlt := dist_lt_card hH r v
  let m := Fintype.card W - (H.dist r v + 1)
  have hm : Fintype.card W - H.dist r v = m + 1 := by omega
  dsimp only [potE]
  rw [hm, potEAux]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hdc := child_dist hc
  have hmc : Fintype.card W - H.dist r c = m := by omega
  rw [hmc]

private lemma potE_badDist_aux {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) :
    ∀ (n : ℕ) (v : W), Fintype.card W - H.dist r v ≤ n →
      potE H r (badDist H hH r) v = 2 ^ topDist H hH r v - 1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro v hv
    have := dist_lt_card hH r v
    omega
  | succ n ih =>
    intro v hv
    rw [potE_eq hH]
    by_cases hne : (children H r v).Nonempty
    · have hnot : ¬ (children H r v = ∅ ∧ v ≠ r) := fun h => by simp [h.1] at hne
      have hD : badDist H hH r v = 0 := by simp [badDist, hnot]
      let c₁ := heavyChild H r v
      have hc₁ : c₁ ∈ children H r v := heavyChild_mem r v hne
      have hc₁_le : Fintype.card W - H.dist r c₁ ≤ n := by
        have := child_dist hc₁
        omega
      have hih₁ : potE H r (badDist H hH r) c₁ = 2 ^ (topDist H hH r v + 1) - 1 := by
        rw [ih c₁ hc₁_le, topDist_heavy hH r v hne]
      have hdiv₁ : potE H r (badDist H hH r) c₁ / 2 = 2 ^ topDist H hH r v - 1 := by
        rw [hih₁, pow_succ, mul_comm]
        have hpos : 1 ≤ 2 ^ topDist H hH r v := Nat.one_le_pow _ 2 (by omega)
        omega
      have hrest : ∑ c ∈ (children H r v).erase c₁, potE H r (badDist H hH r) c / 2 = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        have hcs : c ∈ children H r v := (Finset.mem_erase.mp hc).2
        have hnc : c ≠ c₁ := (Finset.mem_erase.mp hc).1
        have hc_le : Fintype.card W - H.dist r c ≤ n := by
          have := child_dist hcs
          omega
        rw [ih c hc_le, topDist_light hH hcs hnc]
        simp
      rw [hD, zero_add, ← Finset.add_sum_erase _ _ hc₁, hdiv₁, hrest, add_zero]
    · have hemp : children H r v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, Finset.sum_empty, add_zero]
      by_cases hvr : v = r
      · subst hvr
        simp [badDist, topDist_root hH]
      · simp [badDist, hemp, hvr]

private lemma potE_badDist_root {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) : potE H r (badDist H hH r) r = 0 := by
  rw [potE_badDist_aux hH r (Fintype.card W - H.dist r r) r le_rfl, topDist_root hH]
  simp

private lemma potE_move_down_aux {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) {x y : W} (hy : y ∈ children H r x)
    {D D' : W → ℕ} (hDx : D' x + 2 = D x) (hDy : D' y = D y + 1)
    (hDo : ∀ w, w ≠ x → w ≠ y → D' w = D w) :
    ∀ (n : ℕ) (v : W), Fintype.card W - H.dist r v ≤ n →
      (v = y → potE H r D' v ≤ potE H r D v + 1) ∧
      (v ≠ y → potE H r D' v ≤ potE H r D v) := by
  classical
  intro n
  induction n with
  | zero =>
    intro v hv
    have := dist_lt_card hH r v
    omega
  | succ n ih =>
    intro v hv
    have hxy : x ≠ y := (child_adj hy).ne
    have hchild_le : ∀ c ∈ children H r v, Fintype.card W - H.dist r c ≤ n := by
      intro c hc
      have := child_dist hc
      omega
    constructor
    · intro hvy
      subst v
      rw [potE_eq hH, potE_eq hH, hDy]
      have hsum_le : ∑ c ∈ children H r y, potE H r D' c / 2 ≤
          ∑ c ∈ children H r y, potE H r D c / 2 := by
        apply Finset.sum_le_sum
        intro c hc
        have hcy : c ≠ y := child_ne_self hc
        exact Nat.div_le_div_right ((ih c (hchild_le c hc)).2 hcy)
      omega
    · intro hvy
      by_cases hvx : v = x
      · subst v
        rw [potE_eq hH, potE_eq hH]
        rw [← Finset.add_sum_erase _ _ hy, ← Finset.add_sum_erase _ _ hy]
        have hy_le := (ih y (hchild_le y hy)).1 rfl
        have hy_div : potE H r D' y / 2 ≤ potE H r D y / 2 + 1 := by omega
        have hrest : ∑ c ∈ (children H r x).erase y, potE H r D' c / 2 ≤
            ∑ c ∈ (children H r x).erase y, potE H r D c / 2 := by
          apply Finset.sum_le_sum
          intro c hc
          have hcy : c ≠ y := (Finset.mem_erase.mp hc).1
          have hcx : c ∈ children H r x := (Finset.mem_erase.mp hc).2
          exact Nat.div_le_div_right ((ih c (hchild_le c hcx)).2 hcy)
        omega
      · rw [potE_eq hH, potE_eq hH, hDo v hvx hvy]
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro c hc
        have hcy : c ≠ y := by
          intro heq
          subst heq
          exact hvx (parent_unique hH hc hy)
        exact Nat.div_le_div_right ((ih c (hchild_le c hc)).2 hcy)

private lemma potE_move_up_aux {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) {x y : W} (hx : x ∈ children H r y)
    {D D' : W → ℕ} (hDx : D' x + 2 = D x) (hDy : D' y = D y + 1)
    (hDo : ∀ w, w ≠ x → w ≠ y → D' w = D w) :
    ∀ (n : ℕ) (v : W), Fintype.card W - H.dist r v ≤ n →
      (v = x → potE H r D' v + 2 ≤ potE H r D v) ∧
      (v ≠ x → potE H r D' v ≤ potE H r D v) := by
  classical
  intro n
  induction n with
  | zero =>
    intro v hv
    have := dist_lt_card hH r v
    omega
  | succ n ih =>
    intro v hv
    have hxy : x ≠ y := (child_adj hx).ne.symm
    have hchild_le : ∀ c ∈ children H r v, Fintype.card W - H.dist r c ≤ n := by
      intro c hc
      have := child_dist hc
      omega
    constructor
    · intro hvx
      subst v
      rw [potE_eq hH, potE_eq hH]
      have hsum_le : ∑ c ∈ children H r x, potE H r D' c / 2 ≤
          ∑ c ∈ children H r x, potE H r D c / 2 := by
        apply Finset.sum_le_sum
        intro c hc
        have hcx : c ≠ x := child_ne_self hc
        exact Nat.div_le_div_right ((ih c (hchild_le c hc)).2 hcx)
      omega
    · intro hvx
      by_cases hvy : v = y
      · subst v
        rw [potE_eq hH, potE_eq hH, hDy]
        rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx]
        have hx_le := (ih x (hchild_le x hx)).1 rfl
        have hx_div : potE H r D' x / 2 + 1 ≤ potE H r D x / 2 := by omega
        have hrest : ∑ c ∈ (children H r y).erase x, potE H r D' c / 2 ≤
            ∑ c ∈ (children H r y).erase x, potE H r D c / 2 := by
          apply Finset.sum_le_sum
          intro c hc
          have hcx : c ≠ x := (Finset.mem_erase.mp hc).1
          have hcy : c ∈ children H r y := (Finset.mem_erase.mp hc).2
          exact Nat.div_le_div_right ((ih c (hchild_le c hcy)).2 hcx)
        omega
      · rw [potE_eq hH, potE_eq hH, hDo v hvx hvy]
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro c hc
        have hcx : c ≠ x := by
          intro heq
          subst heq
          exact hvy (parent_unique hH hc hx)
        exact Nat.div_le_div_right ((ih c (hchild_le c hc)).2 hcx)

private lemma potE_move {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) {D D' : W → ℕ} (hm : Move H D D') :
    potE H r D' r ≤ potE H r D r := by
  classical
  rcases hm with ⟨x, y, hxy, h2, hupd⟩
  have hne : x ≠ y := hxy.ne
  have hDx : D' x + 2 = D x := by
    have := hupd x
    simp [hne] at this
    omega
  have hDy : D' y = D y + 1 := by
    have := hupd y
    simp [hne.symm] at this
    omega
  have hDo : ∀ w, w ≠ x → w ≠ y → D' w = D w := by
    intro w hwx hwy
    have := hupd w
    simp [hwx, hwy] at this
    exact this
  rcases hH.dist_eq_dist_add_one_of_adj r hxy with hup | hdown
  · have hx_child : x ∈ children H r y := by
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxy.symm, hup⟩
    have hnr : r ≠ x := (child_ne_root hx_child).symm
    exact (potE_move_up_aux hH r hx_child hDx hDy hDo
      (Fintype.card W - H.dist r r) r le_rfl).2 hnr
  · have hy_child : y ∈ children H r x := by
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxy, hdown⟩
    have hnr : r ≠ y := (child_ne_root hy_child).symm
    exact (potE_move_down_aux hH r hy_child hDx hDy hDo
      (Fintype.card W - H.dist r r) r le_rfl).2 hnr

private lemma potE_moves {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) {D D' : W → ℕ} (hm : Relation.ReflTransGen (Move H) D D') :
    potE H r D' r ≤ potE H r D r := by
  induction hm with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (potE_move hH r hstep) ih

open Classical in
private lemma sum_subtree_badDist_aux {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) :
    ∀ (n : ℕ) (v : W), Fintype.card W - H.dist r v ≤ n →
      ∑ w ∈ subtree hH r v, badDist H hH r w =
        treeB H r v - 1 +
          (if v = r then 0 else 2 ^ (topDist H hH r v + treeHeight H r v) - 2 ^ treeHeight H r v) := by
  classical
  intro n
  induction n with
  | zero =>
    intro v hv
    have := dist_lt_card hH r v
    omega
  | succ n ih =>
    intro v hv
    rw [sum_subtree hH, treeB_eq hH]
    by_cases hne : (children H r v).Nonempty
    · have hnot : ¬ (children H r v = ∅ ∧ v ≠ r) := fun h => by simp [h.1] at hne
      have hDv : badDist H hH r v = 0 := by simp [badDist, hnot]
      let c₁ := heavyChild H r v
      have hc₁ : c₁ ∈ children H r v := heavyChild_mem r v hne
      have hc₁_le : Fintype.card W - H.dist r c₁ ≤ n := by
        have := child_dist hc₁
        omega
      have hc₁_ne : c₁ ≠ r := child_ne_root hc₁
      have hih₁ := ih c₁ hc₁_le
      rw [if_neg hc₁_ne] at hih₁
      have htop₁ : topDist H hH r c₁ = topDist H hH r v + 1 := topDist_heavy hH r v hne
      have hht_v : treeHeight H r v = treeHeight H r c₁ + 1 := heavyChild_height hH r v hne
      have hrest_sum :
          ∑ c ∈ (children H r v).erase c₁, ∑ w ∈ subtree hH r c, badDist H hH r w =
            ∑ c ∈ (children H r v).erase c₁, (treeB H r c + 2 ^ treeHeight H r c - 1) := by
        apply Finset.sum_congr rfl
        intro c hc
        have hcs : c ∈ children H r v := (Finset.mem_erase.mp hc).2
        have hnc : c ≠ c₁ := (Finset.mem_erase.mp hc).1
        have hc_le : Fintype.card W - H.dist r c ≤ n := by
          have := child_dist hcs
          omega
        have hih_c := ih c hc_le
        rw [if_neg (child_ne_root hcs), topDist_light hH hcs hnc] at hih_c
        have h1 : 2 ^ treeHeight H r c ≤ treeB H r c := pow_treeHeight_le_treeB hH r c
        have hpos : 1 ≤ 2 ^ treeHeight H r c := Nat.one_le_pow _ 2 (by omega)
        have hpow : 2 ^ (1 + treeHeight H r c) = 2 * 2 ^ treeHeight H r c := by
          rw [Nat.add_comm 1, pow_succ, mul_comm]
        omega
      rw [hDv, zero_add, ← Finset.add_sum_erase _ _ hc₁, hrest_sum]
      rw [← Finset.add_sum_erase _ _ hc₁]
      have hB₁ : 2 ^ treeHeight H r c₁ ≤ treeB H r c₁ := pow_treeHeight_le_treeB hH r c₁
      have hpos₁ : 1 ≤ 2 ^ treeHeight H r c₁ := Nat.one_le_pow _ 2 (by omega)
      have hpow_v : 2 ^ treeHeight H r v = 2 * 2 ^ treeHeight H r c₁ := by
        rw [hht_v, pow_succ, mul_comm]
      by_cases hvr : v = r
      · rw [if_pos hvr]
        rw [hvr, topDist_root hH] at htop₁
        rw [hih₁, htop₁, zero_add]
        have hpow_le : 2 ^ treeHeight H r c₁ ≤ 2 ^ (1 + treeHeight H r c₁) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpow_1 : 2 ^ (1 + treeHeight H r c₁) = 2 * 2 ^ treeHeight H r c₁ := by
          rw [Nat.add_comm 1, pow_succ, mul_comm]
        omega
      · rw [if_neg hvr]
        have hle_exp : treeHeight H r c₁ ≤ topDist H hH r v + treeHeight H r v := by omega
        have hle_vexp : treeHeight H r v ≤ topDist H hH r v + treeHeight H r v := by omega
        have hp_le1 : 2 ^ treeHeight H r c₁ ≤ 2 ^ (topDist H hH r v + treeHeight H r v) :=
          Nat.pow_le_pow_right (by omega) hle_exp
        have hp_le2 : 2 ^ treeHeight H r v ≤ 2 ^ (topDist H hH r v + treeHeight H r v) :=
          Nat.pow_le_pow_right (by omega) hle_vexp
        have hexp_eq : topDist H hH r c₁ + treeHeight H r c₁ =
            topDist H hH r v + treeHeight H r v := by
          rw [htop₁, hht_v]; omega
        rw [hih₁, hexp_eq]
        omega
    · have hemp : children H r v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hht : treeHeight H r v = 0 := by rw [treeHeight_eq hH, if_neg hne]
      rw [hemp, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero, hht, pow_zero, add_zero]
      by_cases hvr : v = r
      · subst hvr
        simp [badDist]
      · have hpos : 1 ≤ 2 ^ topDist H hH r v := Nat.one_le_pow _ 2 (by omega)
        simp [badDist, hemp, hvr]

private lemma treeB_le_pebblingNumber {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) : treeB H r r ≤ pebblingNumber H := by
  classical
  have hsum : ∑ w : W, badDist H hH r w = treeB H r r - 1 := by
    rw [← subtree_root hH r]
    have h := sum_subtree_badDist_aux hH r (Fintype.card W - H.dist r r) r le_rfl
    rw [h]
    simp
  by_contra hlt
  push Not at hlt
  have hle : pebblingNumber H ≤ ∑ w : W, badDist H hH r w := by omega
  obtain ⟨D', hm, h1⟩ := pebblingNumber_solvable_of_ge hH.connected hle r
  have hpot := potE_moves hH r hm
  rw [potE_badDist_root hH r] at hpot
  have hle_pot : D' r ≤ potE H r D' r := by
    rw [potE_eq hH]
    omega
  omega

end TreeLowerBound

section TreeUpperBound

open Classical in
private lemma push_from_children {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : H.IsTree) (r_H v : W) (r_G : V)
    (a : W → ℕ) :
    ∀ (C : Finset W), C ⊆ children H r_H v →
      ∀ (D : V × W → ℕ), (∀ c ∈ C, 2 * a c ≤ D (r_G, c)) →
        ∃ D' : V × W → ℕ, Relation.ReflTransGen (MoveIn G H (subtree hH r_H v)) D D' ∧
          D (r_G, v) + ∑ c ∈ C, a c ≤ D' (r_G, v) := by
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro _ D _
    exact ⟨D, Relation.ReflTransGen.refl, by simp⟩
  | @insert c s hc ih =>
    intro hsub D hge
    have hc_child : c ∈ children H r_H v := hsub (Finset.mem_insert_self c s)
    have hs_sub : s ⊆ children H r_H v := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hc_sub : c ∈ subtree hH r_H v := child_subtree_subset hH hc_child (mem_subtree_self hH r_H c)
    have hv_sub : v ∈ subtree hH r_H v := mem_subtree_self hH r_H v
    have hadj : (G □ H).Adj (r_G, c) (r_G, v) :=
      SimpleGraph.boxProd_adj.mpr (Or.inr ⟨(child_adj hc_child).symm, rfl⟩)
    obtain ⟨D1, hm1, _, hv1, ho1⟩ :=
      moveIn_k_steps (r_G, c) (r_G, v) hc_sub hv_sub hadj (a c) D
        (hge c (Finset.mem_insert_self c s))
    have hge1 : ∀ c' ∈ s, 2 * a c' ≤ D1 (r_G, c') := by
      intro c' hc'
      have hne1 : (r_G, c') ≠ (r_G, c) := by
        intro heq
        exact hc ((Prod.mk.injEq _ _ _ _).mp heq |>.2 ▸ hc')
      have hne2 : (r_G, c') ≠ (r_G, v) := by
        intro heq
        have hc'_child := hs_sub hc'
        exact child_ne_self hc'_child ((Prod.mk.injEq _ _ _ _).mp heq |>.2)
      rw [ho1 (r_G, c') hne1 hne2]
      exact hge c' (Finset.mem_insert_of_mem hc')
    obtain ⟨D2, hm2, hsum2⟩ := ih hs_sub D1 hge1
    refine ⟨D2, hm1.trans hm2, ?_⟩
    rw [Finset.sum_insert hc]
    omega

open Classical in
private lemma transfer_from_children {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : H.IsTree) (r_H v : W) :
    ∀ (C : Finset W), C ⊆ children H r_H v →
      ∀ (D : V × W → ℕ),
        ∃ D' : V × W → ℕ, Relation.ReflTransGen (MoveIn G H (subtree hH r_H v)) D D' ∧
          (∀ x : V, D' (x, v) = D (x, v) + ∑ c ∈ C, D (x, c) / 2) ∧
          (∀ w : W, w ∉ C → w ≠ v → ∀ x : V, D' (x, w) = D (x, w)) := by
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro _ D
    exact ⟨D, Relation.ReflTransGen.refl, fun _ => by simp, fun _ _ _ _ => rfl⟩
  | @insert c s hc ih =>
    intro hsub D
    have hc_child : c ∈ children H r_H v := hsub (Finset.mem_insert_self c s)
    have hs_sub : s ⊆ children H r_H v := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    obtain ⟨D1, hm1, hv1, hout1⟩ := ih hs_sub D
    have hc_sub : c ∈ subtree hH r_H v := child_subtree_subset hH hc_child (mem_subtree_self hH r_H c)
    have hv_sub : v ∈ subtree hH r_H v := mem_subtree_self hH r_H v
    obtain ⟨D2, hm2, hv2, _, ho2⟩ :=
      transfer_slice_pairs_in (G := G) (H := H) (S := subtree hH r_H v)
        hc_sub hv_sub (child_adj hc_child).symm D1
    refine ⟨D2, hm1.trans hm2, ?_, ?_⟩
    · intro x
      rw [hv2 x, hv1 x, hout1 c hc (child_ne_self hc_child) x, Finset.sum_insert hc]
      omega
    · intro w hw hwv x
      have hwc : w ≠ c := fun h => hw (h ▸ Finset.mem_insert_self c s)
      have hws : w ∉ s := fun h => hw (Finset.mem_insert_of_mem h)
      rw [ho2 x w hwc hwv, hout1 w hws hwv x]

open Classical in
private lemma tree_dichotomy {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (h2p : HasTwoPebblingProperty G) (hH : H.IsTree) (r_G : V) (r_H : W) :
    ∀ (n : ℕ) (v : W), Fintype.card W - H.dist r_H v ≤ n →
      ∀ (k : ℕ), 1 ≤ k → ∀ (D : V × W → ℕ),
        SolvableInK G H (subtree hH r_H v) D (r_G, v) (2 * k) ∨
        ∃ D' : V × W → ℕ,
          Relation.ReflTransGen (MoveIn G H (subtree hH r_H v)) D D' ∧
          (∑ u ∈ subtree hH r_H v, ∑ x : V, D (x, u)) ≤
            treeGVal H r_H v k * pebblingNumber G + ∑ x : V, D' (x, v) / 2 := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have := dist_lt_card hH r_H v
    omega
  | succ n ih =>
    intro v hv k hk D
    by_cases hne : (children H r_H v).Nonempty
    · let P : W → ℕ → Prop := fun c m =>
        SolvableInK G H (subtree hH r_H c) D (r_G, c) (2 * m)
      have hS_ne : ∀ c : W, ((Finset.range (2 * k + 1)).filter (P c)).Nonempty := by
        intro c
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        exact ⟨D, Relation.ReflTransGen.refl, Nat.zero_le _⟩
      let a : W → ℕ := fun c => ((Finset.range (2 * k + 1)).filter (P c)).max' (hS_ne c)
      have ha_mem : ∀ c : W, a c ∈ (Finset.range (2 * k + 1)).filter (P c) :=
        fun c => Finset.max'_mem _ (hS_ne c)
      have ha_le : ∀ c : W, a c ≤ 2 * k := by
        intro c
        have h := Finset.mem_range.mp (Finset.mem_filter.mp (ha_mem c)).1
        omega
      have ha_sol : ∀ c : W, P c (a c) := fun c => (Finset.mem_filter.mp (ha_mem c)).2
      by_cases hbig : 2 * k ≤ ∑ c ∈ children H r_H v, a c
      · left
        let Dsub : W → V × W → ℕ := fun c => Classical.choose (ha_sol c)
        have hDsub_spec : ∀ c, Relation.ReflTransGen (MoveIn G H (subtree hH r_H c)) D (Dsub c) ∧
            2 * a c ≤ Dsub c (r_G, c) :=
          fun c => Classical.choose_spec (ha_sol c)
        obtain ⟨D1, hm1, hagree1, _⟩ := compose_disjoint_movesIn
          (subtree hH r_H v) (subtree hH r_H) D Dsub (children H r_H v)
          (fun c hc => child_subtree_subset hH hc)
          (fun c₁ hc₁ c₂ hc₂ hne12 => children_subtree_disjoint hH hc₁ hc₂ hne12)
          (fun c _ => (hDsub_spec c).1)
        have hge1 : ∀ c ∈ children H r_H v, 2 * a c ≤ D1 (r_G, c) := by
          intro c hc
          rw [hagree1 c hc (r_G, c) (mem_subtree_self hH r_H c)]
          exact (hDsub_spec c).2
        obtain ⟨D2, hm2, hsum2⟩ := push_from_children hH r_H v r_G a (children H r_H v)
          (Finset.Subset.refl _) D1 hge1
        exact ⟨D2, hm1.trans hm2, by omega⟩
      · have ha_sum_le : ∑ c ∈ children H r_H v, a c ≤ 2 * k - 1 := by omega
        have hnot_next : ∀ c ∈ children H r_H v, ¬ P c (a c + 1) := by
          intro c hc hP
          have hsingle : a c ≤ ∑ c' ∈ children H r_H v, a c' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
          have hlt : a c < 2 * k := by omega
          have hmem : a c + 1 ∈ (Finset.range (2 * k + 1)).filter (P c) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP⟩
          have hle_max : a c + 1 ≤ a c := Finset.le_max' _ _ hmem
          omega
        have hchild_res : ∀ c ∈ children H r_H v,
            ∃ Dc' : V × W → ℕ,
              Relation.ReflTransGen (MoveIn G H (subtree hH r_H c)) D Dc' ∧
              (∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u)) ≤
                treeGVal H r_H c (a c + 1) * pebblingNumber G + ∑ x : V, Dc' (x, c) / 2 := by
          intro c hc
          have hc_le : Fintype.card W - H.dist r_H c ≤ n := by
            have := child_dist hc
            omega
          rcases ih c hc_le (a c + 1) (by omega) D with hL | hR
          · exact absurd hL (hnot_next c hc)
          · exact hR
        let Dsub : W → V × W → ℕ := fun c =>
          if hc : c ∈ children H r_H v then Classical.choose (hchild_res c hc) else D
        have hDsub_moves : ∀ c ∈ children H r_H v,
            Relation.ReflTransGen (MoveIn G H (subtree hH r_H c)) D (Dsub c) := by
          intro c hc
          dsimp only [Dsub]
          rw [dif_pos hc]
          exact (Classical.choose_spec (hchild_res c hc)).1
        have hDsub_bound : ∀ c ∈ children H r_H v,
            (∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u)) ≤
              treeGVal H r_H c (a c + 1) * pebblingNumber G + ∑ x : V, Dsub c (x, c) / 2 := by
          intro c hc
          dsimp only [Dsub]
          rw [dif_pos hc]
          exact (Classical.choose_spec (hchild_res c hc)).2
        obtain ⟨D1, hm1, hagree1, hout1⟩ := compose_disjoint_movesIn
          (subtree hH r_H v) (subtree hH r_H) D Dsub (children H r_H v)
          (fun c hc => child_subtree_subset hH hc)
          (fun c₁ hc₁ c₂ hc₂ hne12 => children_subtree_disjoint hH hc₁ hc₂ hne12)
          hDsub_moves
        obtain ⟨D', hm', hD'v, _⟩ := transfer_from_children hH r_H v
          (children H r_H v) (Finset.Subset.refl _) D1
        have hD'v_eq : ∀ x : V,
            D' (x, v) = D (x, v) + ∑ c ∈ children H r_H v, Dsub c (x, c) / 2 := by
          intro x
          rw [hD'v x]
          have hv_out : D1 (x, v) = D (x, v) :=
            hout1 (x, v) (fun c hc => self_notMem_child_subtree hH hc)
          rw [hv_out]
          congr 1
          apply Finset.sum_congr rfl
          intro c hc
          rw [hagree1 c hc (x, c) (mem_subtree_self hH r_H c)]
        let d' : V → ℕ := fun x => D' (x, v)
        let q' := (Finset.univ.filter (fun x : V => 0 < d' x)).card
        by_cases h2p_cond : 2 * k * pebblingNumber G + 1 ≤ (∑ x : V, d' x) + q'
        · left
          obtain ⟨d'', hm_g, h2k⟩ :=
            twoPebbling_implies_evenPebbling hG h2p k hk d' r_G h2p_cond
          have hm_box := movesIn_box_left (H := H) v (mem_subtree_self hH r_H v) hm_g D'
            (fun _ => rfl)
          refine ⟨_, (hm1.trans hm').trans hm_box, ?_⟩
          simpa using h2k
        · right
          refine ⟨D', hm1.trans hm', ?_⟩
          have hM_le : ∑ x : V, d' x ≤ k * pebblingNumber G + ∑ x : V, d' x / 2 := by
            have hslice := slice_sum_le_half_plus_half_q d'
            have hmul : 2 * k * pebblingNumber G = 2 * (k * pebblingNumber G) := by ring
            dsimp only [q'] at h2p_cond
            rw [hmul] at h2p_cond
            omega
          have hsum_d' : ∑ x : V, d' x =
              (∑ x : V, D (x, v)) + ∑ c ∈ children H r_H v, ∑ x : V, Dsub c (x, c) / 2 := by
            simp_rw [d', hD'v_eq, Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_comm
          have hsub_sum : ∑ u ∈ subtree hH r_H v, ∑ x : V, D (x, u) =
              (∑ x : V, D (x, v)) +
                ∑ c ∈ children H r_H v, ∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u) :=
            sum_subtree hH r_H v (fun u => ∑ x : V, D (x, u))
          have hchildren_le :
              ∑ c ∈ children H r_H v, ∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u) ≤
                (∑ c ∈ children H r_H v, treeGVal H r_H c (a c + 1)) * pebblingNumber G +
                  ∑ c ∈ children H r_H v, ∑ x : V, Dsub c (x, c) / 2 := by
            calc ∑ c ∈ children H r_H v, ∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u)
                ≤ ∑ c ∈ children H r_H v,
                    (treeGVal H r_H c (a c + 1) * pebblingNumber G +
                      ∑ x : V, Dsub c (x, c) / 2) :=
                  Finset.sum_le_sum (fun c hc => hDsub_bound c hc)
              _ = (∑ c ∈ children H r_H v, treeGVal H r_H c (a c + 1) * pebblingNumber G) +
                    ∑ c ∈ children H r_H v, ∑ x : V, Dsub c (x, c) / 2 :=
                  Finset.sum_add_distrib
              _ = (∑ c ∈ children H r_H v, treeGVal H r_H c (a c + 1)) * pebblingNumber G +
                    ∑ c ∈ children H r_H v, ∑ x : V, Dsub c (x, c) / 2 := by
                  rw [← Finset.sum_mul]
          have hg_step := treeGVal_step hH r_H v hne k hk a ha_sum_le
          have hmul_step : (k + ∑ c ∈ children H r_H v, treeGVal H r_H c (a c + 1)) *
              pebblingNumber G ≤ treeGVal H r_H v k * pebblingNumber G :=
            Nat.mul_le_mul_right _ hg_step
          rw [hsub_sum]
          calc (∑ x : V, D (x, v)) +
                  ∑ c ∈ children H r_H v, ∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u)
              ≤ (∑ x : V, D (x, v)) +
                  ((∑ c ∈ children H r_H v, treeGVal H r_H c (a c + 1)) * pebblingNumber G +
                    ∑ c ∈ children H r_H v, ∑ x : V, Dsub c (x, c) / 2) := by
                gcongr
            _ = (∑ x : V, d' x) +
                  (∑ c ∈ children H r_H v, treeGVal H r_H c (a c + 1)) * pebblingNumber G := by
                rw [hsum_d']; ring
            _ ≤ (k * pebblingNumber G + ∑ x : V, d' x / 2) +
                  (∑ c ∈ children H r_H v, treeGVal H r_H c (a c + 1)) * pebblingNumber G := by
                gcongr
            _ = (k + ∑ c ∈ children H r_H v, treeGVal H r_H c (a c + 1)) * pebblingNumber G +
                  ∑ x : V, d' x / 2 := by ring
            _ ≤ treeGVal H r_H v k * pebblingNumber G + ∑ x : V, d' x / 2 := by
                gcongr
    · have hemp : children H r_H v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hht : treeHeight H r_H v = 0 := by rw [treeHeight_eq hH, if_neg hne]
      have hB : treeB H r_H v = 1 := by rw [treeB_eq hH, hemp, Finset.sum_empty, add_zero]
      have hG_eq : treeGVal H r_H v k = k := by
        dsimp only [treeGVal, treeL]
        rw [hht, hB]
        simp
      have hsub_eq : ∑ u ∈ subtree hH r_H v, ∑ x : V, D (x, u) = ∑ x : V, D (x, v) := by
        rw [sum_subtree hH, hemp, Finset.sum_empty, add_zero]
      let d : V → ℕ := fun x => D (x, v)
      let q := (Finset.univ.filter (fun x : V => 0 < d x)).card
      by_cases h2p_cond : 2 * k * pebblingNumber G + 1 ≤ (∑ x : V, d x) + q
      · left
        obtain ⟨d', hm_g, h2k⟩ :=
          twoPebbling_implies_evenPebbling hG h2p k hk d r_G h2p_cond
        have hm_box := movesIn_box_left (H := H) v (mem_subtree_self hH r_H v) hm_g D
          (fun _ => rfl)
        refine ⟨_, hm_box, ?_⟩
        simpa using h2k
      · right
        refine ⟨D, Relation.ReflTransGen.refl, ?_⟩
        rw [hsub_eq, hG_eq]
        have hslice := slice_sum_le_half_plus_half_q d
        have hmul : 2 * k * pebblingNumber G = 2 * (k * pebblingNumber G) := by ring
        dsimp only [d, q] at h2p_cond hslice ⊢
        rw [hmul] at h2p_cond
        omega

private lemma moews_tree_product {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.Connected) (hH : H.IsTree)
    (h2p : HasTwoPebblingProperty G) :
    pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H := by
  classical
  apply pebblingNumber_le_of_solvable
  intro D hsum ⟨r_G, r_H⟩
  have hpiH : treeB H r_H r_H ≤ pebblingNumber H := treeB_le_pebblingNumber hH r_H
  have hsum_ge : treeB H r_H r_H * pebblingNumber G ≤
      ∑ u ∈ subtree hH r_H r_H, ∑ x : V, D (x, u) := by
    have h1 : ∑ p : V × W, D p = ∑ w : W, ∑ v : V, D (v, w) := Fintype.sum_prod_type_right D
    rw [subtree_root hH r_H, ← h1, hsum, mul_comm]
    exact Nat.mul_le_mul_left _ hpiH
  by_cases hex : ∃ c ∈ children H r_H r_H,
      SolvableInK G H (subtree hH r_H c) D (r_G, c) 2
  · rcases hex with ⟨c, hc, D1, hm1, h2⟩
    have hm1' : Relation.ReflTransGen (Move (G □ H)) D D1 := movesIn_to_moves hm1
    have hadj : (G □ H).Adj (r_G, c) (r_G, r_H) :=
      SimpleGraph.boxProd_adj.mpr (Or.inr ⟨(child_adj hc).symm, rfl⟩)
    obtain ⟨D2, hm2, _, hr2, _⟩ := move_k_steps (r_G, c) (r_G, r_H) hadj 1 D1 (by omega)
    exact ⟨D2, hm1'.trans hm2, by omega⟩
  · push Not at hex
    have hchild_res : ∀ c ∈ children H r_H r_H,
        ∃ Dc' : V × W → ℕ,
          Relation.ReflTransGen (MoveIn G H (subtree hH r_H c)) D Dc' ∧
          (∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u)) ≤
            treeGVal H r_H c 1 * pebblingNumber G + ∑ x : V, Dc' (x, c) / 2 := by
      intro c hc
      have hle : Fintype.card W - H.dist r_H c ≤ Fintype.card W - H.dist r_H c := le_rfl
      rcases tree_dichotomy hG h2p hH r_G r_H (Fintype.card W - H.dist r_H c) c hle 1 le_rfl D with
        hL | hR
      · exact absurd hL (hex c hc)
      · exact hR
    let Dsub : W → V × W → ℕ := fun c =>
      if hc : c ∈ children H r_H r_H then Classical.choose (hchild_res c hc) else D
    have hDsub_moves : ∀ c ∈ children H r_H r_H,
        Relation.ReflTransGen (MoveIn G H (subtree hH r_H c)) D (Dsub c) := by
      intro c hc
      dsimp only [Dsub]
      rw [dif_pos hc]
      exact (Classical.choose_spec (hchild_res c hc)).1
    have hDsub_bound : ∀ c ∈ children H r_H r_H,
        (∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u)) ≤
          treeGVal H r_H c 1 * pebblingNumber G + ∑ x : V, Dsub c (x, c) / 2 := by
      intro c hc
      dsimp only [Dsub]
      rw [dif_pos hc]
      exact (Classical.choose_spec (hchild_res c hc)).2
    obtain ⟨D1, hm1, hagree1, hout1⟩ := compose_disjoint_movesIn
      (subtree hH r_H r_H) (subtree hH r_H) D Dsub (children H r_H r_H)
      (fun c hc => child_subtree_subset hH hc)
      (fun c₁ hc₁ c₂ hc₂ hne12 => children_subtree_disjoint hH hc₁ hc₂ hne12)
      hDsub_moves
    obtain ⟨D', hm', hD'r, _⟩ := transfer_from_children hH r_H r_H
      (children H r_H r_H) (Finset.Subset.refl _) D1
    have hD'r_eq : ∀ x : V,
        D' (x, r_H) = D (x, r_H) + ∑ c ∈ children H r_H r_H, Dsub c (x, c) / 2 := by
      intro x
      rw [hD'r x]
      have hr_out : D1 (x, r_H) = D (x, r_H) :=
        hout1 (x, r_H) (fun c hc => self_notMem_child_subtree hH hc)
      rw [hr_out]
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      rw [hagree1 c hc (x, c) (mem_subtree_self hH r_H c)]
    have hsum_D' : ∑ x : V, D' (x, r_H) =
        (∑ x : V, D (x, r_H)) + ∑ c ∈ children H r_H r_H, ∑ x : V, Dsub c (x, c) / 2 := by
      simp_rw [hD'r_eq, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    have hsub_sum : ∑ u ∈ subtree hH r_H r_H, ∑ x : V, D (x, u) =
        (∑ x : V, D (x, r_H)) +
          ∑ c ∈ children H r_H r_H, ∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u) :=
      sum_subtree hH r_H r_H (fun u => ∑ x : V, D (x, u))
    have hchildren_le :
        ∑ c ∈ children H r_H r_H, ∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u) ≤
          (∑ c ∈ children H r_H r_H, treeGVal H r_H c 1) * pebblingNumber G +
            ∑ c ∈ children H r_H r_H, ∑ x : V, Dsub c (x, c) / 2 := by
      calc ∑ c ∈ children H r_H r_H, ∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u)
          ≤ ∑ c ∈ children H r_H r_H,
              (treeGVal H r_H c 1 * pebblingNumber G + ∑ x : V, Dsub c (x, c) / 2) :=
            Finset.sum_le_sum (fun c hc => hDsub_bound c hc)
        _ = (∑ c ∈ children H r_H r_H, treeGVal H r_H c 1 * pebblingNumber G) +
              ∑ c ∈ children H r_H r_H, ∑ x : V, Dsub c (x, c) / 2 :=
            Finset.sum_add_distrib
        _ = (∑ c ∈ children H r_H r_H, treeGVal H r_H c 1) * pebblingNumber G +
              ∑ c ∈ children H r_H r_H, ∑ x : V, Dsub c (x, c) / 2 := by
            rw [← Finset.sum_mul]
    have hB_split : treeB H r_H r_H * pebblingNumber G =
        pebblingNumber G + (∑ c ∈ children H r_H r_H, treeGVal H r_H c 1) * pebblingNumber G := by
      rw [treeB_eq_treeGVal hH r_H r_H, add_mul, one_mul]
    have hpi_le : pebblingNumber G ≤ ∑ x : V, D' (x, r_H) := by
      have htot : treeB H r_H r_H * pebblingNumber G ≤
          (∑ x : V, D' (x, r_H)) +
            (∑ c ∈ children H r_H r_H, treeGVal H r_H c 1) * pebblingNumber G := by
        calc treeB H r_H r_H * pebblingNumber G
            ≤ ∑ u ∈ subtree hH r_H r_H, ∑ x : V, D (x, u) := hsum_ge
          _ = (∑ x : V, D (x, r_H)) +
                ∑ c ∈ children H r_H r_H, ∑ u ∈ subtree hH r_H c, ∑ x : V, D (x, u) := hsub_sum
          _ ≤ (∑ x : V, D (x, r_H)) +
                ((∑ c ∈ children H r_H r_H, treeGVal H r_H c 1) * pebblingNumber G +
                  ∑ c ∈ children H r_H r_H, ∑ x : V, Dsub c (x, c) / 2) := by
              gcongr
          _ = (∑ x : V, D' (x, r_H)) +
                (∑ c ∈ children H r_H r_H, treeGVal H r_H c 1) * pebblingNumber G := by
              rw [hsum_D']; ring
      omega
    obtain ⟨d'', hm_g, h1⟩ := pebblingNumber_solvable_of_ge hG hpi_le r_G
    have hm_box := moves_box_left (H := H) r_H hm_g D' (fun _ => rfl)
    refine ⟨_, (movesIn_to_moves (hm1.trans hm')).trans hm_box, ?_⟩
    simpa using h1

end TreeUpperBound

end OMA.Proof_arxiv_1905_08683_R1_H1

theorem OMA.solution : OMA.R_arxiv_1905_08683_R1.H1 := by
  intro V W _ _ G H hG hH _ h2p
  exact OMA.Proof_arxiv_1905_08683_R1_H1.moews_tree_product G H hG hH h2p
