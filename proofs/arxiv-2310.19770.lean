import OMAStatements.S_arxiv_2310_19770
import Mathlib

open OMA.S_arxiv_2310_19770

namespace Proof_2310_19770

open scoped Classical

private lemma wall_ext {M N : ℕ} {W₁ W₂ : Wall M N} (hh : W₁.h = W₂.h) (hv : W₁.v = W₂.v) :
    W₁ = W₂ := by
  cases W₁; cases W₂; simp_all

private lemma maze_ext {M N : ℕ} {m₁ m₂ : Maze M N} (hw : m₁.walls = m₂.walls) :
    m₁ = m₂ := by
  cases m₁; cases m₂; simp_all

private def inNW (A : Finset (ℕ × ℕ)) (r c : ℕ) : Prop :=
  ∃ a ∈ A, r ≤ a.1 ∧ c ≤ a.2

private lemma inNW_anti {A : Finset (ℕ × ℕ)} {r₁ r₂ c₁ c₂ : ℕ}
    (hr : r₁ ≤ r₂) (hc : c₁ ≤ c₂) (h : inNW A r₂ c₂) : inNW A r₁ c₁ := by
  rcases h with ⟨a, ha, h1, h2⟩
  exact ⟨a, ha, le_trans hr h1, le_trans hc h2⟩

private lemma inNW_empty (r c : ℕ) : ¬inNW ∅ r c := by
  rintro ⟨a, ha, _⟩; exact Finset.notMem_empty a ha

private lemma inNW_insert {a : ℕ × ℕ} {A : Finset (ℕ × ℕ)} {r c : ℕ} :
    inNW (insert a A) r c ↔ (r ≤ a.1 ∧ c ≤ a.2) ∨ inNW A r c := by
  simp [inNW]

private def IsAntichainA (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬(a.1 ≤ b.1 ∧ a.2 ≤ b.2)

private lemma antichain_ne_coords {A : Finset (ℕ × ℕ)} (hA : IsAntichainA A)
    {a b : ℕ × ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  constructor
  · intro h1
    rcases le_total a.2 b.2 with h2 | h2
    · exact hA a ha b hb hne ⟨h1.le, h2⟩
    · exact hA b hb a ha hne.symm ⟨h1.symm.le, h2⟩
  · intro h2
    rcases le_total a.1 b.1 with h1 | h1
    · exact hA a ha b hb hne ⟨h1, h2.le⟩
    · exact hA b hb a ha hne.symm ⟨h1, h2.symm.le⟩

private def GoodPts (M N : ℕ) (A : Finset (ℕ × ℕ)) : Prop :=
  A.Nonempty ∧
  (∀ a ∈ A, a.1 ≤ M ∧ a.2 ≤ N ∧ (a.1 < M ∨ a.2 < N)) ∧
  IsAntichainA A

private lemma exists_unique_step {P : ℕ → Prop} {K : ℕ}
    (hanti : ∀ i j, i ≤ j → P j → P i) (h0 : P 0) (hK : ¬P K) :
    ∃! i : Fin K, P i.val ∧ ¬P (i.val + 1) := by
  have hex : ∃ n, ¬P n := ⟨K, hK⟩
  let m := Nat.find hex
  have hm_spec : ¬P m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    exact hm_spec (hm0 ▸ h0)
  have hm_le : m ≤ K := Nat.find_min' hex hK
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · by_contra h
      exact Nat.find_min hex (m := m - 1) (by omega) h
    · simpa [Nat.sub_add_cancel hm_pos] using hm_spec
  · intro i ⟨hi1, hi2⟩
    apply Fin.ext
    have h1 : m ≤ i.val + 1 := Nat.find_min' hex hi2
    have h2 : i.val < m := by
      by_contra h
      exact hm_spec (hanti m i.val (by omega) hi1)
    dsimp only; omega

private lemma filter_card_eq_one_of_unique {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p]
    (h : ∃! x : α, p x) : (Finset.univ.filter p).card = 1 := by
  rcases h with ⟨x, hx, huniq⟩
  have : Finset.univ.filter p = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy => huniq y hy, fun hy => hy ▸ hx⟩
  simp [this]

private lemma bool_shape {a b c d : Prop} (hb : b → a) (hc : c → a) (hd1 : d → b) (hd2 : d → c) :
    let n := a ∧ ¬c
    let s := b ∧ ¬d
    let w := a ∧ ¬b
    let e := c ∧ ¬d
    (n ∧ s ∧ ¬e ∧ ¬w) ∨
    (¬n ∧ ¬s ∧ e ∧ w) ∨
    (n ∧ ¬s ∧ ¬e ∧ w) ∨
    (¬n ∧ s ∧ e ∧ ¬w) ∨
    (¬n ∧ ¬s ∧ ¬e ∧ ¬w) := by
  by_cases ha : a <;> by_cases hbp : b <;> by_cases hcp : c <;> by_cases hdp : d <;> simp_all

private noncomputable def wallH (M N : ℕ) (A : Finset (ℕ × ℕ)) : Finset (Fin M × Fin (N + 1)) :=
  Finset.univ.filter fun e : Fin M × Fin (N + 1) =>
    inNW A e.1.val e.2.val ∧ ¬inNW A (e.1.val + 1) e.2.val

private noncomputable def wallV (M N : ℕ) (A : Finset (ℕ × ℕ)) : Finset (Fin (M + 1) × Fin N) :=
  Finset.univ.filter fun e : Fin (M + 1) × Fin N =>
    inNW A e.1.val e.2.val ∧ ¬inNW A e.1.val (e.2.val + 1)

private noncomputable def wallOfA (M N : ℕ) (A : Finset (ℕ × ℕ)) (hA : GoodPts M N A) :
    Wall M N where
  h := wallH M N A
  v := wallV M N A
  local_shape := fun r c => by
    change let n := (r.castSucc, c) ∈ wallV M N A; let s := (r.succ, c) ∈ wallV M N A
      let w := (r, c.castSucc) ∈ wallH M N A; let e := (r, c.succ) ∈ wallH M N A; _
    simp only [wallH, wallV, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
      Fin.val_succ]
    exact bool_shape
      (inNW_anti (Nat.le_succ _) le_rfl)
      (inNW_anti le_rfl (Nat.le_succ _))
      (inNW_anti le_rfl (Nat.le_succ _))
      (inNW_anti (Nat.le_succ _) le_rfl)
  single_entry := by
    have h00 : inNW A 0 0 := by
      rcases hA.1 with ⟨a, ha⟩
      exact ⟨a, ha, Nat.zero_le _, Nat.zero_le _⟩
    have hMN : ¬inNW A M N := by
      rintro ⟨a, ha, h1, h2⟩
      have hb := hA.2.1 a ha
      omega
    have hft : (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ wallV M N A) =
        Finset.univ.filter fun c : Fin N => inNW A 0 c.val ∧ ¬inNW A 0 (c.val + 1) := by
      ext c; simp [wallV]
    have hfr : (Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ wallH M N A) =
        Finset.univ.filter fun r : Fin M => inNW A r.val N ∧ ¬inNW A (r.val + 1) N := by
      ext r; simp [wallH]
    rw [hft, hfr]
    by_cases h0N : inNW A 0 N
    · have htop : (Finset.univ.filter fun c : Fin N =>
          inNW A 0 c.val ∧ ¬inNW A 0 (c.val + 1)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        rw [Finset.filter_eq_empty_iff]
        intro c _ ⟨_, hnot⟩
        exact hnot (inNW_anti le_rfl (by omega) h0N)
      have hright : (Finset.univ.filter fun r : Fin M =>
          inNW A r.val N ∧ ¬inNW A (r.val + 1) N).card = 1 :=
        filter_card_eq_one_of_unique (exists_unique_step (fun i j hij => inNW_anti hij le_rfl) h0N hMN)
      rw [htop, hright]
    · have hright : (Finset.univ.filter fun r : Fin M =>
          inNW A r.val N ∧ ¬inNW A (r.val + 1) N).card = 0 := by
        apply Finset.card_eq_zero.mpr
        rw [Finset.filter_eq_empty_iff]
        intro r _ ⟨hr, _⟩
        exact h0N (inNW_anti (Nat.zero_le _) le_rfl hr)
      have htop : (Finset.univ.filter fun c : Fin N =>
          inNW A 0 c.val ∧ ¬inNW A 0 (c.val + 1)).card = 1 :=
        filter_card_eq_one_of_unique (exists_unique_step (fun i j hij => inNW_anti le_rfl hij) h00 h0N)
      rw [htop, hright]
  nonempty := by
    have h00 : inNW A 0 0 := by
      rcases hA.1 with ⟨a, ha⟩
      exact ⟨a, ha, Nat.zero_le _, Nat.zero_le _⟩
    have hMN : ¬inNW A M N := by
      rintro ⟨a, ha, h1, h2⟩
      have hb := hA.2.1 a ha
      omega
    by_cases h0N : inNW A 0 N
    · left
      rcases (exists_unique_step (fun i j hij => inNW_anti hij le_rfl) h0N hMN).exists with ⟨r, hr⟩
      exact ⟨(r, Fin.last N), by simp [wallH, hr.1, hr.2]⟩
    · right
      rcases (exists_unique_step (fun i j hij => inNW_anti le_rfl hij) h00 h0N).exists with ⟨c, hc⟩
      exact ⟨(0, c), by simp [wallV, hc.1, hc.2]⟩

private lemma wallOfA_mem_h {M N : ℕ} {A : Finset (ℕ × ℕ)} (hA : GoodPts M N A)
    {r : Fin M} {c : Fin (N + 1)} :
    (r, c) ∈ (wallOfA M N A hA).h ↔ inNW A r.val c.val ∧ ¬inNW A (r.val + 1) c.val := by
  simp [wallOfA, wallH]

private lemma wallOfA_mem_v {M N : ℕ} {A : Finset (ℕ × ℕ)} (hA : GoodPts M N A)
    {r : Fin (M + 1)} {c : Fin N} :
    (r, c) ∈ (wallOfA M N A hA).v ↔ inNW A r.val c.val ∧ ¬inNW A r.val (c.val + 1) := by
  simp [wallOfA, wallV]

private lemma wallOfA_visits {M N : ℕ} {A : Finset (ℕ × ℕ)} (hA : GoodPts M N A)
    (p : Fin M × Fin N) :
    (wallOfA M N A hA).visits p ↔ inNW A p.1.val p.2.val ∧ ¬inNW A (p.1.val + 1) (p.2.val + 1) := by
  have h1 : inNW A (p.1.val + 1) p.2.val → inNW A p.1.val p.2.val :=
    inNW_anti (Nat.le_succ _) le_rfl
  have h2 : inNW A p.1.val (p.2.val + 1) → inNW A p.1.val p.2.val :=
    inNW_anti le_rfl (Nat.le_succ _)
  have h3 : inNW A (p.1.val + 1) (p.2.val + 1) → inNW A (p.1.val + 1) p.2.val :=
    inNW_anti le_rfl (Nat.le_succ _)
  have h4 : inNW A (p.1.val + 1) (p.2.val + 1) → inNW A p.1.val (p.2.val + 1) :=
    inNW_anti (Nat.le_succ _) le_rfl
  simp only [Wall.visits, wallOfA_mem_v, wallOfA_mem_h, Fin.val_castSucc, Fin.val_succ]
  by_cases ha : inNW A p.1.val p.2.val <;>
  by_cases hb : inNW A (p.1.val + 1) p.2.val <;>
  by_cases hc : inNW A p.1.val (p.2.val + 1) <;>
  by_cases hd : inNW A (p.1.val + 1) (p.2.val + 1) <;> simp_all

private lemma wallOfA_isX {M N : ℕ} {A : Finset (ℕ × ℕ)} (hA : GoodPts M N A)
    (p : Fin M × Fin N) :
    (wallOfA M N A hA).isX p ↔ (p.1.val, p.2.val) ∈ A := by
  simp only [Wall.isX, wallOfA_mem_v, wallOfA_mem_h, Fin.val_castSucc]
  constructor
  · rintro ⟨⟨⟨a, ha, h1, h2⟩, hnv⟩, ⟨_, hnh⟩⟩
    have h1' : a.1 = p.1.val := by
      by_contra hne; exact hnh ⟨a, ha, by omega, h2⟩
    have h2' : a.2 = p.2.val := by
      by_contra hne; exact hnv ⟨a, ha, h1, by omega⟩
    have heq : (p.1.val, p.2.val) = a := by ext <;> omega
    exact heq ▸ ha
  · intro hp
    refine ⟨⟨⟨_, hp, le_rfl, le_rfl⟩, ?_⟩, ⟨⟨_, hp, le_rfl, le_rfl⟩, ?_⟩⟩
    · rintro ⟨b, hb, h1, h2⟩
      exact hA.2.2 _ hp b hb (by intro heq; subst heq; omega) ⟨h1, by omega⟩
    · rintro ⟨b, hb, h1, h2⟩
      exact hA.2.2 _ hp b hb (by intro heq; subst heq; omega) ⟨by omega, h2⟩

private lemma wallOfA_right {M N : ℕ} {A : Finset (ℕ × ℕ)} (hA : GoodPts M N A) (r : Fin M) :
    (r, Fin.last N) ∈ (wallOfA M N A hA).h ↔ (r.val, N) ∈ A := by
  rw [wallOfA_mem_h, Fin.val_last]
  constructor
  · rintro ⟨⟨a, ha, h1, h2⟩, hnh⟩
    have hbd := hA.2.1 a ha
    have h1' : a.1 = r.val := by
      by_contra hne; exact hnh ⟨a, ha, by omega, h2⟩
    have h2' : a.2 = N := by omega
    have heq : (r.val, N) = a := by ext <;> omega
    exact heq ▸ ha
  · intro hr
    refine ⟨⟨_, hr, le_rfl, le_rfl⟩, ?_⟩
    rintro ⟨b, hb, h1, h2⟩
    exact hA.2.2 _ hr b hb (by intro heq; subst heq; omega) ⟨by omega, h2⟩

private lemma wallOfA_bottom {M N : ℕ} {A : Finset (ℕ × ℕ)} (hA : GoodPts M N A) (c : Fin N) :
    (Fin.last M, c) ∈ (wallOfA M N A hA).v ↔ (M, c.val) ∈ A := by
  rw [wallOfA_mem_v, Fin.val_last]
  constructor
  · rintro ⟨⟨a, ha, h1, h2⟩, hnv⟩
    have hbd := hA.2.1 a ha
    have h1' : a.1 = M := by omega
    have h2' : a.2 = c.val := by
      by_contra hne; exact hnv ⟨a, ha, h1, by omega⟩
    have heq : (M, c.val) = a := by ext <;> omega
    exact heq ▸ ha
  · intro hc
    refine ⟨⟨_, hc, le_rfl, le_rfl⟩, ?_⟩
    rintro ⟨b, hb, h1, h2⟩
    exact hA.2.2 _ hc b hb (by intro heq; subst heq; omega) ⟨h1, by omega⟩

private lemma wallOfA_hasV {M N : ℕ} {A : Finset (ℕ × ℕ)} (hA : GoodPts M N A) (c : Fin N) :
    (∃ r : Fin (M + 1), (r, c) ∈ (wallOfA M N A hA).v) ↔ ∃ a ∈ A, a.2 = c.val := by
  constructor
  · rintro ⟨r, hr⟩
    rw [wallOfA_mem_v] at hr
    rcases hr.1 with ⟨a, ha, h1, h2⟩
    refine ⟨a, ha, ?_⟩
    by_contra hne; exact hr.2 ⟨a, ha, h1, by omega⟩
  · rintro ⟨a, ha, h2⟩
    have hbd := hA.2.1 a ha
    refine ⟨⟨a.1, by omega⟩, (wallOfA_mem_v hA).mpr ⟨⟨a, ha, le_rfl, h2.symm.le⟩, ?_⟩⟩
    rintro ⟨b, hb, hb1, hb2⟩
    exact hA.2.2 a ha b hb (by intro heq; subst heq; omega) ⟨hb1, by omega⟩

private lemma wallOfA_hasH {M N : ℕ} {A : Finset (ℕ × ℕ)} (hA : GoodPts M N A) (r : Fin M) :
    (∃ c : Fin (N + 1), (r, c) ∈ (wallOfA M N A hA).h) ↔ ∃ a ∈ A, a.1 = r.val := by
  constructor
  · rintro ⟨c, hc⟩
    rw [wallOfA_mem_h] at hc
    rcases hc.1 with ⟨a, ha, h1, h2⟩
    refine ⟨a, ha, ?_⟩
    by_contra hne; exact hc.2 ⟨a, ha, by omega, h2⟩
  · rintro ⟨a, ha, h1⟩
    have hbd := hA.2.1 a ha
    refine ⟨⟨a.2, by omega⟩, (wallOfA_mem_h hA).mpr ⟨⟨a, ha, h1.symm.le, le_rfl⟩, ?_⟩⟩
    rintro ⟨b, hb, hb1, hb2⟩
    exact hA.2.2 a ha b hb (by intro heq; subst heq; omega) ⟨by omega, hb2⟩

/-! ### Recovering `A` from an arbitrary `Wall M N` -/

private noncomputable def tracePts {M N : ℕ} (W : Wall M N) (isV : Bool) (r c : ℕ) :
    Finset (ℕ × ℕ) :=
  if isV then
    if hr : r < M then
      if hc : c < N then
        if ((⟨r + 1, by omega⟩ : Fin (M + 1)), (⟨c, hc⟩ : Fin N)) ∈ W.v then
          tracePts W true (r + 1) c
        else
          insert (r, c) (tracePts W false r c)
      else ∅
    else if r = M ∧ c < N then {(M, c)} else ∅
  else
    if hr : r < M then
      if hc : 0 < c ∧ c ≤ N then
        if ((⟨r, hr⟩ : Fin M), (⟨c - 1, by omega⟩ : Fin (N + 1))) ∈ W.h then
          tracePts W false r (c - 1)
        else
          tracePts W true (r + 1) (c - 1)
      else ∅
    else ∅
termination_by 2 * (M - r) + 2 * c + if isV then 1 else 0

private lemma tracePts_V_spec {M N : ℕ} (W : Wall M N) :
    ∀ k (isV : Bool) (r c : ℕ),
      2 * (M - r) + 2 * c + (if isV then 1 else 0) = k →
      (isV = true → ∀ (hr : r ≤ M) (hc : c < N),
        ((⟨r, by omega⟩ : Fin (M + 1)), (⟨c, hc⟩ : Fin N)) ∈ W.v →
        let A := tracePts W true r c
        A.Nonempty ∧
        (∀ a ∈ A, r ≤ a.1 ∧ a.1 ≤ M ∧ a.2 ≤ c ∧ (a.1 < M ∨ a.2 < N)) ∧
        IsAntichainA A ∧
        (∃ a ∈ A, a.2 = c) ∧
        (∀ (r' : Fin (M + 1)) (c' : Fin N), r ≤ r'.val →
          inNW A r'.val c'.val ∧ ¬inNW A r'.val (c'.val + 1) → (r', c') ∈ W.v) ∧
        (∀ (r' : Fin M) (c' : Fin (N + 1)), r ≤ r'.val →
          inNW A r'.val c'.val ∧ ¬inNW A (r'.val + 1) c'.val → (r', c') ∈ W.h)) ∧
      (isV = false → ∀ (hr : r < M) (hc : c ≤ N),
        ((⟨r, hr⟩ : Fin M), (⟨c, by omega⟩ : Fin (N + 1))) ∈ W.h →
        let A := tracePts W false r c
        (∀ a ∈ A, r + 1 ≤ a.1 ∧ a.1 ≤ M ∧ a.2 < c ∧ (a.1 < M ∨ a.2 < N)) ∧
        IsAntichainA A ∧
        (∀ (r' : Fin (M + 1)) (c' : Fin N), r + 1 ≤ r'.val →
          inNW A r'.val c'.val ∧ ¬inNW A r'.val (c'.val + 1) → (r', c') ∈ W.v) ∧
        (∀ (r' : Fin M) (c' : Fin (N + 1)),
          ((r'.val = r ∧ c'.val ≤ c ∧ ¬inNW A (r + 1) c'.val) ∨
           (r + 1 ≤ r'.val ∧ inNW A r'.val c'.val ∧ ¬inNW A (r'.val + 1) c'.val)) →
          (r', c') ∈ W.h)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro isV r c hk
    constructor
    · intro hisV hr hc hmem
      subst hisV
      rw [tracePts]
      by_cases hlt : r < M
      · simp only [↓reduceIte, hlt, ↓reduceDIte, hc]
        by_cases hdown : ((⟨r + 1, by omega⟩ : Fin (M + 1)), (⟨c, hc⟩ : Fin N)) ∈ W.v
        · simp only [hdown, ↓reduceIte]
          have hspec := (ih (2 * (M - (r + 1)) + 2 * c + 1) (by simp at hk; omega) true (r + 1) c rfl).1
            rfl (by omega) hc hdown
          rcases hspec with ⟨hne, hbd, hanti, ⟨a0, ha0, ha0c⟩, hsubV, hsubH⟩
          refine ⟨hne, fun a ha => ?_, hanti, ⟨a0, ha0, ha0c⟩, ?_, ?_⟩
          · have hb := hbd a ha; omega
          · intro r' c' hrle ⟨hin, hnot⟩
            by_cases hr' : r'.val = r
            · have hc' : c'.val = c := by
                rcases hin with ⟨a, ha, h1, h2⟩
                have hb := hbd a ha
                have hne_c : ¬(c'.val < c) := fun hlt_c => hnot ⟨a0, ha0, by have := hbd a0 ha0; omega, by omega⟩
                omega
              have heq : (r', c') = ((⟨r, by omega⟩ : Fin (M + 1)), (⟨c, hc⟩ : Fin N)) := by
                apply Prod.ext <;> apply Fin.ext <;> simp [hr', hc']
              exact heq ▸ hmem
            · exact hsubV r' c' (by omega) ⟨hin, hnot⟩
          · intro r' c' hrle ⟨hin, hnot⟩
            exact hsubH r' c' (by
              by_cases hr' : r'.val = r
              · exfalso; rcases hin with ⟨a, ha, h1, h2⟩; have hb := hbd a ha; exact hnot ⟨a, ha, by omega, h2⟩
              · omega) ⟨hin, hnot⟩
        · simp only [hdown, ↓reduceIte]
          have hshape := W.local_shape ⟨r, hlt⟩ ⟨c, hc⟩
          have hleft : ((⟨r, hlt⟩ : Fin M), (⟨c, by omega⟩ : Fin (N + 1))) ∈ W.h := by
            have hn : ((⟨r, hlt⟩ : Fin M).castSucc, (⟨c, hc⟩ : Fin N)) ∈ W.v := hmem
            have hs : ((⟨r, hlt⟩ : Fin M).succ, (⟨c, hc⟩ : Fin N)) ∉ W.v := hdown
            rcases hshape with h | h | h | h | h <;> tauto
          have hspec := (ih (2 * (M - r) + 2 * c) (by simp at hk; omega) false r c rfl).2
            rfl hlt (by omega) hleft
          rcases hspec with ⟨hbd, hanti, hsubV, hsubH⟩
          refine ⟨Finset.insert_nonempty _ _, ?_, ?_, ⟨(r, c), Finset.mem_insert_self _ _, rfl⟩, ?_, ?_⟩
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · omega
            · have hb := hbd a ha'; omega
          · intro a ha b hb hne
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact absurd rfl hne
            · have := hbd b hb'; omega
            · have := hbd a ha'; omega
            · exact hanti a ha' b hb' hne
          · intro r' c' hrle ⟨hin, hnot⟩
            rw [inNW_insert] at hin hnot
            by_cases hr' : r'.val = r
            · have hc' : c'.val = c := by
                rcases hin with ⟨_, hc_le⟩ | ⟨a, ha, ha1, _⟩
                · by_contra hne_c
                  exact hnot (Or.inl ⟨by omega, by omega⟩)
                · have hb := hbd a ha; omega
              have heq : (r', c') = ((⟨r, by omega⟩ : Fin (M + 1)), (⟨c, hc⟩ : Fin N)) := by
                apply Prod.ext <;> apply Fin.ext <;> simp [hr', hc']
              exact heq ▸ hmem
            · refine hsubV r' c' (by omega) ⟨?_, fun h => hnot (Or.inr h)⟩
              rcases hin with ⟨hr_le, _⟩ | h
              · omega
              · exact h
          · intro r' c' hrle ⟨hin, hnot⟩
            rw [inNW_insert] at hin hnot
            by_cases hr' : r'.val = r
            · apply hsubH r' c'
              left
              refine ⟨hr', ?_, fun h => hnot (Or.inr (hr' ▸ h))⟩
              rcases hin with ⟨_, hc_le⟩ | ⟨a, ha, ha1, _⟩
              · exact hc_le
              · have hb := hbd a ha; omega
            · apply hsubH r' c'
              right
              have hge : r + 1 ≤ r'.val := by omega
              refine ⟨hge, ?_, fun h => hnot (Or.inr h)⟩
              rcases hin with ⟨hr_le, _⟩ | h
              · omega
              · exact h
      · have hrM : r = M := by omega
        subst r
        simp only [↓reduceIte, lt_irrefl, ↓reduceDIte, true_and, hc]
        refine ⟨Finset.singleton_nonempty _, ?_, ?_, ⟨(M, c), Finset.mem_singleton_self _, rfl⟩, ?_, ?_⟩
        · intro a ha; simp at ha; subst ha; omega
        · intro a ha b hb hne; simp at ha hb; exact absurd (ha.trans hb.symm) hne
        · intro r' c' _ ⟨hin, hnot⟩
          simp only [inNW, Finset.mem_singleton, exists_eq_left] at hin hnot
          have heq : (r', c') = ((⟨M, by omega⟩ : Fin (M + 1)), (⟨c, hc⟩ : Fin N)) := by
            apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
          exact heq ▸ hmem
        · intro r' c' _ ⟨hin, _⟩
          simp only [inNW, Finset.mem_singleton, exists_eq_left] at hin
          omega
    · intro hisV hr hc hmem
      subst hisV
      rw [tracePts]
      simp only [Bool.false_eq_true, ↓reduceIte, hr, ↓reduceDIte]
      by_cases hc0 : 0 < c
      · simp only [hc0, hc, and_self, ↓reduceDIte]
        by_cases hcont : ((⟨r, hr⟩ : Fin M), (⟨c - 1, by omega⟩ : Fin (N + 1))) ∈ W.h
        · simp only [hcont, ↓reduceIte]
          have hspec := (ih (2 * (M - r) + 2 * (c - 1)) (by simp at hk; omega) false r (c - 1) rfl).2
            rfl hr (by omega) hcont
          rcases hspec with ⟨hbd, hanti, hsubV, hsubH⟩
          refine ⟨fun a ha => ?_, hanti, hsubV, ?_⟩
          · have hb := hbd a ha; omega
          · intro r' c' hcond
            rcases hcond with ⟨hr', hc', hnot⟩ | htail
            · by_cases hcc : c'.val = c
              · have heq : (r', c') = ((⟨r, hr⟩ : Fin M), (⟨c, by omega⟩ : Fin (N + 1))) := by
                  apply Prod.ext <;> apply Fin.ext <;> simp [hr', hcc]
                exact heq ▸ hmem
              · exact hsubH r' c' (Or.inl ⟨hr', by omega, hnot⟩)
            · exact hsubH r' c' (Or.inr htail)
        · simp only [hcont, ↓reduceIte]
          have hshape := W.local_shape ⟨r, hr⟩ ⟨c - 1, by omega⟩
          have hturn : ((⟨r + 1, by omega⟩ : Fin (M + 1)), (⟨c - 1, by omega⟩ : Fin N)) ∈ W.v := by
            have he : ((⟨r, hr⟩ : Fin M), (⟨c - 1, by omega⟩ : Fin N).succ) ∈ W.h := by
              convert hmem using 2; apply Fin.ext; simp; omega
            have hw : ((⟨r, hr⟩ : Fin M), (⟨c - 1, by omega⟩ : Fin N).castSucc) ∉ W.h := hcont
            rcases hshape with h | h | h | h | h <;> tauto
          have hspec := (ih (2 * (M - (r + 1)) + 2 * (c - 1) + 1) (by simp at hk; omega) true (r + 1) (c - 1) rfl).1
            rfl (by omega) (by omega) hturn
          rcases hspec with ⟨_, hbd, hanti, ⟨a0, ha0, ha0c⟩, hsubV, hsubH⟩
          refine ⟨fun a ha => ?_, hanti, hsubV, ?_⟩
          · have hb := hbd a ha; omega
          · intro r' c' hcond
            rcases hcond with ⟨hr', hc', hnot⟩ | ⟨hge, hin, hnot⟩
            · have hc'_ge : c ≤ c'.val := by
                by_contra hlt_c
                have ha0bd := hbd a0 ha0
                exact hnot ⟨a0, ha0, ha0bd.1, by omega⟩
              have heq : (r', c') = ((⟨r, hr⟩ : Fin M), (⟨c, by omega⟩ : Fin (N + 1))) := by
                apply Prod.ext <;> apply Fin.ext <;> simp [hr'] <;> omega
              exact heq ▸ hmem
            · exact hsubH r' c' hge ⟨hin, hnot⟩
      · have hc_zero : c = 0 := by omega
        subst c
        simp only [lt_irrefl, false_and, ↓reduceDIte]
        refine ⟨by simp, by intro a ha; simp at ha, ?_, ?_⟩
        · intro r' c' _ ⟨hin, _⟩; exact absurd hin (inNW_empty _ _)
        · intro r' c' hcond
          rcases hcond with ⟨hr', hc', _⟩ | ⟨_, hin, _⟩
          · have heq : (r', c') = ((⟨r, hr⟩ : Fin M), (⟨0, by omega⟩ : Fin (N + 1))) := by
              apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
            exact heq ▸ hmem
          · exact absurd hin (inNW_empty _ _)

private lemma wall_le_eq {M N : ℕ} {B W : Wall M N}
    (hh : B.h ⊆ W.h) (hv : B.v ⊆ W.v) : B = W := by
  have hent_eq :
      (∀ c : Fin N, ((0 : Fin (M + 1)), c) ∈ W.v → ((0 : Fin (M + 1)), c) ∈ B.v) ∧
      (∀ r : Fin M, (r, Fin.last N) ∈ W.h → (r, Fin.last N) ∈ B.h) := by
    have hcard_top :
        (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ B.v) ⊆
        (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W.v) := by
      intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hv hc
    have hcard_right :
        (Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ B.h) ⊆
        (Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W.h) := by
      intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hh hr
    have hle1 := Finset.card_le_card hcard_top
    have hle2 := Finset.card_le_card hcard_right
    have heq1 : (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ B.v) =
        (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W.v) :=
      Finset.eq_of_subset_of_card_le hcard_top (by have := B.single_entry; have := W.single_entry; omega)
    have heq2 : (Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ B.h) =
        (Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W.h) :=
      Finset.eq_of_subset_of_card_le hcard_right (by have := B.single_entry; have := W.single_entry; omega)
    constructor
    · intro c hc
      have : c ∈ Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ B.v := by
        rw [heq1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      exact (Finset.mem_filter.mp this).2
    · intro r hr
      have : r ∈ Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ B.h := by
        rw [heq2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      exact (Finset.mem_filter.mp this).2
  have hmem : ∀ k,
      (∀ (r : Fin (M + 1)) (c : Fin N), 2 * r.val + 2 * (N - c.val) = k →
        (r, c) ∈ W.v → (r, c) ∈ B.v) ∧
      (∀ (r : Fin M) (c : Fin (N + 1)), 2 * r.val + 2 * (N - c.val) + 1 = k →
        (r, c) ∈ W.h → (r, c) ∈ B.h) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      constructor
      · intro r c hk hrc
        by_cases hr0 : r.val = 0
        · have heq : r = 0 := Fin.ext hr0
          exact heq ▸ hent_eq.1 c (heq ▸ hrc)
        · let r' : Fin M := ⟨r.val - 1, by omega⟩
          have hr'_succ : r'.succ = r := Fin.ext (by simp [r']; omega)
          have hsW : (r'.succ, c) ∈ W.v := hr'_succ ▸ hrc
          have hshapeW := W.local_shape r' c
          rcases (show (r'.castSucc, c) ∈ W.v ∨ (r', c.succ) ∈ W.h by
            rcases hshapeW with h | h | h | h | h <;> tauto) with hnW | heW
          · have hnB : (r'.castSucc, c) ∈ B.v :=
              (ih (2 * r'.castSucc.val + 2 * (N - c.val)) (by simp [r']; omega)).1
                r'.castSucc c rfl hnW
            have hshapeB := B.local_shape r' c
            have houtB : (r'.succ, c) ∈ B.v ∨ (r', c.castSucc) ∈ B.h := by
              rcases hshapeB with h | h | h | h | h <;> tauto
            rcases houtB with hsB | hwB
            · exact hr'_succ ▸ hsB
            · have hwW := hh hwB
              rcases hshapeW with h | h | h | h | h <;> tauto
          · have heB : (r', c.succ) ∈ B.h :=
              (ih (2 * r'.val + 2 * (N - c.succ.val) + 1) (by simp [r']; omega)).2
                r' c.succ rfl heW
            have hshapeB := B.local_shape r' c
            have houtB : (r'.succ, c) ∈ B.v ∨ (r', c.castSucc) ∈ B.h := by
              rcases hshapeB with h | h | h | h | h <;> tauto
            rcases houtB with hsB | hwB
            · exact hr'_succ ▸ hsB
            · have hwW := hh hwB
              rcases hshapeW with h | h | h | h | h <;> tauto
      · intro r c hk hrc
        by_cases hcN : c.val = N
        · have heq : c = Fin.last N := Fin.ext hcN
          exact heq ▸ hent_eq.2 r (heq ▸ hrc)
        · let c' : Fin N := ⟨c.val, by omega⟩
          have hc'_cast : c'.castSucc = c := Fin.ext (by simp [c'])
          have hwW : (r, c'.castSucc) ∈ W.h := hc'_cast ▸ hrc
          have hshapeW := W.local_shape r c'
          rcases (show (r.castSucc, c') ∈ W.v ∨ (r, c'.succ) ∈ W.h by
            rcases hshapeW with h | h | h | h | h <;> tauto) with hnW | heW
          · have hnB : (r.castSucc, c') ∈ B.v :=
              (ih (2 * r.castSucc.val + 2 * (N - c'.val)) (by simp [c']; omega)).1
                r.castSucc c' rfl hnW
            have hshapeB := B.local_shape r c'
            have houtB : (r.succ, c') ∈ B.v ∨ (r, c'.castSucc) ∈ B.h := by
              rcases hshapeB with h | h | h | h | h <;> tauto
            rcases houtB with hsB | hwB
            · have hsW := hv hsB
              rcases hshapeW with h | h | h | h | h <;> tauto
            · exact hc'_cast ▸ hwB
          · have heB : (r, c'.succ) ∈ B.h :=
              (ih (2 * r.val + 2 * (N - c'.succ.val) + 1) (by simp [c']; omega)).2
                r c'.succ rfl heW
            have hshapeB := B.local_shape r c'
            have houtB : (r.succ, c') ∈ B.v ∨ (r, c'.castSucc) ∈ B.h := by
              rcases hshapeB with h | h | h | h | h <;> tauto
            rcases houtB with hsB | hwB
            · have hsW := hv hsB
              rcases hshapeW with h | h | h | h | h <;> tauto
            · exact hc'_cast ▸ hwB
  apply wall_ext
  · exact Finset.Subset.antisymm hh (fun ⟨r, c⟩ h => (hmem _).2 r c rfl h)
  · exact Finset.Subset.antisymm hv (fun ⟨r, c⟩ h => (hmem _).1 r c rfl h)

private lemma wall_eq_some_wallOfA {M N : ℕ} (W : Wall M N) :
    ∃ (A : Finset (ℕ × ℕ)) (hA : GoodPts M N A), W = wallOfA M N A hA := by
  have hent := W.single_entry
  by_cases htop : (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W.v).Nonempty
  · rcases htop with ⟨c, hc⟩
    have hmem : ((0 : Fin (M + 1)), c) ∈ W.v := (Finset.mem_filter.mp hc).2
    have hspec := (tracePts_V_spec W (2 * (M - 0) + 2 * c.val + 1) true 0 c.val rfl).1
      rfl (Nat.zero_le _) c.isLt (by simpa using hmem)
    rcases hspec with ⟨hne, hbd, hanti, _, hsubV, hsubH⟩
    have hgood : GoodPts M N (tracePts W true 0 c.val) :=
      ⟨hne, fun a ha => by have := hbd a ha; omega, hanti⟩
    refine ⟨tracePts W true 0 c.val, hgood, (wall_le_eq ?_ ?_).symm⟩
    · intro ⟨r', c'⟩ h; exact hsubH r' c' (Nat.zero_le _) ((wallOfA_mem_h hgood).mp h)
    · intro ⟨r', c'⟩ h; exact hsubV r' c' (Nat.zero_le _) ((wallOfA_mem_v hgood).mp h)
  · have hright : (Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W.h).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty] at htop
      rw [htop, Finset.card_empty, zero_add] at hent
      exact Finset.card_pos.mp (by omega)
    rcases hright with ⟨r, hr⟩
    have hmem : (r, Fin.last N) ∈ W.h := (Finset.mem_filter.mp hr).2
    have hspec := (tracePts_V_spec W (2 * (M - r.val) + 2 * N) false r.val N rfl).2
      rfl r.isLt le_rfl (by simpa [Fin.last] using hmem)
    rcases hspec with ⟨hbd, hanti, hsubV, hsubH⟩
    let A := insert (r.val, N) (tracePts W false r.val N)
    have hgood : GoodPts M N A := by
      refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · omega
        · have := hbd a ha'; omega
      · intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hne
        · have := hbd b hb'; omega
        · have := hbd a ha'; omega
        · exact hanti a ha' b hb' hne
    refine ⟨A, hgood, (wall_le_eq ?_ ?_).symm⟩
    · intro ⟨r', c'⟩ h
      have ⟨hin, hnot⟩ := (wallOfA_mem_h hgood).mp h
      rw [inNW_insert] at hin hnot
      by_cases hr' : r'.val = r.val
      · apply hsubH r' c'
        left
        refine ⟨hr', Nat.le_of_lt_succ c'.isLt, fun h0 => hnot (Or.inr (hr' ▸ h0))⟩
      · apply hsubH r' c'
        right
        have hge : r.val + 1 ≤ r'.val := by
          rcases hin with ⟨hr_le, _⟩ | ⟨a, ha, ha1, _⟩
          · by_contra hlt_r
            exact hnot (Or.inl ⟨by omega, by have := c'.isLt; omega⟩)
          · have := hbd a ha; omega
        refine ⟨hge, ?_, fun h0 => hnot (Or.inr h0)⟩
        rcases hin with ⟨hr_le, _⟩ | h0
        · omega
        · exact h0
    · intro ⟨r', c'⟩ h
      have ⟨hin, hnot⟩ := (wallOfA_mem_v hgood).mp h
      rw [inNW_insert] at hin hnot
      have hge : r.val + 1 ≤ r'.val := by
        rcases hin with ⟨hr_le, _⟩ | ⟨a, ha, ha1, _⟩
        · exfalso; exact hnot (Or.inl ⟨hr_le, by have := c'.isLt; omega⟩)
        · have := hbd a ha; omega
      refine hsubV r' c' hge ⟨?_, fun h0 => hnot (Or.inr h0)⟩
      rcases hin with ⟨hr_le, _⟩ | h0
      · omega
      · exact h0

private noncomputable def wallPts {M N : ℕ} (W : Wall M N) : Finset (ℕ × ℕ) :=
  ((Finset.univ.filter fun p : Fin M × Fin N => W.isX p).image fun p => (p.1.val, p.2.val)) ∪
  ((Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W.h).image fun r => (r.val, N)) ∪
  ((Finset.univ.filter fun c : Fin N => (Fin.last M, c) ∈ W.v).image fun c => (M, c.val))

private lemma wallPts_wallOfA {M N : ℕ} {A : Finset (ℕ × ℕ)} (hA : GoodPts M N A) :
    wallPts (wallOfA M N A hA) = A := by
  ext ⟨r, c⟩
  simp only [wallPts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, wallOfA_isX, wallOfA_right, wallOfA_bottom, Prod.mk.injEq]
  constructor
  · rintro ((⟨⟨r', c'⟩, h, rfl, rfl⟩ | ⟨r', h, rfl, rfl⟩) | ⟨c', h, rfl, rfl⟩) <;> exact h
  · intro ha
    have hbd := hA.2.1 (r, c) ha
    by_cases hr : r < M
    · by_cases hc : c < N
      · left; left; exact ⟨(⟨r, hr⟩, ⟨c, hc⟩), ha, rfl, rfl⟩
      · have hcN : c = N := by omega
        left; right; exact ⟨⟨r, hr⟩, hcN ▸ ha, rfl, hcN.symm⟩
    · have hrM : r = M := by omega
      have hc : c < N := by omega
      right; exact ⟨⟨c, hc⟩, hrM ▸ ha, hrM.symm, rfl⟩

private lemma wall_eq_wallOfA_wallPts {M N : ℕ} (W : Wall M N) :
    ∃ hA : GoodPts M N (wallPts W), W = wallOfA M N (wallPts W) hA := by
  rcases wall_eq_some_wallOfA W with ⟨A, hA, rfl⟩
  rw [wallPts_wallOfA hA]
  exact ⟨hA, rfl⟩

private lemma wallOfA_eq_iff {M N : ℕ} {A B : Finset (ℕ × ℕ)}
    (hA : GoodPts M N A) (hB : GoodPts M N B) :
    wallOfA M N A hA = wallOfA M N B hB ↔ A = B := by
  constructor
  · intro h
    have := congrArg wallPts h
    simpa [wallPts_wallOfA] using this
  · intro h; subst h; rfl

private lemma wall_isX_iff_wallPts {M N : ℕ} (W : Wall M N) (p : Fin M × Fin N) :
    W.isX p ↔ (p.1.val, p.2.val) ∈ wallPts W := by
  rcases wall_eq_wallOfA_wallPts W with ⟨hA, hW⟩
  conv_lhs => rw [hW]
  exact wallOfA_isX hA p

private lemma wall_hasV_iff_wallPts {M N : ℕ} (W : Wall M N) (c : Fin N) :
    (∃ r : Fin (M + 1), (r, c) ∈ W.v) ↔ ∃ a ∈ wallPts W, a.2 = c.val := by
  rcases wall_eq_wallOfA_wallPts W with ⟨hA, hW⟩
  conv_lhs => rw [hW]
  exact wallOfA_hasV hA c

private lemma wall_hasH_iff_wallPts {M N : ℕ} (W : Wall M N) (r : Fin M) :
    (∃ c : Fin (N + 1), (r, c) ∈ W.h) ↔ ∃ a ∈ wallPts W, a.1 = r.val := by
  rcases wall_eq_wallOfA_wallPts W with ⟨hA, hW⟩
  conv_lhs => rw [hW]
  exact wallOfA_hasH hA r

private lemma wall_visits_iff_wallPts {M N : ℕ} (W : Wall M N) (p : Fin M × Fin N) :
    W.visits p ↔ inNW (wallPts W) p.1.val p.2.val ∧ ¬inNW (wallPts W) (p.1.val + 1) (p.2.val + 1) := by
  rcases wall_eq_wallOfA_wallPts W with ⟨hA, hW⟩
  conv_lhs => rw [hW]
  exact wallOfA_visits hA p

private lemma wall_right_iff_wallPts {M N : ℕ} (W : Wall M N) (r : Fin M) :
    (r, Fin.last N) ∈ W.h ↔ (r.val, N) ∈ wallPts W := by
  rcases wall_eq_wallOfA_wallPts W with ⟨hA, hW⟩
  conv_lhs => rw [hW]
  exact wallOfA_right hA r

private lemma wall_bottom_iff_wallPts {M N : ℕ} (W : Wall M N) (c : Fin N) :
    (Fin.last M, c) ∈ W.v ↔ (M, c.val) ∈ wallPts W := by
  rcases wall_eq_wallOfA_wallPts W with ⟨hA, hW⟩
  conv_lhs => rw [hW]
  exact wallOfA_bottom hA c

/-! ### Construction of a maze from a rook placement via antichain layers -/

private noncomputable def extOfRook (M N : ℕ) (R : Finset (Fin M × Fin N)) : Finset (ℕ × ℕ) :=
  (R.image fun p => (p.1.val, p.2.val)) ∪
  ((Finset.univ.filter fun c : Fin N => ¬∃ p ∈ R, p.2 = c).image fun c => (M, c.val)) ∪
  ((Finset.univ.filter fun r : Fin M => ¬∃ p ∈ R, p.1 = r).image fun r => (r.val, N))

private lemma extOfRook_mem_lt {M N : ℕ} {R : Finset (Fin M × Fin N)} {r : Fin M} {c : Fin N} :
    (r.val, c.val) ∈ extOfRook M N R ↔ (r, c) ∈ R := by
  simp only [extOfRook, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  constructor
  · rintro ((⟨p, hp, h1, h2⟩ | ⟨c', _, h1, _⟩) | ⟨r', _, _, h2⟩)
    · have : p = (r, c) := Prod.ext (Fin.ext h1) (Fin.ext h2); exact this ▸ hp
    · omega
    · omega
  · intro h; left; left; exact ⟨(r, c), h, rfl, rfl⟩

private lemma extOfRook_bd {M N : ℕ} {R : Finset (Fin M × Fin N)} {a : ℕ × ℕ}
    (ha : a ∈ extOfRook M N R) : a.1 ≤ M ∧ a.2 ≤ N ∧ (a.1 < M ∨ a.2 < N) := by
  simp only [extOfRook, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at ha
  rcases ha with (⟨p, _, rfl⟩ | ⟨c, _, rfl⟩) | ⟨r, _, rfl⟩
  · have := p.1.isLt; have := p.2.isLt; omega
  · have := c.isLt; omega
  · have := r.isLt; omega

private lemma extOfRook_row_unique {M N : ℕ} {R : Finset (Fin M × Fin N)}
    (hR : IsRookPlacement M N R) (r : Fin M) :
    ∃! a : ℕ × ℕ, a ∈ extOfRook M N R ∧ a.1 = r.val := by
  by_cases hex : ∃ p ∈ R, p.1 = r
  · rcases hex with ⟨p, hp, hpr⟩
    refine ⟨(p.1.val, p.2.val),
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
       congrArg Fin.val hpr⟩, ?_⟩
    intro a ⟨ha, ha1⟩
    simp only [extOfRook, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha
    rcases ha with (⟨q, hq, rfl⟩ | ⟨c, _, rfl⟩) | ⟨r', hr', rfl⟩
    · have hq1 : q.1 = r := Fin.ext ha1
      by_cases hpq : q = p
      · simp [hpq]
      · exact absurd (hq1.trans hpr.symm) (hR q hq p hp hpq).1
    · have := r.isLt; omega
    · have : r' = r := Fin.ext ha1; exact absurd ⟨p, hp, hpr⟩ (this ▸ hr')
  · refine ⟨(r.val, N),
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)),
       rfl⟩, ?_⟩
    intro a ⟨ha, ha1⟩
    simp only [extOfRook, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha
    rcases ha with (⟨q, hq, rfl⟩ | ⟨c, _, rfl⟩) | ⟨r', _, rfl⟩
    · exact absurd ⟨q, hq, Fin.ext ha1⟩ hex
    · have := r.isLt; omega
    · ext <;> omega

private lemma extOfRook_col_unique {M N : ℕ} {R : Finset (Fin M × Fin N)}
    (hR : IsRookPlacement M N R) (c : Fin N) :
    ∃! a : ℕ × ℕ, a ∈ extOfRook M N R ∧ a.2 = c.val := by
  by_cases hex : ∃ p ∈ R, p.2 = c
  · rcases hex with ⟨p, hp, hpc⟩
    refine ⟨(p.1.val, p.2.val),
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
       congrArg Fin.val hpc⟩, ?_⟩
    intro a ⟨ha, ha2⟩
    simp only [extOfRook, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha
    rcases ha with (⟨q, hq, rfl⟩ | ⟨c', hc', rfl⟩) | ⟨r', _, rfl⟩
    · have hq2 : q.2 = c := Fin.ext ha2
      by_cases hpq : q = p
      · simp [hpq]
      · exact absurd (hq2.trans hpc.symm) (hR q hq p hp hpq).2
    · have : c' = c := Fin.ext ha2; exact absurd ⟨p, hp, hpc⟩ (this ▸ hc')
    · have := c.isLt; omega
  · refine ⟨(M, c.val),
      ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))),
       rfl⟩, ?_⟩
    intro a ⟨ha, ha2⟩
    simp only [extOfRook, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha
    rcases ha with (⟨q, hq, rfl⟩ | ⟨c', _, rfl⟩) | ⟨r', _, rfl⟩
    · exact absurd ⟨q, hq, Fin.ext ha2⟩ hex
    · ext <;> omega
    · have := c.isLt; omega

private noncomputable def rankX (M N : ℕ) (X : Finset (ℕ × ℕ)) (a : ℕ × ℕ) : ℕ :=
  let higher := X.filter fun b => b.1 ≤ M ∧ b.2 ≤ N ∧ a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b
  (higher.attach.image fun b => rankX M N X b.val + 1).sup id
termination_by M + N - (a.1 + a.2)
decreasing_by
  have hb := (Finset.mem_filter.mp b.property).2
  have hne : a.1 < b.val.1 ∨ a.2 < b.val.2 := by
    by_contra h
    exact hb.2.2.2.2 (Prod.ext (by omega) (by omega))
  omega

private lemma rankX_eq_sup {M N : ℕ} (X : Finset (ℕ × ℕ)) (a : ℕ × ℕ) :
    rankX M N X a =
      ((X.filter fun b => b.1 ≤ M ∧ b.2 ≤ N ∧ a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b).image
        fun b => rankX M N X b + 1).sup id := by
  conv_lhs => rw [rankX]
  congr 1
  ext v
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩

private lemma rankX_lt {M N : ℕ} {X : Finset (ℕ × ℕ)}
    (hbd : ∀ x ∈ X, x.1 ≤ M ∧ x.2 ≤ N)
    {a b : ℕ × ℕ} (hb : b ∈ X) (h1 : a.1 ≤ b.1) (h2 : a.2 ≤ b.2) (hne : a ≠ b) :
    rankX M N X b < rankX M N X a := by
  rw [rankX_eq_sup X a]
  have hmem : b ∈ X.filter fun b => b.1 ≤ M ∧ b.2 ≤ N ∧ a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b :=
    Finset.mem_filter.mpr ⟨hb, (hbd b hb).1, (hbd b hb).2, h1, h2, hne⟩
  have hle : rankX M N X b + 1 ≤
      ((X.filter fun b => b.1 ≤ M ∧ b.2 ≤ N ∧ a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b).image
        fun b => rankX M N X b + 1).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hmem)
  omega

private lemma rankX_exists_pred {M N : ℕ} {X : Finset (ℕ × ℕ)} {a : ℕ × ℕ}
    (hpos : 0 < rankX M N X a) :
    ∃ b ∈ X, a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b ∧ rankX M N X b + 1 = rankX M N X a := by
  have hdef := rankX_eq_sup (M := M) (N := N) X a
  set higher := X.filter fun b => b.1 ≤ M ∧ b.2 ≤ N ∧ a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b
  have hne : (higher.image fun b => rankX M N X b + 1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sup_empty] at hdef
    simp at hdef
    omega
  rcases Finset.exists_mem_eq_sup _ hne id with ⟨v, hv, hveq⟩
  rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
  have hb' := Finset.mem_filter.mp hb
  exact ⟨b, hb'.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2, by simpa [← hdef] using hveq.symm⟩

private lemma rankX_step_to {M N : ℕ} {X : Finset (ℕ × ℕ)} :
    ∀ d {a : ℕ × ℕ} (k : ℕ), a ∈ X → rankX M N X a = k + d →
      ∃ b ∈ X, a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ (d = 0 ∨ a ≠ b) ∧ rankX M N X b = k := by
  intro d
  induction d with
  | zero =>
    intro a k ha hr
    exact ⟨a, ha, le_rfl, le_rfl, Or.inl rfl, by simpa using hr⟩
  | succ d ih =>
    intro a k _ hr
    rcases rankX_exists_pred (M := M) (N := N) (X := X) (a := a) (by omega) with
      ⟨b, hb, h1, h2, _, hrb⟩
    rcases ih k hb (by omega) with ⟨c, hc, hc1, hc2, _, hrc⟩
    exact ⟨c, hc, le_trans h1 hc1, le_trans h2 hc2, Or.inr (by intro heq; subst heq; omega), hrc⟩

private lemma layer_good {M N : ℕ} {R : Finset (Fin M × Fin N)} {k : ℕ}
    (hk : k ∈ (extOfRook M N R).image (rankX M N (extOfRook M N R))) :
    GoodPts M N ((extOfRook M N R).filter fun a => rankX M N (extOfRook M N R) a = k) := by
  rcases Finset.mem_image.mp hk with ⟨a0, ha0, hrank⟩
  refine ⟨⟨a0, Finset.mem_filter.mpr ⟨ha0, hrank⟩⟩, ?_, ?_⟩
  · intro a ha; exact extOfRook_bd (Finset.mem_filter.mp ha).1
  · intro a ha b hb hne ⟨h1, h2⟩
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hlt := rankX_lt (fun x hx => ⟨(extOfRook_bd hx).1, (extOfRook_bd hx).2.1⟩) hb'.1 h1 h2 hne
    omega

private noncomputable def layerWall {M N : ℕ} (R : RookPlacement M N)
    (k : { x : ℕ // x ∈ (extOfRook M N R.1).image (rankX M N (extOfRook M N R.1)) }) : Wall M N :=
  wallOfA M N ((extOfRook M N R.1).filter fun a => rankX M N (extOfRook M N R.1) a = k.val)
    (layer_good k.property)

private noncomputable def mazeOfRook {M N : ℕ} (R : RookPlacement M N) : Maze M N where
  walls := ((extOfRook M N R.1).image (rankX M N (extOfRook M N R.1))).attach.image (layerWall R)
  disjoint_walls := by
    set X := extOfRook M N R.1
    intro W₁ hW₁ W₂ hW₂ hne p ⟨hv₁, hv₂⟩
    rcases Finset.mem_image.mp hW₁ with ⟨⟨k₁, hk₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hW₂ with ⟨⟨k₂, hk₂⟩, _, rfl⟩
    have hk_ne : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
    have haux : ∀ {a b : ℕ} (ha : a ∈ X.image (rankX M N X)) (hb : b ∈ X.image (rankX M N X)),
        a < b → (layerWall R ⟨a, ha⟩).visits p → (layerWall R ⟨b, hb⟩).visits p → False := by
      intro a b ha hb hlt hva hvb
      simp only [layerWall] at hva hvb
      rw [wallOfA_visits] at hva hvb
      rcases hvb.1 with ⟨x, hx, hx1, hx2⟩
      have hx' := Finset.mem_filter.mp hx
      have hrx : rankX M N X x = b := hx'.2
      rcases rankX_step_to (M := M) (N := N) (X := X) (b - a) a hx'.1 (by omega) with
        ⟨y, hy, hy1, hy2, hne_xy, hrank_y⟩
      have hne' : x ≠ y := hne_xy.resolve_left (by omega)
      have hrow_lt : p.1.val + 1 ≤ y.1 := by
        by_contra hnot
        have hx1_eq : x.1 = p.1.val := by omega
        have hy1_eq : y.1 = p.1.val := by omega
        exact hne' ((extOfRook_row_unique R.2 p.1).unique ⟨hx'.1, hx1_eq⟩ ⟨hy, hy1_eq⟩)
      have hcol_lt : p.2.val + 1 ≤ y.2 := by
        by_contra hnot
        have hx2_eq : x.2 = p.2.val := by omega
        have hy2_eq : y.2 = p.2.val := by omega
        exact hne' ((extOfRook_col_unique R.2 p.2).unique ⟨hx'.1, hx2_eq⟩ ⟨hy, hy2_eq⟩)
      exact hva.2 ⟨y, Finset.mem_filter.mpr ⟨hy, hrank_y⟩, hrow_lt, hcol_lt⟩
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact haux hk₁ hk₂ hlt hv₁ hv₂
    · exact haux hk₂ hk₁ hgt hv₂ hv₁
  cover_col := by
    set X := extOfRook M N R.1
    intro c
    rcases extOfRook_col_unique R.2 c with ⟨a, ⟨ha, ha2⟩, huniq⟩
    have hk : rankX M N X a ∈ X.image (rankX M N X) := Finset.mem_image_of_mem _ ha
    refine ⟨layerWall R ⟨rankX M N X a, hk⟩,
      ⟨Finset.mem_image.mpr ⟨⟨rankX M N X a, hk⟩, Finset.mem_attach _ _, rfl⟩,
       (wallOfA_hasV (layer_good hk) c).mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, ha2⟩⟩, ?_⟩
    intro W ⟨hW, hV⟩
    rcases Finset.mem_image.mp hW with ⟨⟨k, hk'⟩, _, rfl⟩
    simp only [layerWall] at hV
    rw [wallOfA_hasV] at hV
    rcases hV with ⟨b, hb, hb2⟩
    have hb' := Finset.mem_filter.mp hb
    have hba : b = a := huniq b ⟨hb'.1, hb2⟩
    subst hba
    have hkeq : k = rankX M N X b := hb'.2.symm
    subst hkeq
    rfl
  cover_row := by
    set X := extOfRook M N R.1
    intro r
    rcases extOfRook_row_unique R.2 r with ⟨a, ⟨ha, ha1⟩, huniq⟩
    have hk : rankX M N X a ∈ X.image (rankX M N X) := Finset.mem_image_of_mem _ ha
    refine ⟨layerWall R ⟨rankX M N X a, hk⟩,
      ⟨Finset.mem_image.mpr ⟨⟨rankX M N X a, hk⟩, Finset.mem_attach _ _, rfl⟩,
       (wallOfA_hasH (layer_good hk) r).mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, ha1⟩⟩, ?_⟩
    intro W ⟨hW, hH⟩
    rcases Finset.mem_image.mp hW with ⟨⟨k, hk'⟩, _, rfl⟩
    simp only [layerWall] at hH
    rw [wallOfA_hasH] at hH
    rcases hH with ⟨b, hb, hb1⟩
    have hb' := Finset.mem_filter.mp hb
    have hba : b = a := huniq b ⟨hb'.1, hb1⟩
    subst hba
    have hkeq : k = rankX M N X b := hb'.2.symm
    subst hkeq
    rfl

private lemma mazeOfRook_x_iff {M N : ℕ} (R : RookPlacement M N) (p : Fin M × Fin N) :
    p ∈ R.1 ↔ ∃ W ∈ (mazeOfRook R).walls, W.isX p := by
  set X := extOfRook M N R.1
  constructor
  · intro hp
    have hx : (p.1.val, p.2.val) ∈ X := extOfRook_mem_lt.mpr hp
    have hk : rankX M N X (p.1.val, p.2.val) ∈ X.image (rankX M N X) :=
      Finset.mem_image_of_mem _ hx
    refine ⟨layerWall R ⟨rankX M N X (p.1.val, p.2.val), hk⟩,
      Finset.mem_image.mpr ⟨⟨_, hk⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    exact (wallOfA_isX (layer_good hk) p).mpr (Finset.mem_filter.mpr ⟨hx, rfl⟩)
  · rintro ⟨W, hW, hX⟩
    rcases Finset.mem_image.mp hW with ⟨⟨k, hk⟩, _, rfl⟩
    simp only [layerWall] at hX
    rw [wallOfA_isX] at hX
    exact extOfRook_mem_lt.mp (Finset.mem_filter.mp hX).1

/-! ### Every maze yields a rook placement and is uniquely determined by it -/

private lemma maze_xSet_isRook {M N : ℕ} (m : Maze M N) : IsRookPlacement M N (xSet m) := by
  intro p hp q hq hne
  have hp' : ∃ W ∈ m.walls, W.isX p := by simpa [xSet] using hp
  have hq' : ∃ W ∈ m.walls, W.isX q := by simpa [xSet] using hq
  rcases hp' with ⟨W₁, hW₁, hpX⟩
  rcases hq' with ⟨W₂, hW₂, hqX⟩
  constructor
  · intro hr
    have hW_eq : W₁ = W₂ :=
      (m.cover_row p.1).unique ⟨hW₁, ⟨p.2.castSucc, hpX.2⟩⟩
        ⟨hW₂, ⟨q.2.castSucc, hr ▸ hqX.2⟩⟩
    subst hW_eq
    rcases wall_eq_wallOfA_wallPts W₁ with ⟨hA, _⟩
    have hpA := (wall_isX_iff_wallPts W₁ p).mp hpX
    have hqA := (wall_isX_iff_wallPts W₁ q).mp hqX
    have hneA : (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) := fun heq =>
      hne (Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq)))
    exact (antichain_ne_coords hA.2.2 hpA hqA hneA).1 (congrArg Fin.val hr)
  · intro hc
    have hW_eq : W₁ = W₂ :=
      (m.cover_col p.2).unique ⟨hW₁, ⟨p.1.castSucc, hpX.1⟩⟩
        ⟨hW₂, ⟨q.1.castSucc, hc ▸ hqX.1⟩⟩
    subst hW_eq
    rcases wall_eq_wallOfA_wallPts W₁ with ⟨hA, _⟩
    have hpA := (wall_isX_iff_wallPts W₁ p).mp hpX
    have hqA := (wall_isX_iff_wallPts W₁ q).mp hqX
    have hneA : (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) := fun heq =>
      hne (Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq)))
    exact (antichain_ne_coords hA.2.2 hpA hqA hneA).2 (congrArg Fin.val hc)

private lemma inNW_const_on_wall {M N : ℕ} {m : Maze M N} {W₁ W₂ : Wall M N}
    (hW₁ : W₁ ∈ m.walls) (hW₂ : W₂ ∈ m.walls) (hne : W₁ ≠ W₂) :
    ∀ p q : Fin M × Fin N, W₁.visits p → W₁.visits q →
      (inNW (wallPts W₂) p.1.val p.2.val ↔ inNW (wallPts W₂) q.1.val q.2.val) := by
  set A₂ := wallPts W₂
  have hstep_v : ∀ (r : Fin M) (c : Fin N) (hr : r.val + 1 < M),
      (r.succ, c) ∈ W₁.v →
      (inNW A₂ r.val c.val ↔ inNW A₂ (r.val + 1) c.val) := by
    intro r c hr hmem
    let p₁ : Fin M × Fin N := (r, c)
    let p₂ : Fin M × Fin N := (⟨r.val + 1, hr⟩, c)
    have hv₁ : W₁.visits p₁ := Or.inr (Or.inl hmem)
    have hv₂ : W₁.visits p₂ := Or.inl (by
      have heq : p₂.1.castSucc = r.succ := Fin.ext (by simp [p₂])
      rw [heq]; exact hmem)
    have hnot₁ : ¬W₂.visits p₁ := fun h => m.disjoint_walls W₁ hW₁ W₂ hW₂ hne p₁ ⟨hv₁, h⟩
    have hnot₂ : ¬W₂.visits p₂ := fun h => m.disjoint_walls W₁ hW₁ W₂ hW₂ hne p₂ ⟨hv₂, h⟩
    rw [wall_visits_iff_wallPts] at hnot₁ hnot₂
    have ha1 := inNW_anti (A := A₂) (r₁ := r.val) (r₂ := r.val + 1) (c₁ := c.val) (c₂ := c.val)
      (by omega) le_rfl
    have ha2 := inNW_anti (A := A₂) (r₁ := r.val + 1) (r₂ := r.val + 1) (c₁ := c.val) (c₂ := c.val + 1)
      le_rfl (by omega)
    constructor
    · intro h; exact ha2 (by tauto)
    · exact ha1
  have hstep_h : ∀ (r : Fin M) (c : Fin N) (hc : c.val + 1 < N),
      (r, c.succ) ∈ W₁.h →
      (inNW A₂ r.val c.val ↔ inNW A₂ r.val (c.val + 1)) := by
    intro r c hc hmem
    let p₁ : Fin M × Fin N := (r, c)
    let p₂ : Fin M × Fin N := (r, ⟨c.val + 1, hc⟩)
    have hv₁ : W₁.visits p₁ := Or.inr (Or.inr (Or.inr hmem))
    have hv₂ : W₁.visits p₂ := Or.inr (Or.inr (Or.inl (by
      have heq : p₂.2.castSucc = c.succ := Fin.ext (by simp [p₂])
      rw [heq]; exact hmem)))
    have hnot₁ : ¬W₂.visits p₁ := fun h => m.disjoint_walls W₁ hW₁ W₂ hW₂ hne p₁ ⟨hv₁, h⟩
    have hnot₂ : ¬W₂.visits p₂ := fun h => m.disjoint_walls W₁ hW₁ W₂ hW₂ hne p₂ ⟨hv₂, h⟩
    rw [wall_visits_iff_wallPts] at hnot₁ hnot₂
    have ha1 := inNW_anti (A := A₂) (r₁ := r.val) (r₂ := r.val) (c₁ := c.val) (c₂ := c.val + 1)
      le_rfl (by omega)
    have ha2 := inNW_anti (A := A₂) (r₁ := r.val) (r₂ := r.val + 1) (c₁ := c.val + 1) (c₂ := c.val + 1)
      (by omega) le_rfl
    constructor
    · intro h; exact ha2 (by tauto)
    · exact ha1
  have hto_ent : ∀ (P : Prop),
      ((∃ c0 : Fin N, ((0 : Fin (M + 1)), c0) ∈ W₁.v ∧ (∀ (hr : 0 < M), (inNW A₂ 0 c0.val ↔ P))) ∨
       (∃ r0 : Fin M, (r0, Fin.last N) ∈ W₁.h ∧ (∀ (hc : 0 < N), (inNW A₂ r0.val (N - 1) ↔ P)))) →
      ∀ k,
      (∀ (r : Fin (M + 1)) (c : Fin N), 2 * r.val + 2 * (N - c.val) = k →
        (r, c) ∈ W₁.v →
        (∀ (hrm : r.val < M), inNW A₂ r.val c.val ↔ P) ∧
        (∀ (hpos : 0 < r.val), inNW A₂ (r.val - 1) c.val ↔ P)) ∧
      (∀ (r : Fin M) (c : Fin (N + 1)), 2 * r.val + 2 * (N - c.val) + 1 = k →
        (r, c) ∈ W₁.h →
        (∀ (hcp : 0 < c.val), inNW A₂ r.val (c.val - 1) ↔ P) ∧
        (∀ (hcm : c.val < N), inNW A₂ r.val c.val ↔ P)) := by
    intro P hent k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      constructor
      · intro r c hk hrc
        by_cases hr0 : r.val = 0
        · refine ⟨fun _ => ?_, fun hpos => by omega⟩
          rcases hent with ⟨c0, hc0, hP⟩ | ⟨r0, hr0', _⟩
          · have hc_eq : c = c0 := by
              have hcard := W₁.single_entry
              have h1 : c ∈ Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W₁.v :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have heq : (0 : Fin (M + 1)) = r := Fin.ext hr0.symm
                  rw [heq]; exact hrc⟩
              have h2 : c0 ∈ Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W₁.v :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩
              by_contra hne_c
              have : 2 ≤ (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W₁.v).card :=
                Finset.one_lt_card.mpr ⟨c, h1, c0, h2, hne_c⟩
              omega
            simpa [hr0, hc_eq] using hP (by omega)
          · have hcard := W₁.single_entry
            have h1 : c ∈ Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W₁.v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have heq : (0 : Fin (M + 1)) = r := Fin.ext hr0.symm
                rw [heq]; exact hrc⟩
            have h2 : r0 ∈ Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W₁.h :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0'⟩
            have hp1 := Finset.card_pos.mpr ⟨c, h1⟩
            have hp2 := Finset.card_pos.mpr ⟨r0, h2⟩
            omega
        · let r' : Fin M := ⟨r.val - 1, by omega⟩
          have hr'_succ : r'.succ = r := Fin.ext (by simp [r']; omega)
          have hshape := W₁.local_shape r' c
          have hbox : inNW A₂ r'.val c.val ↔ P := by
            rcases (show (r'.castSucc, c) ∈ W₁.v ∨ (r', c.succ) ∈ W₁.h by
              have : (r'.succ, c) ∈ W₁.v := hr'_succ ▸ hrc
              rcases hshape with h | h | h | h | h <;> tauto) with hn | he
            · exact ((ih (2 * r'.castSucc.val + 2 * (N - c.val)) (by simp [r']; omega)).1
                r'.castSucc c rfl hn).1 r'.isLt
            · exact ((ih (2 * r'.val + 2 * (N - c.succ.val) + 1) (by simp [r']; omega)).2
                r' c.succ rfl he).1 (by simp)
          refine ⟨fun hrm => ?_, fun _ => by simpa [r'] using hbox⟩
          have hs := hstep_v r' c (by simp [r']; omega) (hr'_succ ▸ hrc)
          have heq_r : r'.val + 1 = r.val := by simp [r']; omega
          rw [heq_r] at hs
          exact hs.symm.trans hbox
      · intro r c hk hrc
        by_cases hcN : c.val = N
        · refine ⟨fun hcp => ?_, fun hcm => by omega⟩
          rcases hent with ⟨c0, hc0, _⟩ | ⟨r0, hr0', hP⟩
          · have hcard := W₁.single_entry
            have h1 : c0 ∈ Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W₁.v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩
            have h2 : r ∈ Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W₁.h :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have heq : Fin.last N = c := Fin.ext hcN.symm
                rw [heq]; exact hrc⟩
            have hp1 := Finset.card_pos.mpr ⟨c0, h1⟩
            have hp2 := Finset.card_pos.mpr ⟨r, h2⟩
            omega
          · have hr_eq : r = r0 := by
              have hcard := W₁.single_entry
              have h1 : r ∈ Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W₁.h :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have heq : Fin.last N = c := Fin.ext hcN.symm
                  rw [heq]; exact hrc⟩
              have h2 : r0 ∈ Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W₁.h :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0'⟩
              by_contra hne_r
              have : 2 ≤ (Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W₁.h).card :=
                Finset.one_lt_card.mpr ⟨r, h1, r0, h2, hne_r⟩
              omega
            simpa [hcN, hr_eq] using hP (by omega)
        · let c' : Fin N := ⟨c.val, by omega⟩
          have hc'_cast : c'.castSucc = c := Fin.ext (by simp [c'])
          have hshape := W₁.local_shape r c'
          have hbox : inNW A₂ r.val c'.val ↔ P := by
            rcases (show (r.castSucc, c') ∈ W₁.v ∨ (r, c'.succ) ∈ W₁.h by
              have : (r, c'.castSucc) ∈ W₁.h := hc'_cast ▸ hrc
              rcases hshape with h | h | h | h | h <;> tauto) with hn | he
            · exact ((ih (2 * r.castSucc.val + 2 * (N - c'.val)) (by simp [c']; omega)).1
                r.castSucc c' rfl hn).1 r.isLt
            · exact ((ih (2 * r.val + 2 * (N - c'.succ.val) + 1) (by simp [c']; omega)).2
                r c'.succ rfl he).1 (by simp)
          refine ⟨fun hcp => ?_, fun _ => by simpa [c'] using hbox⟩
          let c'' : Fin N := ⟨c.val - 1, by omega⟩
          have hs := hstep_h r c'' (by simp [c'']; omega) (by
            have heq : c''.succ = c := Fin.ext (by simp [c'']; omega)
            rw [heq]; exact hrc)
          have heq_c : c''.val + 1 = c.val := by simp [c'']; omega
          rw [heq_c] at hs
          exact hs.trans (by simpa [c'] using hbox)
  have hall : ∀ (P : Prop),
      ((∃ c0 : Fin N, ((0 : Fin (M + 1)), c0) ∈ W₁.v ∧ (∀ (hr : 0 < M), (inNW A₂ 0 c0.val ↔ P))) ∨
       (∃ r0 : Fin M, (r0, Fin.last N) ∈ W₁.h ∧ (∀ (hc : 0 < N), (inNW A₂ r0.val (N - 1) ↔ P)))) →
      ∀ p : Fin M × Fin N, W₁.visits p → (inNW A₂ p.1.val p.2.val ↔ P) := by
    intro P hent p hp
    rcases hp with h | h | h | h
    · exact ((hto_ent P hent _).1 p.1.castSucc p.2 rfl h).1 p.1.isLt
    · exact by simpa using ((hto_ent P hent _).1 p.1.succ p.2 rfl h).2 (by simp)
    · exact ((hto_ent P hent _).2 p.1 p.2.castSucc rfl h).2 p.2.isLt
    · exact by simpa using ((hto_ent P hent _).2 p.1 p.2.succ rfl h).1 (by simp)
  intro p q hp hq
  have hent1 := W₁.single_entry
  by_cases htop : (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W₁.v).Nonempty
  · rcases htop with ⟨c0, hc0⟩
    have hmem : ((0 : Fin (M + 1)), c0) ∈ W₁.v := (Finset.mem_filter.mp hc0).2
    have h1 := hall (inNW A₂ 0 c0.val) (Or.inl ⟨c0, hmem, fun _ => Iff.rfl⟩) p hp
    have h2 := hall (inNW A₂ 0 c0.val) (Or.inl ⟨c0, hmem, fun _ => Iff.rfl⟩) q hq
    exact h1.trans h2.symm
  · have hright : (Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ W₁.h).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty] at htop
      rw [htop, Finset.card_empty, zero_add] at hent1
      exact Finset.card_pos.mp (by omega)
    rcases hright with ⟨r0, hr0⟩
    have hmem : (r0, Fin.last N) ∈ W₁.h := (Finset.mem_filter.mp hr0).2
    have h1 := hall (inNW A₂ r0.val (N - 1)) (Or.inr ⟨r0, hmem, fun _ => Iff.rfl⟩) p hp
    have h2 := hall (inNW A₂ r0.val (N - 1)) (Or.inr ⟨r0, hmem, fun _ => Iff.rfl⟩) q hq
    exact h1.trans h2.symm

private def wallDom {M N : ℕ} (W₁ W₂ : Wall M N) : Prop :=
  W₁ ≠ W₂ ∧ ∀ p : Fin M × Fin N, W₁.visits p → inNW (wallPts W₂) p.1.val p.2.val

private lemma wallDom_exists_gt {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {m : Maze M N} {W₁ W₂ : Wall M N}
    (hW₁ : W₁ ∈ m.walls) (hW₂ : W₂ ∈ m.walls) (hdom : wallDom W₁ W₂)
    {a : ℕ × ℕ} (ha : a ∈ wallPts W₁) :
    ∃ b ∈ wallPts W₂, a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b := by
  rcases wall_eq_wallOfA_wallPts W₁ with ⟨hA₁, _⟩
  have hbd := hA₁.2.1 a ha
  by_cases hr : a.1 < M
  · by_cases hc : a.2 < N
    · let p : Fin M × Fin N := (⟨a.1, hr⟩, ⟨a.2, hc⟩)
      have hv : W₁.visits p := Or.inl ((wall_isX_iff_wallPts W₁ p).mpr ha).1
      have hin := hdom.2 p hv
      have hnot : ¬W₂.visits p := fun h => m.disjoint_walls W₁ hW₁ W₂ hW₂ hdom.1 p ⟨hv, h⟩
      rw [wall_visits_iff_wallPts] at hnot
      have hin' : inNW (wallPts W₂) (a.1 + 1) (a.2 + 1) := by tauto
      rcases hin' with ⟨b, hb, h1, h2⟩
      exact ⟨b, hb, by omega, by omega, by intro heq; subst heq; omega⟩
    · have hcN : a.2 = N := by omega
      let p : Fin M × Fin N := (⟨a.1, hr⟩, ⟨N - 1, by omega⟩)
      have hrh : (⟨a.1, hr⟩, Fin.last N) ∈ W₁.h :=
        (wall_right_iff_wallPts W₁ ⟨a.1, hr⟩).mpr (by convert ha using 2; exact hcN.symm)
      have hv : W₁.visits p := Or.inr (Or.inr (Or.inr (by
        have heq : p.2.succ = Fin.last N := Fin.ext (by simp [p]; omega)
        rw [heq]; exact hrh)))
      have hin := hdom.2 p hv
      have hnot : ¬W₂.visits p := fun h => m.disjoint_walls W₁ hW₁ W₂ hW₂ hdom.1 p ⟨hv, h⟩
      rw [wall_visits_iff_wallPts] at hnot
      have hin' : inNW (wallPts W₂) (a.1 + 1) ((N - 1) + 1) := by
        dsimp only [p] at hin hnot; tauto
      rcases hin' with ⟨b, hb, h1, h2⟩
      exact ⟨b, hb, by omega, by omega, by intro heq; subst heq; omega⟩
  · have hrM : a.1 = M := by omega
    have hc : a.2 < N := by omega
    let p : Fin M × Fin N := (⟨M - 1, by omega⟩, ⟨a.2, hc⟩)
    have hbv : (Fin.last M, ⟨a.2, hc⟩) ∈ W₁.v :=
      (wall_bottom_iff_wallPts W₁ ⟨a.2, hc⟩).mpr (by convert ha using 2; exact hrM.symm)
    have hv : W₁.visits p := Or.inr (Or.inl (by
      have heq : p.1.succ = Fin.last M := Fin.ext (by simp [p]; omega)
      rw [heq]; exact hbv))
    have hin := hdom.2 p hv
    have hnot : ¬W₂.visits p := fun h => m.disjoint_walls W₁ hW₁ W₂ hW₂ hdom.1 p ⟨hv, h⟩
    rw [wall_visits_iff_wallPts] at hnot
    have hin' : inNW (wallPts W₂) ((M - 1) + 1) (a.2 + 1) := by
      dsimp only [p] at hin hnot; tauto
    rcases hin' with ⟨b, hb, h1, h2⟩
    exact ⟨b, hb, by omega, by omega, by intro heq; subst heq; omega⟩

private lemma wallDom_asym {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {m : Maze M N} {W₁ W₂ : Wall M N}
    (hW₁ : W₁ ∈ m.walls) (hW₂ : W₂ ∈ m.walls)
    (h12 : wallDom W₁ W₂) (h21 : wallDom W₂ W₁) : False := by
  rcases wall_eq_wallOfA_wallPts W₁ with ⟨hA₁, _⟩
  rcases hA₁.1 with ⟨a, ha⟩
  rcases wallDom_exists_gt hM hN hW₁ hW₂ h12 ha with ⟨b, hb, h1, h2, hne1⟩
  rcases wallDom_exists_gt hM hN hW₂ hW₁ h21 hb with ⟨c, hc, h3, h4, _⟩
  have hne : a ≠ c := by intro heq; subst heq; exact hne1 (by ext <;> omega)
  exact hA₁.2.2 a ha c hc hne ⟨le_trans h1 h3, le_trans h2 h4⟩

private lemma wallDom_total {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {m : Maze M N} {W₁ W₂ : Wall M N}
    (hW₁ : W₁ ∈ m.walls) (hW₂ : W₂ ∈ m.walls) (hne : W₁ ≠ W₂) :
    wallDom W₁ W₂ ∨ wallDom W₂ W₁ := by
  have htop_or_right : ∀ (W : Wall M N),
      (∃ c : Fin N, ((0 : Fin (M + 1)), c) ∈ W.v) ∨ (∃ r : Fin M, (r, Fin.last N) ∈ W.h) := by
    intro W
    have h := W.single_entry
    by_cases ht : (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ W.v).Nonempty
    · rcases ht with ⟨c, hc⟩; exact Or.inl ⟨c, (Finset.mem_filter.mp hc).2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      rw [ht, Finset.card_empty, zero_add] at h
      rcases Finset.card_pos.mp (h.symm ▸ Nat.one_pos) with ⟨r, hr⟩
      exact Or.inr ⟨r, (Finset.mem_filter.mp hr).2⟩
  rcases htop_or_right W₁ with ⟨c₁, hc₁⟩ | ⟨r₁, hr₁⟩ <;>
  rcases htop_or_right W₂ with ⟨c₂, hc₂⟩ | ⟨r₂, hr₂⟩
  · have hne_c : c₁ ≠ c₂ := by
      intro heq; subst heq
      exact m.disjoint_walls W₁ hW₁ W₂ hW₂ hne (⟨0, hM⟩, c₁) ⟨Or.inl hc₁, Or.inl hc₂⟩
    rcases lt_or_gt_of_ne (fun h => hne_c (Fin.ext h)) with hlt | hgt
    · left; refine ⟨hne, fun p hp => ?_⟩
      have hv1 : W₁.visits (⟨0, hM⟩, c₁) := Or.inl hc₁
      rw [inNW_const_on_wall hW₁ hW₂ hne p (⟨0, hM⟩, c₁) hp hv1]
      have hv2 : W₂.visits (⟨0, hM⟩, c₂) := Or.inl hc₂
      have hin2 : inNW (wallPts W₂) 0 c₂.val := ((wall_visits_iff_wallPts W₂ (⟨0, hM⟩, c₂)).mp hv2).1
      exact inNW_anti le_rfl (by dsimp; omega) hin2
    · right; refine ⟨hne.symm, fun p hp => ?_⟩
      have hv2 : W₂.visits (⟨0, hM⟩, c₂) := Or.inl hc₂
      rw [inNW_const_on_wall hW₂ hW₁ hne.symm p (⟨0, hM⟩, c₂) hp hv2]
      have hv1 : W₁.visits (⟨0, hM⟩, c₁) := Or.inl hc₁
      have hin1 : inNW (wallPts W₁) 0 c₁.val := ((wall_visits_iff_wallPts W₁ (⟨0, hM⟩, c₁)).mp hv1).1
      exact inNW_anti le_rfl (by dsimp; omega) hin1
  · left; refine ⟨hne, fun p hp => ?_⟩
    have hv1 : W₁.visits (⟨0, hM⟩, c₁) := Or.inl hc₁
    rw [inNW_const_on_wall hW₁ hW₂ hne p (⟨0, hM⟩, c₁) hp hv1]
    have ha2 : (r₂.val, N) ∈ wallPts W₂ := (wall_right_iff_wallPts W₂ r₂).mp hr₂
    exact ⟨(r₂.val, N), ha2, Nat.zero_le _, by omega⟩
  · right; refine ⟨hne.symm, fun p hp => ?_⟩
    have hv2 : W₂.visits (⟨0, hM⟩, c₂) := Or.inl hc₂
    rw [inNW_const_on_wall hW₂ hW₁ hne.symm p (⟨0, hM⟩, c₂) hp hv2]
    have ha1 : (r₁.val, N) ∈ wallPts W₁ := (wall_right_iff_wallPts W₁ r₁).mp hr₁
    exact ⟨(r₁.val, N), ha1, Nat.zero_le _, by omega⟩
  · have hne_r : r₁ ≠ r₂ := by
      intro heq; subst heq
      let p : Fin M × Fin N := (r₁, ⟨N - 1, by omega⟩)
      have heqp : p.2.succ = Fin.last N := Fin.ext (by simp [p]; omega)
      have hv1 : W₁.visits p := Or.inr (Or.inr (Or.inr (by rw [heqp]; exact hr₁)))
      have hv2 : W₂.visits p := Or.inr (Or.inr (Or.inr (by rw [heqp]; exact hr₂)))
      exact m.disjoint_walls W₁ hW₁ W₂ hW₂ hne p ⟨hv1, hv2⟩
    rcases lt_or_gt_of_ne (fun h => hne_r (Fin.ext h)) with hlt | hgt
    · left; refine ⟨hne, fun p hp => ?_⟩
      let p1 : Fin M × Fin N := (r₁, ⟨N - 1, by omega⟩)
      have hv1 : W₁.visits p1 := Or.inr (Or.inr (Or.inr (by
        have heqp : p1.2.succ = Fin.last N := Fin.ext (by simp [p1]; omega)
        rw [heqp]; exact hr₁)))
      rw [inNW_const_on_wall hW₁ hW₂ hne p p1 hp hv1]
      have ha2 : (r₂.val, N) ∈ wallPts W₂ := (wall_right_iff_wallPts W₂ r₂).mp hr₂
      exact ⟨(r₂.val, N), ha2, by dsimp [p1]; omega, by dsimp [p1]; omega⟩
    · right; refine ⟨hne.symm, fun p hp => ?_⟩
      let p2 : Fin M × Fin N := (r₂, ⟨N - 1, by omega⟩)
      have hv2 : W₂.visits p2 := Or.inr (Or.inr (Or.inr (by
        have heqp : p2.2.succ = Fin.last N := Fin.ext (by simp [p2]; omega)
        rw [heqp]; exact hr₂)))
      rw [inNW_const_on_wall hW₂ hW₁ hne.symm p p2 hp hv2]
      have ha1 : (r₁.val, N) ∈ wallPts W₁ := (wall_right_iff_wallPts W₁ r₁).mp hr₁
      exact ⟨(r₁.val, N), ha1, by dsimp [p2]; omega, by dsimp [p2]; omega⟩

private lemma wallDom_trans {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {m : Maze M N} {W₁ W₂ W₃ : Wall M N}
    (hW₁ : W₁ ∈ m.walls) (hW₂ : W₂ ∈ m.walls) (hW₃ : W₃ ∈ m.walls)
    (h12 : wallDom W₁ W₂) (h23 : wallDom W₂ W₃) : wallDom W₁ W₃ := by
  have hne13 : W₁ ≠ W₃ := fun heq => wallDom_asym hM hN hW₁ hW₂ h12 (heq ▸ h23)
  rcases wallDom_total hM hN hW₁ hW₃ hne13 with h13 | h31
  · exact h13
  · exfalso
    rcases wall_eq_wallOfA_wallPts W₁ with ⟨hA₁, _⟩
    rcases hA₁.1 with ⟨a, ha⟩
    rcases wallDom_exists_gt hM hN hW₁ hW₂ h12 ha with ⟨b, hb, h1, h2, hne1⟩
    rcases wallDom_exists_gt hM hN hW₂ hW₃ h23 hb with ⟨c, hc, h3, h4, _⟩
    rcases wallDom_exists_gt hM hN hW₃ hW₁ h31 hc with ⟨d, hd, h5, h6, _⟩
    have hne : a ≠ d := by intro heq; subst heq; exact hne1 (by ext <;> omega)
    exact hA₁.2.2 a ha d hd hne ⟨by omega, by omega⟩

private lemma maze_unique {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (R : RookPlacement M N) (m : Maze M N)
    (hm : ∀ p, p ∈ R.1 ↔ ∃ W ∈ m.walls, W.isX p) :
    m = mazeOfRook R := by
  set X := extOfRook M N R.1
  have hbdX : ∀ x ∈ X, x.1 ≤ M ∧ x.2 ≤ N := fun x hx => ⟨(extOfRook_bd hx).1, (extOfRook_bd hx).2.1⟩
  have hbiU : m.walls.biUnion wallPts = X := by
    ext ⟨r, c⟩
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨W, hW, ha⟩
      rcases wall_eq_wallOfA_wallPts W with ⟨hAW, _⟩
      have hbd := hAW.2.1 (r, c) ha
      by_cases hr : r < M
      · by_cases hc : c < N
        · exact extOfRook_mem_lt.mpr ((hm (⟨r, hr⟩, ⟨c, hc⟩)).mpr
            ⟨W, hW, (wall_isX_iff_wallPts W (⟨r, hr⟩, ⟨c, hc⟩)).mpr ha⟩)
        · have hcN : c = N := by omega
          subst c
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rintro ⟨p, hp, hpr⟩
          rcases (hm p).mp hp with ⟨W', hW', hpX⟩
          have hWeq : W' = W :=
            (m.cover_row ⟨r, hr⟩).unique
              ⟨hW', ⟨p.2.castSucc, hpr ▸ hpX.2⟩⟩
              ⟨hW, ⟨Fin.last N, (wall_right_iff_wallPts W ⟨r, hr⟩).mpr ha⟩⟩
          subst hWeq
          have hpA := (wall_isX_iff_wallPts W' p).mp hpX
          have hne : (p.1.val, p.2.val) ≠ (r, N) := by
            have := p.2.isLt; intro heq; have := congrArg Prod.snd heq; omega
          exact (antichain_ne_coords hAW.2.2 hpA ha hne).1 (congrArg Fin.val hpr)
      · have hrM : r = M := by omega
        subst r
        have hc : c < N := by omega
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rintro ⟨p, hp, hpc⟩
        rcases (hm p).mp hp with ⟨W', hW', hpX⟩
        have hWeq : W' = W :=
          (m.cover_col ⟨c, hc⟩).unique
            ⟨hW', ⟨p.1.castSucc, hpc ▸ hpX.1⟩⟩
            ⟨hW, ⟨Fin.last M, (wall_bottom_iff_wallPts W ⟨c, hc⟩).mpr ha⟩⟩
        subst hWeq
        have hpA := (wall_isX_iff_wallPts W' p).mp hpX
        have hne : (p.1.val, p.2.val) ≠ (M, c) := by
          have := p.1.isLt; intro heq; have := congrArg Prod.fst heq; omega
        exact (antichain_ne_coords hAW.2.2 hpA ha hne).2 (congrArg Fin.val hpc)
    · intro hx
      have hbd := extOfRook_bd hx
      by_cases hr : r < M
      · rcases (m.cover_row ⟨r, hr⟩).exists with ⟨W, hW, hH⟩
        rcases (wall_hasH_iff_wallPts W ⟨r, hr⟩).mp hH with ⟨a, ha, ha1⟩
        have haX : a ∈ X := by
          rcases wall_eq_wallOfA_wallPts W with ⟨hAW, _⟩
          have habd := hAW.2.1 a ha
          by_cases hc' : a.2 < N
          · have h1 : (⟨r, hr⟩, ⟨a.2, hc'⟩) ∈ R.1 :=
              (hm _).mpr ⟨W, hW, (wall_isX_iff_wallPts W (⟨r, hr⟩, ⟨a.2, hc'⟩)).mpr (by
                have heq : (r, a.2) = a := Prod.ext ha1.symm rfl
                rw [heq]; exact ha)⟩
            have heq : a = (r, a.2) := Prod.ext ha1 rfl
            rw [heq]; exact extOfRook_mem_lt.mpr h1
          · have hcN : a.2 = N := by omega
            have heq : a = (r, N) := Prod.ext ha1 hcN
            rw [heq]
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rintro ⟨p, hp, hpr⟩
            rcases (hm p).mp hp with ⟨W', hW', hpX⟩
            have hWeq : W' = W :=
              (m.cover_row ⟨r, hr⟩).unique
                ⟨hW', ⟨p.2.castSucc, hpr ▸ hpX.2⟩⟩
                ⟨hW, hH⟩
            subst hWeq
            have hpA := (wall_isX_iff_wallPts W' p).mp hpX
            have hne : (p.1.val, p.2.val) ≠ a := by
              have := p.2.isLt; intro heq'
              have := congrArg Prod.snd heq'; dsimp at this; omega
            exact (antichain_ne_coords hAW.2.2 hpA ha hne).1 (by have := congrArg Fin.val hpr; omega)
        have heq := (extOfRook_row_unique R.2 ⟨r, hr⟩).unique ⟨haX, ha1⟩ ⟨hx, rfl⟩
        exact ⟨W, hW, heq ▸ ha⟩
      · have hrM : r = M := by omega
        have hc : c < N := by omega
        rcases (m.cover_col ⟨c, hc⟩).exists with ⟨W, hW, hV⟩
        rcases (wall_hasV_iff_wallPts W ⟨c, hc⟩).mp hV with ⟨a, ha, ha2⟩
        have haX : a ∈ X := by
          rcases wall_eq_wallOfA_wallPts W with ⟨hAW, _⟩
          have habd := hAW.2.1 a ha
          by_cases hr' : a.1 < M
          · have h1 : (⟨a.1, hr'⟩, ⟨c, hc⟩) ∈ R.1 :=
              (hm _).mpr ⟨W, hW, (wall_isX_iff_wallPts W (⟨a.1, hr'⟩, ⟨c, hc⟩)).mpr (by
                have heq : (a.1, c) = a := Prod.ext rfl ha2.symm
                rw [heq]; exact ha)⟩
            have heq : a = (a.1, c) := Prod.ext rfl ha2
            rw [heq]; exact extOfRook_mem_lt.mpr h1
          · have hrM' : a.1 = M := by omega
            have heq : a = (M, c) := Prod.ext hrM' ha2
            rw [heq]
            apply Finset.mem_union_left
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rintro ⟨p, hp, hpc⟩
            rcases (hm p).mp hp with ⟨W', hW', hpX⟩
            have hWeq : W' = W :=
              (m.cover_col ⟨c, hc⟩).unique
                ⟨hW', ⟨p.1.castSucc, hpc ▸ hpX.1⟩⟩
                ⟨hW, hV⟩
            subst hWeq
            have hpA := (wall_isX_iff_wallPts W' p).mp hpX
            have hne : (p.1.val, p.2.val) ≠ a := by
              have := p.1.isLt; intro heq'
              have := congrArg Prod.fst heq'; dsimp at this; omega
            exact (antichain_ne_coords hAW.2.2 hpA ha hne).2 (by have := congrArg Fin.val hpc; omega)
        have heq := (extOfRook_col_unique R.2 ⟨c, hc⟩).unique ⟨haX, ha2⟩ ⟨hx, rfl⟩
        exact ⟨W, hW, heq ▸ ha⟩
  let depth : Wall M N → ℕ := fun W => (m.walls.filter fun W' => wallDom W W').card
  have hdepth_lt : ∀ {W₁ W₂}, W₁ ∈ m.walls → W₂ ∈ m.walls → wallDom W₁ W₂ →
      depth W₂ < depth W₁ := by
    intro W₁ W₂ hW₁ hW₂ h12
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro W' hW'
      have h' := Finset.mem_filter.mp hW'
      exact Finset.mem_filter.mpr ⟨h'.1, wallDom_trans hM hN hW₁ hW₂ h'.1 h12 h'.2⟩
    · intro heq
      have hmem : W₂ ∈ m.walls.filter fun W' => wallDom W₁ W' :=
        Finset.mem_filter.mpr ⟨hW₂, h12⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2.1 rfl
  have hdepth_inj : ∀ {W₁ W₂}, W₁ ∈ m.walls → W₂ ∈ m.walls → depth W₁ = depth W₂ → W₁ = W₂ := by
    intro W₁ W₂ hW₁ hW₂ heq
    by_contra hne
    rcases wallDom_total hM hN hW₁ hW₂ hne with h12 | h21
    · have := hdepth_lt hW₁ hW₂ h12; omega
    · have := hdepth_lt hW₂ hW₁ h21; omega
  have hrank_eq_depth : ∀ d, ∀ W ∈ m.walls, depth W = d → ∀ a ∈ wallPts W,
      rankX M N X a = d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro W hW hdep a ha
      apply le_antisymm
      · rw [rankX_eq_sup]
        apply Finset.sup_le
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
        have hb' := Finset.mem_filter.mp hb
        have hbu : b ∈ m.walls.biUnion wallPts := hbiU ▸ hb'.1
        rcases Finset.mem_biUnion.mp hbu with ⟨W', hW', hbW'⟩
        have hneW : W' ≠ W := by
          intro heq; subst heq
          rcases wall_eq_wallOfA_wallPts W' with ⟨hAW, _⟩
          exact hAW.2.2 a ha b hbW' hb'.2.2.2.2.2 ⟨hb'.2.2.2.1, hb'.2.2.2.2.1⟩
        have hdom : wallDom W W' := by
          rcases wallDom_total hM hN hW hW' hneW.symm with h | h
          · exact h
          · exfalso
            rcases wallDom_exists_gt hM hN hW' hW h hbW' with ⟨a', ha', h1, h2, hne'⟩
            rcases wall_eq_wallOfA_wallPts W with ⟨hAW, _⟩
            have hne_aa' : a ≠ a' := by intro heq; subst heq; exact hne' (by ext <;> omega)
            exact hAW.2.2 a ha a' ha' hne_aa' ⟨by omega, by omega⟩
        have hlt := hdepth_lt hW hW' hdom
        have hrb := ih (depth W') (by omega) W' hW' rfl b hbW'
        simp only [id_eq]
        omega
      · rw [← hdep]
        have hsub : (m.walls.filter fun W' => wallDom W W').card ≤ (Finset.range (rankX M N X a)).card := by
          apply Finset.card_le_card_of_injOn depth
          · intro W' hW'
            have h' := Finset.mem_filter.mp hW'
            rcases wallDom_exists_gt hM hN hW h'.1 h'.2 ha with ⟨b, hb, h1, h2, hne⟩
            have hbX : b ∈ X := hbiU ▸ Finset.mem_biUnion.mpr ⟨W', h'.1, hb⟩
            have hlt := rankX_lt hbdX hbX h1 h2 hne
            have hdep_lt := hdepth_lt hW h'.1 h'.2
            have hrb := ih (depth W') (by omega) W' h'.1 rfl b hb
            exact Finset.mem_range.mpr (hrb ▸ hlt)
          · intro W₁ hW₁ W₂ hW₂ heq
            exact hdepth_inj (Finset.mem_filter.mp hW₁).1 (Finset.mem_filter.mp hW₂).1 heq
        simpa using hsub
  have hlayer_eq : ∀ W ∈ m.walls, wallPts W = X.filter fun a => rankX M N X a = depth W := by
    intro W hW
    ext a
    simp only [Finset.mem_filter]
    constructor
    · intro ha
      exact ⟨hbiU ▸ Finset.mem_biUnion.mpr ⟨W, hW, ha⟩, hrank_eq_depth (depth W) W hW rfl a ha⟩
    · rintro ⟨haX, hr⟩
      have haU : a ∈ m.walls.biUnion wallPts := by rw [hbiU]; exact haX
      rcases Finset.mem_biUnion.mp haU with ⟨W', hW', haW'⟩
      have hd := hrank_eq_depth (depth W') W' hW' rfl a haW'
      have hWeq : W' = W := hdepth_inj hW' hW (hd.symm.trans hr)
      exact hWeq ▸ haW'
  apply maze_ext
  ext W
  constructor
  · intro hW
    rcases wall_eq_wallOfA_wallPts W with ⟨hAW, hWeq⟩
    rcases hAW.1 with ⟨a, ha⟩
    have haX : a ∈ X := hbiU ▸ Finset.mem_biUnion.mpr ⟨W, hW, ha⟩
    have hk : depth W ∈ X.image (rankX M N X) :=
      Finset.mem_image.mpr ⟨a, haX, hrank_eq_depth (depth W) W hW rfl a ha⟩
    refine Finset.mem_image.mpr ⟨⟨depth W, hk⟩, Finset.mem_attach _ _, ?_⟩
    simp only [layerWall]
    conv_rhs => rw [hWeq]
    exact (wallOfA_eq_iff (layer_good hk) hAW).mpr (hlayer_eq W hW).symm
  · intro hW
    rcases Finset.mem_image.mp hW with ⟨⟨k, hk⟩, _, rfl⟩
    rcases Finset.mem_image.mp hk with ⟨a, haX, hrank⟩
    have haU : a ∈ m.walls.biUnion wallPts := by rw [hbiU]; exact haX
    rcases Finset.mem_biUnion.mp haU with ⟨W', hW', haW'⟩
    have hd := hrank_eq_depth (depth W') W' hW' rfl a haW'
    have hkeq : k = depth W' := hrank.symm.trans hd
    rcases wall_eq_wallOfA_wallPts W' with ⟨hAW', hW'eq⟩
    have heqW : layerWall R ⟨k, hk⟩ = W' := by
      simp only [layerWall]
      rw [hW'eq]
      exact (wallOfA_eq_iff (layer_good hk) hAW').mpr (by rw [hkeq]; exact (hlayer_eq W' hW').symm)
    exact heqW ▸ hW'

end Proof_2310_19770

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_19770.main := by
  intro M N hM hN
  refine ⟨fun m => Proof_2310_19770.maze_xSet_isRook m, fun R => ?_⟩
  refine ⟨Proof_2310_19770.mazeOfRook R,
    Proof_2310_19770.mazeOfRook_x_iff R,
    fun m hm => Proof_2310_19770.maze_unique hM hN R m hm⟩
