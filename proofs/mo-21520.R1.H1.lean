import OMAReductions.R_mo_21520_R1

/-!
# Proof of mo-21520.R1.H1 (Ahlswede-Khachatrian Complete Intersection Theorem)

Proves `OMA.R_mo_21520_R1.H1`: for `1 ≤ t < k < n` with `2 * k < n + t`, every nonempty
pairwise `t`-intersecting `k`-uniform family `F` on `Fin n` satisfies
`F.card ≤ (frankl n k 2 t i).card` for some `i` with `t + 2 * i ≤ n`.

Method (Ahlswede-Khachatrian 1997, generating sets + complement duality):
1. Discharge `t = 1` and the boundary `2 * k + 1 = n + t` via Katona's cycle proof of the
   Erdos-Ko-Rado theorem (`ekr_card`).
2. For `2 ≤ t` and `2 * k + 2 ≤ n + t`, choose a maximum-cardinality left-compressed
   `k`-uniform `t`-intersecting family `F` and analyze its minimal determining prefix `m(F)`.
3. Boundary-trace exchange (`gs1`, `gs2`, `gs3`) proves `m(F) = t + 2 * r` with
   `(n + 2 * t - 2 * k - 2) * r ≤ (k - t + 1) * (t - 1)`.
4. Applying the same bound to the reversed complement family `F*` (`k* = n - k`,
   `t* = n - 2 * k + t`) gives `m(F) + m(F*) ≤ n + 2`, forcing symmetry of `F` on
   `[0, m - 2)` (or `[0, m)`), whence `F ⊆ frankl n k 2 t r` or `F ⊆ frankl n k 2 t (r - 1)`.
-/

namespace OMA.Proof_mo_21520_R1_H1

open OMA.S_mo_21520 OMA.R_mo_21520_R1
open scoped Classical

section Basics

private def IsUniform {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, A.card = k

private def IsTInter {n : ℕ} (t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

private def IsLeftCompressed {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ i j : Fin n, i < j → j ∈ A → i ∉ A → insert i (A.erase j) ∈ F

private def IsSymOn {n : ℕ} (L : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ i j : Fin n, i.val < L → j.val < L → i ∈ A → j ∉ A → insert j (A.erase i) ∈ F

private def initSet (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val < m)

private def tailSet (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => m ≤ x.val)

private def trace {n : ℕ} (m : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  A.filter (fun x : Fin n => x.val < m)

private def DeterminedBy {n : ℕ} (k m : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard k, trace m A ⊆ B → B ∈ F

private def traceFam {n : ℕ} (m : ℕ) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.image (trace m)

private lemma card_initSet {n m : ℕ} (hm : m ≤ n) : (initSet n m).card = m := by
  have hmap : (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) = initSet n m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb, initSet,
      Finset.mem_filter]
    exact ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.isLt,
      fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_tailSet {n m : ℕ} (hm : m ≤ n) : (tailSet n m).card = n - m := by
  have hdisj : Disjoint (initSet n m) (tailSet n m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [initSet, tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  have hunion : initSet n m ∪ tailSet n m = Finset.univ := by
    ext x
    simp only [Finset.mem_union, initSet, tailSet, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_initSet hm] at hcard
  omega

private lemma multiInter_two_imp_isTInter {n t : ℕ} {F : Finset (Finset (Fin n))}
    (h : multiInter 2 t F) : IsTInter t F := by
  intro A hA B hB
  let a : Fin 2 → Finset (Fin n) := fun j => if j.val = 0 then A else B
  have ha : ∀ j : Fin 2, a j ∈ F := by
    intro j
    dsimp only [a]
    split_ifs <;> assumption
  have heq : Finset.univ.filter (fun x : Fin n => ∀ j : Fin 2, x ∈ a j) = A ∩ B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hx
      exact ⟨by simpa [a] using hx ⟨0, by omega⟩, by simpa [a] using hx ⟨1, by omega⟩⟩
    · rintro ⟨hxA, hxB⟩ j
      dsimp only [a]
      split_ifs <;> assumption
  rw [← heq]
  exact h a ha

private lemma card_insert_erase {α : Type*} [DecidableEq α] {A : Finset α} {i j : α}
    (hj : j ∈ A) (hi : i ∉ A) : (insert i (A.erase j)).card = A.card := by
  have hi' : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hi', Finset.card_erase_of_mem hj]
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨j, hj⟩
  omega

end Basics

section EKR

private def cycArc {n k : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).image
    (fun d : Fin k => σ ⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩)

private def cycBase {n k : ℕ} (hn : 0 < n) (j : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).image
    (fun d : Fin k => ⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩)

private lemma cycArc_eq_image {n k : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    cycArc (k := k) hn σ j = (cycBase (k := k) hn j).image σ := by
  ext x
  simp only [cycArc, cycBase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩, ⟨d, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨d, rfl⟩, rfl⟩
    exact ⟨d, rfl⟩

private lemma cycBase_card {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (j : Fin n) :
    (cycBase (k := k) hn j).card = k := by
  rw [cycBase, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fin]
  · intro d₁ d₂ h
    have hval : (j.val + d₁.val) % n = (j.val + d₂.val) % n := congrArg Fin.val h
    have hd1 : d₁.val < n := lt_of_lt_of_le d₁.isLt hkn
    have hd2 : d₂.val < n := lt_of_lt_of_le d₂.isLt hkn
    apply Fin.ext
    by_cases h1 : j.val + d₁.val < n <;> by_cases h2 : j.val + d₂.val < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega

private lemma cycArc_disjoint_shift {n k : ℕ} (hn : 0 < n) (h2k : 2 * k ≤ n)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) (r : ℕ) :
    Disjoint
      (cycArc (k := k) hn σ ⟨(j.val + r) % n, Nat.mod_lt _ hn⟩)
      (cycArc (k := k) hn σ ⟨(j.val + r + n - k) % n, Nat.mod_lt _ hn⟩) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [cycArc, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
  rcases hx1 with ⟨d₁, rfl⟩
  rcases hx2 with ⟨d₂, h2⟩
  have hfin := σ.injective h2
  have hval : ((j.val + r + n - k) % n + d₂.val) % n = ((j.val + r) % n + d₁.val) % n :=
    congrArg Fin.val hfin
  have hmod1 : ((j.val + r) % n + d₁.val) % n = (j.val + r + d₁.val) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hmod2 : ((j.val + r + n - k) % n + d₂.val) % n = (j.val + r + n - k + d₂.val) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod1, hmod2] at hval
  have hsub : j.val + r + n - k + d₂.val = (j.val + r) + (n - k + d₂.val) := by omega
  have hadd : j.val + r + d₁.val = (j.val + r) + d₁.val := rfl
  rw [hsub, hadd] at hval
  have hcong : (n - k + d₂.val) % n = d₁.val % n :=
    Nat.ModEq.add_left_cancel' (j.val + r) hval
  rw [Nat.mod_eq_of_lt (by omega : n - k + d₂.val < n),
      Nat.mod_eq_of_lt (by omega : d₁.val < n)] at hcong
  omega

private lemma cycArc_inter_offset {n k : ℕ} (hn : 0 < n) (h2k : 2 * k ≤ n)
    (σ : Equiv.Perm (Fin n)) (j₀ j : Fin n)
    (hinter : 1 ≤ (cycArc (k := k) hn σ j₀ ∩ cycArc (k := k) hn σ j).card) :
    let δ := (j.val + n - j₀.val) % n
    δ < k ∨ n - k < δ := by
  intro δ
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hinter
  rw [Finset.mem_inter] at hx
  rcases hx with ⟨hx0, hxj⟩
  simp only [cycArc, Finset.mem_image, Finset.mem_univ, true_and] at hx0 hxj
  rcases hx0 with ⟨d₀, rfl⟩
  rcases hxj with ⟨d₁, h1⟩
  have hval : (j.val + d₁.val) % n = (j₀.val + d₀.val) % n := congrArg Fin.val (σ.injective h1)
  have hadd : (n - j₀.val + (j.val + d₁.val)) % n = (n - j₀.val + (j₀.val + d₀.val)) % n :=
    Nat.ModEq.add_left (n - j₀.val) hval
  have hlhs : n - j₀.val + (j.val + d₁.val) = (j.val + n - j₀.val) + d₁.val := by omega
  have hrhs : n - j₀.val + (j₀.val + d₀.val) = d₀.val + n := by omega
  rw [hlhs, hrhs, Nat.add_mod_right] at hadd
  have hδnat : (δ + d₁.val) % n = d₀.val % n := by
    dsimp only [δ]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hadd
  have hδlt : δ < n := Nat.mod_lt _ hn
  rw [Nat.mod_eq_of_lt (by omega : d₀.val < n)] at hδnat
  by_cases hsum : δ + d₁.val < n
  · rw [Nat.mod_eq_of_lt hsum] at hδnat; left; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hδnat; right; omega

private lemma katona_cycle_bound {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    {F : Finset (Finset (Fin n))} (hinter : IsTInter 1 F) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun j : Fin n => cycArc (k := k) hn σ j ∈ F)).card ≤ k := by
  let S := Finset.univ.filter (fun j : Fin n => cycArc (k := k) hn σ j ∈ F)
  by_cases hS : S.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hS
    have hj₀F : cycArc (k := k) hn σ j₀ ∈ F := (Finset.mem_filter.mp hj₀).2
    let f : Fin n → Fin k := fun j =>
      let δ := (j.val + n - j₀.val) % n
      if h1 : δ < k then ⟨δ, h1⟩
      else if h2 : n - k < δ then ⟨δ - (n - k), by have := Nat.mod_lt (j.val + n - j₀.val) hn; omega⟩
      else ⟨0, hk⟩
    have hinj : Set.InjOn f S := by
      intro j₁ hj₁ j₂ hj₂ hfeq
      have h1F : cycArc (k := k) hn σ j₁ ∈ F := (Finset.mem_filter.mp hj₁).2
      have h2F : cycArc (k := k) hn σ j₂ ∈ F := (Finset.mem_filter.mp hj₂).2
      have ho1 := cycArc_inter_offset hn h2k σ j₀ j₁ (hinter _ hj₀F _ h1F)
      have ho2 := cycArc_inter_offset hn h2k σ j₀ j₂ (hinter _ hj₀F _ h2F)
      set δ₁ := (j₁.val + n - j₀.val) % n
      set δ₂ := (j₂.val + n - j₀.val) % n
      have hδ1lt : δ₁ < n := Nat.mod_lt _ hn
      have hδ2lt : δ₂ < n := Nat.mod_lt _ hn
      have hmod_inj : ∀ a b : Fin n, (a.val + n - j₀.val) % n = (b.val + n - j₀.val) % n → a = b := by
        intro a b hab
        apply Fin.ext
        have ha : a.val < n := a.isLt
        have hb : b.val < n := b.isLt
        have hj : j₀.val < n := j₀.isLt
        by_cases ha' : j₀.val ≤ a.val <;> by_cases hb' : j₀.val ≤ b.val
        · have h1 : (a.val + n - j₀.val) % n = a.val - j₀.val := by
            rw [show a.val + n - j₀.val = (a.val - j₀.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (b.val + n - j₀.val) % n = b.val - j₀.val := by
            rw [show b.val + n - j₀.val = (b.val - j₀.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hab; omega
        · have h1 : (a.val + n - j₀.val) % n = a.val - j₀.val := by
            rw [show a.val + n - j₀.val = (a.val - j₀.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (b.val + n - j₀.val) % n = b.val + n - j₀.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1, h2] at hab; omega
        · have h1 : (a.val + n - j₀.val) % n = a.val + n - j₀.val :=
            Nat.mod_eq_of_lt (by omega)
          have h2 : (b.val + n - j₀.val) % n = b.val - j₀.val := by
            rw [show b.val + n - j₀.val = (b.val - j₀.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hab; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
      have hshift_eq : ∀ a : Fin n, a = ⟨(j₀.val + ((a.val + n - j₀.val) % n)) % n, Nat.mod_lt _ hn⟩ := by
        intro a
        apply Fin.ext
        dsimp only
        have ha : a.val < n := a.isLt
        have hj : j₀.val < n := j₀.isLt
        by_cases ha' : j₀.val ≤ a.val
        · have h1 : (a.val + n - j₀.val) % n = a.val - j₀.val := by
            rw [show a.val + n - j₀.val = (a.val - j₀.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show j₀.val + (a.val - j₀.val) = a.val by omega, Nat.mod_eq_of_lt ha]
        · have h1 : (a.val + n - j₀.val) % n = a.val + n - j₀.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1, show j₀.val + (a.val + n - j₀.val) = a.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      have hpair_absurd : ∀ a b : Fin n, cycArc (k := k) hn σ a ∈ F → cycArc (k := k) hn σ b ∈ F →
          let da := (a.val + n - j₀.val) % n
          let db := (b.val + n - j₀.val) % n
          da < k → n - k < db → da = db - (n - k) → False := by
        intro a b haF hbF da db hda hdb heq
        have ha_eq : a = ⟨(j₀.val + da) % n, Nat.mod_lt _ hn⟩ := hshift_eq a
        have hb_eq : b = ⟨(j₀.val + da + n - k) % n, Nat.mod_lt _ hn⟩ := by
          have h1 := hshift_eq b
          rw [h1]
          apply Fin.ext
          dsimp only
          have : j₀.val + db = j₀.val + da + n - k := by omega
          rw [this]
        have hdisj := cycArc_disjoint_shift hn h2k σ j₀ da
        rw [← ha_eq, ← hb_eq] at hdisj
        have hi := hinter _ haF _ hbF
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj] at hi
        simp at hi
      have hval := congrArg Fin.val hfeq
      have hf1 : ∀ (h : δ₁ < k), (f j₁).val = δ₁ := fun h => by simp [f, δ₁, h]
      have hf1' : ∀ (h1 : ¬ δ₁ < k) (h2 : n - k < δ₁), (f j₁).val = δ₁ - (n - k) := fun h1 h2 => by
        simp [f, δ₁, h1, h2]
      have hf2 : ∀ (h : δ₂ < k), (f j₂).val = δ₂ := fun h => by simp [f, δ₂, h]
      have hf2' : ∀ (h1 : ¬ δ₂ < k) (h2 : n - k < δ₂), (f j₂).val = δ₂ - (n - k) := fun h1 h2 => by
        simp [f, δ₂, h1, h2]
      rcases ho1 with h1a | h1b <;> rcases ho2 with h2a | h2b
      · rw [hf1 h1a, hf2 h2a] at hval
        exact hmod_inj j₁ j₂ hval
      · have hn2 : ¬ δ₂ < k := by omega
        rw [hf1 h1a, hf2' hn2 h2b] at hval
        exact False.elim (hpair_absurd j₁ j₂ h1F h2F h1a h2b hval)
      · have hn1 : ¬ δ₁ < k := by omega
        rw [hf1' hn1 h1b, hf2 h2a] at hval
        exact False.elim (hpair_absurd j₂ j₁ h2F h1F h2a h1b hval.symm)
      · have hn1 : ¬ δ₁ < k := by omega
        have hn2 : ¬ δ₂ < k := by omega
        rw [hf1' hn1 h1b, hf2' hn2 h2b] at hval
        exact hmod_inj j₁ j₂ (by omega)
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [S, hS]

private lemma card_perm_image_eq {n k : ℕ} (I A : Finset (Fin n)) (hI : I.card = k)
    (hA : A.card = k) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I.image σ = A)).card =
      k.factorial * (n - k).factorial := by
  let P := {σ : Equiv.Perm (Fin n) // I.image σ = A}
  let Q := ({x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ A}) ×
           ({x : Fin n // x ∉ I} ≃ {y : Fin n // y ∉ A})
  have hmem : ∀ (σ : Equiv.Perm (Fin n)), I.image σ = A → ∀ x : Fin n, σ x ∈ A ↔ x ∈ I := by
    intro σ hσ x
    constructor
    · intro hx
      rw [← hσ, Finset.mem_image] at hx
      rcases hx with ⟨y, hy, hyx⟩
      rwa [← σ.injective hyx]
    · intro hx
      rw [← hσ]
      exact Finset.mem_image_of_mem σ hx
  let e : P ≃ Q :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ( { toFun := fun ⟨x, hx⟩ => ⟨σ x, (hmem σ hσ x).mpr hx⟩
            invFun := fun ⟨y, hy⟩ => ⟨σ.symm y, (hmem σ hσ (σ.symm y)).mp (by simpa using hy)⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) },
          { toFun := fun ⟨x, hx⟩ => ⟨σ x, fun h => hx ((hmem σ hσ x).mp h)⟩
            invFun := fun ⟨y, hy⟩ => ⟨σ.symm y, fun h => hy (by simpa using (hmem σ hσ (σ.symm y)).mpr h)⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) } )
      invFun := fun ⟨f, g⟩ =>
        let σ : Equiv.Perm (Fin n) :=
          { toFun := fun x => if h : x ∈ I then (f ⟨x, h⟩).1 else (g ⟨x, h⟩).1
            invFun := fun y => if h : y ∈ A then (f.symm ⟨y, h⟩).1 else (g.symm ⟨y, h⟩).1
            left_inv := fun x => by
              by_cases h : x ∈ I
              · simp [h, (f ⟨x, h⟩).2]
              · simp [h, (g ⟨x, h⟩).2]
            right_inv := fun y => by
              by_cases h : y ∈ A
              · simp [h, (f.symm ⟨y, h⟩).2]
              · simp [h, (g.symm ⟨y, h⟩).2] }
        ⟨σ, by
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            simp [σ, hx, (f ⟨x, hx⟩).2]
          · intro hy
            refine ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, ?_⟩
            simp [σ, (f.symm ⟨y, hy⟩).2]⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext x
        simp only [Equiv.coe_fn_mk]
        split_ifs <;> rfl
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · ext ⟨x, hx⟩
          simp only [Equiv.coe_fn_mk, dif_pos hx]
        · ext ⟨x, hx⟩
          simp only [Equiv.coe_fn_mk, dif_neg hx] }
  have hcard1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I.image σ = A)).card =
      Fintype.card P := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_prod]
  have hIcard : Fintype.card {x : Fin n // x ∈ I} = k := by
    rw [Fintype.card_coe, hI]
  have hAcard : Fintype.card {y : Fin n // y ∈ A} = k := by
    rw [Fintype.card_coe, hA]
  have hIccard : Fintype.card {x : Fin n // x ∉ I} = n - k := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin n => x ∈ I)
    rw [Fintype.card_fin, Fintype.card_coe, hI] at h1
    exact h1
  have hAccard : Fintype.card {y : Fin n // y ∉ A} = n - k := by
    have h1 := Fintype.card_subtype_compl (fun y : Fin n => y ∈ A)
    rw [Fintype.card_fin, Fintype.card_coe, hA] at h1
    exact h1
  have e1 : ({x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ A}) ≃ Equiv.Perm (Fin k) :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq hIcard) (Fintype.equivFinOfCardEq hAcard)
  have e2 : ({x : Fin n // x ∉ I} ≃ {y : Fin n // y ∉ A}) ≃ Equiv.Perm (Fin (n - k)) :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq hIccard) (Fintype.equivFinOfCardEq hAccard)
  rw [Fintype.card_congr e1, Fintype.card_congr e2, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin]

private theorem ekr_card {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter 1 F) :
    F.card ≤ (n - 1).choose (k - 1) := by
  have hn : 0 < n := by omega
  have hkn : k ≤ n := by omega
  let LHS := ∑ σ : Equiv.Perm (Fin n),
    (Finset.univ.filter (fun j : Fin n => cycArc (k := k) hn σ j ∈ F)).card
  have hupper : LHS ≤ n.factorial * k := by
    calc LHS ≤ ∑ _σ : Equiv.Perm (Fin n), k :=
          Finset.sum_le_sum (fun σ _ => katona_cycle_bound hn hk h2k hinter σ)
      _ = (Finset.univ : Finset (Equiv.Perm (Fin n))).card * k := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = n.factorial * k := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hlower : LHS = F.card * n * (k.factorial * (n - k).factorial) := by
    have h1 : LHS = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        ∑ A ∈ F, if cycArc (k := k) hn σ j = A then 1 else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hmem : cycArc (k := k) hn σ j ∈ F
      · simp [hmem]
      · simp [hmem]
    rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
        ∑ A ∈ F, (if cycArc (k := k) hn σ j = A then 1 else 0) =
        ∑ j : Fin n, ∑ A ∈ F,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            (cycBase (k := k) hn j).image σ = A)).card := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [cycArc_eq_image]
    rw [h2]
    have h3 : ∑ j : Fin n, ∑ A ∈ F,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          (cycBase (k := k) hn j).image σ = A)).card =
        ∑ _j : Fin n, ∑ _A ∈ F, (k.factorial * (n - k).factorial) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A hA => ?_
      exact card_perm_image_eq (cycBase (k := k) hn j) A (cycBase_card hn hkn j) (hunif A hA)
    rw [h3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hfac : n.factorial * k =
      ((n - 1).choose (k - 1)) * (n * (k.factorial * (n - k).factorial)) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
    have hsub : n - 1 - (k - 1) = n - k := by omega
    rw [hsub] at hch
    have hnf : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hkf : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    calc n.factorial * k = n * (n - 1).factorial * k := by rw [hnf]
      _ = n * ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) * k := by
          rw [← hch]
      _ = (n - 1).choose (k - 1) * (n * ((k * (k - 1).factorial) * (n - k).factorial)) := by ring
      _ = (n - 1).choose (k - 1) * (n * (k.factorial * (n - k).factorial)) := by rw [← hkf]
  have hmul : F.card * (n * (k.factorial * (n - k).factorial)) ≤
      (n - 1).choose (k - 1) * (n * (k.factorial * (n - k).factorial)) := by
    calc F.card * (n * (k.factorial * (n - k).factorial))
        = F.card * n * (k.factorial * (n - k).factorial) := by ring
      _ = LHS := hlower.symm
      _ ≤ n.factorial * k := hupper
      _ = (n - 1).choose (k - 1) * (n * (k.factorial * (n - k).factorial)) := hfac
  have hpos : 0 < n * (k.factorial * (n - k).factorial) :=
    Nat.mul_pos hn (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma card_frankl_t1_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (frankl n k 2 1 0).card = (n - 1).choose (k - 1) := by
  have hn : 0 < n := by omega
  let z : Fin n := ⟨0, hn⟩
  have hzval : z.val = 0 := rfl
  have hbij : (frankl n k 2 1 0).card = ((tailSet n 1).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun A _ => A.erase z) ?_ ?_ ?_
    · intro A hA
      rw [frankl, Finset.mem_filter, Finset.mem_powersetCard] at hA
      rcases hA with ⟨⟨_, hAcard⟩, hfilt⟩
      simp only [mul_zero, add_zero] at hfilt
      have hzA : z ∈ A := by
        have hpos : 0 < (A.filter (fun x : Fin n => x.val < 1)).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hx
        have hxz : x = z := Fin.ext (by omega)
        exact hxz ▸ hx.1
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Finset.mem_erase] at hx
        simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : x.val ≠ 0 := fun h0 => hx.1 (Fin.ext h0)
        omega
      · rw [Finset.card_erase_of_mem hzA, hAcard]
    · intro A₁ hA₁ A₂ hA₂ heq
      have hz : ∀ A ∈ frankl n k 2 1 0, z ∈ A := by
        intro A hA
        rw [frankl, Finset.mem_filter] at hA
        simp only [mul_zero, add_zero] at hA
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (A.filter (fun x : Fin n => x.val < 1)).card by omega)
        rw [Finset.mem_filter] at hx
        have hxz : x = z := Fin.ext (by omega)
        exact hxz ▸ hx.1
      rw [← Finset.insert_erase (hz A₁ hA₁), ← Finset.insert_erase (hz A₂ hA₂), heq]
    · intro C hC
      rw [Finset.mem_powersetCard] at hC
      rcases hC with ⟨hCsub, hCcard⟩
      have hzC : z ∉ C := by
        intro hz
        have h := hCsub hz
        simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
        omega
      refine ⟨insert z C, ?_, Finset.erase_insert hzC⟩
      rw [frankl, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hzC, hCcard]; omega
      · simp only [mul_zero, add_zero]
        have hzmem : z ∈ (insert z C).filter (fun x : Fin n => x.val < 1) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_insert_self z C, by simp [z]⟩
        exact Finset.card_pos.mpr ⟨z, hzmem⟩
  rw [hbij, Finset.card_powersetCard, card_tailSet (show 1 ≤ n by omega)]

private lemma card_frankl_boundary {n k t : ℕ} (htk : t < k) (_hkn : k < n)
    (heq : 2 * k + 1 = n + t) :
    (frankl n k 2 t (k - t)).card = (n - 1).choose k := by
  have h1 : t + 2 * (k - t) = n - 1 := by omega
  have h2 : t + (2 - 1) * (k - t) = k := by omega
  have hset : frankl n k 2 t (k - t) = (initSet n (n - 1)).powersetCard k := by
    ext A
    simp only [frankl, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      h1, h2]
    constructor
    · rintro ⟨hAcard, hle⟩
      refine ⟨fun x hx => ?_, hAcard⟩
      have hfeq : A.filter (fun y : Fin n => y.val < n - 1) = A :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A) (by omega)
      have hx' : x ∈ A.filter (fun y : Fin n => y.val < n - 1) := by rwa [hfeq]
      simp only [initSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hx').2
    · rintro ⟨hAsub, hAcard⟩
      refine ⟨hAcard, ?_⟩
      have hfeq : A.filter (fun y : Fin n => y.val < n - 1) = A := by
        rw [Finset.filter_eq_self]
        intro x hx
        exact (Finset.mem_filter.mp (hAsub hx)).2
      rw [hfeq, hAcard]
  rw [hset, Finset.card_powersetCard, card_initSet (by omega)]

private lemma h1_t_eq_one {n k : ℕ} (hk : 1 < k) (hkn : k < n) (h2k : n < 1 + 2 * (n - k))
    (F : Finset (Finset (Fin n))) (hunif : IsUniform k F) (hinter : IsTInter 1 F) :
    ∃ i : ℕ, 1 + 2 * i ≤ n ∧ F.card ≤ (frankl n k 2 1 i).card := by
  refine ⟨0, by omega, ?_⟩
  rw [card_frankl_t1_zero (by omega) (by omega)]
  exact ekr_card (by omega) (by omega) hunif hinter

private lemma h1_d_eq_one {n k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hkn : k < n)
    (heq : 2 * k + 1 = n + t)
    (F : Finset (Finset (Fin n))) (hunif : IsUniform k F) (hinter : IsTInter t F) :
    ∃ i : ℕ, t + 2 * i ≤ n ∧ F.card ≤ (frankl n k 2 t i).card := by
  let Fc := F.image (fun A : Finset (Fin n) => Finset.univ \ A)
  have hFc_card : Fc.card = F.card := by
    apply Finset.card_image_of_injective
    intro A B hAB
    ext x
    have hx := Finset.ext_iff.mp hAB x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    tauto
  have hFc_unif : IsUniform (n - k) Fc := by
    intro X hX
    rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hunif A hA]
  have hFc_inter : IsTInter 1 Fc := by
    intro X hX Y hY
    rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
    have hdisj : (Finset.univ \ A) ∩ (Finset.univ \ B) = Finset.univ \ (A ∪ B) := by
      ext x; simp [not_or]
    rw [hdisj, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hun := Finset.card_union_add_card_inter A B
    rw [hunif A hA, hunif B hB] at hun
    have hi := hinter A hA B hB
    omega
  have hekr := ekr_card (k := n - k) (by omega) (by omega) hFc_unif hFc_inter
  rw [hFc_card] at hekr
  have hsym : (n - 1).choose (n - k - 1) = (n - 1).choose k := by
    have h := Nat.choose_symm (show n - k - 1 ≤ n - 1 by omega)
    rw [show n - 1 - (n - k - 1) = k by omega] at h
    exact h.symm
  rw [hsym] at hekr
  refine ⟨k - t, by omega, ?_⟩
  rw [card_frankl_boundary htk hkn heq]
  exact hekr

end EKR

section Shifting

private def shiftSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

private def shiftFam {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  F.image (fun A => if shiftSet i j A ∈ F then A else shiftSet i j A)

private lemma shiftSet_invol {n : ℕ} {i j : Fin n} (hne : i ≠ j) {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) :
    j ∉ insert i (A.erase j) ∧ i ∈ insert i (A.erase j) ∧
      insert j ((insert i (A.erase j)).erase i) = A := by
  refine ⟨by simp [hne.symm], Finset.mem_insert_self i _, ?_⟩
  have hi' : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert hi', Finset.insert_erase hj]

private lemma shiftFam_card {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (F : Finset (Finset (Fin n))) : (shiftFam i j F).card = F.card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB heq
  dsimp only at heq
  split_ifs at heq with h1 h2 h2
  · exact heq
  · exfalso
    have hBcond : j ∈ B ∧ i ∉ B := by
      by_contra hc
      have : shiftSet i j B = B := if_neg hc
      rw [this] at h2; exact h2 hB
    rw [heq] at hA
    exact h2 hA
  · exfalso
    have hAcond : j ∈ A ∧ i ∉ A := by
      by_contra hc
      have : shiftSet i j A = A := if_neg hc
      rw [this] at h1; exact h1 hA
    rw [← heq] at hB
    exact h1 hB
  · have hAcond : j ∈ A ∧ i ∉ A := by
      by_contra hc; have : shiftSet i j A = A := if_neg hc; rw [this] at h1; exact h1 hA
    have hBcond : j ∈ B ∧ i ∉ B := by
      by_contra hc; have : shiftSet i j B = B := if_neg hc; rw [this] at h2; exact h2 hB
    have hshA : shiftSet i j A = insert i (A.erase j) := if_pos hAcond
    have hshB : shiftSet i j B = insert i (B.erase j) := if_pos hBcond
    rw [hshA, hshB] at heq
    have hA' := (shiftSet_invol hne hAcond.1 hAcond.2).2.2
    have hB' := (shiftSet_invol hne hBcond.1 hBcond.2).2.2
    rw [← hA', ← hB', heq]

private lemma shiftFam_uniform {n k : ℕ} {i j : Fin n} {F : Finset (Finset (Fin n))}
    (hunif : IsUniform k F) : IsUniform k (shiftFam i j F) := by
  intro X hX
  rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
  split_ifs
  · exact hunif A hA
  · unfold shiftSet
    split_ifs with hc
    · rw [card_insert_erase hc.1 hc.2, hunif A hA]
    · exact hunif A hA

private lemma shiftFam_tInter {n t : ℕ} {i j : Fin n} (hne : i ≠ j)
    {F : Finset (Finset (Fin n))} (hinter : IsTInter t F) :
    IsTInter t (shiftFam i j F) := by
  intro X hX Y hY
  rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
  rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
  by_cases h1 : shiftSet i j A ∈ F <;> by_cases h2 : shiftSet i j B ∈ F
  · simp only [h1, h2, ↓reduceIte]
    exact hinter A hA B hB
  · simp only [h1, h2, ↓reduceIte]
    have hBcond : j ∈ B ∧ i ∉ B := by
      by_contra hc; have : shiftSet i j B = B := if_neg hc; rw [this] at h2; exact h2 hB
    have hshB : shiftSet i j B = insert i (B.erase j) := if_pos hBcond
    rw [hshB]
    by_cases hAcond : j ∈ A ∧ i ∉ A
    · have hAsh : insert i (A.erase j) ∈ F := by
        simpa [shiftSet, hAcond] using h1
      have hsub : insert i (A.erase j) ∩ B ⊆ A ∩ insert i (B.erase j) := by
        intro x hx
        rw [Finset.mem_inter] at hx ⊢
        rcases hx with ⟨hx1, hx2⟩
        rw [Finset.mem_insert, Finset.mem_erase] at hx1
        rcases hx1 with rfl | ⟨hxne, hxA⟩
        · exact False.elim (hBcond.2 hx2)
        · exact ⟨hxA, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxne, hx2⟩)⟩
      exact le_trans (hinter _ hAsh _ hB) (Finset.card_le_card hsub)
    · by_cases hjA : j ∈ A
      · have hiA : i ∈ A := by tauto
        have hcard_eq : (A ∩ insert i (B.erase j)).card = (A ∩ B).card := by
          have heq : A ∩ insert i (B.erase j) = insert i ((A ∩ B).erase j) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
            by_cases hxi : x = i
            · subst hxi; simp [hiA, hne]
            · by_cases hxj : x = j
              · subst hxj; simp [hxi]
              · simp [hxi, hxj]
          rw [heq]
          exact card_insert_erase (Finset.mem_inter.mpr ⟨hjA, hBcond.1⟩)
            (fun h => hBcond.2 (Finset.mem_inter.mp h).2)
        rw [hcard_eq]
        exact hinter A hA B hB
      · have hsub : A ∩ B ⊆ A ∩ insert i (B.erase j) := by
          intro x hx
          rw [Finset.mem_inter] at hx ⊢
          have hxj : x ≠ j := fun h => hjA (h ▸ hx.1)
          exact ⟨hx.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx.2⟩)⟩
        exact le_trans (hinter A hA B hB) (Finset.card_le_card hsub)
  · simp only [h1, h2, ↓reduceIte]
    have hAcond : j ∈ A ∧ i ∉ A := by
      by_contra hc; have : shiftSet i j A = A := if_neg hc; rw [this] at h1; exact h1 hA
    have hshA : shiftSet i j A = insert i (A.erase j) := if_pos hAcond
    rw [hshA]
    by_cases hBcond : j ∈ B ∧ i ∉ B
    · have hBsh : insert i (B.erase j) ∈ F := by
        simpa [shiftSet, hBcond] using h2
      have hsub : A ∩ insert i (B.erase j) ⊆ insert i (A.erase j) ∩ B := by
        intro x hx
        rw [Finset.mem_inter] at hx ⊢
        rcases hx with ⟨hx1, hx2⟩
        rw [Finset.mem_insert, Finset.mem_erase] at hx2
        rcases hx2 with rfl | ⟨hxne, hxB⟩
        · exact False.elim (hAcond.2 hx1)
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxne, hx1⟩), hxB⟩
      exact le_trans (hinter _ hA _ hBsh) (Finset.card_le_card hsub)
    · by_cases hjB : j ∈ B
      · have hiB : i ∈ B := by tauto
        have hcard_eq : (insert i (A.erase j) ∩ B).card = (A ∩ B).card := by
          have heq : insert i (A.erase j) ∩ B = insert i ((A ∩ B).erase j) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
            by_cases hxi : x = i
            · subst hxi; simp [hiB, hne]
            · by_cases hxj : x = j
              · subst hxj; simp [hxi]
              · simp [hxi, hxj]
          rw [heq]
          exact card_insert_erase (Finset.mem_inter.mpr ⟨hAcond.1, hjB⟩)
            (fun h => hAcond.2 (Finset.mem_inter.mp h).1)
        rw [hcard_eq]
        exact hinter A hA B hB
      · have hsub : A ∩ B ⊆ insert i (A.erase j) ∩ B := by
          intro x hx
          rw [Finset.mem_inter] at hx ⊢
          have hxj : x ≠ j := fun h => hjB (h ▸ hx.2)
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx.1⟩), hx.2⟩
        exact le_trans (hinter A hA B hB) (Finset.card_le_card hsub)
  · simp only [h1, h2, ↓reduceIte]
    have hAcond : j ∈ A ∧ i ∉ A := by
      by_contra hc; have : shiftSet i j A = A := if_neg hc; rw [this] at h1; exact h1 hA
    have hBcond : j ∈ B ∧ i ∉ B := by
      by_contra hc; have : shiftSet i j B = B := if_neg hc; rw [this] at h2; exact h2 hB
    have hshA : shiftSet i j A = insert i (A.erase j) := if_pos hAcond
    have hshB : shiftSet i j B = insert i (B.erase j) := if_pos hBcond
    rw [hshA, hshB]
    have heq : insert i (A.erase j) ∩ insert i (B.erase j) = insert i ((A ∩ B).erase j) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      by_cases hxi : x = i
      · subst hxi; simp [hne]
      · by_cases hxj : x = j
        · subst hxj; simp [hxi]
        · simp [hxi, hxj]
    rw [heq, card_insert_erase (Finset.mem_inter.mpr ⟨hAcond.1, hBcond.1⟩)
      (fun h => hAcond.2 (Finset.mem_inter.mp h).1)]
    exact hinter A hA B hB

private def famWeight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ F, ∑ x ∈ A, x.val

private lemma shiftFam_weight_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {F : Finset (Finset (Fin n))} {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ F)
    (hj₀ : j ∈ A₀) (hi₀ : i ∉ A₀) (hnot : insert i (A₀.erase j) ∉ F) :
    famWeight (shiftFam i j F) < famWeight F := by
  have hne : i ≠ j := ne_of_lt hij
  let g : Finset (Fin n) → Finset (Fin n) :=
    fun A => if shiftSet i j A ∈ F then A else shiftSet i j A
  have hinj : Set.InjOn g F := by
    intro A hA B hB heq
    dsimp only [g] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · rw [heq] at hA; exact False.elim (h2 hA)
    · rw [← heq] at hB; exact False.elim (h1 hB)
    · have hAcond : j ∈ A ∧ i ∉ A := by
        by_contra hc; have : shiftSet i j A = A := if_neg hc; rw [this] at h1; exact h1 hA
      have hBcond : j ∈ B ∧ i ∉ B := by
        by_contra hc; have : shiftSet i j B = B := if_neg hc; rw [this] at h2; exact h2 hB
      have hshA : shiftSet i j A = insert i (A.erase j) := if_pos hAcond
      have hshB : shiftSet i j B = insert i (B.erase j) := if_pos hBcond
      rw [hshA, hshB] at heq
      rw [← (shiftSet_invol hne hAcond.1 hAcond.2).2.2,
          ← (shiftSet_invol hne hBcond.1 hBcond.2).2.2, heq]
  have hsum_eq : famWeight (shiftFam i j F) = ∑ A ∈ F, ∑ x ∈ g A, x.val := by
    rw [famWeight, shiftFam, Finset.sum_image hinj]
  rw [hsum_eq, famWeight]
  have hterm_lt : ∀ A : Finset (Fin n), j ∈ A → i ∉ A →
      ∑ x ∈ insert i (A.erase j), x.val < ∑ x ∈ A, x.val := by
    intro A hj hi
    have hi' : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    rw [Finset.sum_insert hi']
    have hA_eq := Finset.add_sum_erase A (fun x : Fin n => x.val) hj
    have hlt : i.val < j.val := hij
    omega
  refine Finset.sum_lt_sum ?_ ⟨A₀, hA₀, ?_⟩
  · intro A _
    dsimp only [g]
    split_ifs with h1
    · exact le_rfl
    · unfold shiftSet
      split_ifs with hc
      · exact le_of_lt (hterm_lt A hc.1 hc.2)
      · exact le_rfl
  · dsimp only [g]
    have hsh : shiftSet i j A₀ = insert i (A₀.erase j) := if_pos ⟨hj₀, hi₀⟩
    rw [hsh, if_neg hnot]
    exact hterm_lt A₀ hj₀ hi₀

private lemma exists_leftCompressed_of {n k t : ℕ} (F₀ : Finset (Finset (Fin n)))
    (hunif : IsUniform k F₀) (hinter : IsTInter t F₀) :
    ∃ F : Finset (Finset (Fin n)), F.card = F₀.card ∧ IsUniform k F ∧ IsTInter t F ∧
      IsLeftCompressed F := by
  suffices h : ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)), famWeight F = w →
      IsUniform k F → IsTInter t F →
      ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ IsUniform k G ∧ IsTInter t G ∧
        IsLeftCompressed G from h (famWeight F₀) F₀ rfl hunif hinter
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro F hw hU hI
    by_cases hlc : IsLeftCompressed F
    · exact ⟨F, rfl, hU, hI, hlc⟩
    · unfold IsLeftCompressed at hlc
      push Not at hlc
      rcases hlc with ⟨A, hA, i, j, hij, hjA, hiA, hnot⟩
      let F' := shiftFam i j F
      have hne : i ≠ j := ne_of_lt hij
      have hw' : famWeight F' < w := hw ▸ shiftFam_weight_lt hij hA hjA hiA hnot
      obtain ⟨G, hGc, hGU, hGI, hGL⟩ :=
        ih (famWeight F') hw' F' rfl (shiftFam_uniform hU) (shiftFam_tInter hne hI)
      exact ⟨G, hGc.trans (shiftFam_card hne F), hGU, hGI, hGL⟩

private lemma exists_max_leftCompressed {n k t : ℕ} (F₀ : Finset (Finset (Fin n)))
    (hunif : IsUniform k F₀) (hinter : IsTInter t F₀) :
    ∃ F : Finset (Finset (Fin n)),
      F₀.card ≤ F.card ∧ IsUniform k F ∧ IsTInter t F ∧ IsLeftCompressed F ∧
      (∀ H : Finset (Finset (Fin n)), IsUniform k H → IsTInter t H → H.card ≤ F.card) := by
  let valid : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter (fun H => IsUniform k H ∧ IsTInter t H)
  have hne : valid.Nonempty := ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunif, hinter⟩⟩
  obtain ⟨F₁, hF₁mem, hF₁max⟩ := Finset.exists_max_image valid Finset.card hne
  rcases (Finset.mem_filter.mp hF₁mem).2 with ⟨hU₁, hI₁⟩
  obtain ⟨F, hFc, hU, hI, hLC⟩ := exists_leftCompressed_of F₁ hU₁ hI₁
  refine ⟨F, ?_, hU, hI, hLC, ?_⟩
  · rw [hFc]
    exact hF₁max F₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunif, hinter⟩)
  · intro H hUH hIH
    rw [hFc]
    exact hF₁max H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUH, hIH⟩)

end Shifting

section TraceAndLemmaA

private lemma determinedBy_n {n k : ℕ} (F : Finset (Finset (Fin n))) (hunif : IsUniform k F) :
    DeterminedBy k n F := by
  intro A hA B hB hsub
  have htr : trace n A = A := by
    rw [trace, Finset.filter_eq_self]
    intro x _; exact x.isLt
  rw [htr] at hsub
  have hBcard : B.card = k := (Finset.mem_powersetCard.mp hB).2
  have heq : A = B := Finset.eq_of_subset_of_card_le hsub (by rw [hunif A hA, hBcard])
  rwa [← heq]

private lemma card_fiber_eq_choose {n k m : ℕ} (hm : m ≤ n) {E : Finset (Fin n)}
    (hEsub : ∀ x ∈ E, x.val < m) (hEk : E.card ≤ k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => trace m A = E)).card =
      (n - m).choose (k - E.card) := by
  have hbij : (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun A => trace m A = E)).card = ((tailSet n m).powersetCard (k - E.card)).card := by
    refine Finset.card_bij (fun A _ => A.filter (fun x : Fin n => m ≤ x.val)) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      rcases hA with ⟨⟨_, hAcard⟩, htr⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hx).2
      · have hdisj : Disjoint (trace m A) (A.filter (fun x : Fin n => m ≤ x.val)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hx2).2
          omega
        have hunion : trace m A ∪ A.filter (fun x : Fin n => m ≤ x.val) = A := by
          ext x
          simp only [Finset.mem_union, trace, Finset.mem_filter]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro hx; by_cases h : x.val < m
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, by omega⟩
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, htr, hAcard] at hsum
        omega
    · intro A₁ hA₁ A₂ hA₂ heq
      have htr1 : trace m A₁ = E := (Finset.mem_filter.mp hA₁).2
      have htr2 : trace m A₂ = E := (Finset.mem_filter.mp hA₂).2
      ext x
      by_cases hx : x.val < m
      · have h1 : x ∈ A₁ ↔ x ∈ trace m A₁ := by simp [trace, hx]
        have h2 : x ∈ A₂ ↔ x ∈ trace m A₂ := by simp [trace, hx]
        rw [h1, h2, htr1, htr2]
      · have h1 : x ∈ A₁ ↔ x ∈ A₁.filter (fun y : Fin n => m ≤ y.val) := by
          simp [show m ≤ x.val by omega]
        have h2 : x ∈ A₂ ↔ x ∈ A₂.filter (fun y : Fin n => m ≤ y.val) := by
          simp [show m ≤ x.val by omega]
        rw [h1, h2, heq]
    · intro C hC
      rw [Finset.mem_powersetCard] at hC
      rcases hC with ⟨hCsub, hCcard⟩
      have hdisj : Disjoint E C := by
        rw [Finset.disjoint_left]
        intro x hxE hxC
        have h1 := hEsub x hxE
        have h2 := (Finset.mem_filter.mp (hCsub hxC)).2
        omega
      refine ⟨E ∪ C, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hCcard]; omega
        · ext x
          simp only [trace, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hxE | hxC, hxlt⟩
            · exact hxE
            · have := (Finset.mem_filter.mp (hCsub hxC)).2; omega
          · intro hxE
            exact ⟨Or.inl hxE, hEsub x hxE⟩
      · ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hxE | hxC, hxge⟩
          · have := hEsub x hxE; omega
          · exact hxC
        · intro hxC
          exact ⟨Or.inr hxC, (Finset.mem_filter.mp (hCsub hxC)).2⟩
  rw [hbij, Finset.card_powersetCard, card_tailSet hm]

private lemma exists_kset_of_trace {n k m : ℕ} (hm : m ≤ n) {E : Finset (Fin n)}
    (hEsub : ∀ x ∈ E, x.val < m) (hEk : E.card ≤ k) (hfit : k ≤ E.card + (n - m)) :
    ∃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, trace m A = E := by
  have hpos : 0 < (n - m).choose (k - E.card) := Nat.choose_pos (by omega)
  rw [← card_fiber_eq_choose hm hEsub hEk] at hpos
  obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hA
  exact ⟨A, hA.1, hA.2⟩

private lemma exists_min_inter_ksets {n k : ℕ} (hkn : k ≤ n)
    {E₁ E₂ : Finset (Fin n)} (h1 : E₁.card ≤ k) (h2 : E₂.card ≤ k) :
    ∃ A B : Finset (Fin n),
      A.card = k ∧ B.card = k ∧ E₁ ⊆ A ∧ E₂ ⊆ B ∧
      (A ∩ B).card ≤ max (2 * k - n) (E₁ ∩ E₂).card := by
  let U := Finset.univ \ (E₁ ∪ E₂)
  by_cases hU1 : k - E₁.card ≤ U.card
  · obtain ⟨C₁, hC₁sub, hC₁card⟩ := Finset.exists_subset_card_eq hU1
    let A := E₁ ∪ C₁
    have hdisj1 : Disjoint E₁ C₁ := by
      rw [Finset.disjoint_left]
      intro x hx1 hxC
      have := hC₁sub hxC
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at this
      exact this.1 hx1
    have hAcard : A.card = k := by
      rw [Finset.card_union_of_disjoint hdisj1, hC₁card]; omega
    have hAE2 : A ∩ E₂ = E₁ ∩ E₂ := by
      ext x
      simp only [A, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hxC, hx2⟩
        · exact ⟨hx1, hx2⟩
        · have := hC₁sub hxC
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at this
          exact False.elim (this.2 hx2)
      · rintro ⟨hx1, hx2⟩
        exact ⟨Or.inl hx1, hx2⟩
    let V := Finset.univ \ (A ∪ E₂)
    by_cases hV2 : k - E₂.card ≤ V.card
    · obtain ⟨C₂, hC₂sub, hC₂card⟩ := Finset.exists_subset_card_eq hV2
      let B := E₂ ∪ C₂
      have hdisj2 : Disjoint E₂ C₂ := by
        rw [Finset.disjoint_left]
        intro x hx2 hxC
        have := hC₂sub hxC
        simp only [V, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at this
        exact this.2 hx2
      have hBcard : B.card = k := by
        rw [Finset.card_union_of_disjoint hdisj2, hC₂card]; omega
      have hAB : A ∩ B = E₁ ∩ E₂ := by
        rw [← hAE2]
        ext x
        simp only [B, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxA, hx2 | hxC⟩
          · exact ⟨hxA, hx2⟩
          · have := hC₂sub hxC
            simp only [V, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at this
            exact False.elim (this.1 hxA)
        · rintro ⟨hxA, hx2⟩
          exact ⟨hxA, Or.inl hx2⟩
      exact ⟨A, B, hAcard, hBcard, Finset.subset_union_left, Finset.subset_union_left,
        by rw [hAB]; exact le_max_right _ _⟩
    · have hVlt : V.card < k - E₂.card := lt_of_not_ge hV2
      have hrem_le : k - E₂.card - V.card ≤ (A \ E₂).card := by
        have hpart : (A ∪ E₂).card + V.card = n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have : (A ∪ E₂).card ≤ n := (A ∪ E₂).card_le_univ.trans_eq (Fintype.card_fin n)
          omega
        have hu : (A ∪ E₂).card = E₂.card + (A \ E₂).card := by
          have := Finset.card_union_of_disjoint
            (show Disjoint E₂ (A \ E₂) from Finset.disjoint_left.mpr
              (fun _ hx h => (Finset.mem_sdiff.mp h).2 hx))
          rw [Finset.union_sdiff_self_eq_union, Finset.union_comm] at this
          exact this
        omega
      obtain ⟨D₂, hD₂sub, hD₂card⟩ := Finset.exists_subset_card_eq hrem_le
      let B := E₂ ∪ V ∪ D₂
      have hdisjEV : Disjoint E₂ V := by
        rw [Finset.disjoint_left]; intro x hx2 hxV
        simp only [V, Finset.mem_sdiff, Finset.mem_union, not_or] at hxV; exact hxV.2.2 hx2
      have hdisjD : Disjoint (E₂ ∪ V) D₂ := by
        rw [Finset.disjoint_left]; intro x hx hxD
        have hxA := hD₂sub hxD
        rw [Finset.mem_sdiff] at hxA
        rw [Finset.mem_union] at hx
        rcases hx with hx2 | hxV
        · exact hxA.2 hx2
        · simp only [V, Finset.mem_sdiff, Finset.mem_union, not_or] at hxV; exact hxV.2.1 hxA.1
      have hBcard : B.card = k := by
        rw [Finset.card_union_of_disjoint hdisjD, Finset.card_union_of_disjoint hdisjEV, hD₂card]
        omega
      have huniv : A ∪ B = Finset.univ := by
        ext x
        simp only [B, Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hx : x ∈ A ∪ E₂
        · rw [Finset.mem_union] at hx
          rcases hx with hxA | hx2
          · exact Or.inl hxA
          · exact Or.inr (Or.inl (Or.inl hx2))
        · exact Or.inr (Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)))
      have hint : (A ∩ B).card = 2 * k - n := by
        have h := Finset.card_union_add_card_inter A B
        rw [huniv, Finset.card_univ, Fintype.card_fin, hAcard, hBcard] at h
        omega
      refine ⟨A, B, hAcard, hBcard, Finset.subset_union_left, ?_,
        by rw [hint]; exact le_max_left _ _⟩
      intro x hx2; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx2)
  · have hUlt : U.card < k - E₁.card := lt_of_not_ge hU1
    have hrem1 : k - E₁.card - U.card ≤ (E₂ \ E₁).card := by
      have hpart : (E₁ ∪ E₂).card + U.card = n := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have : (E₁ ∪ E₂).card ≤ n := (E₁ ∪ E₂).card_le_univ.trans_eq (Fintype.card_fin n)
        omega
      have hu : (E₁ ∪ E₂).card = E₁.card + (E₂ \ E₁).card := by
        have := Finset.card_union_of_disjoint
          (show Disjoint E₁ (E₂ \ E₁) from Finset.disjoint_left.mpr
            (fun _ hx h => (Finset.mem_sdiff.mp h).2 hx))
        rw [Finset.union_sdiff_self_eq_union] at this
        exact this
      omega
    obtain ⟨D₁, hD₁sub, hD₁card⟩ := Finset.exists_subset_card_eq hrem1
    let A := E₁ ∪ U ∪ D₁
    have hdisjEU : Disjoint E₁ U := by
      rw [Finset.disjoint_left]; intro x hx1 hxU
      simp only [U, Finset.mem_sdiff, Finset.mem_union, not_or] at hxU; exact hxU.2.1 hx1
    have hdisjD1 : Disjoint (E₁ ∪ U) D₁ := by
      rw [Finset.disjoint_left]; intro x hx hxD
      have hx2 := hD₁sub hxD; rw [Finset.mem_sdiff] at hx2
      rw [Finset.mem_union] at hx
      rcases hx with hx1 | hxU
      · exact hx2.2 hx1
      · simp only [U, Finset.mem_sdiff, Finset.mem_union, not_or] at hxU; exact hxU.2.2 hx2.1
    have hAcard : A.card = k := by
      rw [Finset.card_union_of_disjoint hdisjD1, Finset.card_union_of_disjoint hdisjEU, hD₁card]
      omega
    have hrem2 : k - E₂.card ≤ (Finset.univ \ E₂).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨C₂, hC₂sub, hC₂card⟩ := Finset.exists_subset_card_eq hrem2
    let B := E₂ ∪ C₂
    have hdisj2 : Disjoint E₂ C₂ := by
      rw [Finset.disjoint_left]; intro x hx2 hxC
      exact (Finset.mem_sdiff.mp (hC₂sub hxC)).2 hx2
    have hBcard : B.card = k := by
      rw [Finset.card_union_of_disjoint hdisj2, hC₂card]; omega
    have huniv : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hx : x ∈ E₁ ∪ E₂
      · rw [Finset.mem_union] at hx
        rcases hx with hx1 | hx2
        · exact Or.inl (Or.inl (Or.inl hx1))
        · exact Or.inr (Or.inl hx2)
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)))
    have hint : (A ∩ B).card = 2 * k - n := by
      have h := Finset.card_union_add_card_inter A B
      rw [huniv, Finset.card_univ, Fintype.card_fin, hAcard, hBcard] at h
      omega
    refine ⟨A, B, hAcard, hBcard, ?_, Finset.subset_union_left,
      by rw [hint]; exact le_max_left _ _⟩
    intro x hx1; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx1)

private lemma lemma_A {n k t m : ℕ} (hkn : k ≤ n) (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter t F)
    (hdet : DeterminedBy k m F)
    {E₁ E₂ : Finset (Fin n)} (hE₁ : E₁ ∈ traceFam m F) (hE₂ : E₂ ∈ traceFam m F) :
    t ≤ (E₁ ∩ E₂).card := by
  rcases Finset.mem_image.mp hE₁ with ⟨A₁, hA₁, rfl⟩
  rcases Finset.mem_image.mp hE₂ with ⟨A₂, hA₂, rfl⟩
  have h1 : (trace m A₁).card ≤ k :=
    (Finset.card_le_card (Finset.filter_subset _ A₁)).trans_eq (hunif A₁ hA₁)
  have h2 : (trace m A₂).card ≤ k :=
    (Finset.card_le_card (Finset.filter_subset _ A₂)).trans_eq (hunif A₂ hA₂)
  obtain ⟨B₁, B₂, hB₁c, hB₂c, hsub1, hsub2, hmax⟩ := exists_min_inter_ksets hkn h1 h2
  have hB₁F : B₁ ∈ F := hdet A₁ hA₁ B₁ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₁c⟩) hsub1
  have hB₂F : B₂ ∈ F := hdet A₂ hA₂ B₂ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₂c⟩) hsub2
  have ht := hinter B₁ hB₁F B₂ hB₂F
  have hmax' : (B₁ ∩ B₂).card ≤ 2 * k - n ∨ (B₁ ∩ B₂).card ≤ (trace m A₁ ∩ trace m A₂).card :=
    le_max_iff.mp hmax
  omega

end TraceAndLemmaA

section GeneratingSets

private def T1Star (n k m : ℕ) (F : Finset (Finset (Fin n))) (hm : 0 < m) (hmn : m ≤ n) :
    Finset (Finset (Fin n)) :=
  let ell : Fin n := ⟨m - 1, by omega⟩
  ((initSet n (m - 1)).powerset).filter (fun E =>
    insert ell E ∈ traceFam m F ∧ E ∉ traceFam m F ∧ k ≤ E.card + (n - m))

private lemma T1Star_nonempty {n k m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {F : Finset (Finset (Fin n))} (hdet : DeterminedBy k m F) (hndet : ¬ DeterminedBy k (m - 1) F)
    (hlc : IsLeftCompressed F) :
    (T1Star n k m F hm hmn).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hndet
  intro A hA B hB hsub
  let ell : Fin n := ⟨m - 1, by omega⟩
  have hell_val : ell.val = m - 1 := rfl
  by_cases hellB : ell ∈ B
  · refine hdet A hA B hB (fun x hx => ?_)
    rw [trace, Finset.mem_filter] at hx
    by_cases hxlt : x.val < m - 1
    · exact hsub (Finset.mem_filter.mpr ⟨hx.1, hxlt⟩)
    · have : x = ell := Fin.ext (by omega)
      rwa [this]
  · by_cases hellA : ell ∈ A
    · let E := trace (m - 1) A
      have hEsub : E ⊆ initSet n (m - 1) := by
        intro x hx
        simp only [initSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hx).2
      have hins : trace m A = insert ell E := by
        ext x
        simp only [trace, E, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxA, hxlt⟩
          by_cases h1 : x.val < m - 1
          · exact Or.inr ⟨hxA, h1⟩
          · left; exact Fin.ext (by omega)
        · rintro (rfl | ⟨hxA, hxlt⟩)
          · exact ⟨hellA, by omega⟩
          · exact ⟨hxA, by omega⟩
      by_cases hEtr : E ∈ traceFam m F
      · rcases Finset.mem_image.mp hEtr with ⟨A', hA', hA'tr⟩
        exact hdet A' hA' B hB (hA'tr.symm ▸ hsub)
      · have hnotfit : ¬ k ≤ E.card + (n - m) := by
          intro hfit
          have hmem : E ∈ T1Star n k m F hm hmn := by
            rw [T1Star, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨hEsub, ?_, hEtr, hfit⟩
            rw [← hins]
            exact Finset.mem_image_of_mem _ hA
          rw [hemp] at hmem
          exact Finset.notMem_empty E hmem
        have hBcard : B.card = k := (Finset.mem_powersetCard.mp hB).2
        have hBtail : (B.filter (fun x : Fin n => m ≤ x.val)).card ≤ n - m := by
          calc (B.filter (fun x : Fin n => m ≤ x.val)).card
              ≤ (tailSet n m).card := Finset.card_le_card (fun x hx =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩)
            _ = n - m := card_tailSet hmn
        have hBsplit : (trace (m - 1) B).card + (B.filter (fun x : Fin n => m ≤ x.val)).card = k := by
          have hdisj : Disjoint (trace (m - 1) B) (B.filter (fun x : Fin n => m ≤ x.val)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hunion : trace (m - 1) B ∪ B.filter (fun x : Fin n => m ≤ x.val) = B := by
            ext x
            simp only [Finset.mem_union, trace, Finset.mem_filter]
            constructor
            · rintro (h | h) <;> exact h.1
            · intro hxB
              by_cases hlt : x.val < m - 1
              · exact Or.inl ⟨hxB, hlt⟩
              · have hne : x.val ≠ m - 1 := fun h0 => hellB (Fin.ext (h0.trans hell_val.symm) ▸ hxB)
                exact Or.inr ⟨hxB, by omega⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion, hBcard]
        have hEsubB : E ⊆ trace (m - 1) B := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨hsub hx, (Finset.mem_filter.mp hx).2⟩
        have hgt : E.card < (trace (m - 1) B).card := by omega
        obtain ⟨x, hxBtr, hxnotE⟩ := Finset.exists_mem_notMem_of_card_lt_card hgt
        have hxlt : x.val < m - 1 := (Finset.mem_filter.mp hxBtr).2
        have hxB : x ∈ B := (Finset.mem_filter.mp hxBtr).1
        have hxnotA : x ∉ A := fun hxA => hxnotE (Finset.mem_filter.mpr ⟨hxA, hxlt⟩)
        have hA'F : insert x (A.erase ell) ∈ F :=
          hlc A hA x ell (show x.val < ell.val by simp [ell]; omega) hellA hxnotA
        refine hdet _ hA'F B hB (fun y hy => ?_)
        rw [trace, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hy
        rcases hy with ⟨rfl | ⟨hyne, hyA⟩, hylt⟩
        · exact hxB
        · have hyne' : y.val ≠ m - 1 := fun h0 => hyne (Fin.ext h0)
          exact hsub (Finset.mem_filter.mpr ⟨hyA, by omega⟩)
    · refine hdet A hA B hB (fun x hx => ?_)
      rw [trace, Finset.mem_filter] at hx
      have hne : x.val ≠ m - 1 := fun h0 => hellA (Fin.ext (h0.trans hell_val.symm) ▸ hx.1)
      exact hsub (Finset.mem_filter.mpr ⟨hx.1, by omega⟩)

private lemma gs1_conflict {n k t m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hkn : k ≤ n)
    (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter t F)
    (hdet : DeterminedBy k m F) (hlc : IsLeftCompressed F)
    {E₁ E₂ : Finset (Fin n)} (hE₁ : E₁ ∈ T1Star n k m F hm hmn) (hE₂ : E₂ ∈ traceFam m F)
    (hlt : (E₁ ∩ E₂).card < t) :
    let ell : Fin n := ⟨m - 1, by omega⟩
    ell ∈ E₂ ∧ E₂.erase ell ∈ T1Star n k m F hm hmn ∧
      E₁ ∪ E₂.erase ell = initSet n (m - 1) ∧
      (E₁ ∩ E₂.erase ell).card = t - 1 ∧
      E₁.card + (E₂.erase ell).card = m + t - 2 := by
  intro ell
  rw [T1Star, Finset.mem_filter, Finset.mem_powerset] at hE₁
  rcases hE₁ with ⟨hE₁sub, hins1, hE₁not, _⟩
  have hell1 : ell ∉ E₁ := by
    intro h; have := (Finset.mem_filter.mp (hE₁sub h)).2; simp [ell] at this
  have hge : t ≤ (insert ell E₁ ∩ E₂).card := lemma_A hkn h2k hunif hinter hdet hins1 hE₂
  have hell2 : ell ∈ E₂ := by
    by_contra hnot
    have heq : insert ell E₁ ∩ E₂ = E₁ ∩ E₂ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h1, h2⟩
        · exact False.elim (hnot h2)
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    rw [heq] at hge; omega
  have hinter_eq : (E₁ ∩ E₂.erase ell).card = t - 1 := by
    have h1 : insert ell E₁ ∩ E₂ = insert ell (E₁ ∩ E₂) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hell2⟩
        · exact ⟨Or.inr h1, h2⟩
    have h2 : E₁ ∩ E₂.erase ell = E₁ ∩ E₂ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => hell1 (h ▸ h1), h2⟩⟩
    rw [h1, Finset.card_insert_of_notMem (fun h => hell1 (Finset.mem_inter.mp h).1)] at hge
    rw [h2]; omega
  have hE₂sub_m : ∀ x ∈ E₂, x.val < m := by
    rcases Finset.mem_image.mp hE₂ with ⟨A, _, rfl⟩
    intro x hx; exact (Finset.mem_filter.mp hx).2
  have hE₂'sub : E₂.erase ell ⊆ initSet n (m - 1) := by
    intro x hx
    rw [Finset.mem_erase] at hx
    have hlt := hE₂sub_m x hx.2
    have hne : x.val ≠ m - 1 := fun h0 => hx.1 (Fin.ext h0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
  have hE₂'not : E₂.erase ell ∉ traceFam m F := by
    intro hmem
    have h := lemma_A hkn h2k hunif hinter hdet hins1 hmem
    have heq : insert ell E₁ ∩ E₂.erase ell = E₁ ∩ E₂.erase ell := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | h1, hne, h2⟩
        · exact False.elim (hne rfl)
        · exact ⟨h1, hne, h2⟩
      · rintro ⟨h1, hne, h2⟩; exact ⟨Or.inr h1, hne, h2⟩
    rw [heq, hinter_eq] at h
    have htpos : 1 ≤ t := by omega
    omega
  have hunion : E₁ ∪ E₂.erase ell = initSet n (m - 1) := by
    apply Finset.Subset.antisymm (Finset.union_subset hE₁sub hE₂'sub)
    intro x hx
    by_contra hxnot
    rw [Finset.mem_union, not_or] at hxnot
    have hxlt : x.val < m - 1 := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_image.mp hins1 with ⟨A₁, hA₁, hA₁tr⟩
    have hellA₁ : ell ∈ A₁ := by
      have : ell ∈ trace m A₁ := by rw [hA₁tr]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_filter.mp this).1
    have hxnotA₁ : x ∉ A₁ := by
      intro hxA₁
      have : x ∈ trace m A₁ := Finset.mem_filter.mpr ⟨hxA₁, by omega⟩
      rw [hA₁tr, Finset.mem_insert] at this
      rcases this with rfl | hx1
      · change m - 1 < m - 1 at hxlt; omega
      · exact hxnot.1 hx1
    have hA₁'F : insert x (A₁.erase ell) ∈ F :=
      hlc A₁ hA₁ x ell (show x.val < ell.val by simp [ell]; omega) hellA₁ hxnotA₁
    have htr' : trace m (insert x (A₁.erase ell)) = insert x E₁ := by
      ext y
      simp only [trace, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hyne, hyA⟩, hylt⟩
        · exact Or.inl rfl
        · have : y ∈ insert ell E₁ := by rw [← hA₁tr]; exact Finset.mem_filter.mpr ⟨hyA, hylt⟩
          rw [Finset.mem_insert] at this
          rcases this with rfl | hy1
          · exact False.elim (hyne rfl)
          · exact Or.inr hy1
      · rintro (rfl | hy1)
        · exact ⟨Or.inl rfl, by omega⟩
        · have hyA : y ∈ A₁ := by
            have : y ∈ trace m A₁ := by rw [hA₁tr]; exact Finset.mem_insert_of_mem hy1
            exact (Finset.mem_filter.mp this).1
          have hyne : y ≠ ell := fun h => hell1 (h ▸ hy1)
          have hylt : y.val < m - 1 := (Finset.mem_filter.mp (hE₁sub hy1)).2
          exact ⟨Or.inr ⟨hyne, hyA⟩, by omega⟩
    have hinsx : insert x E₁ ∈ traceFam m F := by
      rw [← htr']; exact Finset.mem_image_of_mem _ hA₁'F
    have hge' := lemma_A hkn h2k hunif hinter hdet hinsx hE₂
    have heq : insert x E₁ ∩ E₂ = E₁ ∩ E₂.erase ell := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | hy1, hy2⟩
        · have hne : y ≠ ell := fun h => by have := congrArg Fin.val h; change y.val = m - 1 at this; omega
          exact False.elim (hxnot.2 (Finset.mem_erase.mpr ⟨hne, hy2⟩))
        · exact ⟨hy1, fun h => hell1 (h ▸ hy1), hy2⟩
      · rintro ⟨hy1, _, hy2⟩; exact ⟨Or.inr hy1, hy2⟩
    rw [heq, hinter_eq] at hge'
    have htpos : 1 ≤ t := by omega
    omega
  have hsum : E₁.card + (E₂.erase ell).card = m + t - 2 := by
    have h := Finset.card_union_add_card_inter E₁ (E₂.erase ell)
    rw [hunion, card_initSet (by omega), hinter_eq] at h
    have htpos : 1 ≤ t := by omega
    omega
  have hE₁le : E₁.card + 1 ≤ k := by
    rcases Finset.mem_image.mp hins1 with ⟨A₁, hA₁, hA₁tr⟩
    have hc : (insert ell E₁).card ≤ k := by
      rw [← hA₁tr]
      exact (Finset.card_le_card (Finset.filter_subset _ A₁)).trans_eq (hunif A₁ hA₁)
    rwa [Finset.card_insert_of_notMem hell1] at hc
  have hE₂'mem : E₂.erase ell ∈ T1Star n k m F hm hmn := by
    rw [T1Star, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hE₂'sub, ?_, hE₂'not, by omega⟩
    rwa [Finset.insert_erase hell2]
  exact ⟨hell2, hE₂'mem, hunion, hinter_eq, hsum⟩

private lemma gs1_exists_partner {n k t m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hkn : k ≤ n)
    (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter t F)
    (hdet : DeterminedBy k m F) (hlc : IsLeftCompressed F)
    (hmax : ∀ H : Finset (Finset (Fin n)), IsUniform k H → IsTInter t H → H.card ≤ F.card)
    {E₁ : Finset (Fin n)} (hE₁ : E₁ ∈ T1Star n k m F hm hmn) :
    ∃ E₂ ∈ T1Star n k m F hm hmn, E₁.card + E₂.card = m + t - 2 := by
  have hE₁' := hE₁
  rw [T1Star, Finset.mem_filter, Finset.mem_powerset] at hE₁'
  rcases hE₁' with ⟨hE₁sub, hins1, hE₁not, hE₁fit⟩
  let ell : Fin n := ⟨m - 1, by omega⟩
  have hell1 : ell ∉ E₁ := by
    intro h; have := (Finset.mem_filter.mp (hE₁sub h)).2; simp [ell] at this
  have hE₁le : E₁.card ≤ k := by
    rcases Finset.mem_image.mp hins1 with ⟨A₁, hA₁, hA₁tr⟩
    have hc : (insert ell E₁).card ≤ k := by
      rw [← hA₁tr]
      exact (Finset.card_le_card (Finset.filter_subset _ A₁)).trans_eq (hunif A₁ hA₁)
    rw [Finset.card_insert_of_notMem hell1] at hc
    omega
  by_contra hno
  push Not at hno
  have hall : ∀ E₂ ∈ traceFam m F, t ≤ (E₁ ∩ E₂).card := by
    intro E₂ hE₂
    by_contra hlt
    push Not at hlt
    have hc := gs1_conflict hm hmn hkn h2k hunif hinter hdet hlc hE₁ hE₂ hlt
    exact hno (E₂.erase ell) hc.2.1 hc.2.2.2.2
  have hE₁sub_m : ∀ x ∈ E₁, x.val < m := by
    intro x hx; have := (Finset.mem_filter.mp (hE₁sub hx)).2; omega
  obtain ⟨A₀, hA₀pow, hA₀tr⟩ := exists_kset_of_trace hmn hE₁sub_m hE₁le hE₁fit
  have hA₀notF : A₀ ∉ F := by
    intro hA₀F; exact hE₁not (hA₀tr ▸ Finset.mem_image_of_mem _ hA₀F)
  let H := insert A₀ F
  have hHU : IsUniform k H := by
    intro A hA
    rw [Finset.mem_insert] at hA
    rcases hA with rfl | hAF
    · exact (Finset.mem_powersetCard.mp hA₀pow).2
    · exact hunif A hAF
  have hHI : IsTInter t H := by
    intro A hA B hB
    rw [Finset.mem_insert] at hA hB
    rcases hA with rfl | hAF <;> rcases hB with rfl | hBF
    · rw [Finset.inter_self, (Finset.mem_powersetCard.mp hA₀pow).2]
      have h1 := hall (insert ell E₁) hins1
      have : E₁ ∩ insert ell E₁ = E₁ := Finset.inter_eq_left.mpr (Finset.subset_insert _ _)
      rw [this] at h1
      omega
    · have h1 := hall (trace m B) (Finset.mem_image_of_mem _ hBF)
      have hsub : E₁ ∩ trace m B ⊆ A ∩ B := by
        rw [← hA₀tr]
        exact Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      exact le_trans h1 (Finset.card_le_card hsub)
    · have h1 := hall (trace m A) (Finset.mem_image_of_mem _ hAF)
      have hsub : E₁ ∩ trace m A ⊆ A ∩ B := by
        rw [← hA₀tr, Finset.inter_comm]
        exact Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      exact le_trans h1 (Finset.card_le_card hsub)
    · exact hinter A hAF B hBF
  have hle := hmax H hHU hHI
  rw [Finset.card_insert_of_notMem hA₀notF] at hle
  omega

private lemma card_swap_traces {n k m : ℕ} (hm : m ≤ n)
    {F : Finset (Finset (Fin n))} (_hunif : IsUniform k F) (hdet : DeterminedBy k m F)
    {AddSet RemSet : Finset (Finset (Fin n))}
    (hAdd_sub : ∀ E ∈ AddSet, (∀ x ∈ E, x.val < m) ∧ E.card ≤ k ∧ E ∉ traceFam m F)
    (hRem_sub : ∀ E ∈ RemSet, (∀ x ∈ E, x.val < m) ∧ E.card ≤ k ∧ E ∈ traceFam m F) :
    let UAdd := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => trace m A ∈ AddSet)
    let URem := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => trace m A ∈ RemSet)
    ((F \ URem) ∪ UAdd).card + ∑ E ∈ RemSet, (n - m).choose (k - E.card) =
      F.card + ∑ E ∈ AddSet, (n - m).choose (k - E.card) := by
  intro UAdd URem
  have hRem_le : URem ⊆ F := by
    intro A hA
    rw [Finset.mem_filter] at hA
    rcases Finset.mem_image.mp (hRem_sub _ hA.2).2.2 with ⟨A', hA', hA'tr⟩
    exact hdet A' hA' A hA.1 (by rw [hA'tr]; exact Finset.filter_subset _ A)
  have hAdd_disj : Disjoint (F \ URem) UAdd := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    rw [Finset.mem_sdiff] at hA1
    rw [Finset.mem_filter] at hA2
    exact (hAdd_sub _ hA2.2).2.2 (Finset.mem_image_of_mem _ hA1.1)
  have hUAdd_card : UAdd.card = ∑ E ∈ AddSet, (n - m).choose (k - E.card) := by
    have h1 : UAdd = AddSet.biUnion (fun E =>
        ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => trace m A = E)) := by
      ext A; simp only [UAdd, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, h2⟩ => ⟨trace m A, h2, h1, rfl⟩, fun ⟨E, hE, h1, h2⟩ => ⟨h1, h2 ▸ hE⟩⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun E hE =>
        card_fiber_eq_choose hm (hAdd_sub E hE).1 (hAdd_sub E hE).2.1
    · intro E₁ _ E₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro A hA1 hA2
      exact hne ((Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2)
  have hURem_card : URem.card = ∑ E ∈ RemSet, (n - m).choose (k - E.card) := by
    have h1 : URem = RemSet.biUnion (fun E =>
        ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => trace m A = E)) := by
      ext A; simp only [URem, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, h2⟩ => ⟨trace m A, h2, h1, rfl⟩, fun ⟨E, hE, h1, h2⟩ => ⟨h1, h2 ▸ hE⟩⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun E hE =>
        card_fiber_eq_choose hm (hRem_sub E hE).1 (hRem_sub E hE).2.1
    · intro E₁ _ E₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro A hA1 hA2
      exact hne ((Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2)
  rw [Finset.card_union_of_disjoint hAdd_disj, Finset.card_sdiff_of_subset hRem_le, hUAdd_card, hURem_card]
  have hle : URem.card ≤ F.card := Finset.card_le_card hRem_le
  rw [hURem_card] at hle
  omega

private lemma T1Star_props {n k m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F)
    {E : Finset (Fin n)} (hE : E ∈ T1Star n k m F hm hmn) :
    let ell : Fin n := ⟨m - 1, by omega⟩
    (∀ x ∈ E, x.val < m) ∧ ell ∉ E ∧ E.card + 1 ≤ k ∧ k ≤ E.card + (n - m) ∧
      insert ell E ∈ traceFam m F ∧ E ∉ traceFam m F := by
  intro ell
  rw [T1Star, Finset.mem_filter, Finset.mem_powerset] at hE
  rcases hE with ⟨hEsub, hins, hEnot, hEfit⟩
  have hell : ell ∉ E := by
    intro h; have := (Finset.mem_filter.mp (hEsub h)).2; change m - 1 < m - 1 at this; omega
  have hle : E.card + 1 ≤ k := by
    rcases Finset.mem_image.mp hins with ⟨A, hA, hAtr⟩
    have hc : (insert ell E).card ≤ k := by
      rw [← hAtr]; exact (Finset.card_le_card (Finset.filter_subset _ A)).trans_eq (hunif A hA)
    rwa [Finset.card_insert_of_notMem hell] at hc
  exact ⟨fun x hx => by have := (Finset.mem_filter.mp (hEsub hx)).2; omega,
    hell, hle, hEfit, hins, hEnot⟩

private lemma gs2_swap_bound {n k t m p q : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hkn : k ≤ n)
    (h2k : 2 * k < n + t) (hpq : p ≠ q) (hpqs : p + q = m + t - 2)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter t F)
    (hdet : DeterminedBy k m F) (hlc : IsLeftCompressed F)
    (hmax : ∀ H : Finset (Finset (Fin n)), IsUniform k H → IsTInter t H → H.card ≤ F.card) :
    ((T1Star n k m F hm hmn).filter (fun E => E.card = p)).card * (n - m).choose (k - p) ≤
      ((T1Star n k m F hm hmn).filter (fun E => E.card = q)).card * (n - m).choose (k - q - 1) := by
  let ell : Fin n := ⟨m - 1, by omega⟩
  let Gp := (T1Star n k m F hm hmn).filter (fun E => E.card = p)
  let Gq := (T1Star n k m F hm hmn).filter (fun E => E.card = q)
  let RemSet := Gq.image (insert ell)
  let UAdd := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => trace m A ∈ Gp)
  let URem := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => trace m A ∈ RemSet)
  let H := (F \ URem) ∪ UAdd
  have hHU : IsUniform k H := by
    intro A hA
    rw [Finset.mem_union, Finset.mem_sdiff] at hA
    rcases hA with ⟨hAF, _⟩ | hAadd
    · exact hunif A hAF
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAadd).1).2
  have hHI : IsTInter t H := by
    have hGp_inter : ∀ E₁ ∈ Gp, ∀ E₂ ∈ Gp, t ≤ (E₁ ∩ E₂).card := by
      intro E₁ h1 E₂ h2
      by_contra hlt
      push Not at hlt
      have h1T := (Finset.mem_filter.mp h1).1
      have h2T := (Finset.mem_filter.mp h2).1
      have h1c := (Finset.mem_filter.mp h1).2
      have h2c := (Finset.mem_filter.mp h2).2
      have h1p := T1Star_props hm hmn hunif h1T
      have h2p := T1Star_props hm hmn hunif h2T
      have hell1 : ell ∉ E₁ := h1p.2.1
      have hell2 : ell ∉ E₂ := h2p.2.1
      have h2ins : insert ell E₂ ∈ traceFam m F := h2p.2.2.2.2.1
      have heq : E₁ ∩ insert ell E₂ = E₁ ∩ E₂ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hx1, h2'⟩ => ⟨hx1, h2'.resolve_left (fun h => hell1 (h ▸ hx1))⟩,
          fun ⟨hx1, hx2⟩ => ⟨hx1, Or.inr hx2⟩⟩
      have hlt' : (E₁ ∩ insert ell E₂).card < t := by rwa [heq]
      have hsum := (gs1_conflict hm hmn hkn h2k hunif hinter hdet hlc h1T h2ins hlt').2.2.2.2
      change E₁.card + ((insert ell E₂).erase ell).card = m + t - 2 at hsum
      rw [Finset.erase_insert hell2, h1c, h2c] at hsum
      omega
    have hcross : ∀ A ∈ F \ URem, ∀ B ∈ UAdd, t ≤ (A ∩ B).card := by
      intro A hA B hB
      rw [Finset.mem_sdiff] at hA
      have hBtr : trace m B ∈ Gp := (Finset.mem_filter.mp hB).2
      have hBT := (Finset.mem_filter.mp hBtr).1
      have hBc := (Finset.mem_filter.mp hBtr).2
      have hAtr : trace m A ∈ traceFam m F := Finset.mem_image_of_mem _ hA.1
      have htr_ge : t ≤ (trace m B ∩ trace m A).card := by
        by_contra hlt
        push Not at hlt
        have hc := gs1_conflict hm hmn hkn h2k hunif hinter hdet hlc hBT hAtr hlt
        dsimp only at hc
        have hsum : (trace m B).card + ((trace m A).erase ell).card = m + t - 2 := hc.2.2.2.2
        have hAc : (trace m A).erase ell ∈ Gq := by
          rw [Finset.mem_filter]
          exact ⟨hc.2.1, by omega⟩
        have hmemRem : trace m A ∈ RemSet := by
          rw [Finset.mem_image]
          exact ⟨(trace m A).erase ell, hAc, Finset.insert_erase hc.1⟩
        apply hA.2
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hunif A hA.1⟩, hmemRem⟩
      have hsub : trace m B ∩ trace m A ⊆ A ∩ B := by
        rw [Finset.inter_comm]
        exact Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      exact le_trans htr_ge (Finset.card_le_card hsub)
    intro A hA B hB
    rw [Finset.mem_union] at hA hB
    rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
    · exact hinter A (Finset.mem_sdiff.mp hA1).1 B (Finset.mem_sdiff.mp hB1).1
    · exact hcross A hA1 B hB2
    · rw [Finset.inter_comm]; exact hcross B hB1 A hA2
    · have h1 := hGp_inter (trace m A) (Finset.mem_filter.mp hA2).2
          (trace m B) (Finset.mem_filter.mp hB2).2
      exact le_trans h1 (Finset.card_le_card
        (Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  have hHle : ((F \ URem) ∪ UAdd).card ≤ F.card := hmax H hHU hHI
  have hcard := card_swap_traces (AddSet := Gp) (RemSet := RemSet) hmn hunif hdet
    (fun E hE => by
      have hp := T1Star_props hm hmn hunif (Finset.mem_filter.mp hE).1
      exact ⟨hp.1, by omega, hp.2.2.2.2.2⟩)
    (fun E hE => by
      rcases Finset.mem_image.mp hE with ⟨E', hE', rfl⟩
      have hp := T1Star_props hm hmn hunif (Finset.mem_filter.mp hE').1
      refine ⟨fun x hx => ?_, ?_, hp.2.2.2.2.1⟩
      · rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · change m - 1 < m; omega
        · exact hp.1 x hx'
      · rw [Finset.card_insert_of_notMem hp.2.1]; exact hp.2.2.1)
  have hsumAdd : ∑ E ∈ Gp, (n - m).choose (k - E.card) = Gp.card * (n - m).choose (k - p) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun E hE => by rw [(Finset.mem_filter.mp hE).2]
  have hsumRem : ∑ E ∈ RemSet, (n - m).choose (k - E.card) =
      Gq.card * (n - m).choose (k - q - 1) := by
    have hinj : Set.InjOn (insert ell) (Gq : Set (Finset (Fin n))) := by
      intro E₁ h1 E₂ h2 heq
      have h1' : ell ∉ E₁ := (T1Star_props hm hmn hunif (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).2.1
      have h2' : ell ∉ E₂ := (T1Star_props hm hmn hunif (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1).2.1
      rw [← Finset.erase_insert h1', ← Finset.erase_insert h2', heq]
    rw [Finset.sum_image hinj, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun E hE => ?_
    have hT := (Finset.mem_filter.mp hE).1
    have hc := (Finset.mem_filter.mp hE).2
    have hellE : ell ∉ E := (T1Star_props hm hmn hunif hT).2.1
    rw [Finset.card_insert_of_notMem hellE, hc, Nat.sub_add_eq]
  dsimp only [UAdd, URem] at hHle
  dsimp only at hcard
  rw [hsumAdd, hsumRem] at hcard
  change Gp.card * (n - m).choose (k - p) ≤ Gq.card * (n - m).choose (k - q - 1)
  omega

private lemma gs2_arith_contra {n k t m a b : ℕ} (hmn : m ≤ n) (hmt : 2 ≤ m + t)
    (hd : 2 * k + 2 ≤ n + t)
    (hab : a + b = m + t - 2) (ha_le : a + 1 ≤ k) (hb_le : b + 1 ≤ k)
    (ha_fit : k ≤ a + (n - m)) (hb_fit : k ≤ b + (n - m))
    (hch_le : (n - m).choose (k - a) * (n - m).choose (k - b) ≤
      (n - m).choose (k - a - 1) * (n - m).choose (k - b - 1)) : False := by
  let N := n - m
  let a' := k - a - 1
  let b' := k - b - 1
  have hch_leN : N.choose (k - a) * N.choose (k - b) ≤ N.choose a' * N.choose b' := hch_le
  have ha's : k - a = a' + 1 := by omega
  have hb's : k - b = b' + 1 := by omega
  have hch_leN' : N.choose (a' + 1) * N.choose (b' + 1) ≤ N.choose a' * N.choose b' := by
    rwa [← ha's, ← hb's]
  have hca := Nat.choose_succ_right_eq N a'
  have hcb := Nat.choose_succ_right_eq N b'
  have hch_le' : (N.choose (a' + 1) * (a' + 1)) * (N.choose (b' + 1) * (b' + 1)) ≤
      (N.choose a' * (a' + 1)) * (N.choose b' * (b' + 1)) := by
    calc (N.choose (a' + 1) * (a' + 1)) * (N.choose (b' + 1) * (b' + 1))
        = (N.choose (a' + 1) * N.choose (b' + 1)) * ((a' + 1) * (b' + 1)) := by ring
      _ ≤ (N.choose a' * N.choose b') * ((a' + 1) * (b' + 1)) :=
          Nat.mul_le_mul_right _ hch_leN'
      _ = (N.choose a' * (a' + 1)) * (N.choose b' * (b' + 1)) := by ring
  rw [hca, hcb] at hch_le'
  have hpos_ch : 0 < N.choose a' * N.choose b' :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hmul_le : (N - a') * (N - b') ≤ (a' + 1) * (b' + 1) := by
    apply Nat.le_of_mul_le_mul_left _ hpos_ch
    calc (N.choose a' * N.choose b') * ((N - a') * (N - b'))
        = (N.choose a' * (N - a')) * (N.choose b' * (N - b')) := by ring
      _ ≤ (N.choose a' * (a' + 1)) * (N.choose b' * (b' + 1)) := hch_le'
      _ = (N.choose a' * N.choose b') * ((a' + 1) * (b' + 1)) := by ring
  have hmul_z : ((N - a' : ℕ) : ℤ) * ((N - b' : ℕ) : ℤ) ≤
      ((a' + 1 : ℕ) : ℤ) * ((b' + 1 : ℕ) : ℤ) := by
    exact_mod_cast hmul_le
  have hNa : a' ≤ N := by omega
  have hNb : b' ≤ N := by omega
  rw [Int.ofNat_sub hNa, Int.ofNat_sub hNb] at hmul_z
  have hNz : (N : ℤ) = (n : ℤ) - m := Int.ofNat_sub hmn
  have hab_nat : a' + b' + m + t = 2 * k := by omega
  have habz : (a' : ℤ) + b' = 2 * (k : ℤ) - m - t := by
    have hz : ((a' + b' + m + t : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) := by exact_mod_cast hab_nat
    push_cast at hz
    omega
  have hd_z : (2 : ℤ) ≤ (n : ℤ) + t - 2 * k := by omega
  have hab_nn : (0 : ℤ) ≤ (a' : ℤ) + b' := by positivity
  have h1' : (N : ℤ) - ((a' : ℤ) + b') = (n : ℤ) + t - 2 * k := by omega
  have h2' : (N : ℤ) = ((n : ℤ) + t - 2 * k) + ((a' : ℤ) + b') := by omega
  have hdiff : ((N : ℤ) - a') * ((N : ℤ) - b') - ((a' : ℤ) + 1) * ((b' : ℤ) + 1) =
      ((n : ℤ) + t - 2 * k) ^ 2 + ((a' : ℤ) + b') * (((n : ℤ) + t - 2 * k) - 1) - 1 := by
    calc ((N : ℤ) - a') * ((N : ℤ) - b') - ((a' : ℤ) + 1) * ((b' : ℤ) + 1)
        = (N : ℤ) * ((N : ℤ) - ((a' : ℤ) + b')) - (((a' : ℤ) + b') + 1) := by ring
      _ = (((n : ℤ) + t - 2 * k) + ((a' : ℤ) + b')) * ((n : ℤ) + t - 2 * k) -
            (((a' : ℤ) + b') + 1) := by rw [h1', h2']
      _ = ((n : ℤ) + t - 2 * k) ^ 2 + ((a' : ℤ) + b') * (((n : ℤ) + t - 2 * k) - 1) - 1 := by ring
  have hpos1 : (4 : ℤ) ≤ ((n : ℤ) + t - 2 * k) ^ 2 := by
    rw [sq]
    exact mul_le_mul hd_z hd_z (by norm_num) (by omega)
  have hpos2 : (0 : ℤ) ≤ ((a' : ℤ) + b') * (((n : ℤ) + t - 2 * k) - 1) :=
    mul_nonneg hab_nn (by omega)
  have hcast1 : ((a' + 1 : ℕ) : ℤ) = (a' : ℤ) + 1 := by push_cast; rfl
  have hcast2 : ((b' + 1 : ℕ) : ℤ) = (b' : ℤ) + 1 := by push_cast; rfl
  rw [hcast1, hcast2] at hmul_z
  omega

private lemma gs2_same_card {n k t m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hmt : 2 ≤ m + t)
    (hkn : k ≤ n) (hd : 2 * k + 2 ≤ n + t)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter t F)
    (hdet : DeterminedBy k m F) (hlc : IsLeftCompressed F)
    (hmax : ∀ H : Finset (Finset (Fin n)), IsUniform k H → IsTInter t H → H.card ≤ F.card)
    {E₀ : Finset (Fin n)} (hE₀ : E₀ ∈ T1Star n k m F hm hmn) :
    2 * E₀.card = m + t - 2 := by
  have h2k : 2 * k < n + t := by omega
  by_contra hne2
  let a := E₀.card
  obtain ⟨E₀', hE₀', hsum0⟩ := gs1_exists_partner hm hmn hkn h2k hunif hinter hdet hlc hmax hE₀
  let b := E₀'.card
  have hab : a + b = m + t - 2 := hsum0
  have hne : a ≠ b := by omega
  let Ga := (T1Star n k m F hm hmn).filter (fun E => E.card = a)
  let Gb := (T1Star n k m F hm hmn).filter (fun E => E.card = b)
  have hGa_ne : 0 < Ga.card := Finset.card_pos.mpr ⟨E₀, Finset.mem_filter.mpr ⟨hE₀, rfl⟩⟩
  have hGb_ne : 0 < Gb.card := Finset.card_pos.mpr ⟨E₀', Finset.mem_filter.mpr ⟨hE₀', rfl⟩⟩
  have ha_le : a + 1 ≤ k := (T1Star_props hm hmn hunif hE₀).2.2.1
  have hb_le : b + 1 ≤ k := (T1Star_props hm hmn hunif hE₀').2.2.1
  have ha_fit : k ≤ a + (n - m) := (T1Star_props hm hmn hunif hE₀).2.2.2.1
  have hb_fit : k ≤ b + (n - m) := (T1Star_props hm hmn hunif hE₀').2.2.2.1
  have h1 : Ga.card * (n - m).choose (k - a) ≤ Gb.card * (n - m).choose (k - b - 1) :=
    gs2_swap_bound hm hmn hkn h2k hne hab hunif hinter hdet hlc hmax
  have h2 : Gb.card * (n - m).choose (k - b) ≤ Ga.card * (n - m).choose (k - a - 1) :=
    gs2_swap_bound hm hmn hkn h2k hne.symm (by omega) hunif hinter hdet hlc hmax
  have hprod : (Ga.card * Gb.card) * ((n - m).choose (k - a) * (n - m).choose (k - b)) ≤
      (Ga.card * Gb.card) * ((n - m).choose (k - a - 1) * (n - m).choose (k - b - 1)) := by
    calc (Ga.card * Gb.card) * ((n - m).choose (k - a) * (n - m).choose (k - b))
        = (Ga.card * (n - m).choose (k - a)) * (Gb.card * (n - m).choose (k - b)) := by ring
      _ ≤ (Gb.card * (n - m).choose (k - b - 1)) * (Ga.card * (n - m).choose (k - a - 1)) :=
          Nat.mul_le_mul h1 h2
      _ = (Ga.card * Gb.card) * ((n - m).choose (k - a - 1) * (n - m).choose (k - b - 1)) := by
          ring
  have hch_le : (n - m).choose (k - a) * (n - m).choose (k - b) ≤
      (n - m).choose (k - a - 1) * (n - m).choose (k - b - 1) :=
    Nat.le_of_mul_le_mul_left hprod (Nat.mul_pos hGa_ne hGb_ne)
  exact gs2_arith_contra hmn hmt hd hab ha_le hb_le ha_fit hb_fit hch_le

private lemma gs3_ineq {n k t m r : ℕ} (hr : 1 ≤ r) (hm_eq : m = t + 2 * r)
    (hmn : m ≤ n) (hkn : k ≤ n) (h2k : 2 * k < n + t) (ht : 1 ≤ t)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter t F)
    (hdet : DeterminedBy k m F) (hlc : IsLeftCompressed F)
    (hmax : ∀ H : Finset (Finset (Fin n)), IsUniform k H → IsTInter t H → H.card ≤ F.card)
    (hne : (T1Star n k m F (by omega) hmn).Nonempty)
    (hall_card : ∀ E ∈ T1Star n k m F (by omega) hmn, E.card = t + r - 1) :
    (n + 2 * t - 2 * k - 2) * r ≤ (k - t + 1) * (t - 1) := by
  have hm : 0 < m := by omega
  let ell : Fin n := ⟨m - 1, by omega⟩
  let T1 := T1Star n k m F hm hmn
  let a0 := t + r - 1
  obtain ⟨E₀, hE₀⟩ := hne
  have hT1_props : ∀ E ∈ T1,
      (∀ x ∈ E, x.val < m) ∧ ell ∉ E ∧ E.card = a0 ∧ a0 + 1 ≤ k ∧ k ≤ a0 + (n - m) ∧
      insert ell E ∈ traceFam m F ∧ E ∉ traceFam m F := by
    intro E hE
    have hc := hall_card E hE
    have hp := T1Star_props hm hmn hunif hE
    exact ⟨hp.1, hp.2.1, hc, by omega, by omega, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have ha0_le : a0 + 1 ≤ k := (hT1_props E₀ hE₀).2.2.2.1
  have ha0_fit : k ≤ a0 + (n - m) := (hT1_props E₀ hE₀).2.2.2.2.1
  have hper_x : ∀ x ∈ initSet n (m - 1),
      (T1.filter (fun E => x ∉ E)).card * (n - k - r) ≤
        (T1.filter (fun E => x ∈ E)).card * (k - t - r + 1) := by
    intro x hx
    have hxlt : x.val < m - 1 := (Finset.mem_filter.mp hx).2
    let Sx := T1.filter (fun E => x ∉ E)
    let Rx := T1.filter (fun E => x ∈ E)
    let RemSet := Rx.image (insert ell)
    let UAdd := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => trace m A ∈ Sx)
    let URem := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => trace m A ∈ RemSet)
    let H := (F \ URem) ∪ UAdd
    have hHU : IsUniform k H := by
      intro A hA
      rw [Finset.mem_union, Finset.mem_sdiff] at hA
      rcases hA with ⟨hAF, _⟩ | hAadd
      · exact hunif A hAF
      · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAadd).1).2
    have hHI : IsTInter t H := by
      have hSx_inter : ∀ E₁ ∈ Sx, ∀ E₂ ∈ Sx, t ≤ (E₁ ∩ E₂).card := by
        intro E₁ h1 E₂ h2
        have h1T := (Finset.mem_filter.mp h1).1
        have h1x := (Finset.mem_filter.mp h1).2
        have h2T := (Finset.mem_filter.mp h2).1
        have h2x := (Finset.mem_filter.mp h2).2
        have h1p := hT1_props E₁ h1T
        have h2p := hT1_props E₂ h2T
        rcases Finset.mem_image.mp h1p.2.2.2.2.2.1 with ⟨A₁, hA₁, hA₁tr⟩
        have hellA₁ : ell ∈ A₁ := by
          have : ell ∈ trace m A₁ := by rw [hA₁tr]; exact Finset.mem_insert_self _ _
          exact (Finset.mem_filter.mp this).1
        have hxnotA₁ : x ∉ A₁ := by
          intro hxA₁
          have : x ∈ trace m A₁ := Finset.mem_filter.mpr ⟨hxA₁, by omega⟩
          rw [hA₁tr, Finset.mem_insert] at this
          rcases this with rfl | h1'
          · simp [ell] at hxlt
          · exact h1x h1'
        have hA₁'F : insert x (A₁.erase ell) ∈ F :=
          hlc A₁ hA₁ x ell (show x.val < ell.val by simp [ell]; omega) hellA₁ hxnotA₁
        have htr' : trace m (insert x (A₁.erase ell)) = insert x E₁ := by
          ext y
          simp only [trace, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hyne, hyA⟩, hylt⟩
            · exact Or.inl rfl
            · have : y ∈ insert ell E₁ := by rw [← hA₁tr]; exact Finset.mem_filter.mpr ⟨hyA, hylt⟩
              rw [Finset.mem_insert] at this
              rcases this with rfl | hy1
              · exact False.elim (hyne rfl)
              · exact Or.inr hy1
          · rintro (rfl | hy1)
            · exact ⟨Or.inl rfl, by omega⟩
            · have hyA : y ∈ A₁ := by
                have : y ∈ trace m A₁ := by rw [hA₁tr]; exact Finset.mem_insert_of_mem hy1
                exact (Finset.mem_filter.mp this).1
              have hyne : y ≠ ell := fun h => h1p.2.1 (h ▸ hy1)
              exact ⟨Or.inr ⟨hyne, hyA⟩, h1p.1 y hy1⟩
        have hinsx : insert x E₁ ∈ traceFam m F := by
          rw [← htr']; exact Finset.mem_image_of_mem _ hA₁'F
        have hge := lemma_A hkn h2k hunif hinter hdet hinsx h2p.2.2.2.2.2.1
        have heq : insert x E₁ ∩ insert ell E₂ = E₁ ∩ E₂ := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hy1, rfl | hy2⟩
            · simp [ell] at hxlt
            · exact False.elim (h2x hy2)
            · exact False.elim (h1p.2.1 hy1)
            · exact ⟨hy1, hy2⟩
          · rintro ⟨hy1, hy2⟩; exact ⟨Or.inr hy1, Or.inr hy2⟩
        rwa [heq] at hge
      have hcross : ∀ A ∈ F \ URem, ∀ B ∈ UAdd, t ≤ (A ∩ B).card := by
        intro A hA B hB
        rw [Finset.mem_sdiff] at hA
        have hBtr : trace m B ∈ Sx := (Finset.mem_filter.mp hB).2
        have hBT := (Finset.mem_filter.mp hBtr).1
        have hBx := (Finset.mem_filter.mp hBtr).2
        have hAtr : trace m A ∈ traceFam m F := Finset.mem_image_of_mem _ hA.1
        have htr_ge : t ≤ (trace m B ∩ trace m A).card := by
          by_contra hlt
          push Not at hlt
          have hc := gs1_conflict hm hmn hkn h2k hunif hinter hdet hlc hBT hAtr hlt
          have hxA' : x ∈ (trace m A).erase ell := by
            have hxU : x ∈ trace m B ∪ (trace m A).erase ell := by rw [hc.2.2.1]; exact hx
            rw [Finset.mem_union] at hxU
            exact hxU.resolve_left hBx
          have hmemRem : trace m A ∈ RemSet := by
            rw [Finset.mem_image]
            exact ⟨(trace m A).erase ell, Finset.mem_filter.mpr ⟨hc.2.1, hxA'⟩,
              Finset.insert_erase hc.1⟩
          apply hA.2
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hunif A hA.1⟩, hmemRem⟩
        have hsub : trace m B ∩ trace m A ⊆ A ∩ B := by
          rw [Finset.inter_comm]
          exact Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        exact le_trans htr_ge (Finset.card_le_card hsub)
      intro A hA B hB
      rw [Finset.mem_union] at hA hB
      rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
      · exact hinter A (Finset.mem_sdiff.mp hA1).1 B (Finset.mem_sdiff.mp hB1).1
      · exact hcross A hA1 B hB2
      · rw [Finset.inter_comm]; exact hcross B hB1 A hA2
      · have h1 := hSx_inter (trace m A) (Finset.mem_filter.mp hA2).2
            (trace m B) (Finset.mem_filter.mp hB2).2
        exact le_trans h1 (Finset.card_le_card
          (Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
    have hHle : ((F \ URem) ∪ UAdd).card ≤ F.card := hmax H hHU hHI
    have hcard := card_swap_traces (AddSet := Sx) (RemSet := RemSet) hmn hunif hdet
      (fun E hE => by
        have hp := hT1_props E (Finset.mem_filter.mp hE).1
        exact ⟨hp.1, by omega, hp.2.2.2.2.2.2⟩)
      (fun E hE => by
        rcases Finset.mem_image.mp hE with ⟨E', hE', rfl⟩
        have hp := hT1_props E' (Finset.mem_filter.mp hE').1
        refine ⟨fun y hy => ?_, ?_, hp.2.2.2.2.2.1⟩
        · rw [Finset.mem_insert] at hy
          rcases hy with rfl | hy'
          · change m - 1 < m; omega
          · exact hp.1 y hy'
        · rw [Finset.card_insert_of_notMem hp.2.1, hp.2.2.1]; exact hp.2.2.2.1)
    have hsumAdd : ∑ E ∈ Sx, (n - m).choose (k - E.card) = Sx.card * (n - m).choose (k - a0) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun E hE => by rw [(hT1_props E (Finset.mem_filter.mp hE).1).2.2.1]
    have hsumRem : ∑ E ∈ RemSet, (n - m).choose (k - E.card) =
        Rx.card * (n - m).choose (k - a0 - 1) := by
      have hinj : Set.InjOn (insert ell) (Rx : Set (Finset (Fin n))) := by
        intro E₁ h1 E₂ h2 heq
        have h1' := (hT1_props E₁ (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).2.1
        have h2' := (hT1_props E₂ (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1).2.1
        rw [← Finset.erase_insert h1', ← Finset.erase_insert h2', heq]
      rw [Finset.sum_image hinj, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun E hE => ?_
      have hp := hT1_props E (Finset.mem_filter.mp hE).1
      rw [Finset.card_insert_of_notMem hp.2.1, hp.2.2.1, Nat.sub_add_eq]
    dsimp only [UAdd, URem] at hHle
    dsimp only at hcard
    rw [hsumAdd, hsumRem] at hcard
    have hch_le : Sx.card * (n - m).choose (k - a0) ≤ Rx.card * (n - m).choose (k - a0 - 1) := by
      omega
    let a' := k - a0 - 1
    have ha's : k - a0 = a' + 1 := by omega
    have hch_id := Nat.choose_succ_right_eq (n - m) a'
    have hpos : 0 < (n - m).choose a' := Nat.choose_pos (by omega)
    have h1 : (n - m).choose a' * (Sx.card * (n - m - a')) ≤
        (n - m).choose a' * (Rx.card * (a' + 1)) := by
      calc (n - m).choose a' * (Sx.card * (n - m - a'))
          = Sx.card * ((n - m).choose a' * (n - m - a')) := by ring
        _ = Sx.card * ((n - m).choose (a' + 1) * (a' + 1)) := by rw [← hch_id]
        _ = (Sx.card * (n - m).choose (k - a0)) * (a' + 1) := by rw [← ha's]; ring
        _ ≤ (Rx.card * (n - m).choose a') * (a' + 1) := Nat.mul_le_mul_right _ hch_le
        _ = (n - m).choose a' * (Rx.card * (a' + 1)) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hpos
    have hsub1 : n - m - a' = n - k - r := by omega
    have hsub2 : a' + 1 = k - t - r + 1 := by omega
    rwa [hsub1, hsub2] at h2
  have hsum_le := Finset.sum_le_sum hper_x
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hsum_le
  have hsumS : ∑ x ∈ initSet n (m - 1), (T1.filter (fun E => x ∉ E)).card = r * T1.card := by
    have h1 : ∑ x ∈ initSet n (m - 1), (T1.filter (fun E => x ∉ E)).card =
        ∑ E ∈ T1, ((initSet n (m - 1)).filter (fun x => x ∉ E)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    have h2 : ∑ E ∈ T1, ((initSet n (m - 1)).filter (fun x => x ∉ E)).card =
        ∑ _E ∈ T1, r := by
      refine Finset.sum_congr rfl fun E hE => ?_
      have hEsub : E ⊆ initSet n (m - 1) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      have hfilt : (initSet n (m - 1)).filter (fun x => x ∉ E) = initSet n (m - 1) \ E := by
        ext x; simp [Finset.mem_sdiff]
      rw [hfilt, Finset.card_sdiff_of_subset hEsub, card_initSet (by omega), hall_card E hE]
      omega
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumR : ∑ x ∈ initSet n (m - 1), (T1.filter (fun E => x ∈ E)).card =
      (t + r - 1) * T1.card := by
    have h1 : ∑ x ∈ initSet n (m - 1), (T1.filter (fun E => x ∈ E)).card =
        ∑ E ∈ T1, ((initSet n (m - 1)).filter (fun x => x ∈ E)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    have h2 : ∑ E ∈ T1, ((initSet n (m - 1)).filter (fun x => x ∈ E)).card =
        ∑ _E ∈ T1, (t + r - 1) := by
      refine Finset.sum_congr rfl fun E hE => ?_
      have hEsub : E ⊆ initSet n (m - 1) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      have hfilt : (initSet n (m - 1)).filter (fun x => x ∈ E) = E := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hx => ⟨hEsub hx, hx⟩⟩
      rw [hfilt, hall_card E hE]
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsumS, hsumR] at hsum_le
  have hT1pos : 0 < T1.card := Finset.card_pos.mpr ⟨E₀, hE₀⟩
  have hcancel : r * (n - k - r) ≤ (t + r - 1) * (k - t - r + 1) := by
    apply Nat.le_of_mul_le_mul_left _ hT1pos
    calc T1.card * (r * (n - k - r)) = r * T1.card * (n - k - r) := by ring
      _ ≤ (t + r - 1) * T1.card * (k - t - r + 1) := hsum_le
      _ = T1.card * ((t + r - 1) * (k - t - r + 1)) := by ring
  have hcancel_z : (r : ℤ) * ((n - k - r : ℕ) : ℤ) ≤
      ((t + r - 1 : ℕ) : ℤ) * ((k - t - r + 1 : ℕ) : ℤ) := by
    exact_mod_cast hcancel
  have h1z : ((n - k - r : ℕ) : ℤ) = (n : ℤ) - k - r := by omega
  have h2z : ((t + r - 1 : ℕ) : ℤ) = (t : ℤ) + r - 1 := by omega
  have h3z : ((k - t - r + 1 : ℕ) : ℤ) = (k : ℤ) - t - r + 1 := by omega
  rw [h1z, h2z, h3z] at hcancel_z
  have hdiff : ((n : ℤ) + 2 * t - 2 * k - 2) * r ≤ ((k : ℤ) - t + 1) * ((t : ℤ) - 1) := by
    nlinarith
  have h4z : ((n + 2 * t - 2 * k - 2 : ℕ) : ℤ) = (n : ℤ) + 2 * t - 2 * k - 2 := by omega
  have h5z : ((k - t + 1 : ℕ) : ℤ) = (k : ℤ) - t + 1 := by omega
  have h6z : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have hfinal_z : (((n + 2 * t - 2 * k - 2) * r : ℕ) : ℤ) ≤
      (((k - t + 1) * (t - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, h4z, h5z, h6z]; exact hdiff
  exact_mod_cast hfinal_z

private lemma extent_bound {n k t : ℕ} (ht : 2 ≤ t) (_htk : t < k) (hkn : k < n)
    (hd : 2 * k + 2 ≤ n + t)
    {F : Finset (Finset (Fin n))} (hFne : F.Nonempty) (hunif : IsUniform k F)
    (hinter : IsTInter t F) (hlc : IsLeftCompressed F)
    (hmax : ∀ H : Finset (Finset (Fin n)), IsUniform k H → IsTInter t H → H.card ≤ F.card) :
    ∃ r : ℕ, t + 2 * r ≤ n ∧ DeterminedBy k (t + 2 * r) F ∧
      (n + 2 * t - 2 * k - 2) * r ≤ (k - t + 1) * (t - 1) := by
  have hex : ∃ m : ℕ, DeterminedBy k m F := ⟨n, determinedBy_n F hunif⟩
  let m := Nat.find hex
  have hdet : DeterminedBy k m F := Nat.find_spec hex
  have hmn : m ≤ n := Nat.find_min' hex (determinedBy_n F hunif)
  have h2k : 2 * k < n + t := by omega
  by_cases hmt : m ≤ t
  · obtain ⟨A, hA⟩ := hFne
    have hge : t ≤ (trace m A ∩ trace m A).card :=
      lemma_A (by omega) h2k hunif hinter hdet (Finset.mem_image_of_mem _ hA)
        (Finset.mem_image_of_mem _ hA)
    rw [Finset.inter_self] at hge
    have hle : (trace m A).card ≤ m := by
      calc (trace m A).card ≤ (initSet n m).card := Finset.card_le_card (fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩)
        _ = m := card_initSet hmn
    have hmeq : m = t := by omega
    refine ⟨0, by omega, ?_, by simp⟩
    simpa [hmeq] using hdet
  · have hm_gt : t < m := lt_of_not_ge hmt
    have hm_pos : 0 < m := by omega
    have hndet : ¬ DeterminedBy k (m - 1) F := Nat.find_min hex (by omega)
    have hT1ne := T1Star_nonempty hm_pos hmn hdet hndet hlc
    obtain ⟨E₀, hE₀⟩ := hT1ne
    have h2e := gs2_same_card hm_pos hmn (by omega) (by omega) hd hunif hinter hdet hlc hmax hE₀
    let r := (m - t) / 2
    have hmeq : m = t + 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    have hall : ∀ E ∈ T1Star n k m F hm_pos hmn, E.card = t + r - 1 := by
      intro E hE
      have h := gs2_same_card hm_pos hmn (by omega) (by omega) hd hunif hinter hdet hlc hmax hE
      omega
    have hineq := gs3_ineq hr1 hmeq hmn (by omega) h2k (by omega) hunif hinter hdet hlc hmax
      ⟨E₀, hE₀⟩ hall
    exact ⟨r, by omega, hmeq ▸ hdet, hineq⟩

end GeneratingSets

section DualityAndFinish

private def dualSet {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ \ A).map Fin.revPerm.toEmbedding

private def dualFam {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.image dualSet

private lemma mem_dualSet {n : ℕ} {A : Finset (Fin n)} {x : Fin n} :
    x ∈ dualSet A ↔ Fin.rev x ∉ A := by
  simp only [dualSet, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply, Fin.revPerm_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [Fin.rev_rev]
  · intro hx
    exact ⟨Fin.rev x, hx, Fin.rev_rev x⟩

private lemma dualSet_invol {n : ℕ} (A : Finset (Fin n)) : dualSet (dualSet A) = A := by
  ext x
  rw [mem_dualSet, mem_dualSet, Fin.rev_rev, not_not]

private lemma dualFam_card {n : ℕ} (F : Finset (Finset (Fin n))) : (dualFam F).card = F.card := by
  apply Finset.card_image_of_injective
  intro A B h
  rw [← dualSet_invol A, ← dualSet_invol B, h]

private lemma dualSet_card {n : ℕ} (A : Finset (Fin n)) : (dualSet A).card = n - A.card := by
  rw [dualSet, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
    Fintype.card_fin]

private lemma dualFam_uniform {n k : ℕ} {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) :
    IsUniform (n - k) (dualFam F) := by
  intro X hX
  rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
  rw [dualSet_card, hunif A hA]

private lemma dualFam_tInter {n k t : ℕ} (_hkn : k ≤ n) (h2k : 2 * k ≤ n + t)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter t F) :
    IsTInter (n + t - 2 * k) (dualFam F) := by
  intro X hX Y hY
  rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
  rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
  have heq : dualSet A ∩ dualSet B = (Finset.univ \ (A ∪ B)).map Fin.revPerm.toEmbedding := by
    ext x
    rw [Finset.mem_inter, mem_dualSet, mem_dualSet, Finset.mem_map]
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or,
      Equiv.toEmbedding_apply, Fin.revPerm_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Fin.rev x, ⟨h1, h2⟩, Fin.rev_rev x⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; rw [Fin.rev_rev]; exact ⟨h1, h2⟩
  rw [heq, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]
  have hun := Finset.card_union_add_card_inter A B
  rw [hunif A hA, hunif B hB] at hun
  have hi := hinter A hA B hB
  omega

private lemma dualSet_insert_erase {n : ℕ} {A : Finset (Fin n)} {i j : Fin n} (hne : i ≠ j)
    (hj : j ∈ dualSet A) (hi : i ∉ dualSet A) :
    dualSet (insert (Fin.rev j) (A.erase (Fin.rev i))) = insert i ((dualSet A).erase j) := by
  ext x
  rw [mem_dualSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_insert, Finset.mem_erase,
    mem_dualSet]
  have hrev_eq : ∀ u v : Fin n, Fin.rev u = Fin.rev v ↔ u = v :=
    fun u v => ⟨fun h => by rw [← Fin.rev_rev u, ← Fin.rev_rev v, h], fun h => by rw [h]⟩
  by_cases hxi : x = i
  · subst hxi; simp [hne, hrev_eq]
  · by_cases hxj : x = j
    · subst hxj; simp [hxi]
    · simp [hxi, hxj, hrev_eq]

private lemma dualFam_leftCompressed {n : ℕ} {F : Finset (Finset (Fin n))}
    (hlc : IsLeftCompressed F) : IsLeftCompressed (dualFam F) := by
  intro X hX i j hij hjX hiX
  rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
  have hrev_lt : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
  have hri : Fin.rev i ∈ A := by
    have := mt mem_dualSet.mpr hiX
    simpa using this
  have hrj : Fin.rev j ∉ A := mem_dualSet.mp hjX
  have hA' : insert (Fin.rev j) (A.erase (Fin.rev i)) ∈ F :=
    hlc A hA (Fin.rev j) (Fin.rev i) hrev_lt hri hrj
  rw [← dualSet_insert_erase (ne_of_lt hij) hjX hiX]
  exact Finset.mem_image_of_mem _ hA'

private lemma dualFam_max {n k t : ℕ} (hkn : k ≤ n) (h2k : 2 * k ≤ n + t)
    {F : Finset (Finset (Fin n))}
    (hmax : ∀ H : Finset (Finset (Fin n)), IsUniform k H → IsTInter t H → H.card ≤ F.card) :
    ∀ H : Finset (Finset (Fin n)), IsUniform (n - k) H → IsTInter (n + t - 2 * k) H →
      H.card ≤ (dualFam F).card := by
  intro H hHU hHI
  let H' := dualFam H
  have hH'U : IsUniform k H' := by
    have h := dualFam_uniform hHU
    rwa [show n - (n - k) = k by omega] at h
  have hH'I : IsTInter t H' := by
    have h := dualFam_tInter (show n - k ≤ n by omega) (by omega) hHU hHI
    rwa [show n + (n + t - 2 * k) - 2 * (n - k) = t by omega] at h
  rw [dualFam_card, ← dualFam_card H]
  exact hmax H' hH'U hH'I

private lemma determinedBy_dual_imp_symOn {n k m : ℕ} (hmn : m ≤ n)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F)
    (hdet : DeterminedBy (n - k) m (dualFam F)) :
    IsSymOn (n - m) F := by
  intro A hA i j hi hj hiA hjA
  have hne : i ≠ j := fun h => hjA (h ▸ hiA)
  let A' := dualSet A
  have hA'mem : A' ∈ dualFam F := Finset.mem_image_of_mem _ hA
  have hri : Fin.rev i ∉ A' := by rw [mem_dualSet, Fin.rev_rev, not_not]; exact hiA
  have hrj : Fin.rev j ∈ A' := by rw [mem_dualSet, Fin.rev_rev]; exact hjA
  let B' := insert (Fin.rev i) (A'.erase (Fin.rev j))
  have hB'card : B'.card = n - k := by
    rw [card_insert_erase hrj hri, dualSet_card, hunif A hA]
  have hri_ge : m ≤ (Fin.rev i).val := by rw [Fin.val_rev]; omega
  have hrj_ge : m ≤ (Fin.rev j).val := by rw [Fin.val_rev]; omega
  have hsub : trace m A' ⊆ B' := by
    intro x hx
    rw [trace, Finset.mem_filter] at hx
    have hxne : x ≠ Fin.rev j := fun h => by subst h; omega
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxne, hx.1⟩)
  have hB'mem : B' ∈ dualFam F :=
    hdet A' hA'mem B' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB'card⟩) hsub
  rcases Finset.mem_image.mp hB'mem with ⟨B, hBF, hBeq⟩
  have hB_eq : B = insert j (A.erase i) := by
    rw [← dualSet_invol B, hBeq]
    have h := dualSet_insert_erase (A := A') (i := j) (j := i) hne.symm
      (by rwa [dualSet_invol]) (by rwa [dualSet_invol])
    rw [dualSet_invol] at h
    exact h
  rwa [← hB_eq]

private lemma symOn_replace_trace {n L : ℕ} {F : Finset (Finset (Fin n))} (hsym : IsSymOn L F) :
    ∀ d : ℕ, ∀ A ∈ F, ∀ E : Finset (Fin n),
      (∀ x ∈ E, x.val < L) → E.card = (trace L A).card →
      (trace L A \ E).card = d →
      ∃ B ∈ F, trace L B = E ∧ B.filter (fun x : Fin n => L ≤ x.val) =
        A.filter (fun x : Fin n => L ≤ x.val) := by
  intro d
  induction d with
  | zero =>
    intro A hA E hEsub hEcard hdiff
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hdiff
    have heq : trace L A = E := Finset.eq_of_subset_of_card_le hdiff (by omega)
    exact ⟨A, hA, heq, rfl⟩
  | succ d ih =>
    intro A hA E hEsub hEcard hdiff
    have hpos1 : 0 < (trace L A \ E).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos1
    rw [Finset.mem_sdiff] at hi
    have hiA : i ∈ A := (Finset.mem_filter.mp hi.1).1
    have hilt : i.val < L := (Finset.mem_filter.mp hi.1).2
    have hcard_eq2 : (E \ trace L A).card = (trace L A \ E).card := by
      have h1 := Finset.card_sdiff_add_card_inter E (trace L A)
      have h2 := Finset.card_sdiff_add_card_inter (trace L A) E
      rw [Finset.inter_comm] at h2
      omega
    have hpos2 : 0 < (E \ trace L A).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos2
    rw [Finset.mem_sdiff] at hj
    have hjlt : j.val < L := hEsub j hj.1
    have hjnotA : j ∉ A := fun hjA => hj.2 (Finset.mem_filter.mpr ⟨hjA, hjlt⟩)
    let A' := insert j (A.erase i)
    have hA'F : A' ∈ F := hsym A hA i j hilt hjlt hiA hjnotA
    have hne : i ≠ j := fun h => hjnotA (h ▸ hiA)
    have htr' : trace L A' = insert j ((trace L A).erase i) := by
      ext x
      simp only [A', trace, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxne, hxA⟩, hxlt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxne, hxA, hxlt⟩
      · rintro (rfl | ⟨hxne, hxA, hxlt⟩)
        · exact ⟨Or.inl rfl, hjlt⟩
        · exact ⟨Or.inr ⟨hxne, hxA⟩, hxlt⟩
    have htail' : A'.filter (fun x : Fin n => L ≤ x.val) = A.filter (fun x : Fin n => L ≤ x.val) := by
      ext x
      simp only [A', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hxA⟩, hxge⟩
        · omega
        · exact ⟨hxA, hxge⟩
      · rintro ⟨hxA, hxge⟩
        exact ⟨Or.inr ⟨fun h => by subst h; omega, hxA⟩, hxge⟩
    have hdiff' : trace L A' \ E = (trace L A \ E).erase i := by
      rw [htr']
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxne, hxtr⟩, hxnotE⟩
        · exact False.elim (hxnotE hj.1)
        · exact ⟨hxne, hxtr, hxnotE⟩
      · rintro ⟨hxne, hxtr, hxnotE⟩
        exact ⟨Or.inr ⟨hxne, hxtr⟩, hxnotE⟩
    have hcard' : E.card = (trace L A').card := by
      rw [htr', card_insert_erase hi.1 hj.2, hEcard]
    have hdiff_card : (trace L A' \ E).card = d := by
      rw [hdiff', Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hi), hdiff]
      omega
    obtain ⟨B, hBF, hBtr, hBtail⟩ := ih A' hA'F E hEsub hcard' hdiff_card
    exact ⟨B, hBF, hBtr, hBtail.trans htail'⟩

private lemma card_inter_intervals (n L s₁ s₂ : ℕ) (_hL : L ≤ n) (_h1 : s₁ ≤ L) (h2 : s₂ ≤ L) :
    ((Finset.univ.filter (fun x : Fin n => x.val < s₁)) ∩
      (Finset.univ.filter (fun x : Fin n => L - s₂ ≤ x.val ∧ x.val < L))).card ≤
      s₁ + s₂ - L := by
  let S := (Finset.univ.filter (fun x : Fin n => x.val < s₁)) ∩
      (Finset.univ.filter (fun x : Fin n => L - s₂ ≤ x.val ∧ x.val < L))
  by_cases hsum : s₁ + s₂ ≤ L
  · have hemp : S = ∅ := by
      ext x
      simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    change S.card ≤ s₁ + s₂ - L
    rw [hemp, Finset.card_empty]; omega
  · have hbij : S.card ≤ (Finset.range (s₁ + s₂ - L)).card := by
      let f : Fin n → ℕ := fun x => x.val - (L - s₂)
      have hinj : Set.InjOn f S := by
        intro x hx y hy hfeq
        have hx' := Finset.mem_coe.mp hx
        have hy' := Finset.mem_coe.mp hy
        simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx' hy'
        dsimp only [f] at hfeq
        exact Fin.ext (by omega)
      have himg : S.image f ⊆ Finset.range (s₁ + s₂ - L) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_range]; dsimp only [f]; omega
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    rwa [Finset.card_range] at hbij

private lemma card_top_segment (n L s : ℕ) (hL : L ≤ n) (hs : s ≤ L) :
    (Finset.univ.filter (fun x : Fin n => L - s ≤ x.val ∧ x.val < L)).card = s := by
  have hbij : (Finset.univ.filter (fun x : Fin n => L - s ≤ x.val ∧ x.val < L)).card =
      (Finset.range s).card := by
    refine Finset.card_bij (fun x _ => x.val - (L - s)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_range]; omega
    · intro x hx y hy heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact Fin.ext (by omega)
    · intro y hy
      rw [Finset.mem_range] at hy
      refine ⟨⟨L - s + y, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rwa [Finset.card_range] at hbij

private lemma sub_frankl_of_symOn_m {n k t r : ℕ} (ht : 1 ≤ t) (hkn : k ≤ n) (h2k : 2 * k < n + t)
    (hmn : t + 2 * r ≤ n)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter t F)
    (hdet : DeterminedBy k (t + 2 * r) F) (hsym : IsSymOn (t + 2 * r) F) :
    F ⊆ frankl n k 2 t r := by
  let m := t + 2 * r
  intro A hA
  rw [frankl, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨Finset.subset_univ A, hunif A hA⟩, ?_⟩
  simp only [Nat.reduceSub, one_mul]
  change t + r ≤ (trace m A).card
  by_contra hlt
  push Not at hlt
  let s := (trace m A).card
  have hs_le : s ≤ m := by
    calc s ≤ (initSet n m).card := Finset.card_le_card (fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩)
      _ = m := card_initSet hmn
  let E₁ := initSet n s
  let E₂ := Finset.univ.filter (fun x : Fin n => m - s ≤ x.val ∧ x.val < m)
  obtain ⟨B₁, hB₁F, hB₁tr, _⟩ := symOn_replace_trace hsym _ A hA E₁
    (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega) (card_initSet (by omega)) rfl
  obtain ⟨B₂, hB₂F, hB₂tr, _⟩ := symOn_replace_trace hsym _ A hA E₂
    (fun x hx => (Finset.mem_filter.mp hx).2.2) (card_top_segment n m s hmn hs_le) rfl
  have hge := lemma_A hkn h2k hunif hinter hdet
    (hB₁tr ▸ Finset.mem_image_of_mem (trace m) hB₁F)
    (hB₂tr ▸ Finset.mem_image_of_mem (trace m) hB₂F)
  have hle := card_inter_intervals n m s s hmn hs_le hs_le
  dsimp only [E₁, E₂, initSet] at hge
  omega

private lemma sub_frankl_of_symOn_m_sub_two {n k t r : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hkn : k ≤ n) (h2k : 2 * k < n + t) (hmn : t + 2 * r ≤ n)
    {F : Finset (Finset (Fin n))} (hunif : IsUniform k F) (hinter : IsTInter t F)
    (hdet : DeterminedBy k (t + 2 * r) F) (hlc : IsLeftCompressed F)
    (hsym : IsSymOn (t + 2 * r - 2) F) :
    F ⊆ frankl n k 2 t (r - 1) ∨ F ⊆ frankl n k 2 t r := by
  let m := t + 2 * r
  let L := m - 2
  have hLm : L + 2 = m := by omega
  have hLn : L ≤ n := by omega
  let u : Fin n := ⟨L, by omega⟩
  let v : Fin n := ⟨L + 1, by omega⟩
  have hu_val : u.val = L := rfl
  have hv_val : v.val = L + 1 := rfl
  have huv_lt : u < v := by show u.val < v.val; omega
  have htrace_split : ∀ A : Finset (Fin n),
      trace m A = trace L A ∪ (A.filter (fun x => x = u ∨ x = v)) := by
    intro A; ext x
    simp only [trace, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hxA, hxlt⟩
      by_cases h1 : x.val < L
      · exact Or.inl ⟨hxA, h1⟩
      · right; refine ⟨hxA, ?_⟩
        by_cases h2 : x.val = L
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (Fin.ext (by omega))
    · rintro (⟨hxA, hxlt⟩ | ⟨hxA, rfl | rfl⟩)
      · exact ⟨hxA, by omega⟩
      · exact ⟨hxA, by omega⟩
      · exact ⟨hxA, by omega⟩
  have htail_eq_uv : ∀ A B : Finset (Fin n),
      B.filter (fun x : Fin n => L ≤ x.val) = A.filter (fun x : Fin n => L ≤ x.val) →
      B.filter (fun x => x = u ∨ x = v) = A.filter (fun x => x = u ∨ x = v) := by
    intro A B htail
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxB, hxu | hxv⟩
      · have : x ∈ B.filter (fun y : Fin n => L ≤ y.val) :=
          Finset.mem_filter.mpr ⟨hxB, by subst hxu; simp [u]⟩
        rw [htail] at this
        exact ⟨(Finset.mem_filter.mp this).1, Or.inl hxu⟩
      · have : x ∈ B.filter (fun y : Fin n => L ≤ y.val) :=
          Finset.mem_filter.mpr ⟨hxB, by subst hxv; simp [v]⟩
        rw [htail] at this
        exact ⟨(Finset.mem_filter.mp this).1, Or.inr hxv⟩
    · rintro ⟨hxA, hxu | hxv⟩
      · have : x ∈ A.filter (fun y : Fin n => L ≤ y.val) :=
          Finset.mem_filter.mpr ⟨hxA, by subst hxu; simp [u]⟩
        rw [← htail] at this
        exact ⟨(Finset.mem_filter.mp this).1, Or.inl hxu⟩
      · have : x ∈ A.filter (fun y : Fin n => L ≤ y.val) :=
          Finset.mem_filter.mpr ⟨hxA, by subst hxv; simp [v]⟩
        rw [← htail] at this
        exact ⟨(Finset.mem_filter.mp this).1, Or.inr hxv⟩
  by_cases hex0 : ∃ A₀ ∈ F, u ∈ A₀ ∧ v ∈ A₀ ∧ (trace L A₀).card ≤ t + r - 2
  · right
    obtain ⟨A₀, hA₀F, hu0, hv0, hs0_le⟩ := hex0
    let s₀ := (trace L A₀).card
    have hs0_L : s₀ ≤ L := by
      calc s₀ ≤ (initSet n L).card := Finset.card_le_card (fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩)
        _ = L := card_initSet hLn
    let E₀_L := Finset.univ.filter (fun x : Fin n => L - s₀ ≤ x.val ∧ x.val < L)
    obtain ⟨B₀, hB₀F, hB₀trL, hB₀tail⟩ := symOn_replace_trace hsym _ A₀ hA₀F E₀_L
      (fun x hx => (Finset.mem_filter.mp hx).2.2) (card_top_segment n L s₀ hLn hs0_L) rfl
    have hB₀uv : B₀.filter (fun x => x = u ∨ x = v) = {u, v} := by
      rw [htail_eq_uv A₀ B₀ hB₀tail]
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    have hB₀trm : trace m B₀ = E₀_L ∪ {u, v} := by rw [htrace_split, hB₀trL, hB₀uv]
    intro A hA
    rw [frankl, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ A, hunif A hA⟩, ?_⟩
    simp only [Nat.reduceSub, one_mul]
    change t + r ≤ (trace m A).card
    let s := (trace L A).card
    have hs_L : s ≤ L := by
      calc s ≤ (initSet n L).card := Finset.card_le_card (fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩)
        _ = L := card_initSet hLn
    have hdisj_tr : Disjoint (trace L A) (A.filter (fun x => x = u ∨ x = v)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hlt := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp h2).2 with rfl | rfl <;> simp [u, v] at hlt
    have hcard_m : (trace m A).card = s + (A.filter (fun x => x = u ∨ x = v)).card := by
      rw [htrace_split, Finset.card_union_of_disjoint hdisj_tr]
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · have huv_card : (A.filter (fun x => x = u ∨ x = v)).card = 2 := by
        have heq : A.filter (fun x => x = u ∨ x = v) = {u, v} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [heq, Finset.card_pair (ne_of_lt huv_lt)]
      rw [hcard_m, huv_card]
      by_contra hlt
      push Not at hlt
      have hs_small : s + 2 ≤ L := by omega
      have hdiff_ge : 2 ≤ (initSet n L \ trace L A).card := by
        have hsub : trace L A ⊆ initSet n L := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
        rw [Finset.card_sdiff_of_subset hsub, card_initSet hLn]
        omega
      obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hdiff_ge
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPcard
      have hx : x ∈ initSet n L \ trace L A := hPsub (Finset.mem_insert_self x {y})
      have hy : y ∈ initSet n L \ trace L A := hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rw [Finset.mem_sdiff] at hx hy
      have hxlt : x.val < L := (Finset.mem_filter.mp hx.1).2
      have hylt : y.val < L := (Finset.mem_filter.mp hy.1).2
      have hxnotA : x ∉ A := fun h => hx.2 (Finset.mem_filter.mpr ⟨h, hxlt⟩)
      have hynotA : y ∉ A := fun h => hy.2 (Finset.mem_filter.mpr ⟨h, hylt⟩)
      have hA1F : insert x (A.erase u) ∈ F :=
        hlc A hA x u (show x.val < u.val by simp [u]; omega) huA hxnotA
      have hvA1 : v ∈ insert x (A.erase u) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(ne_of_lt huv_lt).symm, hvA⟩)
      have hynotA1 : y ∉ insert x (A.erase u) := by
        rw [Finset.mem_insert, Finset.mem_erase]; push Not
        exact ⟨hxy.symm, fun _ => hynotA⟩
      have hA2F : insert y ((insert x (A.erase u)).erase v) ∈ F :=
        hlc _ hA1F y v (show y.val < v.val by simp [v]; omega) hvA1 hynotA1
      let A2 := insert y ((insert x (A.erase u)).erase v)
      have hu_notA2 : u ∉ A2 := by
        simp only [A2, Finset.mem_insert, Finset.mem_erase]
        push Not
        refine ⟨fun h => by subst h; simp [u] at hylt, fun _ => ⟨fun h => by subst h; simp [u] at hxlt,
          fun h => False.elim (h rfl)⟩⟩
      have hv_notA2 : v ∉ A2 := by
        simp only [A2, Finset.mem_insert, Finset.mem_erase]
        push Not
        exact ⟨fun h => by subst h; simp [v] at hylt, fun h => False.elim (h rfl)⟩
      have htrL_A2 : trace L A2 = insert y (insert x (trace L A)) := by
        ext z
        simp only [A2, trace, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, rfl | ⟨_, hzA⟩⟩, hzlt⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hzA, hzlt⟩)
        · rintro (rfl | rfl | ⟨hzA, hzlt⟩)
          · exact ⟨Or.inl rfl, hylt⟩
          · exact ⟨Or.inr ⟨fun h => by subst h; simp [v] at hxlt, Or.inl rfl⟩, hxlt⟩
          · exact ⟨Or.inr ⟨fun h => by subst h; simp [v] at hzlt,
              Or.inr ⟨fun h => by subst h; simp [u] at hzlt, hzA⟩⟩, hzlt⟩
      have hcard_A2L : (trace L A2).card = s + 2 := by
        rw [htrL_A2, Finset.card_insert_of_notMem (by simp [hxy.symm, hy.2]),
          Finset.card_insert_of_notMem hx.2]
      obtain ⟨B1, hB1F, hB1trL, hB1tail⟩ := symOn_replace_trace hsym _ A2 hA2F (initSet n (s + 2))
        (fun z hz => by have := (Finset.mem_filter.mp hz).2; omega)
        (by rw [card_initSet (by omega), hcard_A2L]) rfl
      have hB1uv : B1.filter (fun z => z = u ∨ z = v) = ∅ := by
        rw [htail_eq_uv A2 B1 hB1tail]
        ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hz, rfl | rfl⟩
        · exact hu_notA2 hz
        · exact hv_notA2 hz
      have hB1trm : trace m B1 = initSet n (s + 2) := by
        rw [htrace_split, hB1trL, hB1uv, Finset.union_empty]
      have hge := lemma_A hkn h2k hunif hinter hdet
        (hB1trm ▸ Finset.mem_image_of_mem (trace m) hB1F)
        (hB₀trm ▸ Finset.mem_image_of_mem (trace m) hB₀F)
      have hint_eq : initSet n (s + 2) ∩ (E₀_L ∪ {u, v}) = initSet n (s + 2) ∩ E₀_L := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, initSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzlt, hzE | rfl | rfl⟩
          · exact ⟨hzlt, hzE⟩
          · simp [u] at hzlt; omega
          · simp [v] at hzlt; omega
        · rintro ⟨hzlt, hzE⟩; exact ⟨hzlt, Or.inl hzE⟩
      rw [hint_eq] at hge
      have hle := card_inter_intervals n L (s + 2) s₀ hLn hs_small hs0_L
      dsimp only [initSet, E₀_L] at hge
      omega
    · have huv_card : (A.filter (fun x => x = u ∨ x = v)).card = 1 := by
        have heq : A.filter (fun x => x = u ∨ x = v) = {u} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxA, rfl | rfl⟩
            · rfl
            · exact False.elim (hvA hxA)
          · rintro rfl; exact ⟨huA, Or.inl rfl⟩
        rw [heq, Finset.card_singleton]
      rw [hcard_m, huv_card]
      by_contra hlt
      push Not at hlt
      obtain ⟨B1, hB1F, hB1trL, hB1tail⟩ := symOn_replace_trace hsym _ A hA (initSet n s)
        (fun z hz => by have := (Finset.mem_filter.mp hz).2; omega)
        (card_initSet (by omega)) rfl
      have hB1uv : B1.filter (fun z => z = u ∨ z = v) = {u} := by
        rw [htail_eq_uv A B1 hB1tail]
        ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hz, h⟩ => h.resolve_right (fun h' => hvA (h' ▸ hz)),
          fun h => ⟨h ▸ huA, Or.inl h⟩⟩
      have hB1trm : trace m B1 = initSet n s ∪ {u} := by rw [htrace_split, hB1trL, hB1uv]
      have hge := lemma_A hkn h2k hunif hinter hdet
        (hB1trm ▸ Finset.mem_image_of_mem (trace m) hB1F)
        (hB₀trm ▸ Finset.mem_image_of_mem (trace m) hB₀F)
      have hint_sub : (initSet n s ∪ {u}) ∩ (E₀_L ∪ {u, v}) ⊆ (initSet n s ∩ E₀_L) ∪ {u} := by
        intro z hz
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, initSet, E₀_L, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases hz with ⟨hz1 | hz1, hz2 | hz2 | hz2⟩
        · exact Or.inl ⟨hz1, hz2⟩
        · exact Or.inr hz2
        · subst hz2; omega
        · exact Or.inr hz1
        · exact Or.inr hz1
        · exact Or.inr hz1
      have hle1 : ((initSet n s ∪ {u}) ∩ (E₀_L ∪ {u, v})).card ≤ (initSet n s ∩ E₀_L).card + 1 :=
        (Finset.card_le_card hint_sub).trans (Finset.card_union_le _ _)
      have hle2 := card_inter_intervals n L s s₀ hLn hs_L hs0_L
      dsimp only [initSet, E₀_L] at hge hle1
      omega
    · have huv_card : (A.filter (fun x => x = u ∨ x = v)).card = 1 := by
        have heq : A.filter (fun x => x = u ∨ x = v) = {v} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxA, rfl | rfl⟩
            · exact False.elim (huA hxA)
            · rfl
          · rintro rfl; exact ⟨hvA, Or.inr rfl⟩
        rw [heq, Finset.card_singleton]
      rw [hcard_m, huv_card]
      by_contra hlt
      push Not at hlt
      obtain ⟨B1, hB1F, hB1trL, hB1tail⟩ := symOn_replace_trace hsym _ A hA (initSet n s)
        (fun z hz => by have := (Finset.mem_filter.mp hz).2; omega)
        (card_initSet (by omega)) rfl
      have hB1uv : B1.filter (fun z => z = u ∨ z = v) = {v} := by
        rw [htail_eq_uv A B1 hB1tail]
        ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hz, h⟩ => h.resolve_left (fun h' => huA (h' ▸ hz)),
          fun h => ⟨h ▸ hvA, Or.inr h⟩⟩
      have hB1trm : trace m B1 = initSet n s ∪ {v} := by rw [htrace_split, hB1trL, hB1uv]
      have hge := lemma_A hkn h2k hunif hinter hdet
        (hB1trm ▸ Finset.mem_image_of_mem (trace m) hB1F)
        (hB₀trm ▸ Finset.mem_image_of_mem (trace m) hB₀F)
      have hint_sub : (initSet n s ∪ {v}) ∩ (E₀_L ∪ {u, v}) ⊆ (initSet n s ∩ E₀_L) ∪ {v} := by
        intro z hz
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, initSet, E₀_L, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases hz with ⟨hz1 | hz1, hz2 | hz2 | hz2⟩
        · exact Or.inl ⟨hz1, hz2⟩
        · subst hz2; omega
        · exact Or.inr hz2
        · exact Or.inr hz1
        · exact Or.inr hz1
        · exact Or.inr hz1
      have hle1 : ((initSet n s ∪ {v}) ∩ (E₀_L ∪ {u, v})).card ≤ (initSet n s ∩ E₀_L).card + 1 :=
        (Finset.card_le_card hint_sub).trans (Finset.card_union_le _ _)
      have hle2 := card_inter_intervals n L s s₀ hLn hs_L hs0_L
      dsimp only [initSet, E₀_L] at hge hle1
      omega
    · have huv_card : (A.filter (fun x => x = u ∨ x = v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hxA; rintro (rfl | rfl)
        · exact huA hxA
        · exact hvA hxA
      rw [hcard_m, huv_card, add_zero]
      by_contra hlt
      push Not at hlt
      obtain ⟨B1, hB1F, hB1trL, hB1tail⟩ := symOn_replace_trace hsym _ A hA (initSet n s)
        (fun z hz => by have := (Finset.mem_filter.mp hz).2; omega)
        (card_initSet (by omega)) rfl
      have hB1uv : B1.filter (fun z => z = u ∨ z = v) = ∅ := by
        rw [htail_eq_uv A B1 hB1tail]
        ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hz, rfl | rfl⟩
        · exact huA hz
        · exact hvA hz
      have hB1trm : trace m B1 = initSet n s := by
        rw [htrace_split, hB1trL, hB1uv, Finset.union_empty]
      have hge := lemma_A hkn h2k hunif hinter hdet
        (hB1trm ▸ Finset.mem_image_of_mem (trace m) hB1F)
        (hB₀trm ▸ Finset.mem_image_of_mem (trace m) hB₀F)
      have hint_eq : initSet n s ∩ (E₀_L ∪ {u, v}) = initSet n s ∩ E₀_L := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, initSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzlt, hzE | rfl | rfl⟩
          · exact ⟨hzlt, hzE⟩
          · simp [u] at hzlt; omega
          · simp [v] at hzlt; omega
        · rintro ⟨hzlt, hzE⟩; exact ⟨hzlt, Or.inl hzE⟩
      rw [hint_eq] at hge
      have hle := card_inter_intervals n L s s₀ hLn hs_L hs0_L
      dsimp only [initSet, E₀_L] at hge
      omega
  · left
    push Not at hex0
    intro A hA
    rw [frankl, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ A, hunif A hA⟩, ?_⟩
    simp only [Nat.reduceSub, one_mul]
    have hL_eq : t + 2 * (r - 1) = L := by omega
    rw [hL_eq]
    change t + (r - 1) ≤ (trace L A).card
    by_contra hlt
    push Not at hlt
    let s := (trace L A).card
    have hs_small : s ≤ t + r - 2 := by omega
    have hs_L : s ≤ L := by
      calc s ≤ (initSet n L).card := Finset.card_le_card (fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩)
        _ = L := card_initSet hLn
    have hnotboth : ¬ (u ∈ A ∧ v ∈ A) := fun ⟨hu, hv⟩ => by
      have := hex0 A hA hu hv; omega
    let E₁ := initSet n s
    let E₂ := Finset.univ.filter (fun x : Fin n => L - s ≤ x.val ∧ x.val < L)
    obtain ⟨B₁, hB₁F, hB₁trL, hB₁tail⟩ := symOn_replace_trace hsym _ A hA E₁
      (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega) (card_initSet (by omega)) rfl
    obtain ⟨B₂, hB₂F, hB₂trL, hB₂tail⟩ := symOn_replace_trace hsym _ A hA E₂
      (fun x hx => (Finset.mem_filter.mp hx).2.2) (card_top_segment n L s hLn hs_L) rfl
    have hB₁uv := htail_eq_uv A B₁ hB₁tail
    have hB₂uv := htail_eq_uv A B₂ hB₂tail
    have huv_le1 : (A.filter (fun x => x = u ∨ x = v)).card ≤ 1 := by
      by_cases hu : u ∈ A
      · have hv : v ∉ A := fun hv => hnotboth ⟨hu, hv⟩
        have heq : A.filter (fun x => x = u ∨ x = v) = {u} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hx, h⟩ => h.resolve_right (fun h' => hv (h' ▸ hx)),
            fun h => ⟨h ▸ hu, Or.inl h⟩⟩
        rw [heq, Finset.card_singleton]
      · by_cases hv : v ∈ A
        · have heq : A.filter (fun x => x = u ∨ x = v) = {v} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨hx, h⟩ => h.resolve_left (fun h' => hu (h' ▸ hx)),
              fun h => ⟨h ▸ hv, Or.inr h⟩⟩
          rw [heq, Finset.card_singleton]
        · have heq : A.filter (fun x => x = u ∨ x = v) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨hx, rfl | rfl⟩ <;> tauto
          rw [heq, Finset.card_empty]; omega
    have hge := lemma_A hkn h2k hunif hinter hdet
      (Finset.mem_image_of_mem _ hB₁F) (Finset.mem_image_of_mem _ hB₂F)
    rw [htrace_split B₁, htrace_split B₂, hB₁trL, hB₂trL, hB₁uv, hB₂uv] at hge
    let U := A.filter (fun x => x = u ∨ x = v)
    have hint_sub : (E₁ ∪ U) ∩ (E₂ ∪ U) ⊆ (E₁ ∩ E₂) ∪ U := by
      intro z hz
      rw [Finset.mem_inter, Finset.mem_union, Finset.mem_union] at hz
      rw [Finset.mem_union, Finset.mem_inter]
      rcases hz with ⟨hz1 | hzU, hz2 | hzU'⟩
      · exact Or.inl ⟨hz1, hz2⟩
      · exact Or.inr hzU'
      · exact Or.inr hzU
      · exact Or.inr hzU
    have hle1 : ((E₁ ∪ U) ∩ (E₂ ∪ U)).card ≤ (E₁ ∩ E₂).card + U.card :=
      (Finset.card_le_card hint_sub).trans (Finset.card_union_le _ _)
    have hle2 := card_inter_intervals n L s s hLn hs_L hs_L
    dsimp only [E₁, E₂, initSet, U] at hge hle1
    omega

private lemma h1_main_case {n k t : ℕ} (ht : 2 ≤ t) (htk : t < k) (hkn : k < n)
    (hd : 2 * k + 2 ≤ n + t)
    (F₀ : Finset (Finset (Fin n))) (hF₀ne : F₀.Nonempty) (hunif₀ : IsUniform k F₀)
    (hinter₀ : IsTInter t F₀) :
    ∃ i : ℕ, t + 2 * i ≤ n ∧ F₀.card ≤ (frankl n k 2 t i).card := by
  obtain ⟨F, hFcard, hFU, hFI, hFLC, hFmax⟩ := exists_max_leftCompressed F₀ hunif₀ hinter₀
  have hFne : F.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hF₀ne) hFcard)
  obtain ⟨r, hrm, hdetF, hineqF⟩ := extent_bound ht htk hkn hd hFne hFU hFI hFLC hFmax
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨0, by omega, ?_⟩
    have hsub : F ⊆ frankl n k 2 t 0 := by
      intro A hA
      rw [frankl, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ A, hFU A hA⟩, ?_⟩
      simp only [mul_zero, add_zero]
      have hge := lemma_A (by omega) (by omega) hFU hFI (by simpa using hdetF)
        (Finset.mem_image_of_mem _ hA) (Finset.mem_image_of_mem _ hA)
      rwa [Finset.inter_self] at hge
    exact le_trans hFcard (Finset.card_le_card hsub)
  · have hr1 : 1 ≤ r := by omega
    let Fstar := dualFam F
    have hFstar_ne : Fstar.Nonempty := hFne.image dualSet
    have hFstar_U : IsUniform (n - k) Fstar := dualFam_uniform hFU
    have hFstar_I : IsTInter (n + t - 2 * k) Fstar := dualFam_tInter (by omega) (by omega) hFU hFI
    have hFstar_LC : IsLeftCompressed Fstar := dualFam_leftCompressed hFLC
    have hFstar_max := dualFam_max (by omega) (by omega) hFmax
    obtain ⟨r', hr'm, hdetFstar, hineqFstar⟩ := extent_bound (n := n) (k := n - k)
      (t := n + t - 2 * k) (by omega) (by omega) (by omega) (by omega)
      hFstar_ne hFstar_U hFstar_I hFstar_LC hFstar_max
    have hD_eq : n + 2 * (n + t - 2 * k) - 2 * (n - k) - 2 = n + 2 * t - 2 * k - 2 := by omega
    have hkt_eq : (n - k) - (n + t - 2 * k) + 1 = k - t + 1 := by omega
    rw [hD_eq, hkt_eq] at hineqFstar
    let D := n + 2 * t - 2 * k - 2
    have hD_pos : 0 < D := by omega
    have hadd : D * (r + r') ≤ D * (k - t + 1) := by
      have hsum_rhs : (t - 1) + (n + t - 2 * k - 1) = D := by omega
      calc D * (r + r') = D * r + D * r' := by ring
        _ ≤ (k - t + 1) * (t - 1) + (k - t + 1) * (n + t - 2 * k - 1) :=
            Nat.add_le_add hineqF hineqFstar
        _ = (k - t + 1) * ((t - 1) + (n + t - 2 * k - 1)) := by ring
        _ = D * (k - t + 1) := by rw [hsum_rhs, mul_comm]
    have hrr' : r + r' ≤ k - t + 1 := Nat.le_of_mul_le_mul_left hadd hD_pos
    let m := t + 2 * r
    let mstar := (n + t - 2 * k) + 2 * r'
    have hmmstar : m + mstar ≤ n + 2 := by omega
    have hsym_n : IsSymOn (n - mstar) F := determinedBy_dual_imp_symOn hr'm hFU hdetFstar
    have hsym_mono : ∀ L₁ L₂ : ℕ, L₁ ≤ L₂ → IsSymOn L₂ F → IsSymOn L₁ F :=
      fun L₁ L₂ hle hS A hA i j hi hj => hS A hA i j (lt_of_lt_of_le hi hle) (lt_of_lt_of_le hj hle)
    by_cases hcase : m ≤ n - mstar
    · have hsym_m : IsSymOn m F := hsym_mono m (n - mstar) hcase hsym_n
      have hsub := sub_frankl_of_symOn_m (by omega) (by omega) (by omega) hrm hFU hFI hdetF hsym_m
      exact ⟨r, hrm, le_trans hFcard (Finset.card_le_card hsub)⟩
    · have hsym_m2 : IsSymOn (m - 2) F := hsym_mono (m - 2) (n - mstar) (by omega) hsym_n
      rcases sub_frankl_of_symOn_m_sub_two ht hr1 (by omega) (by omega) hrm hFU hFI hdetF hFLC hsym_m2
        with hsub1 | hsub2
      · exact ⟨r - 1, by omega, le_trans hFcard (Finset.card_le_card hsub1)⟩
      · exact ⟨r, hrm, le_trans hFcard (Finset.card_le_card hsub2)⟩

end DualityAndFinish

end OMA.Proof_mo_21520_R1_H1

theorem OMA.solution : OMA.R_mo_21520_R1.H1 := by
  intro n k t ht htk hkn h2k F hFne hcard hinter
  have hI := OMA.Proof_mo_21520_R1_H1.multiInter_two_imp_isTInter hinter
  by_cases ht1 : t = 1
  · subst ht1
    exact OMA.Proof_mo_21520_R1_H1.h1_t_eq_one htk hkn h2k F hcard hI
  · have ht2 : 2 ≤ t := by omega
    by_cases hd1 : 2 * k + 1 = n + t
    · exact OMA.Proof_mo_21520_R1_H1.h1_d_eq_one ht htk hkn hd1 F hcard hI
    · have hd2 : 2 * k + 2 ≤ n + t := by omega
      exact OMA.Proof_mo_21520_R1_H1.h1_main_case ht2 htk hkn hd2 F hFne hcard hI
