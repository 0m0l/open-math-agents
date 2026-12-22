import OMAReductions.R_Erdos107_erdos_107_R2

/-!
Toth-Valtr projective radial fan reduction for Erdos Problem 107 (R2.H2).

Given 2^(n - 2) + 1 points in the plane in x-injective general position, let p0 be the
leftmost point and map the remaining 2^(n - 2) points by
  phi(p) = ((p.2 - p0.2) / (p.1 - p0.1), -1 / (p.1 - p0.1)),
then order the image by first coordinate into a strictly x-increasing sequence
P : Fin (2^(n - 2)) -> R x R. The n = 4 case (five points) is discharged outright; for
n >= 5, any (n - 1)-cap upgrades with p0 to an n-point convex configuration, any n-cup
pulls back directly, and the indexed Erdos-Szekeres cup-cap hypothesis H1 saturates every
(choose (n - 2) 2 + 1)-subset before invoking the cap-free core H2.
-/

namespace OMA.R_Erdos107_erdos_107_R2_H2_R1

open Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ r s : ℕ, ∀ P : Fin ((r + s).choose r + 1) → ℝ × ℝ,
    StrictMono (fun i => (P i).1) →
    (∀ i j k : Fin ((r + s).choose r + 1), i < j → j < k →
      ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0) →
    (∃ C : Finset (Fin ((r + s).choose r + 1)), C.card = r + 2 ∧
      ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
        0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)) ∨
    (∃ D : Finset (Fin ((r + s).choose r + 1)), D.card = s + 2 ∧
      ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
        ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0)

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ P : Fin (2 ^ (n - 2)) → ℝ × ℝ,
    StrictMono (fun i => (P i).1) →
    (∀ i j k : Fin (2 ^ (n - 2)), i < j → j < k →
      ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0) →
    (¬ ∃ D : Finset (Fin (2 ^ (n - 2))), D.card = n - 1 ∧
      ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
        ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0) →
    (¬ ∃ C : Finset (Fin (2 ^ (n - 2))), C.card = n ∧
      ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
        0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)) →
    (∀ A : Finset (Fin (2 ^ (n - 2))), A.card = (n - 2).choose 2 + 1 →
      (∃ C ⊆ A, C.card = 4 ∧
        ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
          0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)) ∨
      (∃ D ⊆ A, D.card = n - 2 ∧
        ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
          ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0)) →
    ∃ S : Finset (Fin (2 ^ (n - 2))), S.card = n ∧ ∀ j ∈ S,
      ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧
            ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧
            0 < ((P j).1 - (P a).1) * ((P c).2 - (P j).2) - ((P j).2 - (P a).2) * ((P c).1 - (P j).1)))

section

private lemma finite_image_pullback {α β : Type*} [DecidableEq β] (L : α → β) (X : Finset α)
    (Z : Finset β) (hZ : Z ⊆ X.image L) (hL : Set.InjOn L (X : Set α)) :
    ∃ Y ⊆ X, Y.image L = Z ∧ Y.card = Z.card := by
  classical
  let Y := X.filter fun y => L y ∈ Z
  have hYX : Y ⊆ X := Finset.filter_subset _ _
  have hYZ : Y.image L = Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hy).2
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hZ hz)
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hz⟩, rfl⟩
  exact ⟨Y, hYX, hYZ, by rw [← hYZ, Finset.card_image_of_injOn (hL.mono hYX)]⟩

private lemma orient_ne_of_distinct (X : Finset (ℝ × ℝ))
    (hinj : Set.InjOn Prod.fst (X : Set (ℝ × ℝ)))
    (hnz : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0)
    {a b c : ℝ × ℝ} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0 := by
  have habx : a.1 ≠ b.1 := fun h => hab (hinj ha hb h)
  have hbcx : b.1 ≠ c.1 := fun h => hbc (hinj hb hc h)
  have hacx : a.1 ≠ c.1 := fun h => hac (hinj ha hc h)
  intro he
  rcases lt_or_gt_of_ne habx with h1 | h1
  · rcases lt_or_gt_of_ne hbcx with h2 | h2
    · exact hnz a ha b hb c hc h1 h2 he
    rcases lt_or_gt_of_ne hacx with h3 | h3
    · exact hnz a ha c hc b hb h3 h2 (by linarith only [he])
    · exact hnz c hc a ha b hb h3 h1 (by linarith only [he])
  · rcases lt_or_gt_of_ne hacx with h3 | h3
    · exact hnz b hb a ha c hc h1 h3 (by linarith only [he])
    rcases lt_or_gt_of_ne hbcx with h2 | h2
    · exact hnz b hb c hc a ha h2 h3 (by linarith only [he])
    · exact hnz c hc b hb a ha h2 h1 (by linarith only [he])

private lemma radial_fst_injOn (X : Finset (ℝ × ℝ))
    (hinj : Set.InjOn Prod.fst (X : Set (ℝ × ℝ)))
    (hnz : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0)
    (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ X) (hpos : ∀ p ∈ X.erase p₀, 0 < p.1 - p₀.1) :
    Set.InjOn (fun p : ℝ × ℝ => (p.2 - p₀.2) / (p.1 - p₀.1)) ((X.erase p₀ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  intro p hp q hq he
  by_contra hpq
  have hpX : p ∈ X := Finset.mem_of_mem_erase hp
  have hqX : q ∈ X := Finset.mem_of_mem_erase hq
  have hp₀p : p₀ ≠ p := (Finset.mem_erase.mp hp).1.symm
  have hp₀q : p₀ ≠ q := (Finset.mem_erase.mp hq).1.symm
  have hcross : (p.2 - p₀.2) * (q.1 - p₀.1) = (q.2 - p₀.2) * (p.1 - p₀.1) := by
    have h := he
    rw [div_eq_div_iff (hpos p hp).ne' (hpos q hq).ne'] at h
    exact h
  exact orient_ne_of_distinct X hinj hnz hp₀ hpX hqX hp₀p hpq hp₀q (by linarith only [hcross])

private lemma radial_orient_identity (p₀ a b c : ℝ × ℝ)
    (ha : a.1 - p₀.1 ≠ 0) (hb : b.1 - p₀.1 ≠ 0) (hc : c.1 - p₀.1 ≠ 0) :
    let φ : ℝ × ℝ → ℝ × ℝ := fun p => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1))
    (a.1 - p₀.1) * (b.1 - p₀.1) * (c.1 - p₀.1) *
      (((φ b).1 - (φ a).1) * ((φ c).2 - (φ b).2) - ((φ b).2 - (φ a).2) * ((φ c).1 - (φ b).1)) =
      - ((b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)) := by
  dsimp only
  field_simp
  ring

private lemma radial_orient_ne (X : Finset (ℝ × ℝ))
    (hinj : Set.InjOn Prod.fst (X : Set (ℝ × ℝ)))
    (hnz : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0)
    (p₀ : ℝ × ℝ) (hpos : ∀ p ∈ X.erase p₀, 0 < p.1 - p₀.1) :
    let φ : ℝ × ℝ → ℝ × ℝ := fun p => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1))
    let Q := (X.erase p₀).image φ
    ∀ u ∈ Q, ∀ v ∈ Q, ∀ w ∈ Q, u.1 < v.1 → v.1 < w.1 →
      (v.1 - u.1) * (w.2 - v.2) - (v.2 - u.2) * (w.1 - v.1) ≠ 0 := by
  intro φ Q u hu v hv w hw huv hvw he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
  have hab : a ≠ b := fun h => huv.ne (congrArg (fun p => (φ p).1) h)
  have hbc : b ≠ c := fun h => hvw.ne (congrArg (fun p => (φ p).1) h)
  have hac : a ≠ c := fun h => (huv.trans hvw).ne (congrArg (fun p => (φ p).1) h)
  have hid := radial_orient_identity p₀ a b c (hpos a ha).ne' (hpos b hb).ne' (hpos c hc).ne'
  dsimp only at hid
  rw [he, mul_zero] at hid
  exact orient_ne_of_distinct X hinj hnz (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)
    (Finset.mem_of_mem_erase hc) hab hbc hac (by linarith only [hid])

private lemma weights_of_opposite_chords (Y : Finset (ℝ × ℝ)) {b p q a c : ℝ × ℝ}
    (hp : p ∈ Y) (hq : q ∈ Y) (ha : a ∈ Y) (hc : c ∈ Y)
    (hpb : p.1 < b.1) (hbq : b.1 < q.1) (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hneg : (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0)
    (hpos : 0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)) :
    ∃ w : ℝ × ℝ → ℝ, (∀ r ∈ Y.erase b, 0 ≤ w r) ∧ (∑ r ∈ Y.erase b, w r = 1) ∧
      (∑ r ∈ Y.erase b, w r * r.1 = b.1) ∧ (∑ r ∈ Y.erase b, w r * r.2 = b.2) := by
  classical
  have hqp : 0 < q.1 - p.1 := by linarith
  have hca : 0 < c.1 - a.1 := by linarith
  let t₁ : ℝ := (b.1 - p.1) / (q.1 - p.1)
  let t₂ : ℝ := (b.1 - a.1) / (c.1 - a.1)
  have ht₁0 : 0 ≤ t₁ := div_nonneg (by linarith) hqp.le
  have ht₁1 : t₁ ≤ 1 := (div_le_iff₀ hqp).mpr (by linarith)
  have ht₂0 : 0 ≤ t₂ := div_nonneg (by linarith) hca.le
  have ht₂1 : t₂ ≤ 1 := (div_le_iff₀ hca).mpr (by linarith)
  have ht₁eq : t₁ * (q.1 - p.1) = b.1 - p.1 := div_mul_cancel₀ _ hqp.ne'
  have ht₂eq : t₂ * (c.1 - a.1) = b.1 - a.1 := div_mul_cancel₀ _ hca.ne'
  let u₂ : ℝ := (1 - t₁) * p.2 + t₁ * q.2
  let v₂ : ℝ := (1 - t₂) * a.2 + t₂ * c.2
  have hu₂ : u₂ < b.2 := by
    have hmul : (q.1 - p.1) * (u₂ - b.2) = (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) := by
      dsimp [u₂]; linear_combination (q.2 - p.2) * ht₁eq
    nlinarith only [hqp, hneg, hmul]
  have hv₂ : b.2 < v₂ := by
    have hmul : (c.1 - a.1) * (v₂ - b.2) = (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) := by
      dsimp [v₂]; linear_combination (c.2 - a.2) * ht₂eq
    nlinarith only [hca, hpos, hmul]
  have hvu : 0 < v₂ - u₂ := by linarith
  let s : ℝ := (b.2 - u₂) / (v₂ - u₂)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hvu.le
  have hs1 : s ≤ 1 := (div_le_iff₀ hvu).mpr (by linarith)
  have hseq : s * (v₂ - u₂) = b.2 - u₂ := div_mul_cancel₀ _ hvu.ne'
  let w : ℝ × ℝ → ℝ := fun r =>
    (if r = p then (1 - s) * (1 - t₁) else 0) + (if r = q then (1 - s) * t₁ else 0) +
    (if r = a then s * (1 - t₂) else 0) + (if r = c then s * t₂ else 0)
  have hp' : p ∈ Y.erase b := Finset.mem_erase.mpr ⟨fun h => hpb.ne (congrArg Prod.fst h), hp⟩
  have hq' : q ∈ Y.erase b := Finset.mem_erase.mpr ⟨fun h => hbq.ne' (congrArg Prod.fst h), hq⟩
  have ha' : a ∈ Y.erase b := Finset.mem_erase.mpr ⟨fun h => hab.ne (congrArg Prod.fst h), ha⟩
  have hc' : c ∈ Y.erase b := Finset.mem_erase.mpr ⟨fun h => hbc.ne' (congrArg Prod.fst h), hc⟩
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro r _
    dsimp [w]
    have h1 : 0 ≤ (if r = p then (1 - s) * (1 - t₁) else 0) := by split_ifs <;> nlinarith
    have h2 : 0 ≤ (if r = q then (1 - s) * t₁ else 0) := by split_ifs <;> nlinarith
    have h3 : 0 ≤ (if r = a then s * (1 - t₂) else 0) := by split_ifs <;> nlinarith
    have h4 : 0 ≤ (if r = c then s * t₂ else 0) := by split_ifs <;> nlinarith
    linarith
  · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', hp', hq', ha', hc', ↓reduceIte]
    ring
  · have hmul_sum : ∀ f : ℝ × ℝ → ℝ,
        ∑ r ∈ Y.erase b, w r * f r =
          (1 - s) * ((1 - t₁) * f p + t₁ * f q) + s * ((1 - t₂) * f a + t₂ * f c) := by
      intro f
      simp only [w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        hp', hq', ha', hc', ↓reduceIte]
      ring
    rw [hmul_sum Prod.fst]
    have hx1 : (1 - t₁) * p.1 + t₁ * q.1 = b.1 := by linarith only [ht₁eq]
    have hx2 : (1 - t₂) * a.1 + t₂ * c.1 = b.1 := by linarith only [ht₂eq]
    rw [hx1, hx2]; ring
  · have hmul_sum : ∀ f : ℝ × ℝ → ℝ,
        ∑ r ∈ Y.erase b, w r * f r =
          (1 - s) * ((1 - t₁) * f p + t₁ * f q) + s * ((1 - t₂) * f a + t₂ * f c) := by
      intro f
      simp only [w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        hp', hq', ha', hc', ↓reduceIte]
      ring
    rw [hmul_sum Prod.snd]
    change (1 - s) * u₂ + s * v₂ = b.2
    linarith only [hseq]

private lemma double_sum_pos {α β : Type*} (L : Finset α) (R : Finset β) (f : α → β → ℝ)
    (hnn : ∀ a ∈ L, ∀ c ∈ R, 0 ≤ f a c) {a₀ : α} {c₀ : β} (ha₀ : a₀ ∈ L) (hc₀ : c₀ ∈ R)
    (hpos : 0 < f a₀ c₀) : 0 < ∑ a ∈ L, ∑ c ∈ R, f a c :=
  Finset.sum_pos' (fun a ha => Finset.sum_nonneg fun c hc => hnn a ha c hc)
    ⟨a₀, ha₀, Finset.sum_pos' (fun c hc => hnn a₀ ha₀ c hc) ⟨c₀, hc₀, hpos⟩⟩

private lemma weighted_double_sum_identity (Y : Finset (ℝ × ℝ))
    (hinj : Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)))
    (u : ℝ × ℝ) (hu : u ∈ Y) (lam : ℝ × ℝ → ℝ)
    (h0 : ∀ v ∈ Y.erase u, 0 ≤ lam v)
    (h1 : ∑ v ∈ Y.erase u, lam v = 1)
    (hx : ∑ v ∈ Y.erase u, lam v * v.1 = u.1) :
    let F := Y.erase u
    let L := F.filter (fun v => v.1 < u.1)
    let R := F.filter (fun v => u.1 < v.1)
    let M := ∑ a ∈ L, lam a * (u.1 - a.1)
    0 < M ∧ (∃ a₀ ∈ L, 0 < lam a₀) ∧ (∃ c₀ ∈ R, 0 < lam c₀) ∧
      ∑ a ∈ L, ∑ c ∈ R,
        lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1)) =
        M * ((∑ v ∈ F, lam v * v.2) - u.2) := by
  intro F L R M
  have hdisj : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hunion : L ∪ R = F := by
    ext v
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hne : v.1 ≠ u.1 := fun he => (Finset.mem_erase.mp hv).1 (hinj (Finset.mem_of_mem_erase hv) hu he)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, hgt⟩
  have hpart (g : ℝ × ℝ → ℝ) : ∑ v ∈ F, g v = (∑ a ∈ L, g a) + ∑ c ∈ R, g c := by
    rw [← hunion, Finset.sum_union hdisj]
  have hM_eq : ∑ c ∈ R, lam c * (c.1 - u.1) = M := by
    have h1' : ∑ v ∈ F, lam v * (v.1 - u.1) = 0 := by
      calc ∑ v ∈ F, lam v * (v.1 - u.1)
          = (∑ v ∈ F, lam v * v.1) - (∑ v ∈ F, lam v) * u.1 := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 0 := by rw [hx, h1]; ring
    rw [hpart (fun v => lam v * (v.1 - u.1))] at h1'
    have hneg : ∑ a ∈ L, lam a * (a.1 - u.1) = -M := by
      dsimp [M]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith only [h1', hneg]
  have hM_pos : 0 < M := by
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun a ha =>
      mul_nonneg (h0 a (Finset.mem_filter.mp ha).1) (sub_nonneg.mpr (Finset.mem_filter.mp ha).2.le)
    refine lt_of_le_of_ne hM0 fun hMz => ?_
    have hL0 : ∀ a ∈ L, lam a = 0 := fun a ha => by
      have ht := (Finset.sum_eq_zero_iff_of_nonneg fun b hb =>
        mul_nonneg (h0 b (Finset.mem_filter.mp hb).1)
          (sub_nonneg.mpr (Finset.mem_filter.mp hb).2.le)).mp hMz.symm a ha
      exact (mul_eq_zero.mp ht).resolve_right (sub_pos.mpr (Finset.mem_filter.mp ha).2).ne'
    have hR0 : ∀ c ∈ R, lam c = 0 := fun c hc => by
      have ht := (Finset.sum_eq_zero_iff_of_nonneg fun d hd =>
        mul_nonneg (h0 d (Finset.mem_filter.mp hd).1)
          (sub_nonneg.mpr (Finset.mem_filter.mp hd).2.le)).mp (hM_eq.trans hMz.symm) c hc
      exact (mul_eq_zero.mp ht).resolve_right (sub_pos.mpr (Finset.mem_filter.mp hc).2).ne'
    have hsum0 : ∑ v ∈ F, lam v = 0 := by
      rw [hpart lam, Finset.sum_eq_zero hL0, Finset.sum_eq_zero hR0, add_zero]
    linarith only [h1, hsum0]
  have ha0 : ∃ a₀ ∈ L, 0 < lam a₀ := by
    by_contra! hle
    have hMle : M ≤ 0 := Finset.sum_nonpos fun a ha =>
      mul_nonpos_of_nonpos_of_nonneg (hle a ha) (sub_nonneg.mpr (Finset.mem_filter.mp ha).2.le)
    linarith only [hM_pos, hMle]
  have hc0 : ∃ c₀ ∈ R, 0 < lam c₀ := by
    by_contra! hle
    have hMle : M ≤ 0 := by
      rw [← hM_eq]
      exact Finset.sum_nonpos fun c hc =>
        mul_nonpos_of_nonpos_of_nonneg (hle c hc) (sub_nonneg.mpr (Finset.mem_filter.mp hc).2.le)
    linarith only [hM_pos, hMle]
  refine ⟨hM_pos, ha0, hc0, ?_⟩
  have hN_eq : (∑ c ∈ R, lam c * (c.2 - u.2)) - (∑ a ∈ L, lam a * (u.2 - a.2)) =
      (∑ v ∈ F, lam v * v.2) - u.2 := by
    have h2 : (∑ v ∈ F, lam v * v.2) - u.2 = ∑ v ∈ F, lam v * (v.2 - u.2) := by
      calc (∑ v ∈ F, lam v * v.2) - u.2
          = (∑ v ∈ F, lam v * v.2) - (∑ v ∈ F, lam v) * u.2 := by rw [h1, one_mul]
        _ = ∑ v ∈ F, lam v * (v.2 - u.2) := by simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h2, hpart (fun v => lam v * (v.2 - u.2))]
    have hneg : ∑ a ∈ L, lam a * (a.2 - u.2) = - ∑ a ∈ L, lam a * (u.2 - a.2) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith only [hneg]
  calc ∑ a ∈ L, ∑ c ∈ R,
        lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1))
      = ∑ a ∈ L, ∑ c ∈ R,
          ((lam a * (u.1 - a.1)) * (lam c * (c.2 - u.2)) -
           (lam a * (u.2 - a.2)) * (lam c * (c.1 - u.1))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = M * (∑ c ∈ R, lam c * (c.2 - u.2)) -
        (∑ a ∈ L, lam a * (u.2 - a.2)) * (∑ c ∈ R, lam c * (c.1 - u.1)) := by
          dsimp [M]; simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = M * ((∑ c ∈ R, lam c * (c.2 - u.2)) - (∑ a ∈ L, lam a * (u.2 - a.2))) := by
          rw [hM_eq]; ring
    _ = M * ((∑ v ∈ F, lam v * v.2) - u.2) := by rw [hN_eq]

private lemma no_opposite_chords_hull_impossible (Y : Finset (ℝ × ℝ))
    (hinj : Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)))
    (hnz : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0)
    (hno : ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))))
    (u : ℝ × ℝ) (hu : u ∈ Y) (lam : ℝ × ℝ → ℝ)
    (h0 : ∀ v ∈ Y.erase u, 0 ≤ lam v)
    (h1 : ∑ v ∈ Y.erase u, lam v = 1)
    (hx : ∑ v ∈ Y.erase u, lam v * v.1 = u.1)
    (hy : ∑ v ∈ Y.erase u, lam v * v.2 = u.2) : False := by
  obtain ⟨_, ⟨a₀, ha₀, hla₀⟩, ⟨c₀, hc₀, hlc₀⟩, hsum⟩ :=
    weighted_double_sum_identity Y hinj u hu lam h0 h1 hx
  rw [hy, sub_self, mul_zero] at hsum
  let F := Y.erase u
  let L := F.filter (fun v => v.1 < u.1)
  let R := F.filter (fun v => u.1 < v.1)
  rcases not_and_or.mp (hno u hu) with hnocap | hnocup
  · have hpos : ∀ a ∈ L, ∀ c ∈ R,
        0 < (u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1) := fun a ha c hc => by
      have ha' := Finset.mem_filter.mp ha; have hc' := Finset.mem_filter.mp hc
      refine lt_of_le_of_ne ?_ (hnz a (Finset.mem_of_mem_erase ha'.1) u hu c
        (Finset.mem_of_mem_erase hc'.1) ha'.2 hc'.2).symm
      by_contra! hlt
      exact hnocap ⟨a, Finset.mem_of_mem_erase ha'.1, c, Finset.mem_of_mem_erase hc'.1, ha'.2, hc'.2, hlt⟩
    have hgt := double_sum_pos L R
      (fun a c => lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1)))
      (fun a ha c hc => mul_nonneg (mul_nonneg (h0 a (Finset.mem_filter.mp ha).1)
        (h0 c (Finset.mem_filter.mp hc).1)) (hpos a ha c hc).le)
      ha₀ hc₀ (mul_pos (mul_pos hla₀ hlc₀) (hpos a₀ ha₀ c₀ hc₀))
    linarith only [hsum, hgt]
  · have hneg : ∀ a ∈ L, ∀ c ∈ R,
        (u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1) < 0 := fun a ha c hc => by
      have ha' := Finset.mem_filter.mp ha; have hc' := Finset.mem_filter.mp hc
      refine lt_of_le_of_ne ?_ (hnz a (Finset.mem_of_mem_erase ha'.1) u hu c
        (Finset.mem_of_mem_erase hc'.1) ha'.2 hc'.2)
      by_contra! hgt
      exact hnocup ⟨a, Finset.mem_of_mem_erase ha'.1, c, Finset.mem_of_mem_erase hc'.1, ha'.2, hc'.2, hgt⟩
    have hgt := double_sum_pos L R
      (fun a c => -(lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1))))
      (fun a ha c hc => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (h0 a (Finset.mem_filter.mp ha).1) (h0 c (Finset.mem_filter.mp hc).1))
        (hneg a ha c hc).le))
      ha₀ hc₀ (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hla₀ hlc₀) (hneg a₀ ha₀ c₀ hc₀)))
    simp only [Finset.sum_neg_distrib] at hgt
    linarith only [hsum, hgt]

private lemma cap_hull_snd_lt (D : Finset (ℝ × ℝ))
    (hinj : Set.InjOn Prod.fst (D : Set (ℝ × ℝ)))
    (hcap : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0)
    (u : ℝ × ℝ) (hu : u ∈ D) (lam : ℝ × ℝ → ℝ)
    (h0 : ∀ v ∈ D.erase u, 0 ≤ lam v)
    (h1 : ∑ v ∈ D.erase u, lam v = 1)
    (hx : ∑ v ∈ D.erase u, lam v * v.1 = u.1) :
    ∑ v ∈ D.erase u, lam v * v.2 < u.2 := by
  obtain ⟨hM_pos, ⟨a₀, ha₀, hla₀⟩, ⟨c₀, hc₀, hlc₀⟩, hsum⟩ :=
    weighted_double_sum_identity D hinj u hu lam h0 h1 hx
  let F := D.erase u
  let L := F.filter (fun v => v.1 < u.1)
  let R := F.filter (fun v => u.1 < v.1)
  have hneg : ∀ a ∈ L, ∀ c ∈ R,
      (u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1) < 0 := fun a ha c hc =>
    hcap a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1) u hu
      c (Finset.mem_of_mem_erase (Finset.mem_filter.mp hc).1)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2
  have hgt := double_sum_pos L R
    (fun a c => -(lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1))))
    (fun a ha c hc => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (h0 a (Finset.mem_filter.mp ha).1) (h0 c (Finset.mem_filter.mp hc).1))
      (hneg a ha c hc).le))
    ha₀ hc₀ (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hla₀ hlc₀) (hneg a₀ ha₀ c₀ hc₀)))
  simp only [Finset.sum_neg_distrib] at hgt
  nlinarith only [hM_pos, hsum, hgt]

private lemma projective_weight_transfer (p₀ b : ℝ × ℝ)
    (T Z : Finset (ℝ × ℝ))
    (hpos : ∀ q ∈ T, 0 < q.1 - p₀.1) (hxb : 0 < b.1 - p₀.1)
    (hZ : Z = T.image (fun p : ℝ × ℝ => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1))))
    (w : ℝ × ℝ → ℝ) (hw0 : ∀ q ∈ T, 0 ≤ w q)
    (hsumx : ∑ q ∈ T, w q * (q.1 - p₀.1) = b.1 - p₀.1)
    (hsumy : ∑ q ∈ T, w q * (q.2 - p₀.2) = b.2 - p₀.2) :
    let φ : ℝ × ℝ → ℝ × ℝ := fun p => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1))
    let lam : ℝ × ℝ → ℝ := fun v =>
      ∑ q ∈ T, if φ q = v then w q * (q.1 - p₀.1) / (b.1 - p₀.1) else 0
    (∀ v ∈ Z, 0 ≤ lam v) ∧ (∑ v ∈ Z, lam v = 1) ∧
      (∑ v ∈ Z, lam v * v.1 = (φ b).1) ∧
      (∑ v ∈ Z, lam v * v.2 = -(∑ q ∈ T, w q) / (b.1 - p₀.1)) := by
  intro φ lam
  have hmem : ∀ q ∈ T, φ q ∈ Z := fun q hq => hZ ▸ Finset.mem_image_of_mem φ hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v _
    exact Finset.sum_nonneg fun q hq => by
      split_ifs
      · exact div_nonneg (mul_nonneg (hw0 q hq) (hpos q hq).le) hxb.le
      · exact le_rfl
  · calc ∑ v ∈ Z, lam v
        = ∑ q ∈ T, ∑ v ∈ Z, (if φ q = v then w q * (q.1 - p₀.1) / (b.1 - p₀.1) else 0) := Finset.sum_comm
      _ = ∑ q ∈ T, w q * (q.1 - p₀.1) / (b.1 - p₀.1) :=
          Finset.sum_congr rfl fun q hq => by simp [hmem q hq]
      _ = (∑ q ∈ T, w q * (q.1 - p₀.1)) / (b.1 - p₀.1) := (Finset.sum_div ..).symm
      _ = 1 := by rw [hsumx, div_self hxb.ne']
  · calc ∑ v ∈ Z, lam v * v.1
        = ∑ v ∈ Z, ∑ q ∈ T, (if φ q = v then w q * (q.1 - p₀.1) / (b.1 - p₀.1) else 0) * v.1 :=
          Finset.sum_congr rfl fun v _ => Finset.sum_mul ..
      _ = ∑ q ∈ T, ∑ v ∈ Z, (if φ q = v then w q * (q.1 - p₀.1) / (b.1 - p₀.1) * v.1 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      _ = ∑ q ∈ T, w q * (q.1 - p₀.1) / (b.1 - p₀.1) * (φ q).1 :=
          Finset.sum_congr rfl fun q hq => by simp [hmem q hq]
      _ = ∑ q ∈ T, w q * (q.2 - p₀.2) / (b.1 - p₀.1) :=
          Finset.sum_congr rfl fun q hq => by
            have hxq := (hpos q hq).ne'; dsimp [φ]; field_simp [hxq, hxb.ne']
      _ = (∑ q ∈ T, w q * (q.2 - p₀.2)) / (b.1 - p₀.1) := (Finset.sum_div ..).symm
      _ = (φ b).1 := by rw [hsumy]
  · calc ∑ v ∈ Z, lam v * v.2
        = ∑ v ∈ Z, ∑ q ∈ T, (if φ q = v then w q * (q.1 - p₀.1) / (b.1 - p₀.1) else 0) * v.2 :=
          Finset.sum_congr rfl fun v _ => Finset.sum_mul ..
      _ = ∑ q ∈ T, ∑ v ∈ Z, (if φ q = v then w q * (q.1 - p₀.1) / (b.1 - p₀.1) * v.2 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      _ = ∑ q ∈ T, w q * (q.1 - p₀.1) / (b.1 - p₀.1) * (φ q).2 :=
          Finset.sum_congr rfl fun q hq => by simp [hmem q hq]
      _ = ∑ q ∈ T, -w q / (b.1 - p₀.1) :=
          Finset.sum_congr rfl fun q hq => by
            have hxq := (hpos q hq).ne'; dsimp [φ]; field_simp [hxq, hxb.ne']
      _ = -(∑ q ∈ T, w q) / (b.1 - p₀.1) := by
          rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]

private lemma pullback_no_opposite_chords (X : Finset (ℝ × ℝ)) (p₀ : ℝ × ℝ)
    (hpos : ∀ p ∈ X.erase p₀, 0 < p.1 - p₀.1)
    (hφ_inj : Set.InjOn (fun p : ℝ × ℝ => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1)))
      ((X.erase p₀ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))
    (Z : Finset (ℝ × ℝ))
    (hZQ : Z ⊆ (X.erase p₀).image (fun p : ℝ × ℝ => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1))))
    (hZ_inj : Set.InjOn Prod.fst (Z : Set (ℝ × ℝ)))
    (hZ_nz : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0)
    (hZ_no : ∀ b ∈ Z,
      ¬ ((∃ p ∈ Z, ∃ q ∈ Z, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Z, ∃ c ∈ Z, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)))) :
    ∃ Y ⊆ X, Y.card = Z.card ∧ ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1))
  obtain ⟨Y, hYX', hYZ, hYcard⟩ := finite_image_pullback φ (X.erase p₀) Z hZQ hφ_inj
  refine ⟨Y, fun q hq => Finset.mem_of_mem_erase (hYX' hq), hYcard, ?_⟩
  rintro b hb ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, ⟨a, ha, c, hc, hab, hbc, hpos'⟩⟩
  obtain ⟨w, hw0, hw1, hwx, hwy⟩ :=
    weights_of_opposite_chords Y hp hq ha hc hpb hbq hab hbc hneg hpos'
  have hsumx : ∑ r ∈ Y.erase b, w r * (r.1 - p₀.1) = b.1 - p₀.1 := by
    calc ∑ r ∈ Y.erase b, w r * (r.1 - p₀.1)
        = (∑ r ∈ Y.erase b, w r * r.1) - (∑ r ∈ Y.erase b, w r) * p₀.1 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = b.1 - p₀.1 := by rw [hwx, hw1, one_mul]
  have hsumy : ∑ r ∈ Y.erase b, w r * (r.2 - p₀.2) = b.2 - p₀.2 := by
    calc ∑ r ∈ Y.erase b, w r * (r.2 - p₀.2)
        = (∑ r ∈ Y.erase b, w r * r.2) - (∑ r ∈ Y.erase b, w r) * p₀.2 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = b.2 - p₀.2 := by rw [hwy, hw1, one_mul]
  have himg : Z.erase (φ b) = (Y.erase b).image φ := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvne, hvZ⟩ := Finset.mem_erase.mp hv
      rw [← hYZ] at hvZ
      obtain ⟨r, hrY, rfl⟩ := Finset.mem_image.mp hvZ
      exact Finset.mem_image_of_mem φ (Finset.mem_erase.mpr ⟨fun h => hvne (congrArg φ h), hrY⟩)
    · intro hv
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hrne, hrY⟩ := Finset.mem_erase.mp hr
      exact Finset.mem_erase.mpr
        ⟨fun he => hrne (hφ_inj (hYX' hrY) (hYX' hb) he), hYZ ▸ Finset.mem_image_of_mem φ hrY⟩
  obtain ⟨h0, h1, hx', hy'⟩ := projective_weight_transfer p₀ b (Y.erase b) (Z.erase (φ b))
    (fun r hr => hpos r (hYX' (Finset.mem_of_mem_erase hr))) (hpos b (hYX' hb))
    himg w hw0 hsumx hsumy
  rw [hw1] at hy'
  exact no_opposite_chords_hull_impossible Z hZ_inj hZ_nz hZ_no (φ b)
    (hYZ ▸ Finset.mem_image_of_mem φ hb) _ h0 h1 hx' (by simpa [φ] using hy')

private lemma pullback_cap_with_origin (X : Finset (ℝ × ℝ)) (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ X)
    (hpos : ∀ p ∈ X.erase p₀, 0 < p.1 - p₀.1)
    (hφ_inj : Set.InjOn (fun p : ℝ × ℝ => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1)))
      ((X.erase p₀ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))
    (D : Finset (ℝ × ℝ))
    (hDQ : D ⊆ (X.erase p₀).image (fun p : ℝ × ℝ => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1))))
    (hD_inj : Set.InjOn Prod.fst (D : Set (ℝ × ℝ)))
    (hD_cap : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0) :
    ∃ Y ⊆ X, Y.card = D.card + 1 ∧ ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1))
  obtain ⟨Y₀, hY₀X', hY₀D, hY₀card⟩ := finite_image_pullback φ (X.erase p₀) D hDQ hφ_inj
  have hp₀_not : p₀ ∉ Y₀ := fun h => (Finset.mem_erase.mp (hY₀X' h)).1 rfl
  refine ⟨insert p₀ Y₀, ?_, by rw [Finset.card_insert_of_notMem hp₀_not, hY₀card], ?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrY₀
    · exact hp₀
    · exact Finset.mem_of_mem_erase (hY₀X' hrY₀)
  · rintro b hb ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, ⟨a, ha, c, hc, hab, hbc, hpos'⟩⟩
    rcases Finset.mem_insert.mp hb with rfl | hbY₀
    · rcases Finset.mem_insert.mp hp with rfl | hpY₀
      · exact lt_irrefl _ hpb
      · linarith only [hpb, hpos p (hY₀X' hpY₀)]
    · obtain ⟨w, hw0, hw1, hwx, hwy⟩ :=
        weights_of_opposite_chords (insert p₀ Y₀) hp hq ha hc hpb hbq hab hbc hneg hpos'
      have hp₀b : p₀ ≠ b := fun h => hp₀_not (h ▸ hbY₀)
      have herase : (insert p₀ Y₀).erase b = insert p₀ (Y₀.erase b) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨by rintro ⟨hrb, rfl | hr⟩; exact Or.inl rfl; exact Or.inr ⟨hrb, hr⟩,
          by rintro (rfl | ⟨hrb, hr⟩); exact ⟨hp₀b, Or.inl rfl⟩; exact ⟨hrb, Or.inr hr⟩⟩
      rw [herase] at hw0 hw1 hwx hwy
      have hp₀_notin : p₀ ∉ Y₀.erase b := fun h => hp₀_not (Finset.mem_of_mem_erase h)
      have hw1' : w p₀ + ∑ r ∈ Y₀.erase b, w r = 1 := by
        simpa only [Finset.sum_insert hp₀_notin] using hw1
      have hwx' : w p₀ * p₀.1 + ∑ r ∈ Y₀.erase b, w r * r.1 = b.1 := by
        simpa only [Finset.sum_insert hp₀_notin] using hwx
      have hwy' : w p₀ * p₀.2 + ∑ r ∈ Y₀.erase b, w r * r.2 = b.2 := by
        simpa only [Finset.sum_insert hp₀_notin] using hwy
      have hsumx : ∑ r ∈ Y₀.erase b, w r * (r.1 - p₀.1) = b.1 - p₀.1 := by
        calc ∑ r ∈ Y₀.erase b, w r * (r.1 - p₀.1)
            = (∑ r ∈ Y₀.erase b, w r * r.1) - (∑ r ∈ Y₀.erase b, w r) * p₀.1 := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = (b.1 - w p₀ * p₀.1) - (1 - w p₀) * p₀.1 := by
                rw [show ∑ r ∈ Y₀.erase b, w r * r.1 = b.1 - w p₀ * p₀.1 by linarith only [hwx'],
                    show ∑ r ∈ Y₀.erase b, w r = 1 - w p₀ by linarith only [hw1']]
          _ = b.1 - p₀.1 := by ring
      have hsumy : ∑ r ∈ Y₀.erase b, w r * (r.2 - p₀.2) = b.2 - p₀.2 := by
        calc ∑ r ∈ Y₀.erase b, w r * (r.2 - p₀.2)
            = (∑ r ∈ Y₀.erase b, w r * r.2) - (∑ r ∈ Y₀.erase b, w r) * p₀.2 := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = (b.2 - w p₀ * p₀.2) - (1 - w p₀) * p₀.2 := by
                rw [show ∑ r ∈ Y₀.erase b, w r * r.2 = b.2 - w p₀ * p₀.2 by linarith only [hwy'],
                    show ∑ r ∈ Y₀.erase b, w r = 1 - w p₀ by linarith only [hw1']]
          _ = b.2 - p₀.2 := by ring
      have himg : D.erase (φ b) = (Y₀.erase b).image φ := by
        ext v
        constructor
        · intro hv
          obtain ⟨hvne, hvD⟩ := Finset.mem_erase.mp hv
          rw [← hY₀D] at hvD
          obtain ⟨r, hrY₀, rfl⟩ := Finset.mem_image.mp hvD
          exact Finset.mem_image_of_mem φ (Finset.mem_erase.mpr ⟨fun h => hvne (congrArg φ h), hrY₀⟩)
        · intro hv
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hrne, hrY₀⟩ := Finset.mem_erase.mp hr
          exact Finset.mem_erase.mpr
            ⟨fun he => hrne (hφ_inj (hY₀X' hrY₀) (hY₀X' hbY₀) he), hY₀D ▸ Finset.mem_image_of_mem φ hrY₀⟩
      obtain ⟨h0, h1, hx', hy'⟩ := projective_weight_transfer p₀ b (Y₀.erase b) (D.erase (φ b))
        (fun r hr => hpos r (hY₀X' (Finset.mem_of_mem_erase hr))) (hpos b (hY₀X' hbY₀))
        himg w (fun r hr => hw0 r (Finset.mem_insert_of_mem hr)) hsumx hsumy
      have hlt := cap_hull_snd_lt D hD_inj hD_cap (φ b) (hY₀D ▸ Finset.mem_image_of_mem φ hbY₀)
        _ h0 h1 hx'
      have hsum_le : ∑ r ∈ Y₀.erase b, w r ≤ 1 := by
        linarith only [hw1', hw0 p₀ (Finset.mem_insert_self p₀ _)]
      have hge : (φ b).2 ≤ -(∑ r ∈ Y₀.erase b, w r) / (b.1 - p₀.1) := by
        dsimp [φ]
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hsum_le (hpos b (hY₀X' hbY₀)).le
      linarith only [hlt, hy', hge]

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R2.H2 := by
  intro h1 h2 n hn X hXcard hXinj hXnz
  have hXne : X.Nonempty := by rw [← Finset.card_pos, hXcard]; exact Nat.succ_pos _
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image X Prod.fst hXne
  have hpos : ∀ p ∈ X.erase p₀, 0 < p.1 - p₀.1 := fun p hp => by
    obtain ⟨hne, hpX⟩ := Finset.mem_erase.mp hp
    have hxne : p.1 ≠ p₀.1 := fun h => hne (hXinj hpX hp₀ h)
    exact sub_pos.mpr (lt_of_le_of_ne (hmin p hpX) hxne.symm)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => ((p.2 - p₀.2) / (p.1 - p₀.1), -1 / (p.1 - p₀.1))
  let X' := X.erase p₀
  let Q := X'.image φ
  have hfst_inj : Set.InjOn (fun p : ℝ × ℝ => (p.2 - p₀.2) / (p.1 - p₀.1)) (X' : Set (ℝ × ℝ)) :=
    radial_fst_injOn X hXinj hXnz p₀ hp₀ hpos
  have hφ_inj : Set.InjOn φ (X' : Set (ℝ × ℝ)) := fun a ha b hb he =>
    hfst_inj ha hb (congrArg Prod.fst he)
  have hQ_inj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) := fun u hu v hv he => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact congrArg φ (hfst_inj ha hb he)
  have hQ_nz : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0 :=
    radial_orient_ne X hXinj hXnz p₀ hpos
  have hQ_card : Q.card = 2 ^ (n - 2) := by
    dsimp [Q, X']
    rw [Finset.card_image_of_injOn hφ_inj, Finset.card_erase_of_mem hp₀, hXcard, Nat.add_sub_cancel]
  let Xs := Q.image Prod.fst
  have hXs_card : Xs.card = 2 ^ (n - 2) := by
    rw [Finset.card_image_of_injOn hQ_inj, hQ_card]
  let e : Fin (2 ^ (n - 2)) ↪o ℝ := Xs.orderEmbOfFin hXs_card
  have hex : ∀ i : Fin (2 ^ (n - 2)), ∃ q ∈ Q, q.1 = e i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem Xs hXs_card i)
  choose P hP_mem hP_fst using hex
  have hP_mono : StrictMono (fun i => (P i).1) := fun i j hij => by
    change (P i).1 < (P j).1
    rw [hP_fst i, hP_fst j]; exact e.strictMono hij
  have hP_inj : Function.Injective P := fun i j he =>
    hP_mono.injective (congrArg Prod.fst he)
  have hP_nz : ∀ i j k : Fin (2 ^ (n - 2)), i < j → j < k →
      ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0 :=
    fun i j k hij hjk => hQ_nz (P i) (hP_mem i) (P j) (hP_mem j) (P k) (hP_mem k)
      (hP_mono hij) (hP_mono hjk)
  have pull_cap : ∀ D : Finset (Fin (2 ^ (n - 2))), D.card = n - 1 →
      (∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
        ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0) →
      ∃ Y ⊆ X, Y.card = n ∧ ∀ b ∈ Y,
        ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
              (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
           (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
              0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))) := by
    intro D hDcard hDcap
    have hDQ : D.image P ⊆ Q := fun u hu => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hP_mem i
    have hDP_cap : ∀ a ∈ D.image P, ∀ b ∈ D.image P, ∀ c ∈ D.image P, a.1 < b.1 → b.1 < c.1 →
        (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0 := by
      intro a ha b hb c hc hab hbc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
      exact hDcap i hi j hj k hk (hP_mono.lt_iff_lt.mp hab) (hP_mono.lt_iff_lt.mp hbc)
    obtain ⟨Y, hYX, hYcard, hYno⟩ :=
      pullback_cap_with_origin X p₀ hp₀ hpos hφ_inj (D.image P) hDQ (hQ_inj.mono hDQ) hDP_cap
    refine ⟨Y, hYX, ?_, hYno⟩
    rw [hYcard, Finset.card_image_of_injective _ hP_inj, hDcard]
    omega
  have pull_no : ∀ S : Finset (Fin (2 ^ (n - 2))), S.card = n →
      (∀ j ∈ S,
        ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧
              ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0) ∧
           (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧
              0 < ((P j).1 - (P a).1) * ((P c).2 - (P j).2) - ((P j).2 - (P a).2) * ((P c).1 - (P j).1)))) →
      ∃ Y ⊆ X, Y.card = n ∧ ∀ b ∈ Y,
        ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
              (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
           (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
              0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))) := by
    intro S hScard hSno
    have hSQ : S.image P ⊆ Q := fun u hu => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hP_mem i
    have hSP_no : ∀ b ∈ S.image P,
        ¬ ((∃ p ∈ S.image P, ∃ q ∈ S.image P, p.1 < b.1 ∧ b.1 < q.1 ∧
              (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
           (∃ a ∈ S.image P, ∃ c ∈ S.image P, a.1 < b.1 ∧ b.1 < c.1 ∧
              0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))) := by
      rintro b hb ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, ⟨a, ha, c, hc, hab, hbc, hpos'⟩⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨ic, hic, rfl⟩ := Finset.mem_image.mp hc
      exact hSno j hj
        ⟨⟨i, hi, k, hk, hP_mono.lt_iff_lt.mp hpb, hP_mono.lt_iff_lt.mp hbq, hneg⟩,
         ⟨ia, hia, ic, hic, hP_mono.lt_iff_lt.mp hab, hP_mono.lt_iff_lt.mp hbc, hpos'⟩⟩
    obtain ⟨Y, hYX, hYcard, hYno⟩ :=
      pullback_no_opposite_chords X p₀ hpos hφ_inj (S.image P) hSQ (hQ_inj.mono hSQ)
        (fun a ha b hb c hc => hQ_nz a (hSQ ha) b (hSQ hb) c (hSQ hc)) hSP_no
    exact ⟨Y, hYX, by rw [hYcard, Finset.card_image_of_injective _ hP_inj, hScard], hYno⟩
  by_cases hn4 : n = 4
  · subst n
    by_cases h012 :
        ((P 1).1 - (P 0).1) * ((P 2).2 - (P 1).2) - ((P 1).2 - (P 0).2) * ((P 2).1 - (P 1).1) < 0
    · refine pull_cap ({0, 1, 2} : Finset (Fin 4)) (by decide) ?_
      intro i hi j hj k hk hij hjk
      have hlt1 : i.val < j.val := hij
      have hlt2 : j.val < k.val := hjk
      have hk2 : k.val ≤ 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> decide
      have hi' : i = 0 := Fin.ext (show i.val = 0 by omega)
      have hj' : j = 1 := Fin.ext (show j.val = 1 by omega)
      have hk' : k = 2 := Fin.ext (show k.val = 2 by omega)
      subst hi' hj' hk'; exact h012
    · by_cases h123 :
          ((P 2).1 - (P 1).1) * ((P 3).2 - (P 2).2) - ((P 2).2 - (P 1).2) * ((P 3).1 - (P 2).1) < 0
      · refine pull_cap ({1, 2, 3} : Finset (Fin 4)) (by decide) ?_
        intro i hi j hj k hk hij hjk
        have hlt1 : i.val < j.val := hij
        have hlt2 : j.val < k.val := hjk
        have hi1 : 1 ≤ i.val := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> decide
        have hk3 : k.val ≤ 3 := by omega
        have hi' : i = 1 := Fin.ext (show i.val = 1 by omega)
        have hj' : j = 2 := Fin.ext (show j.val = 2 by omega)
        have hk' : k = 3 := Fin.ext (show k.val = 3 by omega)
        subst hi' hj' hk'; exact h123
      · have hp012 : 0 < ((P 1).1 - (P 0).1) * ((P 2).2 - (P 1).2) -
            ((P 1).2 - (P 0).2) * ((P 2).1 - (P 1).1) :=
          lt_of_le_of_ne (not_lt.mp h012) (hP_nz 0 1 2 (by decide) (by decide)).symm
        have hp123 : 0 < ((P 2).1 - (P 1).1) * ((P 3).2 - (P 2).2) -
            ((P 2).2 - (P 1).2) * ((P 3).1 - (P 2).1) :=
          lt_of_le_of_ne (not_lt.mp h123) (hP_nz 1 2 3 (by decide) (by decide)).symm
        have hx01 : 0 < (P 1).1 - (P 0).1 := sub_pos.mpr (hP_mono (by decide : (0 : Fin 4) < 1))
        have hx12 : 0 < (P 2).1 - (P 1).1 := sub_pos.mpr (hP_mono (by decide : (1 : Fin 4) < 2))
        have hx23 : 0 < (P 3).1 - (P 2).1 := sub_pos.mpr (hP_mono (by decide : (2 : Fin 4) < 3))
        have hp013 : 0 < ((P 1).1 - (P 0).1) * ((P 3).2 - (P 1).2) -
            ((P 1).2 - (P 0).2) * ((P 3).1 - (P 1).1) := by
          have hid : ((P 2).1 - (P 1).1) *
              (((P 1).1 - (P 0).1) * ((P 3).2 - (P 1).2) - ((P 1).2 - (P 0).2) * ((P 3).1 - (P 1).1)) =
              ((P 3).1 - (P 1).1) *
                (((P 1).1 - (P 0).1) * ((P 2).2 - (P 1).2) - ((P 1).2 - (P 0).2) * ((P 2).1 - (P 1).1)) +
              ((P 1).1 - (P 0).1) *
                (((P 2).1 - (P 1).1) * ((P 3).2 - (P 2).2) - ((P 2).2 - (P 1).2) * ((P 3).1 - (P 2).1)) := by
            ring
          nlinarith only [hx01, hx12, hx23, hp012, hp123, hid]
        have hp023 : 0 < ((P 2).1 - (P 0).1) * ((P 3).2 - (P 2).2) -
            ((P 2).2 - (P 0).2) * ((P 3).1 - (P 2).1) := by
          have hid : ((P 2).1 - (P 1).1) *
              (((P 2).1 - (P 0).1) * ((P 3).2 - (P 2).2) - ((P 2).2 - (P 0).2) * ((P 3).1 - (P 2).1)) =
              ((P 2).1 - (P 0).1) *
                (((P 2).1 - (P 1).1) * ((P 3).2 - (P 2).2) - ((P 2).2 - (P 1).2) * ((P 3).1 - (P 2).1)) +
              ((P 3).1 - (P 2).1) *
                (((P 1).1 - (P 0).1) * ((P 2).2 - (P 1).2) - ((P 1).2 - (P 0).2) * ((P 2).1 - (P 1).1)) := by
            ring
          nlinarith only [hx01, hx12, hx23, hp012, hp123, hid]
        refine pull_no Finset.univ (by decide) ?_
        rintro j _ ⟨⟨i, _, k, _, hij, hjk, hneg⟩, _⟩
        have hlt1 : i.val < j.val := hij
        have hlt2 : j.val < k.val := hjk
        have hk4 : k.val < 4 := k.isLt
        have h0 : (i.val = 0 ∧ j.val = 1 ∧ k.val = 2) ∨ (i.val = 0 ∧ j.val = 1 ∧ k.val = 3) ∨
            (i.val = 0 ∧ j.val = 2 ∧ k.val = 3) ∨ (i.val = 1 ∧ j.val = 2 ∧ k.val = 3) := by omega
        rcases h0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have hi' : i = 0 := Fin.ext h1; have hj' : j = 1 := Fin.ext h2; have hk' : k = 2 := Fin.ext h3
          subst hi' hj' hk'; linarith only [hp012, hneg]
        · have hi' : i = 0 := Fin.ext h1; have hj' : j = 1 := Fin.ext h2; have hk' : k = 3 := Fin.ext h3
          subst hi' hj' hk'; linarith only [hp013, hneg]
        · have hi' : i = 0 := Fin.ext h1; have hj' : j = 2 := Fin.ext h2; have hk' : k = 3 := Fin.ext h3
          subst hi' hj' hk'; linarith only [hp023, hneg]
        · have hi' : i = 1 := Fin.ext h1; have hj' : j = 2 := Fin.ext h2; have hk' : k = 3 := Fin.ext h3
          subst hi' hj' hk'; linarith only [hp123, hneg]
  · have hn5 : 5 ≤ n := by omega
    by_cases hcap : ∃ D : Finset (Fin (2 ^ (n - 2))), D.card = n - 1 ∧
        ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
          ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0
    · obtain ⟨D, hDcard, hDcap⟩ := hcap
      exact pull_cap D hDcard hDcap
    · by_cases hcup : ∃ C : Finset (Fin (2 ^ (n - 2))), C.card = n ∧
          ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
            0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)
      · obtain ⟨C, hCcard, hCcup⟩ := hcup
        refine pull_no C hCcard ?_
        rintro j hj ⟨⟨i, hi, k, hk, hij, hjk, hneg⟩, _⟩
        exact not_lt_of_gt (hCcup i hi j hj k hk hij hjk) hneg
      · have hsat : ∀ A : Finset (Fin (2 ^ (n - 2))), A.card = (n - 2).choose 2 + 1 →
            (∃ C ⊆ A, C.card = 4 ∧
              ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
                0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)) ∨
            (∃ D ⊆ A, D.card = n - 2 ∧
              ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
                ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0) := by
          intro A hAcard
          have hcard' : A.card = (2 + (n - 4)).choose 2 + 1 := by
            rw [show 2 + (n - 4) = n - 2 by omega]; exact hAcard
          let emb : Fin ((2 + (n - 4)).choose 2 + 1) ↪o Fin (2 ^ (n - 2)) := A.orderEmbOfFin hcard'
          rcases h1 2 (n - 4) (fun i => P (emb i)) (hP_mono.comp emb.strictMono)
              (fun i j k hij hjk => hP_nz (emb i) (emb j) (emb k) (emb.strictMono hij) (emb.strictMono hjk)) with
            ⟨C', hC'card, hC'cup⟩ | ⟨D', hD'card, hD'cap⟩
          · left
            refine ⟨C'.image emb, ?_, ?_, ?_⟩
            · intro x hx
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.orderEmbOfFin_mem A hcard' i
            · rw [Finset.card_image_of_injective _ emb.injective, hC'card]
            · intro i hi j hj k hk hij hjk
              obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
              obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
              obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
              exact hC'cup i' hi' j' hj' k' hk' (emb.lt_iff_lt.mp hij) (emb.lt_iff_lt.mp hjk)
          · right
            refine ⟨D'.image emb, ?_, ?_, ?_⟩
            · intro x hx
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.orderEmbOfFin_mem A hcard' i
            · rw [Finset.card_image_of_injective _ emb.injective, hD'card]; omega
            · intro i hi j hj k hk hij hjk
              obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
              obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
              obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
              exact hD'cap i' hi' j' hj' k' hk' (emb.lt_iff_lt.mp hij) (emb.lt_iff_lt.mp hjk)
        obtain ⟨S, hScard, hSno⟩ := h2 n hn5 P hP_mono hP_nz hcap hcup hsat
        exact pull_no S hScard hSno

end

end OMA.R_Erdos107_erdos_107_R2_H2_R1
