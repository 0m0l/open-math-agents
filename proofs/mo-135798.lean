import OMAStatements.S_mo_135798
import Mathlib.Tactic
import Mathlib.Data.Int.Lemmas

open OMA.S_mo_135798

namespace OMA.P_mo_135798

lemma mapSum {G H : AbGroup} (F : AbHom G H) {α : Type} (f : α → G.carrier)
    (L : List α) : F.fn (listSum G f L) = listSum H (fun a => F.fn (f a)) L := by
  induction L with
  | nil => exact F.map_zero
  | cons a L ih => simp only [listSum, F.map_add, ih]

lemma mapEffective {G H : AbGroup} (F : AbHom G H) {α : Type} (f : α → G.carrier)
    (h : ZeroEffectiveIn G f) : ZeroEffectiveIn H (fun a => F.fn (f a)) := by
  obtain ⟨L, hL, hz⟩ := h
  exact ⟨L, hL, (mapSum F f L).symm.trans (hz ▸ F.map_zero)⟩

lemma sumNonneg (S : CycleEquivSystem) (D : S.DivisorClass)
    (hD : ∀ V, 0 ≤ S.interDeg D (classNum S V)) (L : List S.IrrSubvar) :
    0 ≤ S.interDeg D (listSum S.numGroup (classNum S) L) := by
  induction L with
  | nil => simp [listSum, S.interDeg_zero]
  | cons a L ih => simpa only [listSum, S.interDeg_add] using add_nonneg (hD a) ih

lemma hierarchy (S : CycleEquivSystem) :
    (ZeroRatEffective S → ZeroAlgEffective S) ∧
    (ZeroAlgEffective S → ZeroNumEffective S) ∧
    ((∃ D : S.DivisorClass, IsStrictlyPositive S D) →
      ¬ ZeroNumEffective S ∧ ¬ ZeroAlgEffective S ∧ ¬ ZeroRatEffective S) := by
  have hRA : ZeroRatEffective S → ZeroAlgEffective S := mapEffective S.ratToAlg _
  have hAN : ZeroAlgEffective S → ZeroNumEffective S := mapEffective S.algToNum _
  refine ⟨hRA, hAN, ?_⟩
  rintro ⟨D, hD⟩
  have hn : ¬ ZeroNumEffective S := by
    rintro ⟨L, hL, hz⟩
    cases L with
    | nil => exact hL rfl
    | cons a L =>
      have hp := add_pos_of_pos_of_nonneg (hD a) (sumNonneg S D (fun V => (hD V).le) L)
      rw [← S.interDeg_add, ← listSum, hz, S.interDeg_zero] at hp
      exact (lt_irrefl 0) hp
  exact ⟨hn, hn ∘ hAN, hn ∘ hAN ∘ hRA⟩

lemma closedNonneg (S : Z2CycleSystem) (D u : Int × Int) (hd : IsNef S D)
    (hu : InClosedCone S u) : 0 ≤ z2Dot D u := by
  let N := D.1.natAbs + D.2.natAbs + 1
  obtain ⟨L, m, _, hm, h1, h2⟩ := hu N (by dsimp [N]; omega)
  let c := listSum z2Group (classNum (toCycleSystem S)) L
  let e1 := (N : Int) * c.1 - (N : Int) * (m : Int) * u.1
  let e2 := (N : Int) * c.2 - (N : Int) * (m : Int) * u.2
  change e1.natAbs ≤ m at h1
  change e2.natAbs ≤ m at h2
  have hc : 0 ≤ z2Dot D c := sumNonneg (toCycleSystem S) D hd L
  have bound (d e : Int) (he : e.natAbs ≤ m) : d * e ≤ (d.natAbs : Int) * m := by
    calc
      d * e ≤ |d * e| := le_abs_self _
      _ = (d.natAbs : Int) * (e.natAbs : Int) := by rw [abs_mul, Int.natCast_natAbs, Int.natCast_natAbs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity)
  have hN : (N : Int) = (D.1.natAbs : Int) + (D.2.natAbs : Int) + 1 := by simp [N]
  have hm' : (0 : Int) < m := by omega
  have hNm : 0 ≤ (N : Int) * m := by positivity
  by_contra! hn
  have hnu : z2Dot D u ≤ -1 := by omega
  have hlow : (N : Int) * m ≤ (N : Int) * z2Dot D c - (N : Int) * m * z2Dot D u := by
    linarith [mul_nonneg (show 0 ≤ (N : Int) by positivity) hc,
      mul_le_mul_of_nonneg_left hnu hNm]
  have hid : (N : Int) * z2Dot D c - (N : Int) * m * z2Dot D u =
      D.1 * e1 + D.2 * e2 := by simp only [z2Dot, e1, e2]; ring
  rw [hid] at hlow
  nlinarith [bound D.1 e1 h1, bound D.2 e2 h2, congrArg (fun n : Int => n * (m : Int)) hN]

lemma lineBlocks (S : Z2CycleSystem) (u : Int × Int) (hn : u ≠ (0, 0))
    (hp : InClosedCone S u) (hm : InClosedCone S (-u.1, -u.2)) :
    (∀ D, IsNef S D → z2Dot D u = 0) ∧ ¬ ∃ D, IsKleimanAmple S D := by
  have hz (D) (hd : IsNef S D) : z2Dot D u = 0 := by
    have h₁ := closedNonneg S D u hd hp
    have h₂ := closedNonneg S D (-u.1, -u.2) hd hm
    simp only [z2Dot, Prod.fst, Prod.snd, mul_neg] at h₁ h₂ ⊢
    omega
  exact ⟨hz, fun ⟨D, hd, hs⟩ => (ne_of_gt (hs u hn hp)) (hz D hd)⟩

def ident : AbHom z2Group z2Group := ⟨id, rfl, fun _ _ => rfl⟩

def system {α : Type} (f : α → Int × Int) : Z2CycleSystem :=
  ⟨α, z2Group, z2Group, f, ident, ident⟩

lemma gapCone (x : Int) : InClosedCone (system fun a : Int => (a, 1)) (x, 0) := by
  intro N hN
  refine ⟨[(N : Int) * x], N, by simp, hN, ?_, ?_⟩
  · change Int.natAbs ((N : Int) * ((N : Int) * x + 0) - (N : Int) * (N : Int) * x) ≤ N
    have he : (N : Int) * ((N : Int) * x + 0) - (N : Int) * (N : Int) * x = 0 := by ring
    rw [he]
    simp
  · change Int.natAbs ((N : Int) * (1 + 0) - (N : Int) * (N : Int) * 0) ≤ N
    simp

end OMA.P_mo_135798

open OMA.P_mo_135798

theorem OMA.solution : type_of% @OMA.S_mo_135798.main := by
  refine ⟨hierarchy, fun S => ⟨closedNonneg S, lineBlocks S⟩, ?_, ?_, ?_⟩
  · let S := toCycleSystem (system fun b : Bool => (if b then 1 else -1, 0))
    have hr : ZeroRatEffective S := ⟨[true, false], by simp, by simp [S, system, toCycleSystem, listSum, z2Group]⟩
    obtain ⟨hra, han, hn⟩ := hierarchy S
    refine ⟨S, ⟨true, false, ?_, ?_, ?_, ?_⟩,
      hr, hra hr, han (hra hr), fun hd => (hn hd).1 (han (hra hr))⟩ <;>
      simp [S, system, toCycleSystem, z2Group]
  · let S := system fun a : Int => (a, 1)
    have hp : IsStrictlyPositive (toCycleSystem S) (0, 1) := by
      intro a
      change (0 : Int) < 0 * (show Int from a) + 1 * 1
      rw [Int.zero_mul, Int.one_mul, Int.zero_add]
      decide
    have h := (hierarchy (toCycleSystem S)).2.2 ⟨(0, 1), hp⟩
    refine ⟨S, h.1, h.2.1, h.2.2, gapCone 1, gapCone (-1), ?_⟩
    exact (lineBlocks S (1, 0) (by decide) (gapCone 1) (gapCone (-1))).2
  · let S := system fun _ : Unit => (1, 0)
    have hp : IsStrictlyPositive (toCycleSystem S) (1, 1) := by intro a; change 0 < z2Dot (1, 1) (1, 0); decide
    have hz (u : Int × Int) (hu : InClosedCone S u) : u.2 = 0 := by
      have h₁ := closedNonneg S (0, 1) u (by intro a; change 0 ≤ z2Dot (0, 1) (1, 0); decide) hu
      have h₂ := closedNonneg S (0, -1) u (by intro a; change 0 ≤ z2Dot (0, -1) (1, 0); decide) hu
      simp [z2Dot] at h₁ h₂
      omega
    refine ⟨S, ⟨(1, 1), ⟨fun a => (hp a).le, ?_⟩, hp⟩,
      ((hierarchy (toCycleSystem S)).2.2 ⟨(1, 1), hp⟩).1⟩
    intro u hn hu
    have h₂ := hz u hu
    have h₁ := closedNonneg S (1, 1) u (fun a => (hp a).le) hu
    have hne : z2Dot (1, 1) u ≠ 0 := by
      intro he
      apply hn
      apply Prod.ext
      · simpa [z2Dot, h₂] using he
      · exact h₂
    omega
