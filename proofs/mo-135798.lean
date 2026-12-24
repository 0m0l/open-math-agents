import OMAStatements.S_mo_135798
import Mathlib

namespace OMA.S_mo_135798.Proof
open OMA.S_mo_135798

def idHom (G : AbGroup) : AbHom G G where
  fn := id
  map_zero := rfl
  map_add _ _ := rfl

lemma listSum_hom (G H : AbGroup) (φ : AbHom G H) {α : Type} (f : α → G.carrier) :
    ∀ L : List α, φ.fn (listSum G f L) = listSum H (fun a => φ.fn (f a)) L
  | [] => φ.map_zero
  | a :: rest => by
    simp only [listSum]
    rw [φ.map_add, listSum_hom G H φ f rest]

lemma zeroEffective_map (G H : AbGroup) (φ : AbHom G H) {α : Type} (f : α → G.carrier)
    (h : ZeroEffectiveIn G f) : ZeroEffectiveIn H (fun a => φ.fn (f a)) := by
  rcases h with ⟨L, hL, hsum⟩
  refine ⟨L, hL, ?_⟩
  rw [← listSum_hom G H φ f L, hsum, φ.map_zero]

lemma interDeg_listSum_pos (S : CycleEquivSystem) (D : S.DivisorClass)
    (hD : IsStrictlyPositive S D) :
    ∀ L : List S.IrrSubvar, L ≠ [] → 0 < S.interDeg D (listSum S.numGroup (classNum S) L)
  | [], h => absurd rfl h
  | [V], _ => by
    simp only [listSum]
    have hz : S.numGroup.add (classNum S V) S.numGroup.zero = classNum S V := by
      rw [S.numGroup.add_comm, S.numGroup.zero_add]
    rw [hz]
    exact hD V
  | V :: V' :: rest, _ => by
    have h1 : 0 < S.interDeg D (classNum S V) := hD V
    have h2 : 0 < S.interDeg D (listSum S.numGroup (classNum S) (V' :: rest)) :=
      interDeg_listSum_pos S D hD (V' :: rest) (List.cons_ne_nil _ _)
    change 0 < S.interDeg D (S.numGroup.add (classNum S V) (listSum S.numGroup (classNum S) (V' :: rest)))
    rw [S.interDeg_add]
    omega

lemma z2Dot_listSum_nonneg (S : Z2CycleSystem) (D : Int × Int) (hD : IsNef S D) :
    ∀ L : List S.IrrSubvar, 0 ≤ z2Dot D (listSum z2Group (classNum (toCycleSystem S)) L)
  | [] => by
    change 0 ≤ z2Dot D (0, 0)
    simp [z2Dot]
  | V :: rest => by
    have h1 : 0 ≤ z2Dot D (classNum (toCycleSystem S) V) := hD V
    have h2 : 0 ≤ z2Dot D (listSum z2Group (classNum (toCycleSystem S)) rest) :=
      z2Dot_listSum_nonneg S D hD rest
    have hadd : z2Dot D (z2Group.add (classNum (toCycleSystem S) V)
        (listSum z2Group (classNum (toCycleSystem S)) rest)) =
        z2Dot D (classNum (toCycleSystem S) V) +
        z2Dot D (listSum z2Group (classNum (toCycleSystem S)) rest) :=
      (toCycleSystem S).interDeg_add D _ _
    change 0 ≤ z2Dot D (z2Group.add (classNum (toCycleSystem S) V)
      (listSum z2Group (classNum (toCycleSystem S)) rest))
    rw [hadd]
    omega

lemma mul_le_abs_mul (a b : Int) (m : Nat) (hb : Int.natAbs b ≤ m) :
    a * b ≤ |a| * (m : Int) := by
  have hb' : |b| ≤ (m:Int) := by rw [← Int.natCast_natAbs]; exact_mod_cast hb
  calc a * b ≤ |a * b| := le_abs_self _
    _ = |a| * |b| := abs_mul _ _
    _ ≤ |a| * m := mul_le_mul_of_nonneg_left hb' (abs_nonneg _)

lemma nef_on_closedCone (S : Z2CycleSystem) (D u : Int × Int)
    (hD : IsNef S D) (hu : InClosedCone S u) : 0 ≤ z2Dot D u := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨L, m, _, hm, h1, h2⟩ := hu (Int.natAbs D.1 + Int.natAbs D.2 + 1) (by omega)
  have hc : 0 ≤ z2Dot D (listSum z2Group (classNum (toCycleSystem S)) L) :=
    z2Dot_listSum_nonneg S D hD L
  generalize listSum z2Group (classNum (toCycleSystem S)) L = c at hc h1 h2
  have hb1 := mul_le_abs_mul D.1 _ m h1
  have hb2 := mul_le_abs_mul D.2 _ m h2
  generalize hNdef : ((Int.natAbs D.1 + Int.natAbs D.2 + 1 : Nat) : Int) = N at hb1 hb2
  have hNi : N = |D.1| + |D.2| + 1 := by rw [← hNdef]; push_cast; simp
  unfold z2Dot at hc hneg
  have hm' : (1:Int) ≤ m := by exact_mod_cast hm
  have hN0 : 0 ≤ N := by rw [hNi]; positivity
  have e1 := mul_nonneg hN0 hc
  have e2 := mul_le_mul_of_nonneg_left (show D.1 * u.1 + D.2 * u.2 ≤ -1 by omega)
    (mul_nonneg hN0 (show (0:Int) ≤ m by omega))
  have e3 : N * m = (|D.1| + |D.2|) * m + m := by rw [hNi]; ring
  nlinarith

def hironakaSystem : CycleEquivSystem where
  IrrSubvar := Bool
  ratGroup := z2Group
  algGroup := z2Group
  numGroup := z2Group
  classRat b := if b then (1, 0) else (-1, 0)
  ratToAlg := idHom z2Group
  algToNum := idHom z2Group
  DivisorClass := Unit
  interDeg _ _ := 0
  interDeg_zero _ := rfl
  interDeg_add _ _ _ := rfl

def kleimanGapSystem : Z2CycleSystem where
  IrrSubvar := Int
  ratGroup := z2Group
  algGroup := z2Group
  classRat n := (n, 1)
  ratToAlg := idHom z2Group
  algToNum := idHom z2Group

lemma kleimanGap_listSum_snd :
    ∀ L : List Int, (listSum z2Group (classNum (toCycleSystem kleimanGapSystem)) L).2 = (L.length : Int)
  | [] => rfl
  | a :: rest => by
    have ih := kleimanGap_listSum_snd rest
    change (1 : Int) + (listSum z2Group (classNum (toCycleSystem kleimanGapSystem)) rest).2 =
      ((rest.length + 1 : Nat) : Int)
    rw [ih]
    omega

def projSystem : Z2CycleSystem where
  IrrSubvar := Unit
  ratGroup := z2Group
  algGroup := z2Group
  classRat _ := (1, 1)
  ratToAlg := idHom z2Group
  algToNum := idHom z2Group

lemma proj_listSum1 :
    ∀ L : List Unit, (listSum z2Group (classNum (toCycleSystem projSystem)) L).1 = (L.length : Int)
  | [] => rfl
  | _ :: rest => by
    have ih := proj_listSum1 rest
    change (1 : Int) + (listSum z2Group (classNum (toCycleSystem projSystem)) rest).1 =
      ((rest.length + 1 : Nat) : Int)
    rw [ih]
    omega

lemma proj_listSum2 :
    ∀ L : List Unit, (listSum z2Group (classNum (toCycleSystem projSystem)) L).2 = (L.length : Int)
  | [] => rfl
  | _ :: rest => by
    have ih := proj_listSum2 rest
    change (1 : Int) + (listSum z2Group (classNum (toCycleSystem projSystem)) rest).2 =
      ((rest.length + 1 : Nat) : Int)
    rw [ih]
    omega

end OMA.S_mo_135798.Proof

open OMA.S_mo_135798 OMA.S_mo_135798.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_135798.main := by
  have hpart1 : ∀ S : CycleEquivSystem,
      (ZeroRatEffective S → ZeroAlgEffective S) ∧
      (ZeroAlgEffective S → ZeroNumEffective S) ∧
      ((∃ D : S.DivisorClass, IsStrictlyPositive S D) →
        ¬ ZeroNumEffective S ∧ ¬ ZeroAlgEffective S ∧ ¬ ZeroRatEffective S) := by
    intro S
    refine ⟨?_, ?_, ?_⟩
    · exact zeroEffective_map S.ratGroup S.algGroup S.ratToAlg S.classRat
    · exact zeroEffective_map S.algGroup S.numGroup S.algToNum (classAlg S)
    · rintro ⟨D, hD⟩
      have hnum : ¬ ZeroNumEffective S := by
        rintro ⟨L, hL, hsum⟩
        have hpos := interDeg_listSum_pos S D hD L hL
        rw [hsum, S.interDeg_zero] at hpos
        omega
      refine ⟨hnum, ?_, ?_⟩
      · intro halg
        exact hnum (zeroEffective_map S.algGroup S.numGroup S.algToNum (classAlg S) halg)
      · intro hrat
        exact hnum (zeroEffective_map S.algGroup S.numGroup S.algToNum (classAlg S)
          (zeroEffective_map S.ratGroup S.algGroup S.ratToAlg S.classRat hrat))
  have hpart2 : ∀ S : Z2CycleSystem,
      (∀ D u, IsNef S D → InClosedCone S u → 0 ≤ z2Dot D u) ∧
      (∀ u : Int × Int, u ≠ (0, 0) → InClosedCone S u → InClosedCone S (-u.1, -u.2) →
        (∀ D, IsNef S D → z2Dot D u = 0) ∧ ¬ ∃ D, IsKleimanAmple S D) := by
    intro S
    refine ⟨?_, ?_⟩
    · intro D u hD hu
      exact nef_on_closedCone S D u hD hu
    · intro u hu0 hu hnu
      have hzero : ∀ D, IsNef S D → z2Dot D u = 0 := by
        intro D hD
        have h1 : 0 ≤ z2Dot D u := nef_on_closedCone S D u hD hu
        have h2 : 0 ≤ z2Dot D (-u.1, -u.2) := nef_on_closedCone S D (-u.1, -u.2) hD hnu
        unfold z2Dot at h1 h2 ⊢
        simp only at h2
        linarith
      refine ⟨hzero, ?_⟩
      rintro ⟨D, hDnef, hDpos⟩
      have hz := hzero D hDnef
      have hp := hDpos u hu0 hu
      omega
  refine ⟨hpart1, hpart2, ?_, ?_, ?_⟩
  · refine ⟨hironakaSystem, ⟨true, false, ?_⟩, ?_, ?_, ?_, ?_⟩
    · refine ⟨Bool.noConfusion, ?_, ?_, rfl⟩
      · intro h
        have := congrArg Prod.fst h
        simp [hironakaSystem, z2Group] at this
      · intro h
        have := congrArg Prod.fst h
        simp [hironakaSystem, z2Group] at this
    · exact ⟨[true, false], List.cons_ne_nil _ _, rfl⟩
    · exact ⟨[true, false], List.cons_ne_nil _ _, rfl⟩
    · exact ⟨[true, false], List.cons_ne_nil _ _, rfl⟩
    · rintro ⟨D, hD⟩
      have h := hD true
      change (0 : Int) < 0 at h
      omega
  · have hnoNum : ¬ ZeroNumEffective (toCycleSystem kleimanGapSystem) := by
      rintro ⟨L, hL, hsum⟩
      have hsum' : listSum z2Group (classNum (toCycleSystem kleimanGapSystem)) L = z2Group.zero :=
        hsum
      have hsnd := kleimanGap_listSum_snd L
      rw [hsum'] at hsnd
      change (0 : Int) = (L.length : Int) at hsnd
      cases L with
      | nil => exact hL rfl
      | cons a rest =>
        simp at hsnd
        omega
    have hnoAlg : ¬ ZeroAlgEffective (toCycleSystem kleimanGapSystem) := fun h =>
      hnoNum ((hpart1 (toCycleSystem kleimanGapSystem)).2.1 h)
    have hnoRat : ¬ ZeroRatEffective (toCycleSystem kleimanGapSystem) := fun h =>
      hnoAlg ((hpart1 (toCycleSystem kleimanGapSystem)).1 h)
    have hc1 : InClosedCone kleimanGapSystem (1, 0) := by
      intro N hN
      refine ⟨[(N : Int)], N, List.cons_ne_nil _ _, hN, ?_, ?_⟩
      · change Int.natAbs ((N : Int) * ((N : Int) + 0) - (N : Int) * (N : Int) * 1) ≤ N
        simp
      · change Int.natAbs ((N : Int) * (1 + 0) - (N : Int) * (N : Int) * 0) ≤ N
        simp
    have hcm1 : InClosedCone kleimanGapSystem (-1, 0) := by
      intro N hN
      refine ⟨[-(N : Int)], N, List.cons_ne_nil _ _, hN, ?_, ?_⟩
      · change Int.natAbs ((N : Int) * (-(N : Int) + 0) - (N : Int) * (N : Int) * (-1)) ≤ N
        simp
      · change Int.natAbs ((N : Int) * (1 + 0) - (N : Int) * (N : Int) * 0) ≤ N
        simp
    have hnoKA : ¬ ∃ D : Int × Int, IsKleimanAmple kleimanGapSystem D :=
      ((hpart2 kleimanGapSystem).2 (1, 0) (by decide) hc1 hcm1).2
    exact ⟨kleimanGapSystem, hnoNum, hnoAlg, hnoRat, hc1, hcm1, hnoKA⟩
  · refine ⟨projSystem, ⟨(1, 1), ⟨?_, ?_⟩⟩, ?_⟩
    · refine ⟨fun _ => by change (0 : Int) ≤ 1 * 1 + 1 * 1; omega, ?_⟩
      intro u hu0 hu
      obtain ⟨L, m, hL, hm, h1, h2⟩ := hu 3 (by omega)
      have hc1 := proj_listSum1 L
      have hc2 := proj_listSum2 L
      generalize listSum z2Group (classNum (toCycleSystem projSystem)) L = c at hc1 hc2 h1 h2
      generalize (L.length : Int) = l at hc1 hc2
      have hm' : (1:Int) ≤ m := by exact_mod_cast hm
      have a1 : |(3:Int) * c.1 - 3 * m * u.1| ≤ m := by
        rw [← Int.natCast_natAbs]; exact_mod_cast h1
      have a2 : |(3:Int) * c.2 - 3 * m * u.2| ≤ m := by
        rw [← Int.natCast_natAbs]; exact_mod_cast h2
      rw [abs_le] at a1 a2
      rw [hc1] at a1
      rw [hc2] at a2
      have hu1 : 0 ≤ u.1 := by
        by_contra hx
        rw [not_le] at hx
        nlinarith
      have hu2 : 0 ≤ u.2 := by
        by_contra hx
        rw [not_le] at hx
        nlinarith
      have heq : u.1 = u.2 := by
        rcases lt_trichotomy u.1 u.2 with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      have hpos1 : 1 ≤ u.1 := by
        by_contra hle0
        exact hu0 (Prod.ext (by omega) (by omega))
      change 0 < 1 * u.1 + 1 * u.2
      omega
    · intro V
      change (0 : Int) < 1 * 1 + 1 * 1
      omega
    · rintro ⟨L, hL, hsum⟩
      have hsum' : listSum z2Group (classNum (toCycleSystem projSystem)) L = z2Group.zero := hsum
      have hc := proj_listSum1 L
      rw [hsum'] at hc
      change (0 : Int) = (L.length : Int) at hc
      cases L with
      | nil => exact hL rfl
      | cons a rest =>
        simp at hc
        omega
