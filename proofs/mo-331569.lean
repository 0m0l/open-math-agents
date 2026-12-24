import OMAStatements.S_mo_331569
import Mathlib

open OMA.S_mo_331569

namespace OMA.P_mo_331569

theorem collide {m : ℕ} {α : Type} [Fintype α] (f : Fin m → α)
    (h : Fintype.card α < m) : ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra! H
  have := Fintype.card_le_of_injective f (fun i j he => by by_contra hn; exact H i j hn he)
  simp only [Fintype.card_fin] at this
  omega

def residual (a b c : ℚ) (p : ℚ × ℚ) : ℚ := a / b * p.1 + p.2 - c / b
def side (b : ℚ) (s : Bool) : Bool := if 0 < b then s else !s

theorem scale {a b c : ℚ} (hb : b ≠ 0) (p : ℚ × ℚ) :
    eval2 a b c p = b * residual a b c p := by
  unfold eval2 residual
  field_simp
  <;> ring

theorem normalize {V : ℚ × ℚ → Prop} {a b c : ℚ} {s : Bool}
    (hb : b ≠ 0) (h : IsTangent2 V a b c s) :
    (∃ p, V p ∧ residual a b c p = 0) ∧
    (∀ p, V p → if side b s then residual a b c p ≤ 0 else 0 ≤ residual a b c p) := by
  refine ⟨?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, hz⟩ := h.2.1
    exact ⟨p, hp, (mul_eq_zero.mp ((scale hb p).symm.trans hz)).resolve_left hb⟩
  have H := h.2.2 p hp
  rw [scale hb p] at H
  rcases lt_or_gt_of_ne hb with hn | hp'
  · cases s <;> simp_all [side, hn.not_gt, mul_nonpos_iff, mul_nonneg_iff, hn.not_ge]
  · cases s <;> simp_all [side, hp', mul_nonpos_iff, mul_nonneg_iff, hp'.not_ge]

theorem bracket {V : ℚ × ℚ → Prop} {a b c A B C : ℚ} {s t : Bool}
    (hb : b ≠ 0) (hB : B ≠ 0) (hs : side b s = side B t)
    (h : IsTangent2 V a b c s) (H : IsTangent2 V A B C t) :
    (∃ p, V p ∧ (a/b - A/B) * p.1 - (c/b - C/B) ≤ 0) ∧
    (∃ p, V p ∧ 0 ≤ (a/b - A/B) * p.1 - (c/b - C/B)) := by
  obtain ⟨⟨p, hp, hz⟩, hl⟩ := normalize hb h
  obtain ⟨⟨q, hq, hw⟩, hr⟩ := normalize hB H
  have hq' := hl q hq
  have hp' := hr p hp
  rw [← hs] at hp'
  simp only [residual] at hz hw hq' hp'
  cases e : side b s <;> simp [e] at hq' hp'
  · exact ⟨⟨p, hp, by linarith⟩, ⟨q, hq, by linarith⟩⟩
  · exact ⟨⟨q, hq, by linarith⟩, ⟨p, hp, by linarith⟩⟩

theorem normalizedLine {a b c A B C : ℚ} (hb : b ≠ 0) (hB : B ≠ 0)
    (ha : a / b = A / B) (hc : c / b = C / B) (p : ℚ × ℚ) :
    eval2 a b c p = 0 ↔ eval2 A B C p = 0 := by
  rw [scale hb, scale hB]
  simp [hb, hB, residual, ha, hc]

theorem dotSub {d : ℕ} (u v w : Fin d → ℚ) :
    dot u (fun i => v i - w i) = dot u v - dot u w := by
  induction d with
  | zero => simp [dot]
  | succ d ih => simp only [dot, ih]; ring

def parabola (i k : ℕ) : ℚ := ((k : ℚ) - i) * ((k : ℚ) - (i + 1 : ℕ))

theorem parabolaNonneg (i k : ℕ) : 0 ≤ parabola i k := by
  unfold parabola
  by_cases h : k ≤ i
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))
      (sub_nonpos.mpr (by exact_mod_cast show k ≤ i + 1 by omega))
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast show i ≤ k by omega))
      (sub_nonneg.mpr (by exact_mod_cast show i + 1 ≤ k by omega))

theorem parabolaZero (i k : ℕ) : parabola i k = 0 ↔ k = i ∨ k = i + 1 := by
  simp only [parabola, mul_eq_zero, sub_eq_zero, Nat.cast_inj]

theorem parabolaDiff {n : ℕ} (i j : Fin (n - 1)) (h : i ≠ j) :
    ∃ k : Fin n, ¬ (parabola i k = 0 ↔ parabola j k = 0) := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨⟨i, by omega⟩, by
      simp only [parabolaZero]
      change ¬ ((True ∨ i.val = i.val + 1) ↔ (i.val = j.val ∨ i.val = j.val + 1))
      intro h
      rcases h.mp (Or.inl trivial) with he | he <;> omega⟩
  · exact ⟨⟨j, by omega⟩, by
      simp only [parabolaZero]
      change ¬ ((j.val = i.val ∨ j.val = i.val + 1) ↔ (True ∨ j.val = j.val + 1))
      intro h
      rcases h.mpr (Or.inl trivial) with he | he <;> omega⟩

theorem vThree (i k : ℕ) :
    eval3 (plane3 i).1 (plane3 i).2.1 (plane3 i).2.2.1 (plane3 i).2.2.2 (v3 k) =
      parabola i k := by
  simp only [eval3, plane3, v3, parabola, Nat.cast_add, Nat.cast_one]
  ring

theorem wThree (i k : ℕ) :
    eval3 (plane3 i).1 (plane3 i).2.1 (plane3 i).2.2.1 (plane3 i).2.2.2 (w3 k) =
      parabola i k := by
  simp only [eval3, plane3, w3, parabola, Nat.cast_add, Nat.cast_one]
  ring

def factor (i : ℕ) : ℚ := ((i : ℚ) + 1) * ((i : ℚ) + 2)

theorem factorPos (i : ℕ) : 0 < factor i := by unfold factor; positivity

theorem vFour (i j k : ℕ) :
    eval4 (hyper4 i j).1.1 (hyper4 i j).1.2 (hyper4 i j).2.1.1
      (hyper4 i j).2.1.2 (hyper4 i j).2.2 (v4 k) = factor j * parabola i k := by
  simp only [eval4, hyper4, v4, factor, parabola, Nat.cast_add, Nat.cast_one]
  ring

theorem wFour (i j k : ℕ) :
    eval4 (hyper4 i j).1.1 (hyper4 i j).1.2 (hyper4 i j).2.1.1
      (hyper4 i j).2.1.2 (hyper4 i j).2.2 (w4 k) = factor i * parabola j k := by
  simp only [eval4, hyper4, w4, factor, parabola, Nat.cast_add, Nat.cast_one]
  ring

end OMA.P_mo_331569

open OMA.P_mo_331569

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_331569.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V W hV hW L S H
    have hb (i : Fin 5) : (L i).2.1 ≠ 0 := by
      intro hz
      obtain ⟨p, hp, he⟩ := (H i).1.2.1
      obtain ⟨q, hq, hf⟩ := (H i).2.2.1
      have ha := (H i).1.1.resolve_right (not_not_intro hz)
      have hn : p.1 - q.1 ≠ 0 := by have := hV p hp; have := hW q hq; linarith
      simp [eval2, hz] at he hf
      exact (mul_ne_zero ha hn) (by rw [mul_sub]; linarith)
    let f (i : Fin 5) := (side (L i).2.1 (S i).1, side (L i).2.1 (S i).2)
    obtain ⟨i, j, hij, he⟩ := collide f (by decide)
    obtain ⟨⟨p, hp, hpl⟩, ⟨q, hq, hqr⟩⟩ :=
      bracket (hb i) (hb j) (congrArg Prod.fst he) (H i).1 (H j).1
    obtain ⟨⟨r, hr, hrl⟩, ⟨s, hs, hsr⟩⟩ :=
      bracket (hb i) (hb j) (congrArg Prod.snd he) (H i).2 (H j).2
    have hm : (L i).1 / (L i).2.1 - (L j).1 / (L j).2.1 = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl | hg
      · linarith [mul_pos_of_neg_of_neg hl (hV p hp), mul_neg_of_neg_of_pos hl (hW s hs)]
      · linarith [mul_neg_of_pos_of_neg hg (hV q hq), mul_pos hg (hW r hr)]
    have ha := sub_eq_zero.mp hm
    rw [ha, sub_self, zero_mul] at hpl hqr
    exact ⟨i, j, hij, normalizedLine (hb i) (hb j) ha (by linarith)⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p (rfl | rfl | rfl | rfl) <;> norm_num
    · rintro p (rfl | rfl | rfl | rfl) <;> norm_num
    · intro i
      fin_cases i <;>
        norm_num [squareBitangent, squareBitangentSide, IsBitangent2, IsTangent2,
          leftSquare, rightSquare, eval2, or_and_right, exists_or, or_imp, forall_and]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      all_goals
        first
        | refine ⟨(-2, 0), ?_, ?_⟩ <;> norm_num [leftSquare, squareBitangent, eval2] <;> done
        | refine ⟨(-1, 0), ?_, ?_⟩ <;> norm_num [leftSquare, squareBitangent, eval2] <;> done
        | refine ⟨(-1, 1), ?_, ?_⟩ <;> norm_num [leftSquare, squareBitangent, eval2] <;> done
        | refine ⟨(-2, 1), ?_, ?_⟩ <;> norm_num [leftSquare, squareBitangent, eval2] <;> done
  · intro d V W u
    simp only [IsInnerBitangent, SupportsMinkowskiDiffAtZero, dotSub]
    constructor
    · rintro ⟨c, h, ⟨v, hv, he⟩, hl, ⟨w, hw, hf⟩, hr⟩
      exact ⟨h, ⟨v, w, hv, hw, by linarith⟩, fun x y hx hy => by linarith [hl x hx, hr y hy]⟩
    · rintro ⟨h, ⟨v, w, hv, hw, he⟩, hl⟩
      exact ⟨dot u v, h, ⟨v, hv, rfl⟩, fun x hx => by linarith [hl x w hx hw],
        ⟨w, hw, by linarith⟩, fun y hy => by linarith [hl v y hv hy]⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p ⟨k, rfl⟩; rfl
    · rintro p ⟨k, rfl⟩; rfl
    · intro i
      have hi := i.isLt
      have hv : parabola i i = 0 := (parabolaZero _ _).mpr (.inl rfl)
      have hw : parabola i (i.val + 1) = 0 := (parabolaZero _ _).mpr (.inr rfl)
      refine ⟨?_, ?_, (vThree _ _).trans hv, (vThree _ _).trans hw,
        (wThree _ _).trans hv, (wThree _ _).trans hw, ?_, ?_⟩
      · exact ⟨Or.inr (Or.inl one_ne_zero), ⟨v3 i, ⟨⟨i, by omega⟩, rfl⟩, (vThree _ _).trans hv⟩,
          fun _ ⟨k, hk⟩ => hk.symm ▸ by rw [vThree]; exact parabolaNonneg _ _⟩
      · exact ⟨Or.inr (Or.inl one_ne_zero), ⟨w3 i, ⟨⟨i, by omega⟩, rfl⟩, (wThree _ _).trans hv⟩,
          fun _ ⟨k, hk⟩ => hk.symm ▸ by rw [wThree]; exact parabolaNonneg _ _⟩
      · intro h; have := congrArg Prod.fst h; simp [v3] at this
      · intro h; have := congrArg Prod.fst h; simp [w3] at this
    · intro i j h
      obtain ⟨k, hk⟩ := parabolaDiff i j h
      exact ⟨v3 k, ⟨k, rfl⟩, by simpa only [vThree] using hk⟩
  · intro W hW P S H
    let V (p : ℚ × ℚ) := ∃ z, W (p.1, p.2, z)
    have T (i : Fin 3) : IsTangent2 V (P i).1 (P i).2 0 (S i) := by
      obtain ⟨h, ⟨⟨x, y, z⟩, hp, he⟩, hh⟩ := H i
      refine ⟨by simpa using h, ⟨(x,y), ⟨z,hp⟩, by simpa [eval2, eval3] using he⟩, ?_⟩
      rintro ⟨x,y⟩ ⟨z,hz⟩
      simpa [eval2, eval3] using hh (x,y,z) hz
    have hb (i : Fin 3) : (P i).2 ≠ 0 := by
      intro hz
      obtain ⟨p, ⟨z, hp⟩, he⟩ := (T i).2.1
      exact (mul_ne_zero ((T i).1.resolve_right (not_not_intro hz)) (hW _ hp).ne')
        (by simpa [eval2, hz] using he)
    obtain ⟨i, j, hij, he⟩ := collide (fun i => side (P i).2 (S i)) (by decide)
    obtain ⟨⟨p, ⟨z, hp⟩, hl⟩, ⟨q, ⟨w, hq⟩, hr⟩⟩ :=
      bracket (hb i) (hb j) he (T i) (T j)
    simp only [zero_div, sub_self, sub_zero] at hl hr
    have ha := sub_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left hl (hW _ hp))
      (nonneg_of_mul_nonneg_left hr (hW _ hq)))
    exact ⟨i, j, hij, fun p => by
      simpa [eval2, eval3] using normalizedLine (c := 0) (C := 0) (hb i) (hb j) ha (by simp) (p.1,p.2.1)⟩
  · intro V W x y z hxy hxz hyz hx hy hz
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
    all_goals
      first
      | exact Or.inl ⟨x, y, hxy, hx, hy, .inl rfl, .inr (.inl rfl)⟩
      | exact Or.inl ⟨x, z, hxz, hx, hz, .inl rfl, .inr (.inr rfl)⟩
      | exact Or.inl ⟨y, z, hyz, hy, hz, .inr (.inl rfl), .inr (.inr rfl)⟩
      | exact Or.inr ⟨x, y, hxy, hx, hy, .inl rfl, .inr (.inl rfl)⟩
      | exact Or.inr ⟨x, z, hxz, hx, hz, .inl rfl, .inr (.inr rfl)⟩
      | exact Or.inr ⟨y, z, hyz, hy, hz, .inr (.inl rfl), .inr (.inr rfl)⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p ⟨k, rfl⟩; simp [v4]
    · rintro p ⟨k, rfl⟩; rfl
    · intro i j
      have hi := i.isLt
      have hj := j.isLt
      have vi : parabola i i = 0 := (parabolaZero _ _).mpr (.inl rfl)
      have vnext : parabola i (i.val+1) = 0 := (parabolaZero _ _).mpr (.inr rfl)
      have wj : parabola j j = 0 := (parabolaZero _ _).mpr (.inl rfl)
      have wnext : parabola j (j.val+1) = 0 := (parabolaZero _ _).mpr (.inr rfl)
      refine ⟨?_, ?_, by rw [vFour, vi, mul_zero], by rw [vFour, vnext, mul_zero],
        by rw [wFour, wj, mul_zero], by rw [wFour, wnext, mul_zero], ?_, ?_⟩
      · refine ⟨Or.inr (Or.inl (factorPos j).ne'), ⟨v4 i, ⟨⟨i, by omega⟩, rfl⟩, ?_⟩, ?_⟩
        · rw [vFour, vi, mul_zero]
        · rintro _ ⟨k, rfl⟩; rw [vFour]; exact mul_nonneg (factorPos _).le (parabolaNonneg _ _)
      · refine ⟨Or.inr (Or.inl (factorPos j).ne'), ⟨w4 j, ⟨⟨j, by omega⟩, rfl⟩, ?_⟩, ?_⟩
        · rw [wFour, wj, mul_zero]
        · rintro _ ⟨k, rfl⟩; rw [wFour]; exact mul_nonneg (factorPos _).le (parabolaNonneg _ _)
      · intro h; have := congrArg (fun p => p.1.1) h; simp [v4] at this
      · intro h; have := congrArg (fun p => p.2.1) h; simp [w4] at this
    · intro i j I J h
      rcases h with hi | hj
      · obtain ⟨k, hk⟩ := parabolaDiff i I hi
        exact ⟨v4 k, .inl ⟨k, rfl⟩, by simpa [vFour, (factorPos _).ne'] using hk⟩
      · obtain ⟨k, hk⟩ := parabolaDiff j J hj
        exact ⟨w4 k, .inr ⟨k, rfl⟩, by simpa [wFour, (factorPos _).ne'] using hk⟩
