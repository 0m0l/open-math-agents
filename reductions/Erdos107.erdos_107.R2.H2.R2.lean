import OMAReductions.R_Erdos107_erdos_107_R2

/-!
Real-to-integer order-type discretization reduction for Erdos Problem 107 (R2.H2).

Given 2^(n - 2) + 1 points in R x R with injective horizontal coordinates and nonzero
triple orientation determinants, sort the points by horizontal coordinate, approximate
them simultaneously by rational points preserving strict x-order and every triple
orientation sign, and clear a common denominator to obtain an integer configuration
Q : Fin (2^(n - 2) + 1) -> Z x Z with identical triple signs.

The n = 4 (five-point) case is discharged outright via rank-3 signotope parity on
integer coordinates. The n = 5 (nine-point) case reduces to H1, and every n >= 6
reduces to H2 with nine-subset pentagon witnesses supplied by H1.
-/

namespace OMA.R_Erdos107_erdos_107_R2_H2_R2

open Finset Filter Topology
open scoped Classical

def H1 : Prop :=
  ∀ Q : Fin 9 → ℤ × ℤ,
    StrictMono (fun i => (Q i).1) →
    (∀ i j k : Fin 9, i < j → j < k →
      ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) ≠ 0) →
    ∃ S : Finset (Fin 9), S.card = 5 ∧ ∀ b ∈ S,
      ¬ ((∃ p ∈ S, ∃ q ∈ S, p < b ∧ b < q ∧
            ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) - ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1) < 0) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧
            0 < ((Q b).1 - (Q a).1) * ((Q c).2 - (Q b).2) - ((Q b).2 - (Q a).2) * ((Q c).1 - (Q b).1)))

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ Q : Fin (2 ^ (n - 2) + 1) → ℤ × ℤ,
    StrictMono (fun i => (Q i).1) →
    (∀ i j k : Fin (2 ^ (n - 2) + 1), i < j → j < k →
      ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) ≠ 0) →
    (∀ A : Finset (Fin (2 ^ (n - 2) + 1)), A.card = 9 →
      ∃ S ⊆ A, S.card = 5 ∧ ∀ b ∈ S,
        ¬ ((∃ p ∈ S, ∃ q ∈ S, p < b ∧ b < q ∧
              ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) - ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1) < 0) ∧
           (∃ a ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧
              0 < ((Q b).1 - (Q a).1) * ((Q c).2 - (Q b).2) - ((Q b).2 - (Q a).2) * ((Q c).1 - (Q b).1)))) →
    ∃ S : Finset (Fin (2 ^ (n - 2) + 1)), S.card = n ∧ ∀ b ∈ S,
      ¬ ((∃ p ∈ S, ∃ q ∈ S, p < b ∧ b < q ∧
            ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) - ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1) < 0) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧
            0 < ((Q b).1 - (Q a).1) * ((Q c).2 - (Q b).2) - ((Q b).2 - (Q a).2) * ((Q c).1 - (Q b).1)))

section

private lemma sort_real_points {N : ℕ} (X : Finset (ℝ × ℝ))
    (hcard : X.card = N) (hinj : Set.InjOn Prod.fst (X : Set (ℝ × ℝ)))
    (hnz : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) :
    ∃ P : Fin N → ℝ × ℝ, (∀ i, P i ∈ X) ∧ StrictMono (fun i => (P i).1) ∧
      ∀ i j k : Fin N, i < j → j < k →
        ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
          ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0 := by
  let xs := X.image Prod.fst
  have hxs : xs.card = N := (Finset.card_image_of_injOn hinj).trans hcard
  let e : Fin N ↪o ℝ := xs.orderEmbOfFin hxs
  have hex : ∀ i : Fin N, ∃ p ∈ X, p.1 = e i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem xs hxs i)
  choose P hPmem hPfst using hex
  have hmono : StrictMono (fun i => (P i).1) := fun i j hij => by
    change (P i).1 < (P j).1
    rw [hPfst i, hPfst j]
    exact e.strictMono hij
  exact ⟨P, hPmem, hmono, fun i j k hij hjk =>
    hnz (P i) (hPmem i) (P j) (hPmem j) (P k) (hPmem k) (hmono hij) (hmono hjk)⟩

private lemma rational_discretization {N : ℕ} (P : Fin N → ℝ × ℝ)
    (hmono : StrictMono (fun i => (P i).1))
    (hnz : ∀ i j k : Fin N, i < j → j < k →
      ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0) :
    ∃ R : Fin N → ℚ × ℚ, StrictMono (fun i => (R i).1) ∧
      ∀ i j k : Fin N, i < j → j < k →
        let dQ := ((R j).1 - (R i).1) * ((R k).2 - (R j).2) -
          ((R j).2 - (R i).2) * ((R k).1 - (R j).1)
        let dR := ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
          ((P j).2 - (P i).2) * ((P k).1 - (P j).1)
        dQ ≠ 0 ∧ (0 < dQ ↔ 0 < dR) ∧ (dQ < 0 ↔ dR < 0) := by
  choose u _ _ hu using fun i => Real.exists_seq_rat_strictMono_tendsto (P i).1
  choose v _ _ hv using fun i => Real.exists_seq_rat_strictMono_tendsto (P i).2
  let dR (i j k : Fin N) : ℝ :=
    ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)
  let dQ (t : ℕ) (i j k : Fin N) : ℚ :=
    (u j t - u i t) * (v k t - v j t) - (v j t - v i t) * (u k t - u j t)
  have hlim (i j k : Fin N) : Tendsto (fun t => (dQ t i j k : ℝ)) atTop (𝓝 (dR i j k)) := by
    simpa only [dQ, dR, Rat.cast_sub, Rat.cast_mul] using
      (((hu j).sub (hu i)).mul ((hv k).sub (hv j))).sub
        (((hv j).sub (hv i)).mul ((hu k).sub (hu j)))
  have hord : ∀ᶠ t in atTop, ∀ i j : Fin N, i < j → u i t < u j t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · filter_upwards [(hu i).eventually_lt (hu j) (hmono hij)] with t ht _
      exact_mod_cast ht
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have hsign : ∀ᶠ t in atTop, ∀ i j k : Fin N, i < j → j < k →
      dQ t i j k ≠ 0 ∧ (0 < dQ t i j k ↔ 0 < dR i j k) ∧ (dQ t i j k < 0 ↔ dR i j k < 0) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hij : i < j
    · by_cases hjk : j < k
      · rcases lt_or_gt_of_ne (hnz i j k hij hjk) with hneg | hpos
        · filter_upwards [(hlim i j k).eventually_lt tendsto_const_nhds hneg] with t ht _ _
          have hq : dQ t i j k < 0 := by exact_mod_cast ht
          exact ⟨hq.ne, iff_of_false (not_lt_of_gt hq) (not_lt_of_gt hneg), iff_of_true hq hneg⟩
        · filter_upwards [tendsto_const_nhds.eventually_lt (hlim i j k) hpos] with t ht _ _
          have hq : 0 < dQ t i j k := by exact_mod_cast ht
          exact ⟨hq.ne', iff_of_true hq hpos, iff_of_false (not_lt_of_gt hq) (not_lt_of_gt hpos)⟩
      · exact Eventually.of_forall fun _ _ h => (hjk h).elim
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨t, htord, htsign⟩ := (hord.and hsign).exists
  exact ⟨fun i => (u i t, v i t), fun _ _ h => htord _ _ h, htsign⟩

private lemma integer_discretization {N : ℕ} (R : Fin N → ℚ × ℚ)
    (hmono : StrictMono (fun i => (R i).1)) :
    ∃ Q : Fin N → ℤ × ℤ, StrictMono (fun i => (Q i).1) ∧
      ∀ i j k : Fin N,
        let dZ := ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) -
          ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1)
        let dQ := ((R j).1 - (R i).1) * ((R k).2 - (R j).2) -
          ((R j).2 - (R i).2) * ((R k).1 - (R j).1)
        (dZ ≠ 0 ↔ dQ ≠ 0) ∧ (0 < dZ ↔ 0 < dQ) ∧ (dZ < 0 ↔ dQ < 0) := by
  let s : ℕ := ∏ i : Fin N, (R i).1.den * (R i).2.den
  have hs : 0 < s := Finset.prod_pos fun i _ => Nat.mul_pos (R i).1.den_pos (R i).2.den_pos
  have hdvd (i : Fin N) : (R i).1.den * (R i).2.den ∣ s :=
    Finset.dvd_prod_of_mem (fun j => (R j).1.den * (R j).2.den) (Finset.mem_univ i)
  have hclear (q : ℚ) (h : q.den ∣ s) : ∃ z : ℤ, (z : ℚ) = s * q := by
    obtain ⟨k, hk⟩ := h
    refine ⟨(k : ℤ) * q.num, ?_⟩
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hnum : (q.num : ℚ) = q * q.den := (div_eq_iff hden).mp q.num_div_den
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, hnum]
    ring
  choose x hx using fun i => hclear (R i).1 ((dvd_mul_right _ _).trans (hdvd i))
  choose y hy using fun i => hclear (R i).2 ((dvd_mul_left _ _).trans (hdvd i))
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  refine ⟨fun i => (x i, y i), ?_, ?_⟩
  · intro i j hij
    have hlt : (x i : ℚ) < (x j : ℚ) := by
      rw [hx i, hx j]
      exact mul_lt_mul_of_pos_left (hmono hij) hsQ
    exact_mod_cast hlt
  · intro i j k dZ dQ
    have heq : (dZ : ℚ) = (s : ℚ) ^ 2 * dQ := by
      dsimp only [dZ, dQ]
      push_cast
      simp only [hx, hy]
      ring
    have hsq : 0 < (s : ℚ) ^ 2 := sq_pos_of_pos hsQ
    have hnz : (dZ : ℚ) ≠ 0 ↔ dQ ≠ 0 := by simp [heq, hsq.ne']
    have hpos : (0 : ℚ) < dZ ↔ 0 < dQ := by rw [heq, mul_pos_iff_of_pos_left hsq]
    have hneg : (dZ : ℚ) < 0 ↔ dQ < 0 :=
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    exact ⟨by exact_mod_cast hnz, by exact_mod_cast hpos, by exact_mod_cast hneg⟩

private lemma pullback_no_opposite {N n : ℕ} {X : Finset (ℝ × ℝ)}
    (P : Fin N → ℝ × ℝ) (Q : Fin N → ℤ × ℤ)
    (hPmem : ∀ i, P i ∈ X) (hPmono : StrictMono (fun i => (P i).1))
    (hsign : ∀ i j k : Fin N, i < j → j < k →
      (0 < ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) ↔
        0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)) ∧
      (((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) < 0 ↔
        ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0))
    (S : Finset (Fin N)) (hScard : S.card = n)
    (hSno : ∀ b ∈ S,
      ¬ ((∃ p ∈ S, ∃ q ∈ S, p < b ∧ b < q ∧
            ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) - ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1) < 0) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧
            0 < ((Q b).1 - (Q a).1) * ((Q c).2 - (Q b).2) - ((Q b).2 - (Q a).2) * ((Q c).1 - (Q b).1)))) :
    ∃ Y ⊆ X, Y.card = n ∧ ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))) := by
  have hPinj : Function.Injective P := fun i j h => hPmono.injective (congrArg Prod.fst h)
  refine ⟨S.image P, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hPmem i
  · rw [Finset.card_image_of_injective _ hPinj, hScard]
  · rintro y hy ⟨⟨p, hp, q, hq, hpy, hyq, hneg⟩, ⟨a, ha, c, hc, hay, hyc, hpos⟩⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ip, hip, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨iq, hiq, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ic, hic, rfl⟩ := Finset.mem_image.mp hc
    have hpb : ip < b := hPmono.lt_iff_lt.mp hpy
    have hbq : b < iq := hPmono.lt_iff_lt.mp hyq
    have hab : ia < b := hPmono.lt_iff_lt.mp hay
    have hbc : b < ic := hPmono.lt_iff_lt.mp hyc
    exact hSno b hb
      ⟨⟨ip, hip, iq, hiq, hpb, hbq, (hsign ip b iq hpb hbq).2.mpr hneg⟩,
       ⟨ia, hia, ic, hic, hab, hbc, (hsign ia b ic hab hbc).1.mpr hpos⟩⟩

private lemma between_sign_int {u v w a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : c * v = a * u + b * w) (hsame : 0 < u ↔ 0 < w) : 0 < u ↔ 0 < v := by
  by_cases hu : 0 < u
  · have hw : 0 < w := hsame.mp hu
    have hv : 0 < v := by nlinarith
    exact iff_of_true hu hv
  · have hw : w ≤ 0 := le_of_not_gt fun h => hu (hsame.mpr h)
    have hv : ¬ 0 < v := by intro hv; nlinarith
    exact iff_of_false hu hv

private lemma signotope_int {N : ℕ} (Q : Fin N → ℤ × ℤ)
    (hmono : StrictMono (fun i => (Q i).1))
    {a b c d : Fin N} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let D (i j k : Fin N) : ℤ :=
      ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1)
    let A := decide (0 < D a b c)
    let B := decide (0 < D a b d)
    let C := decide (0 < D a c d)
    let E := decide (0 < D b c d)
    (A = B ∧ B = C) ∨ (A = B ∧ C = E) ∨ (B = C ∧ C = E) := by
  intro D A B C E
  have hxab : (Q a).1 < (Q b).1 := hmono hab
  have hxbc : (Q b).1 < (Q c).1 := hmono hbc
  have hxcd : (Q c).1 < (Q d).1 := hmono hcd
  have h1 : (0 < D a b c ↔ 0 < D a c d) → (0 < D a b c ↔ 0 < D a b d) :=
    between_sign_int (a := (Q d).1 - (Q a).1) (b := (Q b).1 - (Q a).1) (c := (Q c).1 - (Q a).1)
      (by omega) (by omega) (by omega) (by dsimp [D]; ring)
  have h2 : (0 < D a b c ↔ 0 < D b c d) → (0 < D a b c ↔ 0 < D a b d) :=
    between_sign_int (a := (Q d).1 - (Q b).1) (b := (Q b).1 - (Q a).1) (c := (Q c).1 - (Q b).1)
      (by omega) (by omega) (by omega) (by dsimp [D]; ring)
  have h3 : (0 < D a b c ↔ 0 < D b c d) → (0 < D a b c ↔ 0 < D a c d) :=
    between_sign_int (a := (Q d).1 - (Q c).1) (b := (Q c).1 - (Q a).1) (c := (Q c).1 - (Q b).1)
      (by omega) (by omega) (by omega) (by dsimp [D]; ring)
  have h4 : (0 < D a b d ↔ 0 < D b c d) → (0 < D a b d ↔ 0 < D a c d) :=
    between_sign_int (a := (Q d).1 - (Q c).1) (b := (Q d).1 - (Q a).1) (c := (Q d).1 - (Q b).1)
      (by omega) (by omega) (by omega) (by dsimp [D]; ring)
  dsimp only [A, B, C, E]
  have hword : ∀ (P₁ P₂ P₃ P₄ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃] [Decidable P₄],
      ((P₁ ↔ P₃) → (P₁ ↔ P₂)) → ((P₁ ↔ P₄) → (P₁ ↔ P₂)) →
      ((P₁ ↔ P₄) → (P₁ ↔ P₃)) → ((P₂ ↔ P₄) → (P₂ ↔ P₃)) →
      (decide P₁ = decide P₂ ∧ decide P₂ = decide P₃) ∨
      (decide P₁ = decide P₂ ∧ decide P₃ = decide P₄) ∨
      (decide P₂ = decide P₃ ∧ decide P₃ = decide P₄) := by
    intro P₁ P₂ P₃ P₄ _ _ _ _ g1 g2 g3 g4
    by_cases hP₁ : P₁ <;> by_cases hP₂ : P₂ <;> by_cases hP₃ : P₃ <;> by_cases hP₄ : P₄ <;> simp_all
  exact hword (0 < D a b c) (0 < D a b d) (0 < D a c d) (0 < D b c d) h1 h2 h3 h4

private lemma no_opposite_of_four_signs {N : ℕ} (Q : Fin N → ℤ × ℤ)
    (S : Finset (Fin N))
    (hfour : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      let D (i j k : Fin N) : ℤ :=
        ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1)
      decide (0 < D a b c) = decide (0 < D a b d) ∧
      decide (0 < D a c d) = decide (0 < D b c d)) :
    ∀ b ∈ S,
      ¬ ((∃ p ∈ S, ∃ q ∈ S, p < b ∧ b < q ∧
            ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) - ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1) < 0) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧
            0 < ((Q b).1 - (Q a).1) * ((Q c).2 - (Q b).2) - ((Q b).2 - (Q a).2) * ((Q c).1 - (Q b).1))) := by
  let D (i j k : Fin N) : ℤ :=
    ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1)
  rintro b hb ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, ⟨a, ha, c, hc, hab, hbc, hpos⟩⟩
  have hpbq : decide (0 < D p b q) = false := decide_eq_false (not_lt_of_gt hneg)
  have habc : decide (0 < D a b c) = true := decide_eq_true hpos
  have habq : decide (0 < D a b q) = false := by
    rcases lt_trichotomy p a with hpa | rfl | hap
    · exact ((hfour p hp a ha b hb q hq hpa hab hbq).2.symm.trans hpbq)
    · exact hpbq
    · exact ((hfour a ha p hp b hb q hq hap hpb hbq).2.trans hpbq)
  have hcontr : decide (0 < D a b c) = false := by
    rcases lt_trichotomy q c with hqc | rfl | hcq
    · exact ((hfour a ha b hb q hq c hc hab hbq hqc).1.symm.trans habq)
    · exact habq
    · exact ((hfour a ha b hb c hc q hq hab hbc hcq).1.trans habq)
  exact Bool.noConfusion (habc.symm.trans hcontr)

private lemma odd_of_bad : ∀ A B C E : Bool,
    ((A = B ∧ B = C) ∨ (A = B ∧ C = E) ∨ (B = C ∧ C = E)) →
    ¬ (A = B ∧ C = E) → ((A.xor B).xor (C.xor E)) = true := by decide

private lemma five_parity : ∀ a b c d e f g h i j : Bool,
    ((a.xor b).xor (d.xor g)) = true →
    ((a.xor c).xor (e.xor h)) = true →
    ((b.xor c).xor (f.xor i)) = true →
    ((d.xor e).xor (f.xor j)) = true →
    ((g.xor h).xor (i.xor j)) = true → False := by decide +kernel

private lemma esther_klein_five (Q : Fin 5 → ℤ × ℤ)
    (hmono : StrictMono (fun i => (Q i).1)) :
    ∃ S : Finset (Fin 5), S.card = 4 ∧ ∀ b ∈ S,
      ¬ ((∃ p ∈ S, ∃ q ∈ S, p < b ∧ b < q ∧
            ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) - ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1) < 0) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧
            0 < ((Q b).1 - (Q a).1) * ((Q c).2 - (Q b).2) - ((Q b).2 - (Q a).2) * ((Q c).1 - (Q b).1))) := by
  let col (i j k : Fin 5) : Bool :=
    decide (0 < ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1))
  have hex : ∃ a b c d : Fin 5, a < b ∧ b < c ∧ c < d ∧
      col a b c = col a b d ∧ col a c d = col b c d := by
    by_contra hno
    have hodd (a b c d : Fin 5) (hab : a < b) (hbc : b < c) (hcd : c < d) :
        (((col a b c).xor (col a b d)).xor ((col a c d).xor (col b c d))) = true := by
      refine odd_of_bad _ _ _ _ (signotope_int Q hmono hab hbc hcd) ?_
      intro h
      exact hno ⟨a, b, c, d, hab, hbc, hcd, h.1, h.2⟩
    exact five_parity _ _ _ _ _ _ _ _ _ _
      (hodd 0 1 2 3 (by decide) (by decide) (by decide))
      (hodd 0 1 2 4 (by decide) (by decide) (by decide))
      (hodd 0 1 3 4 (by decide) (by decide) (by decide))
      (hodd 0 2 3 4 (by decide) (by decide) (by decide))
      (hodd 1 2 3 4 (by decide) (by decide) (by decide))
  obtain ⟨a, b, c, d, hab, hbc, hcd, hleft, hright⟩ := hex
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · simp [hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne, (hbc.trans hcd).ne,
      ((hab.trans hbc).trans hcd).ne]
  · refine no_opposite_of_four_signs Q {a, b, c, d} ?_
    intro i hi j hj k hk l hl hij hjk hkl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk hl
    have heq : i = a ∧ j = b ∧ k = c ∧ l = d := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact ⟨hleft, hright⟩

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R2.H2 := by
  intro h1 h2 n hn X hXcard hXinj hXnz
  obtain ⟨P, hPmem, hPmono, hPnz⟩ := sort_real_points X hXcard hXinj hXnz
  obtain ⟨R, hRmono, hRsign⟩ := rational_discretization P hPmono hPnz
  obtain ⟨Q, hQmono, hQsign⟩ := integer_discretization R hRmono
  have hQnz : ∀ i j k : Fin (2 ^ (n - 2) + 1), i < j → j < k →
      ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) -
        ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) ≠ 0 := fun i j k hij hjk =>
    (hQsign i j k).1.mpr (hRsign i j k hij hjk).1
  have hsign : ∀ i j k : Fin (2 ^ (n - 2) + 1), i < j → j < k →
      (0 < ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) ↔
        0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)) ∧
      (((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) < 0 ↔
        ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0) :=
    fun i j k hij hjk =>
      ⟨(hQsign i j k).2.1.trans (hRsign i j k hij hjk).2.1,
       (hQsign i j k).2.2.trans (hRsign i j k hij hjk).2.2⟩
  by_cases hn4 : n = 4
  · subst n
    obtain ⟨S, hScard, hSno⟩ := esther_klein_five Q hQmono
    exact pullback_no_opposite P Q hPmem hPmono hsign S hScard hSno
  · by_cases hn5 : n = 5
    · subst n
      obtain ⟨S, hScard, hSno⟩ := h1 Q hQmono hQnz
      exact pullback_no_opposite P Q hPmem hPmono hsign S hScard hSno
    · have hn6 : 6 ≤ n := by omega
      have h9 : ∀ A : Finset (Fin (2 ^ (n - 2) + 1)), A.card = 9 →
          ∃ S ⊆ A, S.card = 5 ∧ ∀ b ∈ S,
            ¬ ((∃ p ∈ S, ∃ q ∈ S, p < b ∧ b < q ∧
                  ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) - ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1) < 0) ∧
               (∃ a ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧
                  0 < ((Q b).1 - (Q a).1) * ((Q c).2 - (Q b).2) - ((Q b).2 - (Q a).2) * ((Q c).1 - (Q b).1))) := by
        intro A hAcard
        let emb : Fin 9 ↪o Fin (2 ^ (n - 2) + 1) := A.orderEmbOfFin hAcard
        obtain ⟨S', hS'card, hS'no⟩ := h1 (fun i => Q (emb i)) (hQmono.comp emb.strictMono)
          (fun i j k hij hjk => hQnz (emb i) (emb j) (emb k) (emb.strictMono hij) (emb.strictMono hjk))
        refine ⟨S'.image emb, ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.orderEmbOfFin_mem A hAcard i
        · rw [Finset.card_image_of_injective _ emb.injective, hS'card]
        · rintro b hb ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, ⟨a, ha, c, hc, hab, hbc, hpos⟩⟩
          obtain ⟨ib, hib, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨ip, hip, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨iq, hiq, rfl⟩ := Finset.mem_image.mp hq
          obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨ic, hic, rfl⟩ := Finset.mem_image.mp hc
          exact hS'no ib hib
            ⟨⟨ip, hip, iq, hiq, emb.lt_iff_lt.mp hpb, emb.lt_iff_lt.mp hbq, hneg⟩,
             ⟨ia, hia, ic, hic, emb.lt_iff_lt.mp hab, emb.lt_iff_lt.mp hbc, hpos⟩⟩
      obtain ⟨S, hScard, hSno⟩ := h2 n hn6 Q hQmono hQnz h9
      exact pullback_no_opposite P Q hPmem hPmono hsign S hScard hSno

end

end OMA.R_Erdos107_erdos_107_R2_H2_R2
