import OMAStatements.S_mo_423115

-- Credit: @RiverMint78

/-!
# Nonnegative integer valuations suffice for the two-player item picking game

Positive common scaling preserves minimax comparisons. Separate shifts of the
two valuation lists change each terminal payoff by the same offset, since each
player makes a fixed number of picks. One can therefore clear denominators
and then apply a common integer shift to make all valuations nonnegative. The product of the input
denominators has bit length bounded by the sum of their bit lengths.

H1 isolates the TM2 cost of the normalization and decoding defined below. H2 asks for
a solver only on nonnegative integer instances. The finite-game identity is
proved below, including for subgames with an odd number of picks remaining.
See Zian Yan's report for the payoff shifts and denominator-product estimate:
https://github.com/zianyan233/mo-open-problems-notes/blob/main/mo-423115/report.md
-/

namespace OMA.R_mo_423115_R1

open OMA.S_mo_423115

private theorem value_affine {n : ℕ} (a b : Fin n → ℚ) (r u v : ℚ) (hr : 0 < r)
    (t : ℕ) (S : Finset (Fin n)) (ht : t ≤ S.card) :
    value (fun i => r * a i + u) (fun i => r * b i + v) t S =
      r * value a b t S + ((t / 2 : ℕ) : ℚ) * u - (((t + 1) / 2 : ℕ) : ℚ) * v := by
  classical
  induction t generalizing S with
  | zero => simp [value]
  | succ t ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    have hrec (i : Fin n) (hi : i ∈ S) := ih (S.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    by_cases hev : Even (t + 1)
    · have hmod := Nat.even_iff.mp hev
      have ha : (t + 1) / 2 = t / 2 + 1 := by omega
      have hb : (t + 1 + 1) / 2 = (t + 1) / 2 := by omega
      let d : ℚ := (((t + 1) / 2 : ℕ) : ℚ) * u - (((t + 1 + 1) / 2 : ℕ) : ℚ) * v
      let e : ℚ ≃o ℚ := (OrderIso.mulLeft₀ r hr).trans (OrderIso.addRight d)
      simp only [value, dif_pos hS, if_pos hev]
      rw [add_sub_assoc]
      change S.sup' hS (fun i => r * a i + u + value (fun j => r * a j + u)
        (fun j => r * b j + v) t (S.erase i)) = e (S.sup' hS (fun i => a i + value a b t (S.erase i)))
      rw [map_finset_sup' e]
      apply Finset.sup'_congr hS rfl
      intro i hi
      rw [hrec i hi]
      change _ = r * (a i + value a b t (S.erase i)) + d
      dsimp only [d]
      have hc : (t + 1 + 1) / 2 = t / 2 + 1 := hb.trans ha
      rw [hc, ha, Nat.cast_add, Nat.cast_one]
      ring
    · have hmod : (t + 1) % 2 ≠ 0 := fun h => hev (Nat.even_iff.mpr h)
      have ha : (t + 1) / 2 = t / 2 := by omega
      have hb : (t + 1 + 1) / 2 = (t + 1) / 2 + 1 := by omega
      let d : ℚ := (((t + 1) / 2 : ℕ) : ℚ) * u - (((t + 1 + 1) / 2 : ℕ) : ℚ) * v
      let e : ℚ ≃o ℚ := (OrderIso.mulLeft₀ r hr).trans (OrderIso.addRight d)
      simp only [value, dif_pos hS, if_neg hev]
      rw [add_sub_assoc]
      change S.inf' hS (fun i => value (fun j => r * a j + u) (fun j => r * b j + v) t (S.erase i) -
        (r * b i + v)) = e (S.inf' hS (fun i => value a b t (S.erase i) - b i))
      rw [map_finset_inf' e]
      apply Finset.inf'_congr hS rfl
      intro i hi
      rw [hrec i hi]
      change _ = r * (value a b t (S.erase i) - b i) + d
      dsimp only [d]
      rw [hb, ha, Nat.cast_add, Nat.cast_one]
      ring

private theorem value_relabel {n m : ℕ} (e : Fin n ≃ Fin m) (a b : Fin m → ℚ)
    (t : ℕ) (S : Finset (Fin n)) :
    value (a ∘ e) (b ∘ e) t S = value a b t (S.map e.toEmbedding) := by
  classical
  induction t generalizing S with
  | zero => simp [value]
  | succ t ih =>
    obtain rfl | hS := S.eq_empty_or_nonempty
    · simp [value]
    have hmap : (S.map e.toEmbedding).Nonempty := hS.map
    by_cases hev : Even (t + 1)
    · simp only [value, dif_pos hS, dif_pos hmap, if_pos hev, Finset.sup'_map]
      apply Finset.sup'_congr hS rfl
      intro i _
      rw [ih, Finset.map_erase]
      rfl
    · simp only [value, dif_pos hS, dif_pos hmap, if_neg hev, Finset.inf'_map]
      apply Finset.inf'_congr hS rfl
      intro i _
      rw [ih, Finset.map_erase]
      rfl

private theorem gameValue_affine (k : ℕ) (items : List (ℚ × ℚ)) (r u v : ℚ)
    (hr : 0 < r) (hk : 2 * k ≤ items.length) :
    gameValue (k, items.map (fun p => (r * p.1 + u, r * p.2 + v))) =
      r * gameValue (k, items) + (k : ℚ) * (u - v) := by
  classical
  have h := value_affine (fun i : Fin items.length => (items.get i).1)
    (fun i => (items.get i).2) r u v hr (2 * k) Finset.univ (by simpa using hk)
  have hp : (2 * k) / 2 = k := by omega
  have hq : (2 * k + 1) / 2 = k := by omega
  rw [hp, hq] at h
  let new := items.map (fun p => (r * p.1 + u, r * p.2 + v))
  let e : Fin new.length ≃ Fin items.length := finCongr (List.length_map _)
  let a : Fin items.length → ℚ := fun i => r * (items.get i).1 + u
  let b : Fin items.length → ℚ := fun i => r * (items.get i).2 + v
  have ha : (fun i : Fin new.length => (new.get i).1) = a ∘ e := by
    funext i
    simp [new, a, e]
  have hb : (fun i : Fin new.length => (new.get i).2) = b ∘ e := by
    funext i
    simp [new, b, e]
  change value (fun i : Fin new.length => (new.get i).1)
    (fun i : Fin new.length => (new.get i).2) (2 * k) Finset.univ = _
  rw [ha, hb, value_relabel, Finset.univ_map_equiv_to_embedding, mul_sub, ← add_sub_assoc]
  exact h

/-- The positive common scale used to clear the input denominators. -/
private def denominatorProduct (items : List (ℚ × ℚ)) : ℕ :=
  (items.flatMap (fun p => [p.1.den, p.2.den])).prod

private theorem denominatorProduct_pos (items : List (ℚ × ℚ)) :
    0 < denominatorProduct items := by
  induction items with
  | nil => decide
  | cons p items ih =>
    simpa only [denominatorProduct, List.flatMap_cons, List.cons_append, List.nil_append,
      List.prod_cons] using Nat.mul_pos p.1.den_pos (Nat.mul_pos p.2.den_pos ih)

private theorem scaled_int {d : ℕ} (q : ℚ) (hq : q.den ∣ d) :
    ∃ z : ℤ, (d : ℚ) * q = (z : ℚ) := by
  obtain ⟨n, rfl⟩ := hq
  refine ⟨(n : ℤ) * q.num, ?_⟩
  rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc
    (q.den : ℚ) * (n : ℚ) * q =
        (q.den : ℚ) * (n : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
      congrArg (fun x : ℚ => (q.den : ℚ) * (n : ℚ) * x) q.num_div_den.symm
    _ = _ := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      field_simp

/-- One nonnegative integer shift suffices for all scaled entries of both lists. -/
private def shift (d : ℕ) (items : List (ℚ × ℚ)) : ℕ :=
  (items.map (fun p => (-((d : ℚ) * p.1).num).toNat +
    (-((d : ℚ) * p.2).num).toNat)).sum

private theorem shift_bounds (d : ℕ) (items : List (ℚ × ℚ)) (p : ℚ × ℚ)
    (hp : p ∈ items) :
    (-((d : ℚ) * p.1).num).toNat ≤ shift d items ∧
    (-((d : ℚ) * p.2).num).toNat ≤ shift d items := by
  induction items with
  | nil => simp at hp
  | cons q items ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp only [shift, List.map_cons, List.sum_cons]
      omega
    · have ⟨h1, h2⟩ := ih h
      change _ ≤ _ + shift d items ∧ _ ≤ _ + shift d items
      constructor <;> omega

private theorem normalized_entry (q : ℚ) (d s : ℕ) (hd : q.den ∣ d)
    (hs : (-((d : ℚ) * q).num).toNat ≤ s) :
    0 ≤ (d : ℚ) * q + s ∧ ((d : ℚ) * q + s).den = 1 := by
  obtain ⟨z, hz⟩ := scaled_int q hd
  rw [hz, Rat.num_intCast] at hs
  rw [hz, ← Int.cast_natCast, ← Int.cast_add]
  have hnonneg : 0 ≤ z + (s : ℤ) := by omega
  exact ⟨by exact_mod_cast hnonneg, Rat.den_intCast _⟩

/-- Keep the item order and number of rounds, rescaling and shifting the valuations. -/
private def normalize (g : Instance) : Instance :=
  let d := denominatorProduct g.2
  let s := shift d g.2
  (g.1, g.2.map (fun p => ((d : ℚ) * p.1 + s, (d : ℚ) * p.2 + s)))

private theorem normalize_entries (g : Instance) :
    ∀ p ∈ (normalize g).2, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1.den = 1 ∧ p.2.den = 1 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have ⟨ha, hb⟩ := shift_bounds (denominatorProduct g.2) g.2 q hq
  have hda : q.1.den ∣ denominatorProduct g.2 :=
    List.dvd_prod (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
  have hdb : q.2.den ∣ denominatorProduct g.2 :=
    List.dvd_prod (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
  have ⟨ha₀, ha₁⟩ := normalized_entry q.1 _ _ hda ha
  have ⟨hb₀, hb₁⟩ := normalized_entry q.2 _ _ hdb hb
  exact ⟨ha₀, hb₀, ha₁, hb₁⟩

/-- The indicated normalization and output division have polynomial TM2 overhead. -/
def H1 : Prop :=
  ∀ solve : Instance → ℚ,
    Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat solve) →
    Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat
      (fun g => solve (normalize g) / (denominatorProduct g.2 : ℚ)))

/-- Solve only the nonnegative integer instances. -/
def H2 : Prop :=
  ∃ solve : Instance → ℚ, Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat solve) ∧
    ∀ g, (∀ p ∈ g.2, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1.den = 1 ∧ p.2.den = 1) →
      2 * g.1 ≤ g.2.length → solve g = gameValue g

theorem main : H1 → H2 → type_of% @OMA.S_mo_423115.main := by
  rintro hmachine ⟨solve, hsolve, hcorrect⟩
  refine ⟨fun g => solve (normalize g) / (denominatorProduct g.2 : ℚ), hmachine solve hsolve, ?_⟩
  intro g hg
  have hscale : (0 : ℚ) < (denominatorProduct g.2 : ℚ) := by
    exact_mod_cast denominatorProduct_pos g.2
  have hvalid : 2 * (normalize g).1 ≤ (normalize g).2.length := by
    simpa [normalize] using hg
  have hvalue : gameValue (normalize g) =
      (denominatorProduct g.2 : ℚ) * gameValue g := by
    obtain ⟨k, items⟩ := g
    simpa [normalize] using gameValue_affine k items (denominatorProduct items : ℚ)
      (shift (denominatorProduct items) items : ℚ) (shift (denominatorProduct items) items : ℚ)
      hscale hg
  change solve (normalize g) / (denominatorProduct g.2 : ℚ) = _
  rw [hcorrect (normalize g) (normalize_entries g) hvalid, hvalue]
  exact mul_div_cancel_left₀ _ hscale.ne'

end OMA.R_mo_423115_R1
