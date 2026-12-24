import OMAReductions.R_oeis_a275169_R1_H2_R1

-- Credit: @GearoidDC
-- Fermat's representation theorem for x² + 2y², proved by Euler.
-- We use Thue's pigeonhole argument for small solutions of a congruence.
-- This is the split-prime step of @barislabs' reduction of Zhi-Wei Sun's problem.
private lemma smallDiff {s : ℕ} (i j : Fin (s + 1)) :
    ((i.val : ℤ) - j.val).natAbs ≤ s := by omega

theorem OMA.solution : OMA.R_oeis_a275169_R1_H2_R1.H1 := by
  intro p hp h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr h
  let s := Nat.sqrt p
  have hs : s ^ 2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) ?_
    intro he
    exact hp.not_isSquare ⟨s, by rw [← pow_two, he]⟩
  let f : Fin (s+1) × Fin (s+1) → ZMod p := fun i => i.1.val + r * i.2.val
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, ← pow_two]
    exact Nat.lt_succ_sqrt' p)
  let x : ℤ := (i.1.val : ℤ) - j.1.val
  let y : ℤ := (i.2.val : ℤ) - j.2.val
  have hx : (x : ZMod p) = -r * y := by
    dsimp [x,y]
    push_cast
    dsimp [f] at eq
    linear_combination eq
  have hd : p ∣ x.natAbs ^ 2 + 2 * y.natAbs ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have cast (z : ℤ) : (z.natAbs : ZMod p) ^ 2 = (z : ZMod p) ^ 2 := by
      have h := congrArg (fun a : ℤ => (a : ZMod p)) (show (z.natAbs : ℤ) ^ 2 = z ^ 2 by simp)
      simpa only [Int.cast_pow, Int.cast_natCast] using h
    push_cast
    rw [cast x, cast y, hx, mul_pow, neg_sq, sq r, ← hr]
    ring
  have pos : 0 < x.natAbs ^ 2 + 2 * y.natAbs ^ 2 := by
    by_contra! hz
    have h0 : x.natAbs = 0 ∧ y.natAbs = 0 := by
      constructor <;> nlinarith
    dsimp [x,y] at h0
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have bound : x.natAbs ^ 2 + 2 * y.natAbs ^ 2 < 3 * p := by
    have h1 : x.natAbs ≤ s := smallDiff _ _
    have h2 : y.natAbs ≤ s := smallDiff _ _
    have a := Nat.pow_le_pow_left h1 2
    have b := Nat.pow_le_pow_left h2 2
    omega
  obtain ⟨k,hk⟩ := hd
  have kl : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ pos : 0 < p * k)
  have ku : k < 3 := by nlinarith [hp.pos]
  interval_cases k
  · exact ⟨y.natAbs, x.natAbs, by omega⟩
  · have he : Even x.natAbs := by
      have : Even (x.natAbs ^ 2) := by rw [Nat.even_iff]; omega
      rw [Nat.even_iff] at this ⊢
      rw [Nat.pow_mod] at this
      by_contra hodd
      have hmod : x.natAbs % 2 = 1 := by omega
      rw [hmod] at this
      contradiction
    obtain ⟨t,ht⟩ := he
    exact ⟨t,y.natAbs,by rw [ht] at hk; nlinarith⟩
