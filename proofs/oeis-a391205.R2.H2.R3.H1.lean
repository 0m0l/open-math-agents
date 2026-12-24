import OMAReductions.R_oeis_a391205_R2_H2_R3

/-!
# A391205. A 7 in the lower blocks when L and Q have no outgoing carry

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A391205
-- Source: https://lefttosolve.com/p/oeis-a391205.R2.H2.R3.H1 (@Zac0dev)
-- Source: https://lefttosolve.com/p/oeis-a391205 (@azmiozgen)

The condition at Q(2) gives 10^r > a^2 ≥ 10000, so no power b^k
in the given range can send a carry into L. The next three blocks
are polynomials in a. A digit at index j depends only on a modulo
10^(j+1). Starting with the units, extend a surviving residue by
one decimal digit and test that position in the three polynomials.
No residue with nonzero units survives the first five positions.
-/

namespace DecimalSeven

def clean (b j x : ℕ) : Bool :=
  x % 10 != 0 && (List.range 15).all fun k =>
    k*x*b^(k-1) / 10^j % 10 != 7 &&
    k.choose 2*x^2*b^(k-2) / 10^j % 10 != 7 &&
    k.choose 3*x^3*b^(k-3) / 10^j % 10 != 7

def survivors (b : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | j+1 => ((survivors b j).flatMap fun x =>
      (List.range 10).map fun d => x + 10^j * d).filter (clean b j)

lemma digit_eq {j m n : ℕ} (h : m ≡ n [MOD 10^(j+1)]) :
    m / 10^j % 10 = n / 10^j % 10 := by
  rw [pow_succ] at h
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
  exact congrArg (fun v : ℕ => v / 10^j) h

lemma keep {b a J : ℕ} (ha : a%10 ≠ 0)
    (skip : ∀ k ≤ 14, ∀ j < J,
      k*a*b^(k-1) / 10^j % 10 ≠ 7 ∧
      k.choose 2*a^2*b^(k-2) / 10^j % 10 ≠ 7 ∧
      k.choose 3*a^3*b^(k-3) / 10^j % 10 ≠ 7) :
    a % 10^J ∈ survivors b J := by
  induction J with
  | zero => simp [survivors,Nat.mod_one]
  | succ j ih =>
    rw [survivors]
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_flatMap.mpr
      refine ⟨_,ih fun k hk i hi => skip k hk i (by omega),?_⟩
      refine List.mem_map.mpr ⟨a / 10^j % 10, List.mem_range.mpr (by omega),?_⟩
      rw [pow_succ, Nat.mod_mul]
    · rw [clean,Bool.and_eq_true]
      constructor
      · simp only [pow_succ,Nat.mod_mul_left_mod,bne_iff_ne]
        exact ha
      rw [List.all_eq_true]
      intro k hk
      have kl : k ≤ 14 := by have := List.mem_range.mp hk; omega
      have e : a % 10^(j+1) ≡ a [MOD 10^(j+1)] := Nat.mod_modEq _ _
      have f (u v w : ℕ) : u*(a%10^(j+1))^v*b^w / 10^j % 10 = u*a^v*b^w / 10^j % 10 :=
        digit_eq (((e.pow v).mul_left u).mul_right _)
      simp only [Bool.and_eq_true,bne_iff_ne, digit_eq ((e.mul_left k).mul_right (b^(k-1))),
        f]
      obtain ⟨l,q,c⟩ := skip k kl j (by omega)
      exact ⟨⟨l,q⟩,c⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma empty : survivors 1 5 = [] ∧ survivors 2 5 = [] := by decide +kernel

end DecimalSeven

theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R3.H1 := by
  intro a b r ha hn hb hb' _
  dsimp only
  intro _ _ hQ avoid
  have big : 10000 < 10^r := by
    have e := hQ 2 (by decide)
    norm_num [Nat.choose] at e
    nlinarith
  have hr : 5 ≤ r := by
    by_contra! h
    interval_cases r <;> norm_num at big
  have h : a % 10^5 ∈ DecimalSeven.survivors b 5 := by
    apply DecimalSeven.keep hn
    intro k hk j hj
    have bound : b^k ≤ 2^14 :=
      (Nat.pow_le_pow_left hb' k).trans (Nat.pow_le_pow_right (by decide) hk)
    have carry : b^k / 10^r = 0 := by
      apply Nat.div_eq_of_lt
      exact bound.trans_lt (lt_of_lt_of_le (by decide : 2^14 < 10^5)
        (Nat.pow_le_pow_right (by decide) hr))
    simpa only [carry,Nat.add_zero] using (avoid k hk j (by omega)).2
  interval_cases b <;> simp [DecimalSeven.empty.1,DecimalSeven.empty.2] at h
