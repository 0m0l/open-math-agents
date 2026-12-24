import OMAReductions.R_opg_p_vs_bpp_R1

/-!
A short seed supplies overlapping inputs to a single Boolean function.
For a fixed verifier, the hardness needed here concerns only compositions
of that verifier with small juntas. In a hybrid step, freeze the seed
outside one block. Each earlier output now reads only the intersection
of its block with the free block. Two applications of the correlation
bound, with the test bit fixed high and low, control the step.

The three remaining tasks separate hardness, uniform design construction,
and machine implementation. Padding the length parameter by writing 2^n
allows time polynomial in n. The exhaustive vote uses only 2^(D log₂(n+2))
seeds. The finite hybrid estimate and the vote comparison are proved below.
-/

namespace OMA.R_opg_p_vs_bpp_R1_H2_R2

open Computability Finset
open scoped BigOperators

private lemma packing :
    ∃ pack : ∀ m : ℕ, (Fin m → Bool) ≃ Fin (2^m),
      ∀ m w (i : Fin m), (pack m w).val.testBit i.val = w i := by
  let bits (m : ℕ) (x : Fin (2^m)) (i : Fin m) := x.val.testBit i.val
  have hb (m : ℕ) : Function.Bijective (bits m) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · exact congrFun h ⟨i, hi⟩
    · have hpow : 2^m ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hpow),
        Nat.testBit_lt_two_pow (y.isLt.trans_le hpow)]
  refine ⟨fun m => (Equiv.ofBijective _ (hb m)).symm, ?_⟩
  intro m w i
  exact congrFun ((Equiv.ofBijective _ (hb m)).apply_symm_apply w) i

/-- Swapping the coordinates in a block with a fresh word preserves uniform measure. -/
private lemma refresh {k d : ℕ} (e : Fin k ↪ Fin d) (T : (Fin d → Bool) → ℚ) :
    (𝔼 s, T s) = 𝔼 s : Fin d → Bool, 𝔼 u : Fin k → Bool, T (Function.extend e u s) := by
  let swap (p : (Fin d → Bool) × (Fin k → Bool)) :=
    (Function.extend e p.2 p.1, p.1 ∘ e)
  have inv : Function.Involutive swap := by
    rintro ⟨s,u⟩
    apply Prod.ext
    · funext j
      change Function.extend e (s ∘ e) (Function.extend e u s) j = s j
      by_cases h : ∃ a, e a = j
      · obtain ⟨a,rfl⟩ := h
        rw [e.injective.extend_apply]
        rfl
      · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    · funext l
      exact e.injective.extend_apply u s l
  have h := Equiv.sum_comp (Function.Involutive.toPerm swap inv) (fun p : (Fin d → Bool) × (Fin k → Bool) => T p.1)
  simp only [Fintype.sum_prod_type] at h
  have hs : (∑ s : Fin d → Bool, ∑ u : Fin k → Bool, T (Function.extend e u s)) =
      ∑ s : Fin d → Bool, ∑ _u : Fin k → Bool, T s := h
  simp only [expect_eq_sum_div_card, ← sum_div, hs, sum_const, nsmul_eq_mul,
    ← mul_sum, card_univ]
  have hpos : (Fintype.card (Fin k → Bool) : ℚ) ≠ 0 := by positivity
  field_simp

private lemma fair {m : ℕ} (i : Fin m) (T : (Fin m → Bool) → ℚ) :
    (𝔼 r, T r) = 𝔼 r, (T (Function.update r i true) + T (Function.update r i false))/2 := by
  let flip (r : Fin m → Bool) := Function.update r i (!(r i))
  have inv : Function.Involutive flip := by
    intro r
    funext j
    by_cases hj : j = i
    · subst j
      simp [flip]
    · simp [flip, Function.update_of_ne hj]
  have h : (𝔼 r, T (flip r)) = 𝔼 r, T r := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
    exact congrArg (fun x : ℚ => x / (univ : Finset (Fin m → Bool)).card)
      (Equiv.sum_comp (Function.Involutive.toPerm flip inv) T)
  calc
    _ = 𝔼 r, (T r + T (flip r))/2 := by
      rw [← expect_div, expect_add_distrib, h]
      ring
    _ = _ := by
      apply expect_congr rfl
      intro r _
      have he : Function.update r i (r i) = r := by simp
      cases hr : r i <;> rw [hr] at he <;> simp [flip, hr, he, add_comm]

/-- Each hybrid replaces one random bit by the hard bit on one block. -/
private lemma hybrid {m k d b : ℕ} (S : Fin m → (Fin k ↪ Fin d))
    (overlap : ∀ i j, i ≠ j → ∃ J : Finset (Fin k), J.card ≤ b ∧
      ∀ l t, S i l = S j t → l ∈ J)
    (F : (Fin k → Bool) → Bool) (T : (Fin m → Bool) → ℚ)
    (hard : ∀ A : (Fin k → Bool) → Fin m → Bool,
      (∀ j, ∃ J : Finset (Fin k), J.card ≤ b ∧
        ∀ u v, (∀ l ∈ J, u l = v l) → A u j = A v j) →
      |𝔼 u, (if F u then (1:ℚ) else -1) * T (A u)| ≤ 1 / (8 * ((m : ℚ) + 1))) :
    |(𝔼 s : Fin d → Bool, T (fun j => F (s ∘ S j))) - (𝔼 r, T r)| ≤ 1/8 := by
  let W (a : ℕ) (s : Fin d → Bool) (r : Fin m → Bool) (j : Fin m) :=
    if j.val < a then F (s ∘ S j) else r j
  let P (a : ℕ) := 𝔼 s, 𝔼 r, T (W a s r)
  let ε : ℚ := 1 / (8 * ((m : ℚ) + 1))
  have step (a : ℕ) (ha : a < m) : |P (a+1) - P a| ≤ ε := by
    let i : Fin m := ⟨a,ha⟩
    let U (s : Fin d → Bool) (r : Fin m → Bool) (z : Bool) :=
      W a s (Function.update r i z)
    have next (s : Fin d → Bool) (r : Fin m → Bool) :
        W (a+1) s r = U s r (F (s ∘ S i)) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [U, W, i]
      · have hn : j.val ≠ a := fun hj => h (Fin.ext hj)
        have hl : j.val < a+1 ↔ j.val < a := by omega
        simp only [U, W, hl, Function.update_of_ne h]
    have old (s : Fin d → Bool) : (𝔼 r, T (W a s r)) =
        𝔼 r, (T (U s r true) + T (U s r false))/2 :=
      fair i (fun r => T (W a s r))
    let Δ (s : Fin d → Bool) (r : Fin m → Bool) :=
      T (U s r (F (s ∘ S i))) - (T (U s r true) + T (U s r false))/2
    have diff : P (a+1) - P a = 𝔼 s, 𝔼 r, Δ s r := by
      dsimp only [P, Δ]
      simp_rw [next, old, expect_sub_distrib]
    rw [diff, refresh (S i) (fun s => 𝔼 r, Δ s r)]
    apply (abs_expect_le _ _).trans
    apply expect_le univ_nonempty
    intro s _
    rw [expect_comm]
    apply (abs_expect_le _ _).trans
    apply expect_le univ_nonempty
    intro r _
    let A (z : Bool) (u : Fin k → Bool) := U (Function.extend (S i) u s) r z
    have small (z : Bool) (j : Fin m) : ∃ J : Finset (Fin k), J.card ≤ b ∧
        ∀ u v, (∀ l ∈ J, u l = v l) → A z u j = A z v j := by
      by_cases hj : j.val < a
      · have hij : i ≠ j := fun h => by subst j; exact (lt_irrefl a) hj
        obtain ⟨J,hJ,hmem⟩ := overlap i j hij
        refine ⟨J,hJ,?_⟩
        intro u v huv
        simp only [A, U, W, if_pos hj]
        apply congrArg F
        funext t
        simp only [Function.comp_apply]
        by_cases he : ∃ l, S i l = S j t
        · obtain ⟨l,hl⟩ := he
          rw [← hl, (S i).injective.extend_apply, (S i).injective.extend_apply]
          exact huv l (hmem l t hl)
        · rw [Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ he]
      · refine ⟨∅, by simp, ?_⟩
        intro u v _
        simp only [A, U, W, if_neg hj]
    let C (z : Bool) (u : Fin k → Bool) := (if F u then (1:ℚ) else -1) * T (A z u)
    have identity (u : Fin k → Bool) :
        Δ (Function.extend (S i) u s) r = (C true u - C false u)/2 := by
      have he : Function.extend (S i) u s ∘ S i = u :=
        funext ((S i).injective.extend_apply u s)
      dsimp only [Δ, C, A]
      rw [he]
      cases F u <;> norm_num <;> ring
    simp_rw [identity]
    rw [← expect_div, expect_sub_distrib]
    have hc (z : Bool) : |𝔼 u, C z u| ≤ ε := hard (A z) (small z)
    obtain ⟨ht,ht'⟩ := abs_le.mp (hc true)
    obtain ⟨hf,hf'⟩ := abs_le.mp (hc false)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have p0 : P 0 = 𝔼 r, T r := by simp [P, W]
  have pm : P m = 𝔼 s : Fin d → Bool, T (fun j => F (s ∘ S j)) := by
    simp [P, W]
  rw [← pm, ← p0, ← sum_range_sub P]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ => ε) (fun a ha => step a (mem_range.mp ha))).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  dsimp only [ε]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

private lemma vote (a b N M : ℕ) (hn : 0 < N) (hm : 0 < M)
    (gap : 3*a ≤ N ∨ 2*N ≤ 3*a)
    (close : |(b : ℚ)/M - (a : ℚ)/N| ≤ 1/8) :
    decide (M < 2*b) = decide (N < 2*a) := by
  have hn' : (0:ℚ) < N := by exact_mod_cast hn
  have hm' : (0:ℚ) < M := by exact_mod_cast hm
  obtain ⟨lo,hi⟩ := abs_le.mp close
  rcases gap with h|h
  · have hq : 3*(a:ℚ) ≤ N := by exact_mod_cast h
    have ha : (a:ℚ)/N ≤ 1/3 := (div_le_iff₀ hn').mpr (by linarith)
    have hb : (b:ℚ)/M ≤ 1/2 := by linarith
    have hb' : 2*(b:ℚ) ≤ M := by linarith [(div_le_iff₀ hm').mp hb]
    have hb'' : 2*b ≤ M := by exact_mod_cast hb'
    simp [show ¬ M < 2*b by omega, show ¬ N < 2*a by omega]
  · have hq : 2*(N:ℚ) ≤ 3*a := by exact_mod_cast h
    have ha : (2:ℚ)/3 ≤ (a:ℚ)/N := (le_div_iff₀ hn').mpr (by linarith)
    have hb : (1:ℚ)/2 < (b:ℚ)/M := by linarith
    have hb' : (M:ℚ) < 2*b := by linarith [(lt_div_iff₀ hm').mp hb]
    have hb'' : M < 2*b := by exact_mod_cast hb'
    simp [hb'', show N < 2*a by omega]

/-- A uniformly computable hard bit for the verifier composed with arbitrary
small juntas. No acceptance gap is assumed for these tests. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V) →
    ∀ pack : ∀ m : ℕ, (Fin m → Bool) ≃ Fin (2^m),
    (∀ m w (i : Fin m), (pack m w).val.testBit i.val = w i) →
    ∃ (c : ℕ) (f : ℕ → Bool), 1 < c ∧
      Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode f) ∧
      ∀ x : ℕ,
        let n := (encodeNat x).length
        let b := (n+2).log2
        let k := c*b
        let m := p.eval n
        ∀ A : (Fin k → Bool) → Fin m → Bool,
          (∀ j, ∃ J : Finset (Fin k), J.card ≤ b ∧
            ∀ u v, (∀ l ∈ J, u l = v l) → A u j = A v j) →
          |𝔼 u : Fin k → Bool,
            (if f (Nat.pair (2^n) (pack k u).val) then (1 : ℚ) else -1) *
            (if V (Nat.pair x (pack m (A u)).val) then 1 else 0)| ≤
              1 / (8 * ((m : ℚ) + 1))

/-- A uniform family of small-intersection designs for polynomially many blocks. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (c : ℕ), 1 < c →
    ∃ (D : ℕ) (S : ∀ n : ℕ, Fin (p.eval n) →
        (Fin (c*(n+2).log2) ↪ Fin (D*(n+2).log2))) (g : ℕ → ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode g) ∧
      (∀ n i l, g (Nat.pair (2^n) (Nat.pair i.val l.val)) = (S n i l).val) ∧
      ∀ n i j, i ≠ j → ∃ J : Finset (Fin (c*(n+2).log2)), J.card ≤ (n+2).log2 ∧
        ∀ l t, S n i l = S n j t → l ∈ J

/-- Compile the exhaustive short-seed vote. No overlap or hardness
condition is imposed on the access pattern or the two programs. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (c D : ℕ) (V f : ℕ → Bool) (g : ℕ → ℕ)
    (S : ∀ n : ℕ, Fin (p.eval n) → (Fin (c*(n+2).log2) ↪ Fin (D*(n+2).log2)))
    (pack : ∀ m : ℕ, (Fin m → Bool) ≃ Fin (2^m)),
    (∀ m w (i : Fin m), (pack m w).val.testBit i.val = w i) →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V) →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode f) →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode g) →
    (∀ n i l, g (Nat.pair (2^n) (Nat.pair i.val l.val)) = (S n i l).val) →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode
      (fun x : ℕ =>
        let n := (encodeNat x).length
        let b := (n+2).log2
        decide (2^(D*b) < 2 * (univ.filter fun s : Fin (D*b) → Bool =>
          V (Nat.pair x (pack (p.eval n) (fun j =>
            f (Nat.pair (2^n) (pack (c*b) (s ∘ S n j)).val))).val) = true).card)))

theorem main : H1 → H2 → H3 → OMA.R_opg_p_vs_bpp_R1.H2 := by
  intro hardness design compile p V hV gap
  obtain ⟨pack, hp⟩ := packing
  obtain ⟨c,f,hc,hf,hard⟩ := hardness p V hV pack hp
  obtain ⟨D,S,g,hg,access,overlap⟩ := design p c hc
  have run := compile p c D V f g S pack hp hV hf hg access
  let sim (x : ℕ) :=
    let n := (encodeNat x).length
    let b := (n+2).log2
    decide (2^(D*b) < 2 * (univ.filter fun s : Fin (D*b) → Bool =>
      V (Nat.pair x (pack (p.eval n) (fun j =>
        f (Nat.pair (2^n) (pack (c*b) (s ∘ S n j)).val))).val) = true).card)
  change Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode sim) at run
  suffices eq : sim = (fun x : ℕ =>
      decide (2 ^ p.eval (encodeNat x).length <
        2 * ((range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (Nat.pair x r) = true).card)) by
    rw [eq] at run
    exact run
  funext x
  let n := (encodeNat x).length
  let m := p.eval n
  let b := (n+2).log2
  let F (u : Fin (c*b) → Bool) := f (Nat.pair (2^n) (pack (c*b) u).val)
  let T (w : Fin m → Bool) : ℚ := if V (Nat.pair x (pack m w).val) then 1 else 0
  have close := hybrid (S n) (overlap n) F T (hard x)
  have full : (𝔼 r, T r) =
      ((range (2^m)).filter fun r => V (Nat.pair x r) = true).card / (2^m : ℕ) := by
    rw [expect_eq_sum_div_card]
    have hsum : (∑ r, T r) =
        ∑ r ∈ range (2^m), if V (Nat.pair x r) then (1:ℚ) else 0 := by
      rw [sum_range]
      exact (pack m).sum_comp (fun r => if V (Nat.pair x r.val) then (1:ℚ) else 0)
    rw [hsum, sum_boole, card_univ, Fintype.card_congr (pack m), Fintype.card_fin]
  rw [full, expect_eq_sum_div_card] at close
  dsimp only [T] at close
  rw [sum_boole, card_univ, show Fintype.card (Fin (D*b) → Bool) = 2^(D*b) by simp] at close
  exact vote _ _ (2^m) (2^(D*b)) (by positivity) (by positivity) (gap x) close

end OMA.R_opg_p_vs_bpp_R1_H2_R2
