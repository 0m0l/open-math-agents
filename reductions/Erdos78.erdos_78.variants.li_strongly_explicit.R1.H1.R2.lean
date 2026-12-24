import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Bitwise

/-!
Restrict a disperser on two fixed-width binary words to the desired
dimension. Enlarge the logarithmic exponent by one to absorb the change
of logarithm base and the rounding in the bit width.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R2

open Filter Finset Real ComplexityTheory Turing

private lemma paddedBits_injOn (w : ℕ) :
    Set.InjOn (fun n : ℕ => (List.range w).map n.testBit) {n : ℕ | n < 2 ^ w} := by
  intro u hu v hv h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · have hget := congrArg (fun l : List Bool => l[i]?) h
    simpa [hi] using hget
  · have hwi : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu hwi),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hwi)]

private theorem width_pow_le_log_pow (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (Nat.size n : ℝ) ^ D ≤ (log (n : ℝ)) ^ (D + 1) := by
  let K : ℝ := 1 / log 2 + 1
  have hlim : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (max 1 (K ^ D))] with n hn
  let L := log (n : ℝ)
  have hL : 1 ≤ L := (le_max_left _ _).trans hn
  have hK : K ^ D ≤ L := (le_max_right _ _).trans hn
  have hlog : (Nat.log 2 n : ℝ) ≤ L * (1 / log 2) := by
    simpa [L, Real.logb, div_eq_mul_inv] using Real.natLog_le_logb n 2
  have hsize : Nat.size n ≤ Nat.log 2 n + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hsize' : (Nat.size n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hsize
  have hscale : (Nat.size n : ℝ) ≤ K * L := by
    dsimp [K]
    linarith only [hsize', hlog, hL]
  calc
    (Nat.size n : ℝ) ^ D ≤ (K * L) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hscale _
    _ = K ^ D * L ^ D := mul_pow _ _ _
    _ ≤ L * L ^ D := mul_le_mul_of_nonneg_right hK (pow_nonneg (by positivity) _)
    _ = L ^ (D + 1) := by rw [pow_succ, mul_comm]

/-- The raw-word disperser property from Li, arXiv:2303.06802v2, Theorem 7.6.
Only the two output witnesses are needed. This has the same input model
as the raw disperser leaf for Erdos78.erdos_78.variants.li. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ F : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) F) ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset (List Bool),
      (∀ x ∈ A, x.length = w) → (∀ y ∈ B, y.length = w) →
      w ^ D ≤ A.card → w ^ D ≤ B.card →
      ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B, F (x ++ y) = c

/-- A binary query supplies the bit width in its first field. The machine
passes both vertex labels as little-endian blocks of that width. -/
def H2 : Prop :=
  ∀ F : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) F) →
    IsPolyTime (fun p : ℕ × ℕ × ℕ =>
      F ((List.range (Nat.size p.1)).map p.2.1.testBit ++
         (List.range (Nat.size p.1)).map p.2.2.testBit))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1.H1 := by
  rintro ⟨D, F, hF, hrect⟩ adapt
  let g (p : ℕ × ℕ × ℕ) :=
    F ((List.range (Nat.size p.1)).map p.2.1.testBit ++
       (List.range (Nat.size p.1)).map p.2.2.testBit)
  refine ⟨D + 1, g, adapt F hF, ?_⟩
  obtain ⟨w₀, hrect⟩ := eventually_atTop.mp hrect
  filter_upwards [eventually_ge_atTop (2 ^ w₀), width_pow_le_log_pow D] with n hn hwidth
  intro A B hA hB _ c
  let w := Nat.size n
  have hw₀ : w₀ ≤ w := (Nat.lt_size.mpr hn).le
  have hcut : w ^ D ≤ ⌈(log (n : ℝ)) ^ (D + 1)⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.cast_pow w D).le.trans (hwidth.trans (Nat.le_ceil _))
  let e : Fin n ↪ List Bool :=
    ⟨fun x => (List.range w).map x.val.testBit, by
      intro x y h
      exact Fin.ext (paddedBits_injOn w (x.isLt.trans (Nat.lt_size_self n))
        (y.isLt.trans (Nat.lt_size_self n)) h)⟩
  have wordLength (S : Finset (Fin n)) : ∀ a ∈ S.map e, a.length = w := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_map.mp ha
    change ((List.range w).map x.val.testBit).length = w
    simp
  have hAm : w ^ D ≤ (A.map e).card := by simpa [hA] using hcut
  have hBm : w ^ D ≤ (B.map e).card := by simpa [hB] using hcut
  obtain ⟨a, ha, b, hb, hbit⟩ := hrect w hw₀ (A.map e) (B.map e)
    (wordLength A) (wordLength B) hAm hBm c
  obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
  exact ⟨x, hx, y, hy, hbit⟩

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R2
