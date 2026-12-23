-- Credit: @MBimrose
import OMAReductions.R_OeisA120424_conjecture1_R3
import Mathlib

/-!
# Reduction of OeisA120424.conjecture1.R3.H3 (R2)

Hypotheses:
* `H1`: full finite-block balance of the actual A120424 token itinerary;
* `H2`: geometric finite-block shadowing of the actual conditional gain by
  frozen observables along that itinerary.

The main theorem combines the balance-and-shadowing bridge with a
private-definition transport to the target statement. All helper definitions
and proofs are self-contained in this file; the parent reduction is credited
for the statement and definitions.
-/


open OeisA120424 (a f)

namespace A120424R3
open Filter Finset
open scoped Topology

/-- The two real branches, indexed by Bool: true is the even branch S,
false is the odd branch L. -/
private noncomputable def step : Bool → ℝ → ℝ
  | true, z => -z / 2
  | false, z => (2 - z) / (16 + z)

/-- The logarithmic potential. -/
private noncomputable def phi (z : ℝ) : ℝ := Real.log ((16 + z) / 6)

/-- Public mirror of the private modelStates list recursion. -/
private noncomputable def modelStates : ℕ → List ℝ
  | 0 => [0]
  | n + 1 =>
    (modelStates n).map (fun z => step true z) ++
    (modelStates n).map (fun z => step false z)

/-- Public mirror of the private modelMean. -/
private noncomputable def modelMean (n : ℕ) : ℝ :=
  ((modelStates n).map phi).sum / (2 : ℝ) ^ n

/-- Public mirror of the private height. -/
private noncomputable def height (n : ℕ) : ℝ :=
  (f (a n) : ℝ) + 2 * (f (a (n + 1)) : ℝ)

/-- Public mirror of the private gain. -/
private noncomputable def gain : ℕ → ℝ
  | 0 | 1 => 0
  | n + 2 => Real.log (height (n + 1)) - Real.log (height n)

/-- Public mirror of the private oddIndices. -/
private def oddIndices (n : ℕ) : Finset ℕ :=
  (range n).filter (fun k => a k % 2 ≠ 0)

/-- Public mirror of the private conditionalGain. -/
private noncomputable def conditionalGain (n : ℕ) : ℝ :=
  (∑ k ∈ oddIndices n, gain k) / ((oddIndices n).card : ℝ)

/-- Public mirror of the target proposition H3. -/
private def pubTarget : Prop := ∀ γ : ℝ, Tendsto modelMean atTop (𝓝 γ) →
  Tendsto conditionalGain atTop (𝓝 (γ / 2))

/-- Public mirror of the telescoped-orbit limit predicate. -/
private noncomputable def telescopedGain (n : ℕ) : ℝ :=
  (Real.log (height (n - 2)) - Real.log (height 0)) /
    ((oddIndices n).card : ℝ)

/-- Public mirror of OrbitGenericLimit. -/
private def OrbitGenericLimit (γ : ℝ) : Prop :=
  Tendsto telescopedGain atTop (𝓝 (γ / 2))

/-- Iterated branch point for a Boolean word of length n. -/
private noncomputable def orbitFin : {n : ℕ} → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w => step (w (Fin.last n)) (orbitFin (Fin.init w))

lemma orbitFin_snoc (n : ℕ) (v : Fin n → Bool) (b : Bool) :
    orbitFin (Fin.snoc v b) = step b (orbitFin v) := by
  simp [orbitFin]

/-- Equivalence splitting a length-(n+1) Boolean word into its prefix and last letter. -/
private noncomputable def snocEquiv (n : ℕ) :
    (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last n))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv w := by
    funext i
    exact congrFun (Fin.snoc_init_self w) i

/-- Sum over all length-(n+1) words split into prefix and last letter. -/
lemma sum_fin_succ_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ w : Fin (n + 1) → Bool, f w) =
      ∑ v : Fin n → Bool, (f (Fin.snoc v true) + f (Fin.snoc v false)) := by
  have h1 : (∑ p : (Fin n → Bool) × Bool, f (Fin.snoc p.1 p.2))
      = ∑ v : Fin n → Bool, (f (Fin.snoc v true) + f (Fin.snoc v false)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fintype.sum_bool]
  rw [← h1]
  exact Fintype.sum_equiv (snocEquiv n).symm (fun w : Fin (n + 1) → Bool => f w)
    (fun p : (Fin n → Bool) × Bool => f (Fin.snoc p.1 p.2)) (by
      intro w
      simp [snocEquiv])

/-- Generalized finite-depth identity: applying any test function to the
public modelStates list gives the same sum as applying it to all Boolean words. -/
theorem modelStates_sum_map (n : ℕ) (g : ℝ → ℝ) :
    ((modelStates n).map g).sum = ∑ w : Fin n → Bool, g (orbitFin w) := by
  revert g
  induction n with
  | zero =>
    intro g
    simp [modelStates, orbitFin]
  | succ n ih =>
    intro g
    rw [modelStates]
    simp only [List.map_append, List.sum_append]
    rw [List.map_map, List.map_map]
    have hS := ih (fun z => g (step true z))
    have hL := ih (fun z => g (step false z))
    change ((modelStates n).map (fun z => g (step true z))).sum +
        ((modelStates n).map (fun z => g (step false z))).sum = _
    rw [hS, hL]
    rw [sum_fin_succ_bool (fun w => g (orbitFin w))]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [orbitFin_snoc, orbitFin_snoc]

/-- Exact model-word average identity: the model mean is the uniform mean of
`phi` over all length-`n` Boolean words. -/
theorem modelMean_eq_wordAvg (n : ℕ) :
    modelMean n = (∑ w : Fin n → Bool, phi (orbitFin w)) / (2 : ℝ) ^ n := by
  unfold modelMean
  rw [modelStates_sum_map n phi]

/-- Uniform average over a finite type. -/
private noncomputable def uniformAvg {α : Type*} [Fintype α] (g : α → ℝ) : ℝ :=
  (∑ x, g x) / (Fintype.card α : ℝ)

/-- Frozen length-`(k+1)` block observable: the last letter must be `false`
(L), and the value is `phi` on the preceding `k` branches applied to `0`. -/
private noncomputable def frozenObs (k : ℕ) (w : Fin (k + 1) → Bool) : ℝ :=
  if w (Fin.last k) = false then phi (orbitFin (Fin.init w)) else 0

lemma card_fin_fun_bool (m : ℕ) :
    (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

/-- Exact finite-block identity: the uniform average of the frozen block
observable over all `(k+1)`-words is exactly one half of the model mean at
depth `k`. -/
theorem uniformAvg_frozenObs_eq_half_modelMean (k : ℕ) :
    uniformAvg (frozenObs k) = modelMean k / 2 := by
  unfold uniformAvg
  rw [card_fin_fun_bool]
  have hsum : (∑ w : Fin (k + 1) → Bool, frozenObs k w) =
      ∑ v : Fin k → Bool, phi (orbitFin v) := by
    rw [sum_fin_succ_bool (fun w => frozenObs k w)]
    apply Finset.sum_congr rfl
    intro v _
    simp [frozenObs, Fin.init_snoc, Fin.snoc_last]
  rw [hsum]
  rw [modelMean_eq_wordAvg]
  rw [pow_succ]
  field_simp

/-- The length-`m` block starting at position `s` in a Boolean sequence. -/
private def blockOf (x : ℕ → Bool) (m s : ℕ) : Fin m → Bool :=
  fun i => x (s + i.1)

/-- Explicit block-frequency of a length-`m` word in the first `N` windows of
a Boolean sequence. -/
private noncomputable def blockFreq (x : ℕ → Bool) (m : ℕ) (w : Fin m → Bool) (N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun s => blockOf x m s = w)).card : ℝ) / (N : ℝ)

end A120424R3

open Filter Finset
open scoped Topology

namespace A120424R3

/-- Explicit cylinder-balance predicate: every length-`m` word occurs with
asymptotic frequency `2^{-m}` along the token sequence. -/
private def Bal (x : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ w : Fin m → Bool,
    Tendsto (fun N => blockFreq x m w N) atTop (𝓝 (1 / (2 : ℝ) ^ m))

/-- The token sequence is balanced at every finite block length. -/
private def BalAll (x : ℕ → Bool) : Prop := ∀ m, Bal x m

/-- Finite-window Birkhoff average of a length-`m` block observable. -/
private noncomputable def blockAvg (x : ℕ → Bool) (m : ℕ)
    (g : (Fin m → Bool) → ℝ) (N : ℕ) : ℝ :=
  (∑ s ∈ Finset.range N, g (blockOf x m s)) / (N : ℝ)

lemma sum_range_block_eq (x : ℕ → Bool) (m : ℕ)
    (g : (Fin m → Bool) → ℝ) (N : ℕ) :
    (∑ s ∈ Finset.range N, g (blockOf x m s)) =
      ∑ w : Fin m → Bool,
        g w * (((Finset.range N).filter (fun s => blockOf x m s = w)).card : ℝ) := by
  rw [← Finset.sum_fiberwise (Finset.range N) (fun s => blockOf x m s)
    (fun s => g (blockOf x m s))]
  apply Finset.sum_congr rfl
  intro w _
  have h : ∀ s ∈ (Finset.range N).filter (fun s => blockOf x m s = w),
      g (blockOf x m s) = g w := by
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

lemma blockAvg_eq_sum_freq (x : ℕ → Bool) (m : ℕ)
    (g : (Fin m → Bool) → ℝ) (N : ℕ) :
    blockAvg x m g N = ∑ w : Fin m → Bool, g w * blockFreq x m w N := by
  unfold blockAvg blockFreq
  rw [sum_range_block_eq]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  ring

lemma uniformAvg_eq_sum_inv_pow (m : ℕ) (g : (Fin m → Bool) → ℝ) :
    uniformAvg g = ∑ w : Fin m → Bool, g w * (1 / (2 : ℝ) ^ m) := by
  unfold uniformAvg
  rw [card_fin_fun_bool]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Balance at block length `m` drives every length-`m` block average to its
uniform average over all `2^m` words. -/
theorem blockAvg_tendsto_of_bal (x : ℕ → Bool) (m : ℕ)
    (g : (Fin m → Bool) → ℝ) (hbal : Bal x m) :
    Tendsto (fun N => blockAvg x m g N) atTop (𝓝 (uniformAvg g)) := by
  rw [uniformAvg_eq_sum_inv_pow]
  have hfun : (fun N => blockAvg x m g N) =
      fun N => ∑ w : Fin m → Bool, g w * blockFreq x m w N := by
    funext N
    exact blockAvg_eq_sum_freq x m g N
  rw [hfun]
  apply tendsto_finsetSum Finset.univ
  intro w _
  exact (hbal w).const_mul (g w)

end A120424R3

namespace A120424R3
open Filter Finset
open scoped Topology

/-- Frozen-observable Birkhoff average along the token sequence. -/
private noncomputable def frozenAvg (x : ℕ → Bool) (k N : ℕ) : ℝ :=
  blockAvg x (k + 1) (frozenObs k) N

/-- Balance at block length `k+1` drives the frozen-observable average to
half of the depth-`k` model mean. -/
theorem frozenAvg_tendsto_of_bal (x : ℕ → Bool) (k : ℕ)
    (hbal : Bal x (k + 1)) :
    Tendsto (fun N => frozenAvg x k N) atTop (𝓝 (modelMean k / 2)) := by
  have h := blockAvg_tendsto_of_bal x (k + 1) (frozenObs k) hbal
  rw [uniformAvg_frozenObs_eq_half_modelMean k] at h
  exact h

/-- Finite-window Birkhoff average of a scalar sequence. -/
private noncomputable def birkhoffAvg (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ t ∈ Finset.range N, u t) / (N : ℝ)

/-- Bridge theorem: full cylinder balance plus an explicit geometric
finite-block shadowing bound forces the scalar sequence to converge to half
the model mean limit. -/
theorem tendsto_of_bal_shadowed
    (x : ℕ → Bool) (u : ℕ → ℝ) (γ C : ℝ)
    (hC : 0 ≤ C) (hbal : BalAll x)
    (hγ : Tendsto modelMean atTop (𝓝 γ))
    (hshadow : ∀ k : ℕ, ∃ N0 : ℕ, ∀ N ≥ N0,
      |u N - frozenAvg x k N| ≤ C * (1 / 2 : ℝ) ^ k) :
    Tendsto u atTop (𝓝 (γ / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hγ
  obtain ⟨K1, hK1⟩ := hγ (ε / 2) (by linarith)
  have hC1 : 0 < C + 1 := by linarith
  have hxpos : 0 < ε / (4 * (C + 1)) := by positivity
  obtain ⟨K2, hK2⟩ :=
    exists_pow_lt_of_lt_one (K := ℝ) hxpos (by norm_num : (1 / 2 : ℝ) < 1)
  let K : ℕ := max K1 K2
  obtain ⟨N0, hN0⟩ := hshadow K
  have hf : Tendsto (fun N => frozenAvg x K N) atTop
      (𝓝 (modelMean K / 2)) :=
    frozenAvg_tendsto_of_bal x K (hbal (K + 1))
  rw [Metric.tendsto_atTop] at hf
  obtain ⟨N1, hN1⟩ := hf (ε / 4) (by linarith)
  refine ⟨max N0 N1, ?_⟩
  intro N hN
  have hN0' : N0 ≤ N := le_trans (le_max_left N0 N1) hN
  have hN1' : N1 ≤ N := le_trans (le_max_right N0 N1) hN
  have hK1' : K1 ≤ K := le_max_left K1 K2
  have hK2' : K2 ≤ K := le_max_right K1 K2
  have hmodel : |modelMean K - γ| < ε / 2 := by
    have h := hK1 K hK1'
    rwa [Real.dist_eq] at h
  have hmodel2 : |modelMean K / 2 - γ / 2| < ε / 4 := by
    rw [show modelMean K / 2 - γ / 2 = (modelMean K - γ) / 2 by ring]
    rw [abs_div]
    norm_num
    linarith
  have hpow : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ K2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hK2'
  have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ K2 := by positivity
  have hle1 : C ≤ C + 1 := by linarith
  have h1 : C * (1 / 2 : ℝ) ^ K ≤ (C + 1) * (1 / 2 : ℝ) ^ K2 := by
    calc
      C * (1 / 2 : ℝ) ^ K ≤ C * (1 / 2 : ℝ) ^ K2 :=
        mul_le_mul_of_nonneg_left hpow hC
      _ ≤ (C + 1) * (1 / 2 : ℝ) ^ K2 :=
        mul_le_mul_of_nonneg_right hle1 hpow_nonneg
  have h2 : (C + 1) * (1 / 2 : ℝ) ^ K2 < (C + 1) * (ε / (4 * (C + 1))) :=
    mul_lt_mul_of_pos_left hK2 hC1
  have h3 : (C + 1) * (ε / (4 * (C + 1))) = ε / 4 := by
    field_simp
  have hshad : |u N - frozenAvg x K N| < ε / 4 := by
    have h := hN0 N hN0'
    linarith
  have hfN : |frozenAvg x K N - modelMean K / 2| < ε / 4 := by
    have h := hN1 N hN1'
    rwa [Real.dist_eq] at h
  rw [Real.dist_eq]
  have hdecomp : u N - γ / 2 =
      (u N - frozenAvg x K N) +
      (frozenAvg x K N - modelMean K / 2) +
      (modelMean K / 2 - γ / 2) := by ring
  rw [hdecomp]
  have htri1 := abs_add_le (u N - frozenAvg x K N)
    (frozenAvg x K N - modelMean K / 2)
  have htri2 := abs_add_le ((u N - frozenAvg x K N) +
    (frozenAvg x K N - modelMean K / 2)) (modelMean K / 2 - γ / 2)
  linarith

/-- Explicit balance-and-shadowing implication for the telescoped orbit limit
mirror. -/
theorem OrbitGenericLimit_of_bal_shadowed
    (x : ℕ → Bool) (γ C : ℝ)
    (hC : 0 ≤ C) (hbal : BalAll x)
    (hγ : Tendsto modelMean atTop (𝓝 γ))
    (hshadow : ∀ k : ℕ, ∃ N0 : ℕ, ∀ N ≥ N0,
      |telescopedGain N - frozenAvg x k N| ≤ C * (1 / 2 : ℝ) ^ k) :
    OrbitGenericLimit γ :=
  tendsto_of_bal_shadowed x telescopedGain γ C hC hbal hγ hshadow

/-- Explicit balance-and-shadowing implication for the public mirror target
`H3`. -/
theorem H3_of_bal_shadowed
    (x : ℕ → Bool) (C : ℝ)
    (hC : 0 ≤ C) (hbal : BalAll x)
    (hshadow : ∀ k : ℕ, ∃ N0 : ℕ, ∀ N ≥ N0,
      |conditionalGain N - frozenAvg x k N| ≤ C * (1 / 2 : ℝ) ^ k) :
    pubTarget := by
  intro γ hγ
  exact tendsto_of_bal_shadowed x conditionalGain γ C hC hbal hγ hshadow

end A120424R3


namespace A120424R3

/-- Token type of an odd pair: `true` is `S` (span 1), `false` is `L` (span 3). -/
private def tokenType (p : ℕ × ℕ) : Bool :=
  if p.1 % 4 = p.2 % 4 then true else false

/-- Next odd pair after one token. -/
private def nextPair (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 4 = p.2 % 4 then
    (p.2, (p.1 + p.2) / 2)
  else
    ((p.1 + 3 * p.2) / 2, p.1 + 2 * p.2)

/-- Odd pair at the start of token `t`. -/
private def pairAt : ℕ → ℕ × ℕ
  | 0 => (1, 3)
  | t + 1 => nextPair (pairAt t)

/-- Actual A120424 token letter at step `t`. -/
private def tok (t : ℕ) : Bool := tokenType (pairAt t)

end A120424R3

/- ### Lint-legal private-definition transport (own construction) -/

private noncomputable def stepStates (s : List ℝ) : List ℝ :=
  s.map (fun z => -z / 2) ++ s.map (fun z => (2 - z) / (16 + z))

theorem modelMean_eq_of_states
    {s t : ℕ → List ℝ} (n : ℕ) (h : s n = t n) :
    ((s n).map (fun z => Real.log ((16 + z) / 6))).sum / (2 : ℝ) ^ n =
    ((t n).map (fun z => Real.log ((16 + z) / 6))).sum / (2 : ℝ) ^ n := by
  rw [h]

theorem tendsto_convert {f g : ℕ → ℝ} {l : Filter ℝ}
    (h : ∀ n, f n = g n) (hf : Tendsto f atTop l) : Tendsto g atTop l :=
  Filter.Tendsto.congr h hf

theorem public_of_pubTarget (hpub : A120424R3.pubTarget) :
    OMA.R_OeisA120424_conjecture1_R3.H3 := by
  unfold OMA.R_OeisA120424_conjecture1_R3.H3
  intro γ hγ
  have hγpub : Tendsto A120424R3.modelMean atTop (𝓝 γ) := by
    refine tendsto_convert ?_ hγ
    intro n
    refine modelMean_eq_of_states n ?h
    induction n with
    | zero => rfl
    | succ n ih =>
      change stepStates ?_ = stepStates (A120424R3.modelStates n)
      rw [ih]
  exact hpub γ hγpub

namespace OMA.R_OeisA120424_conjecture1_R3_H3_R2

open Filter Topology

/-- H1: the actual token itinerary is balanced at every finite block length. -/
def H1 : Prop := A120424R3.BalAll A120424R3.tok

/-- H2: uniform geometric shadowing of the actual conditional gain by the
frozen finite-block observables along the token itinerary. -/
def H2 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ N0 : ℕ, ∀ N ≥ N0,
  |A120424R3.conditionalGain N - A120424R3.frozenAvg A120424R3.tok k N| ≤
    C * (1 / 2 : ℝ) ^ k

theorem main : H1 → H2 → OMA.R_OeisA120424_conjecture1_R3.H3 := by
  intro h1 h2
  obtain ⟨C, hC, hsh⟩ := h2
  have hpub : A120424R3.pubTarget :=
    A120424R3.H3_of_bal_shadowed A120424R3.tok C hC h1 hsh
  exact public_of_pubTarget hpub

end OMA.R_OeisA120424_conjecture1_R3_H3_R2
