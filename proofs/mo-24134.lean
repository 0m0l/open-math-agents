import OMAStatements.S_mo_24134
import Mathlib

namespace OMA.HodgeComp
open Filter Topology Finset Function
noncomputable section
alias sma := smul_mul_assoc
alias tp := tendsto_pi_nhds
alias msc := mul_smul_comm
alias mll := mul_le_mul_of_nonneg_left
alias mlr := mul_le_mul_of_nonneg_right
alias rnn := Real.norm_of_nonneg
abbrev Tn {α : Type*} [TopologicalSpace α] (u : ℕ → α) (y : α) : Prop := Tendsto u atTop (𝓝 y)
abbrev J := ℤ × ℤ
abbrev Mr (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Mc (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Gn (n : ℕ) := GL (Fin n) ℝ
abbrev Cf (n : ℕ) := C(ℂˣ, Mr n)
section abstractpart
open NormedSpace
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
 [CompleteSpace B] [ProperSpace B]
lemma ex_add (X : B) (s t : ℝ) : exp ((s + t) • X) = exp (s • X) * exp (t • X) := by
 letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
 rw [add_smul]
 exact exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)
def E (X : B) (s : ℝ) : Bˣ where
 val := exp (s • X)
 inv := exp ((-s) • X)
 val_inv := by rw [← ex_add, add_neg_cancel, zero_smul, exp_zero]
 inv_val := by rw [← ex_add, neg_add_cancel, zero_smul, exp_zero]
lemma E_add (X : B) (s t : ℝ) : E X (s + t) = E X s * E X t := Units.ext (ex_add X s t)
lemma E_zero (X : B) : E X 0 = 1 := Units.ext (by
 show exp ((0 : ℝ) • X) = 1
 rw [zero_smul, exp_zero])
lemma E_neg (X : B) (s : ℝ) : E X (-s) = (E X s)⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← E_add, neg_add_cancel, E_zero]
lemma E_smul (X : B) (c s : ℝ) : E (c • X) s = E X (s * c) := Units.ext (by
 show exp (s • c • X) = exp ((s * c) • X)
 rw [smul_smul])
lemma E_negX (X : B) (s : ℝ) : E (-X) s = E X (-s) := by rw [← neg_one_smul ℝ X, E_smul, mul_neg_one]
lemma E_pow (X : B) (s : ℝ) (n : ℕ) : (E X s) ^ n = E X (n * s) := by
 induction n with
 | zero => rw [pow_zero, Nat.cast_zero, zero_mul, E_zero]
 | succ n ih =>
  rw [pow_succ, ih, ← E_add]
  congr 1
  push_cast
  ring
lemma E_conj (g : Bˣ) (X : B) (s : ℝ) : E (g.1 * X * g⁻¹.1) s = g * E X s * g⁻¹ := Units.ext (by
 letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
 have h : s • (g.1 * X * g⁻¹.1) = g.1 * (s • X) * g⁻¹.1 := by rw [msc, sma]
 show exp (s • (g.1 * X * g⁻¹.1)) = g.1 * exp (s • X) * g⁻¹.1
 rw [h]
 exact exp_units_conj g (s • X))
lemma E_deriv (X : B) (t : ℝ) : HasDerivAt (fun s : ℝ => (E X s).1) ((E X t).1 * X) t := by exact hasDerivAt_exp_smul_const X t
lemma E_cont (X : B) : Continuous (fun s : ℝ => (E X s).1) := continuous_iff_continuousAt.2 fun t => (E_deriv X t).continuousAt
lemma E_tend0 {t : ℕ → ℝ} (ht : Tn t 0) (X : B) : Tn (fun k => (E X (t k)).1) 1 := by
 have h : Tn (fun k => (E X (t k)).1) ((E X 0).1) := ((E_cont X).tendsto 0).comp ht
 rwa [E_zero, Units.val_one] at h
lemma E_tend {t : ℕ → ℝ} (h0 : ∀ k, 0 < t k) (ht : Tn t 0) (X : B) : Tn (fun k => (t k)⁻¹ • ((E X (t k)).1 - 1)) X := by
 have h := (E_deriv X 0).tendsto_slope_zero
 have e : (E X 0).1 * X = X := by rw [E_zero, Units.val_one, one_mul]
 rw [e] at h
 have h2 : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun k => (h0 k).ne'⟩
 refine (h.comp h2).congr fun k => ?_
 show (t k)⁻¹ • ((E X (0 + t k)).1 - (E X 0).1) = _
 rw [zero_add, E_zero, Units.val_one]
lemma pow_est {a b : B} {M : ℝ} (hM : 1 ≤ M) (h1 : ‖(1 : B)‖ ≤ 1) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
  (n : ℕ) : ‖a ^ n‖ ≤ M ^ n ∧ ‖a ^ n - b ^ n‖ ≤ n * M ^ n * ‖a - b‖ := by
 have hM0 : 0 ≤ M := zero_le_one.trans hM
 induction n with
 | zero => simpa using h1
 | succ n ih =>
  obtain ⟨i1, i2⟩ := ih
  have k1 : ‖a ^ (n + 1)‖ ≤ M ^ (n + 1) := by
   rw [pow_succ, pow_succ]
   exact (norm_mul_le _ _).trans (mul_le_mul i1 ha (norm_nonneg _) (pow_nonneg hM0 n))
  refine ⟨k1, ?_⟩
  have e : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
   rw [pow_succ, pow_succ, mul_sub, sub_mul]
   abel
  have hp : M ^ n ≤ M ^ (n + 1) := pow_le_pow_right₀ hM (Nat.le_succ n)
  have j1 : ‖a ^ n * (a - b)‖ ≤ M ^ (n + 1) * ‖a - b‖ := (norm_mul_le _ _).trans (mlr (i1.trans hp) (norm_nonneg _))
  have j2 : ‖(a ^ n - b ^ n) * b‖ ≤ n * M ^ (n + 1) * ‖a - b‖ := by
   calc ‖(a ^ n - b ^ n) * b‖ ≤ ‖a ^ n - b ^ n‖ * ‖b‖ := norm_mul_le _ _
    _ ≤ (n * M ^ n * ‖a - b‖) * M := mul_le_mul i2 hb (norm_nonneg _)
     (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 n)) (norm_nonneg _))
    _ = n * M ^ (n + 1) * ‖a - b‖ := by rw [pow_succ]; ring
  rw [e]
  calc ‖a ^ n * (a - b) + (a ^ n - b ^ n) * b‖
    ≤ ‖a ^ n * (a - b)‖ + ‖(a ^ n - b ^ n) * b‖ := norm_add_le _ _
   _ ≤ M ^ (n + 1) * ‖a - b‖ + n * M ^ (n + 1) * ‖a - b‖ := add_le_add j1 j2
   _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * ‖a - b‖ := by push_cast; ring
lemma nb (h1 : ‖(1 : B)‖ ≤ 1) {y : B} {r : ℝ} (h : ‖y - 1‖ ≤ r) : ‖y‖ ≤ 1 + r := by
 have h2 := norm_add_le (y - 1) 1
 rw [sub_add_cancel] at h2
 linarith
lemma lim_exp (h1 : ‖(1 : B)‖ ≤ 1) {g : ℕ → B} {t : ℕ → ℝ} (h0 : ∀ k, 0 < t k)
  (ht : Tn t 0) {X : B}
  (hg : Tn (fun k => (t k)⁻¹ • (g k - 1)) X) {s : ℝ} (hs : 0 ≤ s) : Tn (fun k => g k ^ ⌊s / t k⌋₊) ((E X s).1) := by
 obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, ∀ k, n k = ⌊s / t k⌋₊ := ⟨_, fun _ => rfl⟩
 simp only [← hn]
 have n1 : ∀ k, (n k : ℝ) * t k ≤ s := fun k => by
  have h := Nat.floor_le (div_nonneg hs (h0 k).le)
  rw [hn]
  exact (le_div_iff₀ (h0 k)).1 h
 have n2 : ∀ k, s - t k ≤ (n k : ℝ) * t k := fun k => by
  have h := (div_lt_iff₀ (h0 k)).1 (Nat.lt_floor_add_one (s / t k))
  rw [← hn, add_mul, one_mul] at h
  linarith
 have n3 : Tn (fun k => (n k : ℝ) * t k) s := by
  have a : Tn (fun k => s - t k) s := by simpa using (tendsto_const_nhds (x := s)).sub ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds n2 n1
 have e1 : Tn (fun k => (E X (t k)).1 ^ n k) ((E X s).1) := by
  refine (((E_cont X).tendsto s).comp n3).congr fun k => ?_
  show (E X ((n k : ℝ) * t k)).1 = _
  rw [← E_pow, Units.val_pow_eq_pow_val]
 obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → B, ∀ k, δ k = (t k)⁻¹ • (g k - 1) - (t k)⁻¹ • ((E X (t k)).1 - 1) := ⟨_, fun _ => rfl⟩
 have hd : Tn δ 0 := by
  have h := hg.sub (E_tend h0 ht X)
  rw [sub_self] at h
  exact h.congr fun k => (hδ k).symm
 obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = ‖X‖ + 1 := ⟨_, rfl⟩
 have hC : 0 ≤ C := by rw [hCd]; positivity
 have hXC : ‖X‖ < C := by rw [hCd]; exact lt_add_one _
 have b1 : ∀ᶠ k in atTop, ‖(t k)⁻¹ • (g k - 1)‖ < C := hg.norm.eventually_lt_const hXC
 have b2 : ∀ᶠ k in atTop, ‖(t k)⁻¹ • ((E X (t k)).1 - 1)‖ < C := (E_tend h0 ht X).norm.eventually_lt_const hXC
 have key : ∀ (y : B) (r : ℝ), 0 < r → ‖r⁻¹ • (y - 1)‖ < C → ‖y‖ ≤ 1 + C * r := by
  intro y r hr h
  rw [norm_smul, norm_inv, rnn hr.le, inv_mul_lt_iff₀ hr] at h
  exact nb h1 (by linarith)
 have main : Tn (fun k => g k ^ n k - (E X (t k)).1 ^ n k) 0 := by
  have hd' : Tn (fun k => Real.exp (C * s) * s * ‖δ k‖) 0 := by simpa using hd.norm.const_mul (Real.exp (C * s) * s)
  refine squeeze_zero_norm' ?_ hd'
  filter_upwards [b1, b2] with k hk1 hk2
  have hCt : 0 ≤ C * t k := mul_nonneg hC (h0 k).le
  have p := (pow_est (by linarith) h1 (key _ _ (h0 k) hk1) (key _ _ (h0 k) hk2) (n k)).2
  have q : (1 + C * t k) ^ n k ≤ Real.exp (C * s) := by
   calc (1 + C * t k) ^ n k ≤ (Real.exp (C * t k)) ^ n k := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (C * t k)]) _
    _ = Real.exp (n k * (C * t k)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (C * s) := Real.exp_le_exp.2 (by
      have := mll (n1 k) hC
      linarith [mul_left_comm (n k : ℝ) C (t k)])
  have r : ‖g k - (E X (t k)).1‖ = t k * ‖δ k‖ := by rw [hδ, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, rnn (h0 k).le, mul_inv_cancel_left₀ (h0 k).ne']
  calc ‖g k ^ n k - (E X (t k)).1 ^ n k‖
    ≤ n k * (1 + C * t k) ^ n k * ‖g k - (E X (t k)).1‖ := p
   _ = (1 + C * t k) ^ n k * ((n k * t k) * ‖δ k‖) := by rw [r]; ring
   _ ≤ Real.exp (C * s) * (s * ‖δ k‖) := mul_le_mul q (mlr (n1 k) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h0 k).le) (norm_nonneg _))
      (Real.exp_pos _).le
   _ = Real.exp (C * s) * s * ‖δ k‖ := by ring
 have h := main.add e1
 rw [zero_add] at h
 exact h.congr fun k => sub_add_cancel _ _
def Cl (G : Subgroup Bˣ) : Prop := ∀ (u : ℕ → Bˣ) (v : Bˣ), (∀ k, u k ∈ G) → Tn (fun k => (u k).1) v.1 → v ∈ G
def Li (g0 : Bˣ) (D : Set B) : Prop := ∀ (h : ℕ → B) (d : ℕ → ℝ) (Y : B), (∀ k, h k ∈ D) → Tn h g0.1 → Tn (fun k => (d k)⁻¹ • (h k - g0)) Y → ∃ X : B, X * g0 - g0 * X = Y
def SS {B : Type*} [Ring B] (g : Bˣ) : Prop := ∀ X Z : B, Z * g = X * g - g * X → Z * g = g * Z → Z = 0
lemma lie_lim (h1 : ‖(1 : B)‖ ≤ 1) {G : Subgroup Bˣ} (hG : Cl G) {g : ℕ → Bˣ}
   (hg : ∀ k, g k ∈ G) {t : ℕ → ℝ} (h0 : ∀ k, 0 < t k) (ht : Tn t 0) {X : B}
   (hX : Tn (fun k => (t k)⁻¹ • ((g k).1 - 1)) X) (s : ℝ) : E X s ∈ G := by
 have pos : ∀ s : ℝ, 0 ≤ s → E X s ∈ G := fun s hs =>
   hG (fun k => g k ^ ⌊s / t k⌋₊) _ (fun k => G.pow_mem (hg k) _) (by simpa only [Units.val_pow_eq_pow_val] using lim_exp h1 h0 ht hX hs)
 rcases le_total 0 s with h | h
 · exact pos s h
 · have h2 := G.inv_mem (pos (-s) (by linarith))
   rwa [E_neg, inv_inv] at h2
def lie (h1 : ‖(1 : B)‖ ≤ 1) {G : Subgroup Bˣ} (hG : Cl G) : Submodule ℝ B where
 carrier := {X | ∀ s, E X s ∈ G}
 zero_mem' := fun s => by
  have h : E (0 : B) s = 1 := Units.ext (by
   show exp (s • (0 : B)) = 1
   rw [smul_zero, exp_zero])
  rw [h]
  exact G.one_mem
 smul_mem' := fun c X hX s => by
  rw [E_smul]
  exact hX _
 add_mem' := by
  intro X Z hX hZ
  have h0 : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have ht : Tn (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) 0 := tendsto_one_div_add_atTop_nhds_zero_nat
  intro s
  refine lie_lim h1 hG (g := fun k => E X (1 / ((k : ℝ) + 1)) * E Z (1 / ((k : ℝ) + 1)))
   (fun k => G.mul_mem (hX _) (hZ _)) h0 ht ?_ s
  have h := ((E_tend h0 ht X).mul (E_tend0 ht Z)).add (E_tend h0 ht Z)
  rw [mul_one] at h
  refine h.congr fun k => ?_
  rw [Units.val_mul, sma, ← smul_add, sub_mul, one_mul]
  congr 1
  abel
lemma lie_conj {G : Subgroup Bˣ} {g : Bˣ} (hg : g ∈ G) {X : B} (hX : ∀ s, E X s ∈ G) (s : ℝ) : E (g.1 * X * g⁻¹.1) s ∈ G := by
 rw [E_conj]
 exact G.mul_mem (G.mul_mem hg (hX s)) (G.inv_mem hg)
lemma solve_in (L : Submodule ℝ B) (g : Bˣ) (hL : ∀ X ∈ L, g.1 * X * g⁻¹.1 ∈ L)
  (hss : SS g) {W X0 : B} (hW : W ∈ L)
  (h : W * g = X0 * g - g * X0) : ∃ X ∈ L, X * g - g * X = W * g := by
 let T : B →ₗ[ℝ] B := LinearMap.id -
  (LinearMap.mulLeft ℝ g.1).comp (LinearMap.mulRight ℝ g⁻¹.1)
 have hT : ∀ X, T X = X - g * X * g⁻¹.1 := fun X => by
  show X - g * (X * g⁻¹.1) = _
  rw [mul_assoc]
 have hTg : ∀ X, T X * g = X * g - g * X := fun X => by rw [hT, sub_mul, Units.inv_mul_cancel_right]
 have hTL : ∀ X ∈ L, T X ∈ L := fun X hX => by
  rw [hT]
  exact L.sub_mem hX (hL X hX)
 let N : L →ₗ[ℝ] L := T.restrict hTL
 have key : ∀ X, T (T X) = 0 → T X = 0 := fun X hX => hss X (T X) (hTg X) (by
  have h2 := hTg (T X)
  rw [hX, zero_mul] at h2
  exact sub_eq_zero.1 h2.symm)
 have hdis : Disjoint (LinearMap.range N) (LinearMap.ker N) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ hx
  have h2 : T (T x.1) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
  exact Subtype.ext (key x h2)
 have htop := Submodule.eq_top_of_disjoint _ _ (LinearMap.finrank_range_add_finrank_ker N).ge hdis
 have hm : (⟨W, hW⟩ : L) ∈ LinearMap.range N ⊔ LinearMap.ker N := by
  rw [htop]
  exact Submodule.mem_top
 obtain ⟨_, ⟨x, rfl⟩, z, hz, e⟩ := Submodule.mem_sup.1 hm
 have e' : T x.1 + z.1 = W := congrArg Subtype.val e
 have hz0 : T z.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hz)
 have hWT : T X0 = W := (Units.mul_left_inj g).1 ((hTg X0).trans h.symm)
 have hz1 : z.1 = T (X0 - x) := by
  rw [map_sub, hWT, ← e']
  abel
 have hz2 : z.1 = 0 := by
  rw [hz1]
  exact key _ (by rw [← hz1]; exact hz0)
 refine ⟨x, x.2, ?_⟩
 rw [← hTg, ← e', hz2, add_zero]
lemma E_small : ∃ δ : ℝ, 0 < δ ∧ ∀ (X : B) (s : ℝ), ‖s • X‖ < δ → ‖(E X s).1 - 1‖ ≤ 2 * ‖s • X‖ := by
 have h := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)).isLittleO
 have h2 := h.def one_pos
 obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h2
 refine ⟨δ, hδ, fun X s hs => ?_⟩
 have h3 := H (y := s • X) (by rwa [dist_zero_right])
 simp only [exp_zero, sub_zero, one_mul, ContinuousLinearMap.one_apply] at h3
 show ‖exp (s • X) - 1‖ ≤ _
 calc ‖exp (s • X) - 1‖ = ‖(exp (s • X) - 1 - s • X) + s • X‖ := by rw [sub_add_cancel]
  _ ≤ ‖exp (s • X) - 1 - s • X‖ + ‖s • X‖ := norm_add_le _ _
  _ ≤ 2 * ‖s • X‖ := by linarith
lemma alg (c : ℝ) (a b h g : B) : c • (a - 1) * (h * b) + h * (c • (b - 1)) + c • (h - g) = c • (a * h * b - g) := by
 rw [sma, msc, ← smul_add, ← smul_add]
 congr 1
 simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
 abel
def Gd (G : Subgroup Bˣ) (g0 h : Bˣ) (C : ℝ) : Prop := ∃ X : B, (∀ s, E X s ∈ G) ∧ ‖X‖ ≤ C ∧ ‖(E X (-‖h.1 - g0‖)).1 * h * (E X ‖h.1 - g0‖).1 - g0‖ ≤ ‖h.1 - g0‖ / 8
lemma step (h1 : ‖(1 : B)‖ ≤ 1) {G : Subgroup Bˣ} (hG : Cl G) {g0 : Bˣ} (hg0 : g0 ∈ G)
  {D : Set B} (hl : Li g0 D) (hs : SS g0) : ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ h : Bˣ, h ∈ G → h.1 ∈ D → h.1 ≠ g0 → ‖h.1 - g0‖ < ε → Gd G g0 h C := by
 by_contra hcon
 have hk : ∀ k : ℕ, ∃ h : Bˣ, h ∈ G ∧ h.1 ∈ D ∧ h.1 ≠ g0 ∧ ‖h.1 - g0‖ < 1 / ((k : ℝ) + 1) ∧ ¬ Gd G g0 h (k + 1) := by
  intro k
  by_contra hk
  push_neg at hk
  exact hcon ⟨k + 1, by positivity, 1 / ((k : ℝ) + 1), by positivity, hk⟩
 choose h hG' hD hne hlt hX using hk
 obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = ‖(h k).1 - g0‖ := ⟨_, fun _ => rfl⟩
 simp only [← hd] at hlt
 have d0 : ∀ k, 0 < d k := fun k => by
  rw [hd]
  exact norm_pos_iff.2 (sub_ne_zero.2 (hne k))
 have dt : Tn d 0 := squeeze_zero (fun k => (d0 k).le) (fun k => (hlt k).le)
  tendsto_one_div_add_atTop_nhds_zero_nat
 have u1 : ∀ k, (d k)⁻¹ • ((h k).1 - g0) ∈ Metric.sphere (0 : B) 1 := fun k => by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, rnn (d0 k).le, ← hd]
  exact inv_mul_cancel₀ (d0 k).ne'
 obtain ⟨Y, -, φ, hφ, hY⟩ := (isCompact_sphere (0 : B) 1).tendsto_subseq u1
 have dφ : Tn (fun k => d (φ k)) 0 := dt.comp hφ.tendsto_atTop
 have dp : ∀ k, 0 < d (φ k) := fun k => d0 _
 have hh : Tn (fun k => (h (φ k)).1) g0.1 := by exact tendsto_iff_norm_sub_tendsto_zero.2 (dφ.congr fun k => hd _)
 have hY' : Tn (fun k => (d (φ k))⁻¹ • ((h (φ k)).1 - g0)) Y := hY
 obtain ⟨X0, hX0⟩ := hl (fun k => (h (φ k)).1) (fun k => d (φ k)) Y (fun k => hD _) hh hY'
 have hW : Y * g0⁻¹.1 ∈ lie h1 hG := by
  intro s
  refine lie_lim h1 hG (g := fun k => h (φ k) * g0⁻¹)
   (fun k => G.mul_mem (hG' _) (G.inv_mem hg0)) (t := fun k => d (φ k)) dp dφ ?_ s
  refine (hY'.mul_const g0⁻¹.1).congr fun k => ?_
  show (d (φ k))⁻¹ • ((h (φ k)).1 - g0) * g0⁻¹.1 = (d (φ k))⁻¹ • ((h (φ k)).1 * g0⁻¹.1 - 1)
  rw [sma, sub_mul, Units.mul_inv]
 obtain ⟨X, hXL, hXe⟩ := solve_in (lie h1 hG) g0 (fun X hX s => lie_conj hg0 hX s) hs (X0 := X0)
  hW (by rw [Units.inv_mul_cancel_right, hX0])
 rw [Units.inv_mul_cancel_right] at hXe
 have L := ((((E_tend dp dφ (-X)).mul (hh.mul (E_tend0 dφ X))).add
  (hh.mul (E_tend dp dφ X))).add hY')
 have z : -X * (g0.1 * 1) + g0 * X + Y = 0 := by
  rw [← hXe, mul_one, neg_mul]
  abel
 rw [z] at L
 have ev := L.norm.eventually_lt_const (show ‖(0 : B)‖ < 1 / 8 by rw [norm_zero]; norm_num)
 have ev2 : ∀ᶠ k in atTop, ‖X‖ ≤ ((φ k : ℕ) : ℝ) + 1 := by
  have h3 : Tendsto (fun k => ((φ k : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  filter_upwards [h3.eventually_ge_atTop ‖X‖] with k hk
  linarith
 obtain ⟨k, k1, k2⟩ := (ev.and ev2).exists
 rw [alg, E_negX, norm_smul, norm_inv, rnn (dp k).le, inv_mul_lt_iff₀ (dp k)] at k1
 refine hX (φ k) ⟨X, hXL, k2, ?_⟩
 rw [← hd]
 linarith
lemma orbit (h1 : ‖(1 : B)‖ ≤ 1) {G H : Subgroup Bˣ} (hG : Cl G) (hHG : H ≤ G) (hH : Cl H)
  (hHe : ∀ X : B, (∀ s, E X s ∈ G) → ∀ s, E X s ∈ H) {g0 : Bˣ} (hg0 : g0 ∈ G) {D : Set B}
  (hD : ∀ g ∈ H, ∀ x ∈ D, g.1 * x * g⁻¹.1 ∈ D)
  (hl : Li g0 D) (hs : SS g0) : ∃ ε : ℝ, 0 < ε ∧ ∀ h : Bˣ, h ∈ G → h.1 ∈ D → ‖h.1 - g0‖ < ε → ∃ g ∈ H, h.1 = g * g0 * g⁻¹.1 := by
 obtain ⟨C, hC, ε1, hε1, hstep⟩ := step h1 hG hg0 hl hs
 obtain ⟨δ, hδ, hsm⟩ := E_small (B := B)
 obtain ⟨m, m0, m1, m2, m3⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ ε1 ∧ m ≤ δ ∧ m ≤ 1 := ⟨min ε1 (min δ 1), lt_min hε1 (lt_min hδ one_pos), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
 obtain ⟨ε, hε, e⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (36 * (C + 1)) = m := ⟨m / (36 * (C + 1)), by positivity, div_mul_cancel₀ _ (by positivity)⟩
 have eC : 0 < ε * C := mul_pos hε hC
 have he1 : 2 * ε ≤ ε1 := by linarith
 have he2 : 2 * ε * C < δ := by linarith
 have he3 : 18 * C * ε ≤ 1 / 2 := by linarith
 refine ⟨ε, hε, fun h hhG hhD hhε => ?_⟩
 let K : Set B := {a | (∃ g ∈ H, g.1 = a) ∧ ‖a - 1‖ ≤ 1 / 2}
 have h1K : (1 : B) ∈ K := ⟨⟨1, H.one_mem, rfl⟩, by rw [sub_self, norm_zero]; norm_num⟩
 have hK : IsCompact K := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsSeqClosed.isClosed ?_
    intro x p hx hp
    have hp2 : ‖p - 1‖ ≤ 1 / 2 := le_of_tendsto (hp.sub_const 1).norm (Eventually.of_forall fun k => (hx k).2)
    choose g hgH hgx using fun k => (hx k).1
    have hu : IsUnit p := by
     have h3 := isUnit_one_sub_of_norm_lt_one (x := 1 - p) (by rw [norm_sub_rev]; linarith)
     rwa [sub_sub_cancel] at h3
    obtain ⟨v, rfl⟩ := hu
    exact ⟨⟨v, hH g v hgH (by simpa only [hgx] using hp), rfl⟩, hp2⟩
  · refine (Metric.isBounded_closedBall (x := (1 : B)) (r := 1 / 2)).subset fun a ha => ?_
    rw [mem_closedBall_iff_norm]
    exact ha.2
 let F : B → ℝ := fun a => ‖a * h - g0 * a‖ + 1 / (12 * C) * ‖a - 1‖
 have hF : Continuous F := (((continuous_id.mul continuous_const).sub
  (continuous_const.mul continuous_id)).norm).add
    (continuous_const.mul (continuous_id.sub continuous_const).norm)
 obtain ⟨a, haK, hmin⟩ := hK.exists_isMinOn ⟨1, h1K⟩ hF.continuousOn
 obtain ⟨⟨g, hgH, rfl⟩, ha2⟩ := haK
 have m4 : ‖g.1 * h - g0 * g‖ + 1 / (12 * C) * ‖g.1 - 1‖ ≤ ‖h.1 - g0‖ := by
  have m0 : F g.1 ≤ F 1 := isMinOn_iff.1 hmin 1 h1K
  have F1 : F 1 = ‖h.1 - g0‖ := by
    show ‖(1 : B) * h - g0 * 1‖ + 1 / (12 * C) * ‖(1 : B) - 1‖ = _
    rw [one_mul, mul_one, sub_self, norm_zero, mul_zero, add_zero]
  rw [F1] at m0
  exact m0
 have n1 : ‖g.1‖ ≤ 3 / 2 := (nb h1 ha2).trans (by norm_num)
 have n2 : ‖g⁻¹.1‖ ≤ 2 := by
  have e : g⁻¹.1 = 1 - g⁻¹.1 * (g.1 - 1) := by rw [mul_sub, Units.inv_mul, mul_one, sub_sub_cancel]
  have a1 := norm_sub_le (1 : B) (g⁻¹.1 * (g.1 - 1))
  rw [← e] at a1
  have a2 := norm_mul_le g⁻¹.1 (g.1 - 1)
  have a3 := mll ha2 (norm_nonneg g⁻¹.1)
  linarith
 obtain ⟨h', hh'⟩ : ∃ h' : Bˣ, h' = g * h * g⁻¹ := ⟨_, rfl⟩
 have hv : h'.1 = g * h * g⁻¹.1 := by rw [hh']; rfl
 have e1 : h'.1 - g0 = (g.1 * h - g0 * g) * g⁻¹.1 := by rw [sub_mul, Units.mul_inv_cancel_right, hv]
 have d1 : ‖h'.1 - g0‖ ≤ 2 * ‖g.1 * h - g0 * g‖ := by
  rw [e1]
  have a1 := norm_mul_le (g.1 * h - g0 * g) g⁻¹.1
  have a2 := mll n2 (norm_nonneg (g.1 * h - g0 * g))
  linarith
 by_contra hcon
 have hh : h'.1 ≠ g0 := fun hh => hcon ⟨g⁻¹, H.inv_mem hgH, by
  rw [← hh, hv, inv_inv]
  simp [mul_assoc]⟩
 have hκ : 0 < 1 / (12 * C) := by positivity
 have c0 : 0 ≤ 1 / (12 * C) * ‖g.1 - 1‖ := mul_nonneg hκ.le (norm_nonneg _)
 obtain ⟨X, hXG, hXC, hX8⟩ := hstep h'
  (by rw [hh']; exact G.mul_mem (G.mul_mem (hHG hgH) hhG) (G.inv_mem (hHG hgH)))
  (by rw [hv]; exact hD g hgH _ hhD) hh (by linarith)
 have dpos : 0 < ‖h'.1 - g0‖ := norm_pos_iff.2 (sub_ne_zero.2 hh)
 obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ‖h'.1 - g0‖ := ⟨_, rfl⟩
 rw [← hd] at hX8 dpos d1
 have d2 : d < 2 * ε := by linarith
 have dC : d * C ≤ 2 * ε * C := mlr d2.le hC.le
 have s1 : ‖(-d) • X‖ ≤ d * C := by
  rw [norm_smul, norm_neg, rnn dpos.le]
  exact mll hXC dpos.le
 have s2 : ‖(E X (-d)).1 - 1‖ ≤ 2 * (d * C) := (hsm X (-d) (by linarith)).trans (by linarith)
 obtain ⟨g', hg'⟩ : ∃ g' : Bˣ, g' = E X (-d) * g := ⟨_, rfl⟩
 have hg'v : g'.1 = (E X (-d)).1 * g := by rw [hg']; rfl
 have dC0 : 0 ≤ d * C := mul_nonneg dpos.le hC.le
 have s3 : ‖g'.1 - g‖ ≤ 3 * (d * C) := by
  have e2 : g'.1 - g = ((E X (-d)).1 - 1) * g := by rw [sub_mul, one_mul, hg'v]
  rw [e2]
  calc _ ≤ ‖(E X (-d)).1 - 1‖ * ‖g.1‖ := norm_mul_le _ _
    _ ≤ (2 * (d * C)) * (3 / 2) := mul_le_mul s2 n1 (norm_nonneg _) (by linarith)
    _ = 3 * (d * C) := by ring
 have s4 : ‖g'.1 - 1‖ ≤ ‖g.1 - 1‖ + 3 * (d * C) := by
  calc ‖g'.1 - 1‖ = ‖(g'.1 - g) + (g.1 - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖g'.1 - g‖ + ‖g.1 - 1‖ := norm_add_le _ _
    _ ≤ _ := by linarith
 have s5 : ‖g.1 - 1‖ ≤ 12 * C * ε := by
  have a1 : 1 / (12 * C) * ‖g.1 - 1‖ ≤ ε := by
    have := norm_nonneg (g.1 * h - g0 * g)
    linarith
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at a1
  exact a1
 have kK : g'.1 ∈ K := ⟨⟨g', by rw [hg']; exact H.mul_mem (hHe X hXG _) hgH, rfl⟩, by linarith⟩
 have m2 : ‖g.1 * h - g0 * g‖ + 1 / (12 * C) * ‖g.1 - 1‖ ≤ ‖g'.1 * h - g0 * g'‖ + 1 / (12 * C) * ‖g'.1 - 1‖ := isMinOn_iff.1 hmin _ kK
 have q : (E X d).1 * (E X (-d)).1 = 1 := by rw [E_neg, Units.mul_inv]
 have e3 : g'.1 * h - g0 * g' = ((E X (-d)).1 * h' * (E X d).1 - g0) * g' := by
  have p1 : g'.1 * h = (E X (-d)).1 * h' * 1 * g := by
    rw [hg'v, hv]
    simp [mul_assoc]
  rw [sub_mul, p1, ← q, hg'v]
  simp only [mul_assoc]
 have s6 : ‖g'.1‖ ≤ 3 / 2 := (nb h1 kK.2).trans (by norm_num)
 have s7 : ‖g'.1 * h - g0 * g'‖ ≤ d / 8 * (3 / 2) := by
  rw [e3]
  exact (norm_mul_le _ _).trans (mul_le_mul hX8 s6 (norm_nonneg _) (by linarith))
 have s8 : 1 / (12 * C) * ‖g'.1 - 1‖ ≤ 1 / (12 * C) * ‖g.1 - 1‖ + d / 4 := by
  have a1 := mll s4 hκ.le
  have a2 : 1 / (12 * C) * (‖g.1 - 1‖ + 3 * (d * C)) = 1 / (12 * C) * ‖g.1 - 1‖ + d / 4 := by
    field_simp
    ring
  linarith
 linarith
end abstractpart
section coords
variable {B κ : Type*} [Ring B] [Algebra ℝ B] (e : κ → B →ₗ[ℝ] ℝ)
def Te (u : ℕ → B) (y : B) : Prop := ∀ i, Tn (fun k => e i (u k)) (e i y)
def Ce (G : Subgroup Bˣ) : Prop := ∀ (u : ℕ → Bˣ) (v : Bˣ), (∀ k, u k ∈ G) → Te e (fun k => (u k).1) v.1 → Te e (fun k => (u k)⁻¹.1) v⁻¹.1 → v ∈ G
def Pe (G H : Subgroup Bˣ) : Prop := ∀ γ : ℝ → Bˣ, γ 0 = 1 → (∀ s, γ s ∈ G) → (∀ i, Continuous fun s => e i (γ s).1) → (∀ i, Continuous fun s => e i (γ s)⁻¹.1) → ∀ s, γ s ∈ H
end coords
section interface
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
lemma orbit2 {κ : Type*} (e : κ → B →ₗ[ℝ] ℝ) {M : ℝ} (hM0 : 0 < M)
  (hM : ∀ (A : B) (η : ℝ), 0 ≤ η → (∀ i, |e i A| ≤ η) → ‖A‖ ≤ M * η) (h1 : ‖(1 : B)‖ ≤ 1)
  {G H : Subgroup Bˣ} (hHG : H ≤ G) (hG : Ce e G) (hH : Ce e H) (hHe : Pe e G H)
  {g0 : Bˣ} (hg0 : g0 ∈ G) {D : Set B}
  (hD : ∀ g ∈ H, ∀ x ∈ D, g.1 * x * g⁻¹.1 ∈ D)
  (hlin : ∀ (h : ℕ → B) (d : ℕ → ℝ) (Y : B), (∀ k, h k ∈ D) → Te e h g0.1 → Te e (fun k => (d k)⁻¹ • (h k - g0)) Y → ∃ X : B, X * g0 - g0 * X = Y)
  (hss : SS g0) : ∃ ε : ℝ, 0 < ε ∧ ∀ h : Bˣ, h ∈ G → h.1 ∈ D → (∀ i, |e i h.1 - e i g0.1| < ε) → ∃ g ∈ H, h.1 = g * g0 * g⁻¹.1 := by
 haveI : CompleteSpace B := FiniteDimensional.complete ℝ B
 haveI : ProperSpace B := FiniteDimensional.proper ℝ B
 have ec : ∀ i, Continuous (e i) := fun i => (e i).continuous_of_finiteDimensional
 have et : ∀ {u : ℕ → B} {y : B}, Tn u y → Te e u y := fun h i => ((ec i).tendsto _).comp h
 have cc : ∀ L : Subgroup Bˣ, Ce e L → Cl L := fun L hL u v hu h => hL u v hu (et h) (et (by
  have h2 := (NormedRing.inverse_continuousAt v).tendsto.comp h
  rw [Ring.inverse_unit] at h2
  exact h2.congr fun k => Ring.inverse_unit _))
 obtain ⟨ε, hε, H0⟩ := orbit h1 (cc G hG) hHG (cc H hH)
  (fun X hX => hHe (E X) (E_zero X) hX (fun i => (ec i).comp (E_cont X)) (fun i => by
   simp only [← E_neg]
   exact (ec i).comp ((E_cont X).comp continuous_neg)))
  hg0 hD (fun h d Y hh t1 t2 => hlin h d Y hh (et t1) (et t2)) hss
 refine ⟨ε / (2 * M), by positivity, fun h hh hD' hc => H0 h hh hD' ?_⟩
 have h3 := hM (h.1 - g0) (ε / (2 * M)) (by positivity) (fun i => by
  rw [map_sub]
  exact (hc i).le)
 have h4 : M * (ε / (2 * M)) = ε / 2 := by field_simp
 rw [h4] at h3
 linarith
lemma near_abs {C ι : Type*} [NormedRing C] [NormedAlgebra ℂ C] (W : Finset ι) (P : ι → C)
  (M : C) {η : ℝ} (hη : η * ∑ q ∈ W, ‖P q‖ < 1) (hM : ∑ q ∈ W, M * P q = M)
  (hq : ∀ q ∈ W, ∃ (a b : ℂ) (R R0 : C), 1 ≤ ‖a - b‖ ∧ ‖R - R0‖ ≤ η ∧ M * R = a • M ∧ R0 * P q = b • P q) : M = 0 := by
 have h1 : ∀ q ∈ W, ‖M * P q‖ ≤ ‖M‖ * (η * ‖P q‖) := by
  intro q hqW
  obtain ⟨a, b, R, R0, hab, hR, e1, e2⟩ := hq q hqW
  have e : M * (R - R0) * P q = (a - b) • (M * P q) := by rw [mul_sub, sub_mul, e1, mul_assoc M R0, e2, sma, msc, sub_smul]
  calc ‖M * P q‖ ≤ ‖a - b‖ * ‖M * P q‖ := le_mul_of_one_le_left (norm_nonneg _) hab
   _ = ‖M * (R - R0) * P q‖ := by rw [e, norm_smul]
   _ ≤ ‖M‖ * ‖R - R0‖ * ‖P q‖ := norm_mul₃_le
   _ ≤ ‖M‖ * η * ‖P q‖ := by gcongr
   _ = ‖M‖ * (η * ‖P q‖) := mul_assoc _ _ _
 have h2 : ‖M‖ ≤ ‖M‖ * (η * ∑ q ∈ W, ‖P q‖) := by
  calc ‖M‖ = ‖∑ q ∈ W, M * P q‖ := by rw [hM]
   _ ≤ ∑ q ∈ W, ‖M * P q‖ := norm_sum_le _ _
   _ ≤ ∑ q ∈ W, ‖M‖ * (η * ‖P q‖) := sum_le_sum h1
   _ = _ := by rw [← mul_sum, ← mul_sum]
 by_contra hne
 have h3 : 0 < ‖M‖ := norm_pos_iff.2 hne
 nlinarith
end interface
section chars
open Complex
def chi (p : J) : ℂˣ →* ℂ where
 toFun z := (z : ℂ) ^ p.1 * ((starRingEnd ℂ) (z : ℂ)) ^ p.2
 map_one' := by simp
 map_mul' z w := by
  show ((z : ℂ) * w) ^ p.1 * ((starRingEnd ℂ) ((z : ℂ) * w)) ^ p.2 = _
  rw [map_mul, mul_zpow, mul_zpow]
  ring
lemma chi_apply (p : J) (z : ℂˣ) : chi p z = (z : ℂ) ^ p.1 * ((starRingEnd ℂ) (z : ℂ)) ^ p.2 := rfl
lemma conj_ne (z : ℂˣ) : (starRingEnd ℂ) (z : ℂ) ≠ 0 := (map_ne_zero _).2 z.ne_zero
lemma chi_mul (p q : J) (z : ℂˣ) : chi p z * chi q z = chi (p + q) z := by
 rw [chi_apply, chi_apply, chi_apply, Prod.fst_add, Prod.snd_add, zpow_add₀ z.ne_zero, zpow_add₀ (conj_ne z)]
 ring
lemma chi_ne (p : J) (z : ℂˣ) : chi p z ≠ 0 := mul_ne_zero (zpow_ne_zero _ z.ne_zero) (zpow_ne_zero _ (conj_ne z))
def circ (θ : ℝ) : ℂˣ := Units.mk0 (exp (θ * I)) (exp_ne_zero _)
def rr (r : ℝ) (hr : r ≠ 0) : ℂˣ := Units.mk0 (r : ℂ) (ofReal_ne_zero.2 hr)
lemma chi_circ (p : J) (θ : ℝ) : chi p (circ θ) = exp ((((p.1 - p.2 : ℤ) : ℝ) * θ : ℝ) * I) := by
 have h : (starRingEnd ℂ) ((θ : ℂ) * I) = -((θ : ℂ) * I) := by rw [map_mul, conj_ofReal, conj_I, mul_neg]
 show (exp (θ * I)) ^ p.1 * ((starRingEnd ℂ) (exp (θ * I))) ^ p.2 = _
 rw [← exp_conj, h, ← exp_int_mul, ← exp_int_mul, ← exp_add]
 congr 1
 push_cast
 ring
lemma chi_rr (p : J) (r : ℝ) (hr : r ≠ 0) : chi p (rr r hr) = ((r ^ (p.1 + p.2) : ℝ) : ℂ) := by
 show (r : ℂ) ^ p.1 * ((starRingEnd ℂ) (r : ℂ)) ^ p.2 = _
 rw [conj_ofReal, ← zpow_add₀ (ofReal_ne_zero.2 hr), ofReal_zpow]
def z0 : ℂˣ := rr 2 two_ne_zero * circ 1
lemma lam_inj : Injective (fun p => chi p z0) := by
 intro p q h
 have hp : ∀ p, chi p z0 = (((2 : ℝ) ^ (p.1 + p.2) : ℝ) : ℂ) * exp ((((p.1 - p.2 : ℤ) : ℝ) * 1 : ℝ) * I) := fun p => by rw [z0, map_mul, chi_rr, chi_circ]
 have nrm : ∀ p, ‖chi p z0‖ = (2 : ℝ) ^ (p.1 + p.2) := fun p => by rw [hp, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, rnn (by positivity)]
 have h' : chi p z0 = chi q z0 := h
 have h1 : p.1 + p.2 = q.1 + q.2 := by
  have h2 : (2 : ℝ) ^ (p.1 + p.2) = (2 : ℝ) ^ (q.1 + q.2) := by rw [← nrm, ← nrm, h']
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h2
 have h3 : p.1 - p.2 = q.1 - q.2 := by
  rw [hp, hp, h1] at h'
  have h4 := mul_left_cancel₀ (ofReal_ne_zero.2 (zpow_ne_zero _ two_ne_zero)) h'
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h4
  have h5 : ((p.1 - p.2 : ℤ) : ℝ) = ((q.1 - q.2 : ℤ) : ℝ) + m * (2 * Real.pi) := by
    apply ofReal_injective
    apply mul_right_cancel₀ I_ne_zero
    push_cast at hm ⊢
    linear_combination hm
  by_cases hm0 : m = 0
  · rw [hm0, Int.cast_zero, zero_mul, add_zero] at h5
    exact_mod_cast h5
  · exfalso
    have hm1 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm0
    refine irrational_pi ⟨(((p.1 - p.2 : ℤ) : ℚ) - ((q.1 - q.2 : ℤ) : ℚ)) / (2 * m), ?_⟩
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, h5, div_eq_iff (by simpa using hm1)]
    ring
 exact Prod.ext (by omega) (by omega)
lemma chi_li : LinearIndependent ℂ (fun p : J => ⇑(chi p)) := (linearIndependent_monoidHom ℂˣ ℂ).comp chi fun p q h => lam_inj (DFunLike.congr_fun h z0)
def KK : Set ℂˣ := circ '' Set.Icc (-Real.pi) Real.pi ∪
 {rr 2 two_ne_zero, rr (1 / 2) (by norm_num), z0}
lemma circ_cont : Continuous circ := by
 refine Units.continuous_iff.2 ⟨?_, ?_⟩
 · show Continuous fun θ : ℝ => exp (θ * I)
   fun_prop
 · show Continuous fun θ : ℝ => (exp (θ * I))⁻¹
   exact Continuous.inv₀ (by fun_prop) fun _ => exp_ne_zero _
lemma KK_compact : IsCompact KK := (isCompact_Icc.image circ_cont).union (Set.toFinite _).isCompact
lemma two_sep {a b : ℤ} (hab : a < b) (hb : 1 ≤ b) : (1 : ℝ) ≤ (2 : ℝ) ^ b - (2 : ℝ) ^ a := by
 have h1 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (b - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
 have h2 : (2 : ℝ) ^ b = 2 ^ (b - 1) * 2 := by rw [← zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), sub_add_cancel]
 have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (b - 1) := one_le_zpow₀ (by norm_num) (by omega)
 linarith
lemma two_sep' {a b : ℤ} (hab : a < b) : 1 ≤ |(2 : ℝ) ^ b - (2 : ℝ) ^ a| ∨ 1 ≤ |(1 / 2 : ℝ) ^ b - (1 / 2 : ℝ) ^ a| := by
 by_cases hb : 1 ≤ b
 · exact Or.inl ((two_sep hab hb).trans (le_abs_self _))
 · right
   have e : ∀ m : ℤ, (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-m) := fun m => by rw [one_div, inv_zpow, zpow_neg]
   rw [e, e, abs_sub_comm]
   exact (two_sep (by omega) (by omega)).trans (le_abs_self _)
lemma sep {p q : J} (hpq : p ≠ q) : ∃ z ∈ KK, 1 ≤ ‖chi p z - chi q z‖ := by
 by_cases hj : p.1 - p.2 = q.1 - q.2
 · have hne : p.1 + p.2 ≠ q.1 + q.2 := fun h => hpq (Prod.ext (by omega) (by omega))
   have key : ∀ (r : ℝ) (hr : r ≠ 0), ‖chi p (rr r hr) - chi q (rr r hr)‖ = |r ^ (p.1 + p.2) - r ^ (q.1 + q.2)| := fun r hr => by rw [chi_rr, chi_rr, ← ofReal_sub, norm_real, Real.norm_eq_abs]
   have fin : (1 ≤ |(2 : ℝ) ^ (p.1 + p.2) - (2 : ℝ) ^ (q.1 + q.2)|) ∨ 1 ≤ |(1 / 2 : ℝ) ^ (p.1 + p.2) - (1 / 2 : ℝ) ^ (q.1 + q.2)| := by
     rcases lt_or_gt_of_ne hne with h | h
     · rw [abs_sub_comm, abs_sub_comm ((1 / 2 : ℝ) ^ (p.1 + p.2))]
       exact two_sep' h
     · exact two_sep' h
   rcases fin with h | h
   · exact ⟨rr 2 two_ne_zero, Or.inr (Or.inl rfl), by rw [key]; exact h⟩
   · exact ⟨rr (1 / 2) (by norm_num), Or.inr (Or.inr (Or.inl rfl)), by rw [key]; exact h⟩
 · obtain ⟨j, hjd⟩ : ∃ j : ℤ, j = (p.1 - p.2) - (q.1 - q.2) := ⟨_, rfl⟩
   have hj0 : j ≠ 0 := by omega
   have hj1 : (j : ℝ) ≠ 0 := Int.cast_ne_zero.2 hj0
   have hj2 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
   have hθ : |Real.pi / j| ≤ Real.pi := by
     rw [abs_div, abs_of_pos Real.pi_pos]
     exact div_le_self Real.pi_pos.le hj2
   refine ⟨circ (Real.pi / j), Or.inl ⟨_, abs_le.1 hθ, rfl⟩, ?_⟩
   have e : chi p (circ (Real.pi / j)) = -chi q (circ (Real.pi / j)) := by
     rw [chi_circ, chi_circ, neg_eq_neg_one_mul, ← exp_pi_mul_I, ← exp_add]
     congr 1
     have h2 : ((p.1 - p.2 : ℤ) : ℝ) * (Real.pi / j) = Real.pi + ((q.1 - q.2 : ℤ) : ℝ) * (Real.pi / j) := by
       have h3 : ((p.1 - p.2 : ℤ) : ℝ) = j + ((q.1 - q.2 : ℤ) : ℝ) := by
        rw [hjd]
        push_cast
        ring
       rw [h3, add_mul, mul_div_cancel₀ _ hj1]
     rw [h2, ofReal_add, add_mul]
   have n1 : ‖chi q (circ (Real.pi / j))‖ = 1 := by rw [chi_circ, norm_exp_ofReal_mul_I]
   rw [e, ← neg_add', norm_neg, ← two_mul, norm_mul, n1, mul_one]
   norm_num
def Asp : Submodule ℂ (ℂˣ → ℂ) := Submodule.span ℂ (Set.range fun p : J => ⇑(chi p))
lemma chi_mem (p : J) : ⇑(chi p) ∈ Asp := Submodule.subset_span ⟨p, rfl⟩
lemma Asp_mul {x y : ℂˣ → ℂ} (hx : x ∈ Asp) (hy : y ∈ Asp) : x * y ∈ Asp := by
 refine Submodule.span_induction (p := fun x _ => x * y ∈ Asp) ?_ ?_ ?_ ?_ hx
 · rintro _ ⟨p, rfl⟩
   refine Submodule.span_induction (p := fun y _ => ⇑(chi p) * y ∈ Asp) ?_ ?_ ?_ ?_ hy
   · rintro _ ⟨q, rfl⟩
     have h : ⇑(chi p) * ⇑(chi q) = ⇑(chi (p + q)) := funext fun z => chi_mul p q z
     rw [h]
     exact chi_mem _
   · rw [mul_zero]
     exact Asp.zero_mem
   · intro a b _ _ ha hb
     rw [mul_add]
     exact Asp.add_mem ha hb
   · intro c a _ ha
     rw [msc]
     exact Asp.smul_mem c ha
 · rw [zero_mul]
   exact Asp.zero_mem
 · intro a b _ _ ha hb
   rw [add_mul]
   exact Asp.add_mem ha hb
 · intro c a _ ha
   rw [sma]
   exact Asp.smul_mem c ha
lemma coord_mem (i : Fin 2) : (fun z : ℂˣ => (((![(z : ℂ).re, (z : ℂ).im] : Fin 2 → ℝ) i : ℝ) : ℂ)) ∈ Asp := by
 have h0 : (fun z : ℂˣ => (((z : ℂ).re : ℝ) : ℂ)) ∈ Asp := by
   have h : (fun z : ℂˣ => (((z : ℂ).re : ℝ) : ℂ)) = (1 / 2 : ℂ) • (⇑(chi (1, 0)) + ⇑(chi (0, 1))) := by
    funext z
    show (((z : ℂ).re : ℝ) : ℂ) = (1 / 2 : ℂ) * (chi (1, 0) z + chi (0, 1) z)
    simp only [chi_apply, zpow_one, zpow_zero, mul_one, one_mul]
    rw [re_eq_add_conj]
    ring
   rw [h]
   exact Asp.smul_mem _ (Asp.add_mem (chi_mem _) (chi_mem _))
 have h1 : (fun z : ℂˣ => (((z : ℂ).im : ℝ) : ℂ)) ∈ Asp := by
   have h : (fun z : ℂˣ => (((z : ℂ).im : ℝ) : ℂ)) = (1 / (2 * I) : ℂ) • (⇑(chi (1, 0)) - ⇑(chi (0, 1))) := by
    funext z
    show (((z : ℂ).im : ℝ) : ℂ) = (1 / (2 * I) : ℂ) * (chi (1, 0) z - chi (0, 1) z)
    simp only [chi_apply, zpow_one, zpow_zero, mul_one, one_mul]
    rw [im_eq_sub_conj]
    ring
   rw [h]
   exact Asp.smul_mem _ (Asp.sub_mem (chi_mem _) (chi_mem _))
 fin_cases i
 · exact h0
 · exact h1
lemma poly_mem (Q : MvPolynomial (Fin 2) ℝ) : (fun z : ℂˣ => ((MvPolynomial.eval ![(z : ℂ).re, (z : ℂ).im] Q : ℝ) : ℂ)) ∈ Asp := by
 induction Q using MvPolynomial.induction_on with
 | C a =>
  have h : (fun z : ℂˣ => ((MvPolynomial.eval ![(z : ℂ).re, (z : ℂ).im]
    (MvPolynomial.C a) : ℝ) : ℂ)) = (a : ℂ) • ⇑(chi 0) := by
   funext z
   show _ = (a : ℂ) * chi 0 z
   rw [MvPolynomial.eval_C, chi_apply, Prod.fst_zero, Prod.snd_zero, zpow_zero, zpow_zero, mul_one, mul_one]
  rw [h]
  exact Asp.smul_mem _ (chi_mem _)
 | add p q hp hq =>
  have h := Asp.add_mem hp hq
  refine (congrArg (· ∈ Asp) (funext fun z => ?_)).mp h
  show (_ : ℂ) + _ = _
  rw [map_add, ofReal_add]
 | mul_X p i hp =>
  have h := Asp_mul hp (coord_mem i)
  refine (congrArg (· ∈ Asp) (funext fun z => ?_)).mp h
  show (_ : ℂ) * _ = _
  rw [map_mul, ofReal_mul, MvPolynomial.eval_X]
end chars
section weights
open Complex
variable {n : ℕ}
def φ : Mr n →+* Mc n := ofRealHom.mapMatrix
lemma φa (A : Mr n) (i j : Fin n) : φ A i j = ((A i j : ℝ) : ℂ) := rfl
lemma φ_inj {A B : Mr n} (h : φ A = φ B) : A = B := by
 ext i j
 exact ofReal_injective (congrFun (congrFun h i) j)
lemma φ_smul (c : ℝ) (A : Mr n) : φ (c • A) = (c : ℂ) • φ A := by
 ext i j
 show ((c * A i j : ℝ) : ℂ) = (c : ℂ) * ((A i j : ℝ) : ℂ)
 exact ofReal_mul _ _
structure Dc (W : Finset J) (l : J → ℂ) (P : J → Mc n)
  (R : Mc n) : Prop where
 out : ∀ p, p ∉ W → P p = 0
 orth : ∀ p q, P p * P q = if p = q then P p else 0
 sum : ∑ p ∈ W, P p = 1
 dec : R = ∑ p ∈ W, l p • P p
section dc
variable {W : Finset J} {l : J → ℂ} {P : J → Mc n}
 {R : Mc n}
lemma Dc.left (h : Dc W l P R) (p : J) : P p * R = l p • P p := by
 by_cases hp : p ∈ W
 · rw [h.dec, mul_sum]
   simp only [msc, h.orth, smul_ite, smul_zero]
   rw [sum_ite_eq, if_pos hp]
 · rw [h.out p hp, zero_mul, smul_zero]
lemma Dc.right (h : Dc W l P R) (p : J) : R * P p = l p • P p := by
 by_cases hp : p ∈ W
 · rw [h.dec, sum_mul]
   have e : ∀ q ∈ W, l q • P q * P p = if p = q then l q • P q else 0 := fun q _ => by
    rw [sma, h.orth]
    by_cases hq : q = p
    · rw [if_pos hq, if_pos hq.symm]
    · rw [if_neg hq, if_neg (Ne.symm hq), smul_zero]
   rw [sum_congr rfl e, sum_ite_eq, if_pos hp]
 · rw [h.out p hp, mul_zero, smul_zero]
lemma Dc.total (h : Dc W l P R) (M : Mc n) : ∑ p ∈ W, ∑ q ∈ W, P p * M * P q = M := by
 have e : ∀ p ∈ W, ∑ q ∈ W, P p * M * P q = P p * M := fun p _ => by rw [← mul_sum, h.sum, mul_one]
 rw [sum_congr rfl e, ← sum_mul, h.sum, one_mul]
lemma Dc.mono (h : Dc W l P R) {W' : Finset J} (hs : ∀ p, P p ≠ 0 → p ∈ W') : Dc W' l P R := by
 have out' : ∀ p, p ∉ W' → P p = 0 := fun p hp => by
  by_contra hne
  exact hp (hs p hne)
 have key : ∀ f : J → Mc n, (∀ p, P p = 0 → f p = 0) → ∑ p ∈ W', f p = ∑ p ∈ W, f p := fun f hf => by
  rw [sum_subset (subset_union_left (s₁ := W') (s₂ := W))
    fun p _ hp => hf p (out' p hp), sum_subset (subset_union_right (s₁ := W') (s₂ := W))
    fun p _ hp => hf p (h.out p hp)]
 exact ⟨out', h.orth, (key _ fun _ hp => hp).trans h.sum, h.dec.trans (key _ fun p hp => by rw [hp, smul_zero]).symm⟩
lemma Dc.conj (h : Dc W l P R) {a b : Mc n} (hab : a * b = 1)
  (hba : b * a = 1) : Dc W l (fun p => a * P p * b) (a * R * b) where
 out p hp := by rw [h.out p hp, mul_zero, zero_mul]
 orth p q := by
  have e : a * P p * b * (a * P q * b) = a * (P p * P q) * b := by
    calc a * P p * b * (a * P q * b) = a * P p * (b * a) * P q * b := by simp only [mul_assoc]
     _ = _ := by rw [hba, mul_one, mul_assoc a]
  rw [e, h.orth]
  by_cases hq : p = q
  · rw [if_pos hq, if_pos hq]
  · rw [if_neg hq, if_neg hq, mul_zero, zero_mul]
 sum := by rw [← sum_mul, ← mul_sum, h.sum, mul_one, hab]
 dec := by
  rw [h.dec, mul_sum, sum_mul]
  exact sum_congr rfl fun p _ => by rw [msc, sma]
lemma Dc.uniq {W' : Finset J} {P' : J → Mc n}
  (hl : Injective l) (h : Dc W l P R) (h' : Dc W' l P' R) {m : J → ℂ}
  {S S' : Mc n} (hS : Dc W m P S) (hS' : Dc W' m P' S') : S = S' := by
 have off : ∀ p q, p ≠ q → P p * P' q = 0 := fun p q hpq => by
  have e : l p • (P p * P' q) = l q • (P p * P' q) := by rw [← sma, ← h.left, mul_assoc, h'.right, msc]
  have e2 : (l p - l q) • (P p * P' q) = 0 := by rw [sub_smul, e, sub_self]
  exact (smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 fun hh => hpq (hl hh))
 have e3 : ∀ p, P p * S' = m p • P p := fun p => by
  rw [hS'.dec, mul_sum]
  have e4 : ∀ q ∈ W', P p * m q • P' q = m p • (P p * P' q) := fun q _ => by
   by_cases hq : p = q
   · rw [hq, msc]
   · rw [msc, off p q hq, smul_zero, smul_zero]
  rw [sum_congr rfl e4, ← smul_sum, ← mul_sum, h'.sum, mul_one]
 rw [hS.dec, ← sum_congr rfl fun p _ => e3 p, ← sum_mul, h.sum, one_mul]
lemma Dc.aeval_mul (h : Dc W l P R) (f : Polynomial ℂ) (q : J) : Polynomial.aeval R f * P q = f.eval (l q) • P q := by
 induction f using Polynomial.induction_on' with
 | add f g hf hg => rw [map_add, add_mul, hf, hg, Polynomial.eval_add, add_smul]
 | monomial k a =>
  have hk : ∀ k : ℕ, R ^ k * P q = (l q) ^ k • P q := fun k => by
   induction k with
   | zero => rw [pow_zero, pow_zero, one_mul, one_smul]
   | succ k ih => rw [pow_succ, mul_assoc, h.right, msc, ih, smul_smul, pow_succ, mul_comm]
  rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, mul_assoc, hk, Algebra.algebraMap_eq_smul_one, sma, one_mul, smul_smul]
lemma Dc.lagrange (hl : Injective l) (h : Dc W l P R) {p : J} (hp : p ∈ W) : Polynomial.aeval R (Lagrange.basis W l p) = P p := by
 rw [← mul_one (Polynomial.aeval R (Lagrange.basis W l p)), ← h.sum, mul_sum]
 simp only [h.aeval_mul]
 rw [sum_eq_single_of_mem p hp fun q hq hqp => by rw [Lagrange.eval_basis_of_ne (Ne.symm hqp) hq, zero_smul]]
 rw [Lagrange.eval_basis_self (hl.injOn) hp, one_smul]
lemma tendM {u : ℕ → Mc n} {v : Mc n}
  (h : ∀ i j, Tn (fun k => u k i j) (v i j)) : Tn u v := tp.2 fun i => tp.2 fun j => h i j
lemma lin_c (hl : Injective l) {g0 : Mr n} (h0 : Dc W l P (φ g0))
  (h : ℕ → Mr n) (d : ℕ → ℝ) (Y : Mr n)
  (hD : ∀ k, ∃ P', Dc W l P' (φ (h k)))
  (t1 : ∀ i j, Tn (fun k => h k i j) (g0 i j))
  (t2 : ∀ i j, Tn (fun k => ((d k)⁻¹ • (h k - g0)) i j) (Y i j)) : ∃ X : Mr n, X * g0 - g0 * X = Y := by
 have c1 : Tn (fun k => φ (h k)) (φ g0) := tendM fun i j => (continuous_ofReal.tendsto _).comp (t1 i j)
 have c2 : Tn (fun k => φ ((d k)⁻¹ • (h k - g0))) (φ Y) := tendM fun i j => (continuous_ofReal.tendsto _).comp (t2 i j)
 choose P' hP' using hD
 have diag : ∀ p ∈ W, P p * φ Y * P p = 0 := fun p hp => by
  have lim : Tn (fun k => Polynomial.aeval (φ (h k)) (Lagrange.basis W l p) * φ ((d k)⁻¹ • (h k - g0)) * P p) (Polynomial.aeval (φ g0) (Lagrange.basis W l p) * φ Y * P p) := ((((Lagrange.basis W l p).continuous_aeval.tendsto _).comp c1).mul c2).mul_const _
  have z : ∀ k, Polynomial.aeval (φ (h k)) (Lagrange.basis W l p) * φ ((d k)⁻¹ • (h k - g0)) * P p = 0 := fun k => by rw [(hP' k).lagrange hl hp, φ_smul, msc, sma, map_sub, mul_sub, sub_mul, (hP' k).left, mul_assoc _ (φ g0), h0.right, sma, msc, sub_self, smul_zero]
  simp only [z] at lim
  rw [h0.lagrange hl hp] at lim
  exact (tendsto_nhds_unique tendsto_const_nhds lim).symm
 obtain ⟨Z, hZ⟩ : ∃ Z : Mc n, Z = ∑ p ∈ W, ∑ q ∈ W, (if p = q then 0 else (l q - l p)⁻¹) • (P p * φ Y * P q) := ⟨_, rfl⟩
 have hZc : Z * φ g0 - φ g0 * Z = φ Y := by
  rw [hZ, sum_mul, mul_sum, ← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun p hp => ?_) (h0.total (φ Y))
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  have e1 : P p * φ Y * P q * φ g0 = l q • (P p * φ Y * P q) := by rw [mul_assoc _ (P q), h0.left, msc]
  have e2 : φ g0 * (P p * φ Y * P q) = l p • (P p * φ Y * P q) := by rw [← mul_assoc, ← mul_assoc, h0.right, sma, sma]
  rw [sma, msc, e1, e2, ← smul_sub, ← sub_smul, smul_smul]
  by_cases hq : p = q
  · rw [if_pos hq, zero_mul, zero_smul, ← hq, diag p hp]
  · rw [if_neg hq, inv_mul_cancel₀ (sub_ne_zero.2 fun hh => hq (hl hh.symm)), one_smul]
 refine ⟨Matrix.of fun i j => (Z i j).re, ?_⟩
 ext i j
 have h3 := congrArg Complex.re (congrFun (congrFun hZc i) j)
 simp only [Matrix.sub_apply, Matrix.mul_apply, sub_re, re_sum, φa, re_mul_ofReal, re_ofReal_mul, ofReal_re] at h3
 simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
 exact h3
lemma ss_c (hl : Injective l) (hl0 : ∀ p, l p ≠ 0) {g0 : Mr n}
  (h0 : Dc W l P (φ g0)) (X Z : Mr n) (e1 : Z * g0 = X * g0 - g0 * X)
  (e2 : Z * g0 = g0 * Z) : Z = 0 := by
 have a1 : φ Z * φ g0 = φ X * φ g0 - φ g0 * φ X := by rw [← map_mul, e1, map_sub, map_mul, map_mul]
 have a2 : φ Z * φ g0 = φ g0 * φ Z := by rw [← map_mul, e2, map_mul]
 have r : ∀ (M : Mc n) p q, P p * (M * φ g0) * P q = l q • (P p * M * P q) := fun M p q => by rw [mul_assoc, mul_assoc, h0.right, msc, msc, mul_assoc]
 have s : ∀ (M : Mc n) p q, P p * (φ g0 * M) * P q = l p • (P p * M * P q) := fun M p q => by rw [← mul_assoc, h0.left, sma, sma]
 have key : ∀ p q, P p * φ Z * P q = 0 := fun p q => by
  by_cases hq : p = q
  · have e3 := r (φ Z) p q
    rw [a1, mul_sub, sub_mul, r, s, hq, sub_self] at e3
    rw [hq]
    exact (smul_eq_zero.1 e3.symm).resolve_left (hl0 q)
  · have e3 := r (φ Z) p q
    rw [a2, s] at e3
    have e4 : (l p - l q) • (P p * φ Z * P q) = 0 := by rw [sub_smul, e3, sub_self]
    exact (smul_eq_zero.1 e4).resolve_left (sub_ne_zero.2 fun hh => hq (hl hh))
 apply φ_inj
 rw [map_zero, ← h0.total (φ Z)]
 exact sum_eq_zero fun p _ => sum_eq_zero fun q _ => key p q
end dc
lemma chi_coef (W : Finset J) (M N : J → Mc n)
  (h : ∀ z : ℂˣ, ∑ p ∈ W, chi p z • M p = ∑ p ∈ W, chi p z • N p) : ∀ p ∈ W, M p = N p := by
 intro p hp
 ext i j
 have h1 := linearIndependent_iff'.1 chi_li W (fun p => M p i j - N p i j) (by
  funext z
  have h2 := congrFun (congrFun (h z) i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h2
  rw [Finset.sum_apply]
  show ∑ p ∈ W, (M p i j - N p i j) * chi p z = 0
  simp only [sub_mul, sum_sub_distrib]
  rw [sub_eq_zero]
  calc ∑ p ∈ W, M p i j * chi p z = ∑ p ∈ W, chi p z * M p i j := sum_congr rfl fun _ _ => mul_comm _ _
   _ = ∑ p ∈ W, chi p z * N p i j := h2
   _ = _ := sum_congr rfl fun _ _ => mul_comm _ _) p hp
 exact sub_eq_zero.1 h1
lemma rep_dc (ρ : ℂˣ →* Gn n) (h : OMA.S_mo_24134.IsAlgebraicRep ρ) : ∃ (W : Finset J) (P : J → Mc n), ∀ z, Dc W (fun p => chi p z) P (φ (ρ z).1) := by
 obtain ⟨k, Q, hQ⟩ := h
 have mem : ∀ i j, (fun z : ℂˣ => (((ρ z).1 i j : ℝ) : ℂ)) ∈ Asp := by
   intro i j
   have h1 := Asp_mul (poly_mem (Q i j)) (chi_mem (-(k : ℤ), -(k : ℤ)))
   refine (congrArg (· ∈ Asp) (funext fun z => ?_)).mp h1
   show _ * chi (-(k : ℤ), -(k : ℤ)) z = _
   rw [hQ, ofReal_div, div_eq_mul_inv, chi_apply]
   congr 1
   show (z : ℂ) ^ (-(k : ℤ)) * ((starRingEnd ℂ) (z : ℂ)) ^ (-(k : ℤ)) = _
   rw [← mul_zpow, mul_conj, zpow_neg, zpow_natCast, ofReal_pow]
 choose c hc using fun i j => Finsupp.mem_span_range_iff_exists_finsupp.1 (mem i j)
 obtain ⟨W, hW⟩ : ∃ W : Finset J, W = univ.biUnion fun i : Fin n =>
   univ.biUnion fun j : Fin n => (c i j).support := ⟨_, rfl⟩
 have hsub : ∀ i j, (c i j).support ⊆ W := fun i j p hp => by
   rw [hW]
   exact mem_biUnion.2 ⟨i, mem_univ _, mem_biUnion.2 ⟨j, mem_univ _, hp⟩⟩
 let P : J → Mc n := fun p => Matrix.of fun i j => c i j p
 have out : ∀ p, p ∉ W → P p = 0 := fun p hp => by
   ext i j
   exact Finsupp.notMem_support_iff.1 fun hh => hp (hsub i j hh)
 have dec : ∀ z, φ (ρ z).1 = ∑ p ∈ W, chi p z • P p := fun z => by
   ext i j
   have h1 := congrFun (hc i j) z
   rw [Finsupp.sum_of_support_subset (c i j) (hsub i j) (fun p a => a • ⇑(chi p))
       (fun _ _ => zero_smul _ _), Finset.sum_apply] at h1
   rw [Matrix.sum_apply]
   exact h1.symm.trans (sum_congr rfl fun p _ => mul_comm _ _)
 have mulz : ∀ z w, φ (ρ (z * w)).1 = φ (ρ z).1 * φ (ρ w).1 := fun z w => by rw [map_mul, Units.val_mul, map_mul]
 have st1 : ∀ w, ∀ p ∈ W, chi p w • P p = P p * φ (ρ w).1 := fun w =>
   chi_coef W _ _ fun z => by
     have e1 : ∑ p ∈ W, chi p z • (P p * φ (ρ w).1) = φ (ρ (z * w)).1 := by
       rw [mulz, dec z, sum_mul]
       exact sum_congr rfl fun p _ => (sma _ _ _).symm
     rw [e1, dec (z * w)]
     exact sum_congr rfl fun p _ => by rw [map_mul, mul_smul]
 have st2 : ∀ p ∈ W, ∀ q ∈ W, P p * P q = if p = q then P p else 0 := fun p hp =>
   chi_coef W _ _ fun z => by
     have e1 : ∑ q ∈ W, chi q z • (P p * P q) = chi p z • P p := by
       rw [st1 z p hp, dec z, mul_sum]
       exact sum_congr rfl fun q _ => (msc _ _ _).symm
     rw [e1]
     simp only [smul_ite, smul_zero]
     rw [sum_ite_eq, if_pos hp]
 refine ⟨W, P, fun z => ⟨out, fun p q => ?_, ?_, dec z⟩⟩
 · by_cases hp : p ∈ W
   · by_cases hq : q ∈ W
     · exact st2 p hp q hq
     · rw [out q hq, mul_zero, if_neg fun hh : p = q => hq (hh ▸ hp)]
   · rw [out p hp, zero_mul, ite_self]
 · have h1 := dec 1
   simp only [map_one, Units.val_one, one_smul] at h1
   exact h1.symm
end weights
def en {n : ℕ} (p : Fin n × Fin n) : Mr n →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ p.1 p.2
section opnorm
variable {n : ℕ}
open scoped Matrix.Norms.Operator
lemma one_le : ‖(1 : Mr n)‖ ≤ 1 := by
 have h : ‖(1 : Mr n)‖ = ‖(fun _ => 1 : Fin n → ℝ)‖ := by
  rw [← Matrix.diagonal_one]
  exact Matrix.linfty_opNorm_diagonal _
 rw [h]
 exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by rw [norm_one]
lemma ent_bound {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) (η : ℝ)
  (h : ∀ i j, ‖A i j‖ ≤ η) (hη : 0 ≤ η) : ‖A‖ ≤ (n + 1) * η := by
 lift η to NNReal using hη
 have h2 : (univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (n + 1) * η := Finset.sup_le fun i _ => by
  refine (sum_le_card_nsmul univ _ η fun j _ => (h i j : ‖A i j‖₊ ≤ η)).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul]
  exact le_self_add
 rw [Matrix.linfty_opNorm_def]
 exact_mod_cast h2
lemma orbitM {G H : Subgroup (Gn n)} (hHG : H ≤ G) (hG : Ce en G) (hH : Ce en H)
  (hHe : Pe en G H)
  {g0 : Gn n} (hg0 : g0 ∈ G) {W : Finset J} {l : J → ℂ}
  (hl : Injective l) (hl0 : ∀ p, l p ≠ 0) {P : J → Mc n}
  (h0 : Dc W l P (φ g0.1)) : ∃ ε : ℝ, 0 < ε ∧ ∀ h : Gn n, h ∈ G → (∃ P', Dc W l P' (φ h.1)) → (∀ i j, |h.1 i j - g0.1 i j| < ε) → ∃ g ∈ H, h.1 = g.1 * g0.1 * g⁻¹.1 := by
 obtain ⟨ε, hε, H0⟩ := orbit2 en (M := n + 1) (by positivity)
  (fun A η hη h => ent_bound A η (fun i j => h (i, j)) hη) one_le hHG hG hH hHe hg0
  (D := {x | ∃ P', Dc W l P' (φ x)})
  (fun g _ x ⟨P', hP'⟩ => ⟨_, by
   have h1 := hP'.conj (a := φ g.1) (b := φ g⁻¹.1)
    (by rw [← map_mul, Units.mul_inv, map_one]) (by rw [← map_mul, Units.inv_mul, map_one])
   rw [← map_mul, ← map_mul] at h1
   exact h1⟩)
  (fun h d Y hD a b => lin_c hl h0 h d Y hD (fun i j => a (i, j)) (fun i j => b (i, j)))
  (fun X Z => ss_c hl hl0 h0 X Z)
 exact ⟨ε, hε, fun h hG hD hc => H0 h hG hD fun p => hc p.1 p.2⟩
lemma nearM {W0 : Finset J} {P0 : J → Mc n}
   {R0 : ℂˣ → Mc n} (h0 : ∀ z, Dc W0 (fun p => chi p z) P0 (R0 z)) : ∃ η : ℝ, 0 < η ∧ ∀ (W : Finset J) (P : J → Mc n)
    (R : ℂˣ → Mc n), (∀ z, Dc W (fun p => chi p z) P (R z)) → (∀ z ∈ KK, ∀ i j, ‖R z i j - R0 z i j‖ ≤ η) → ∀ p, P p ≠ 0 → p ∈ W0 := by
 obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ (A : Mc n) (η : ℝ), (∀ i j, ‖A i j‖ ≤ η) → 0 ≤ η → ‖A‖ ≤ M * η := ⟨n + 1, by positivity, ent_bound⟩
 obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ q ∈ W0, ‖P0 q‖ := ⟨_, rfl⟩
 have hS0 : 0 ≤ S := by
   rw [hS]
   exact sum_nonneg fun _ _ => norm_nonneg _
 refine ⟨1 / (M * (S + 1)), by positivity, fun W P R hR hc p hp => ?_⟩
 by_contra hpW
 refine hp (near_abs W0 P0 (P p) (η := M * (1 / (M * (S + 1)))) ?_ ?_ fun q hq => ?_)
 · rw [← hS]
   have e : M * (1 / (M * (S + 1))) * S = S / (S + 1) := by field_simp
   rw [e, div_lt_one (by positivity)]
   exact lt_add_one S
 · rw [← mul_sum, (h0 1).sum, mul_one]
 · obtain ⟨z, hz, hs⟩ := sep (p := p) (q := q) fun hh => hpW (hh ▸ hq)
   exact ⟨chi p z, chi q z, R z, R0 z, hs, hM _ _ (hc z hz) (by positivity), (hR z).left p, (h0 z).right q⟩
end opnorm
section final
open OMA.S_mo_24134 Complex
variable {n : ℕ} (G : Subgroup (Gn n))
def Hc : Subgroup (Gn n) := (Subgroup.connectedComponentOfOne G).map G.subtype
lemma Hc_le : Hc G ≤ G := by
 rintro _ ⟨g, _, rfl⟩
 exact g.2
variable {G}
lemma G_closed (hG : IsRealAlgebraicSubgroup G) : Ce en G := by
 intro u v hu t _
 obtain ⟨S, hS⟩ := hG
 refine (hS v).2 fun p hp => ?_
 have t3 := ((MvPolynomial.continuous_eval p).tendsto _).comp (tp.2 t)
 exact tendsto_nhds_unique (t3.congr fun k => (hS (u k)).1 (hu k) p hp) tendsto_const_nhds
lemma Hc_closed (hG : IsRealAlgebraicSubgroup G) : Ce en (Hc G) := by
 intro u v hu t t'
 have hv : v ∈ G := G_closed hG u v (fun k => Hc_le G (hu k)) t t'
 choose w hw hwu using hu
 have t2 : Tn u v := Units.isInducing_embedProduct.tendsto_nhds_iff.2 (Tendsto.prodMk_nhds
   (tp.2 fun i => tp.2 fun j => t (i, j))
   ((MulOpposite.continuous_op.tendsto _).comp
    (tp.2 fun i => tp.2 fun j => t' (i, j))))
 have t3 : Tn w (⟨v, hv⟩ : G) := tendsto_subtype_rng.2 (t2.congr fun k => (hwu k).symm)
 exact ⟨⟨v, hv⟩, isClosed_connectedComponent.mem_of_tendsto t3 (Eventually.of_forall hw), rfl⟩
lemma Hc_path : Pe en G (Hc G) := by
 intro γ h0 hγ c c' s
 have h1 : Continuous γ := Units.continuous_iff.2
  ⟨continuous_matrix fun i j => c (i, j), continuous_matrix fun i j => c' (i, j)⟩
 have h2 : Continuous fun s => (⟨γ s, hγ s⟩ : G) := h1.subtype_mk hγ
 exact ⟨⟨γ s, hγ s⟩, (isPreconnected_range h2).subset_connectedComponent
  ⟨0, Subtype.ext h0⟩ ⟨s, rfl⟩, rfl⟩
lemma ev_near (f0 : Cf n) {K : Set ℂˣ} (hK : IsCompact K) {η : ℝ}
  (hη : 0 < η) : ∀ᶠ f in 𝓝 f0, ∀ z ∈ K, ∀ i j, |f z i j - f0 z i j| < η := by
 have h1 : ∀ i j, ∀ᶠ f in 𝓝 f0, ∀ z ∈ K, |f z i j - f0 z i j| < η := fun i j => by
  let en : C(Mr n, ℝ) := ⟨fun A => A i j, (continuous_apply j).comp (continuous_apply i)⟩
  have h2 := (ContinuousMap.continuous_postcomp (X := ℂˣ) en).tendsto f0
  have h3 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 h2 K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h3 η hη] with f hf z hz
  have h4 := hf z hz
  rw [dist_comm, Real.dist_eq] at h4
  exact h4
 filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => h1 i j] with f hf z hz i j
 exact hf i j z hz
lemma local_conj (hG : IsRealAlgebraicSubgroup G) (f0 : Cf n)
  (hf0 : f0 ∈ homS G) : ∀ᶠ f : Cf n in 𝓝[homS G] f0, ∃ g ∈ Hc G, ⇑f = conj g f0 := by
 obtain ⟨ρ0, ha0, hG0, hf0⟩ := hf0
 obtain ⟨W0, P0, hP0⟩ := rep_dc ρ0 ha0
 obtain ⟨ε, hε, horb⟩ := orbitM (Hc_le G) (G_closed hG) (Hc_closed hG) Hc_path (hG0 z0) lam_inj (fun p => chi_ne p z0) (hP0 z0)
 obtain ⟨η, hη, hnear⟩ := nearM hP0
 filter_upwards [mem_nhdsWithin_of_mem_nhds (ev_near f0 KK_compact (lt_min hε hη)), self_mem_nhdsWithin] with f h1 h2
 obtain ⟨ρ, ha, hGρ, hf⟩ := h2
 obtain ⟨W, P, hP⟩ := rep_dc ρ ha
 have hz0 : z0 ∈ KK := Or.inr (Or.inr (Or.inr rfl))
 have hsub := hnear W P _ hP fun z hz i j => by
  have h3 := (h1 z hz i j).le.trans (min_le_right _ _)
  rw [hf, hf0] at h3
  rw [φa, φa, ← ofReal_sub, norm_real]
  exact h3
 have hPm := fun z => (hP z).mono hsub
 obtain ⟨g, hg, hgz⟩ := horb (ρ z0) (hGρ z0) ⟨P, hPm z0⟩ fun i j => by
  have h3 := (h1 z0 hz0 i j).trans_le (min_le_left _ _)
  rw [hf, hf0] at h3
  exact h3
 refine ⟨g, hg, funext fun z => ?_⟩
 have i1 : φ g.1 * φ g⁻¹.1 = 1 := by rw [← map_mul, Units.mul_inv, map_one]
 have i2 : φ g⁻¹.1 * φ g.1 = 1 := by rw [← map_mul, Units.inv_mul, map_one]
 have h4 := (hP0 z0).conj i1 i2
 have h5 := hPm z0
 rw [← map_mul, ← map_mul, ← hgz] at h4
 have h6 := Dc.uniq lam_inj h5 h4 (hPm z) ((hP0 z).conj i1 i2)
 rw [← map_mul, ← map_mul] at h6
 show f z = g.1 * f0 z * g⁻¹.1
 rw [hf, hf0]
 exact φ_inj h6
lemma conj_mem (f : Cf n) (hf : f ∈ homS G) (g : Gn n)
   (hg : g ∈ G) (f' : Cf n) (h : ⇑f' = conj g f) : f' ∈ homS G := by
 obtain ⟨ρ, ⟨k, Q, hQ⟩, hGρ, hρ⟩ := hf
 refine ⟨(MulAut.conj g).toMonoidHom.comp ρ, ⟨k, fun i j => ∑ a, ∑ b, MvPolynomial.C (g.1 i a * g⁻¹.1 b j) * Q a b, fun z i j => ?_⟩, fun z =>
   G.mul_mem (G.mul_mem hg (hGρ z)) (G.inv_mem hg), fun z => ?_⟩
 · show (g.1 * (ρ z).1 * g⁻¹.1) i j = _
   rw [map_sum, sum_div, Matrix.mul_apply]
   simp only [Matrix.mul_apply, sum_mul]
   rw [sum_comm]
   refine sum_congr rfl fun a _ => ?_
   rw [map_sum, sum_div]
   refine sum_congr rfl fun b _ => ?_
   rw [map_mul, MvPolynomial.eval_C, hQ]
   ring
 · rw [h]
   show g.1 * f z * g⁻¹.1 = g.1 * (ρ z).1 * g⁻¹.1
   rw [hρ]
lemma conj_conj (g h : Gn n) (f f' : Cf n)
  (e : ⇑f' = conj h f) : conj g f' = conj (g * h) f := by
 funext z
 show g.1 * f' z * g⁻¹.1 = (g.1 * h.1) * f z * ((g * h)⁻¹).val
 rw [e, mul_inv_rev, Units.val_mul]
 show g.1 * (h.1 * f z * h⁻¹.1) * g⁻¹.1 = _
 simp only [mul_assoc]
lemma conj_symm {g : Gn n} {f f' : Cf n}
  (e : ⇑f' = conj g f) : ⇑f = conj g⁻¹ f' := by
 rw [conj_conj _ g f f' e, inv_mul_cancel]
 funext z
 show f z = (1 : Gn n).1 * f z * ((1 : Gn n)⁻¹).val
 rw [inv_one, Units.val_one, one_mul, mul_one]
lemma conj_cont (f : Cf n) : Continuous fun p : G × ℂˣ => conj (p.1 : Gn n) f p.2 := by
 have h1 : Continuous fun p : G × ℂˣ => ((p.1 : Gn n) : Mr n) := Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
 have h2 : Continuous fun p : G × ℂˣ =>
   (((p.1 : Gn n)⁻¹ : Gn n) : Mr n) := Units.continuous_val.comp (continuous_inv.comp (continuous_subtype_val.comp continuous_fst))
 exact (h1.mul (f.continuous.comp continuous_snd)).mul h2
end final
end
end OMA.HodgeComp
open OMA.S_mo_24134 OMA.HodgeComp in
theorem OMA.solution : type_of% @OMA.S_mo_24134.main := by
 intro n G hG f hf
 apply Set.Subset.antisymm
 · intro f' hf'
   have hsub := connectedComponentIn_subset (homS G) f
   obtain ⟨g, hg, e⟩ := isPreconnected_connectedComponentIn.induction₂'
    (fun f₁ f₂ : Cf n => ∃ g ∈ Hc G, ⇑f₂ = conj g f₁)
    (fun f₁ h₁ => by
     filter_upwards [nhdsWithin_mono f₁ hsub (local_conj hG f₁ (hsub h₁))] with f₂ h₂
     obtain ⟨g, hg, e⟩ := h₂
     exact ⟨⟨g, hg, e⟩, g⁻¹, (Hc G).inv_mem hg, conj_symm e⟩)
    (fun f₁ f₂ f₃ _ _ _ ⟨g, hg, e⟩ ⟨g', hg', e'⟩ =>
     ⟨g' * g, (Hc G).mul_mem hg' hg, by rw [e', conj_conj _ _ _ _ e]⟩)
    (mem_connectedComponentIn hf) hf'
   obtain ⟨w, hw, rfl⟩ := hg
   exact ⟨w, hw, e⟩
 · rintro f' ⟨g, hg, e⟩
   let Φ : G → Cf n := fun g =>
    ⟨conj (g : Gn n) f, (conj_cont f).comp (Continuous.prodMk_right g)⟩
   have hΦ : Continuous Φ := ContinuousMap.continuous_of_continuous_uncurry _ (conj_cont f)
   have h1 : IsPreconnected (Φ '' connectedComponent (1 : G)) := isPreconnected_connectedComponent.image _ hΦ.continuousOn
   have h2 : f ∈ Φ '' connectedComponent (1 : G) := by
    refine ⟨1, mem_connectedComponent, ContinuousMap.ext fun z => ?_⟩
    show (1 : Gn n).1 * f z * ((1 : Gn n)⁻¹).1 = f z
    rw [inv_one, Units.val_one, one_mul, mul_one]
   have h3 : Φ '' connectedComponent (1 : G) ⊆ homS G := by
    rintro _ ⟨w, _, rfl⟩
    exact conj_mem f hf w w.2 _ rfl
   refine h1.subset_connectedComponentIn h2 h3 ⟨g, hg, ?_⟩
   exact ContinuousMap.ext fun z => (congrFun e z).symm
