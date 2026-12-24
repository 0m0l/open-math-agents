import OMAStatements.S_mo_168550
import Mathlib

-- Problem: Kopell's lemma in higher dimensions
-- Upstream: formal-conjectures statements/mo-168550.lean:0 (declaration OMA.S_mo_168550.main)
-- Credit: @mjkang-estrella

/-!
# Kopell's lemma fails in dimension two

We construct commuting `C²` diffeomorphisms `f, g` of the plane fixing `0`, with `f` a contraction,
`D f(0) = 1`, and `g` equal to the identity on a circle `c₀` around `0` but moving a circle between
`c₀` and `f(c₀)` strictly inside itself.

In coordinates `(t, θ)` on the punctured plane, with `|z| ≈ t ^ (-1/56)`, the map `f` is a small
perturbation of `T (t, θ) = (t + 1, θ)`.  `T` commutes with every map of the torus `ℝ² / ℤ²` lifted to
the cylinder.  There is a lift `R` that is a product of 55 elementary maps (hyperbolic, unipotent and
vertical shears), each of which is joined to the identity over a long block of `t` by maps `Ψ` for which
`Ψ T Ψ⁻¹` is very close to `T`; and `R G_c R⁻¹ = G_{rc}` with `r = (10/11)^4` for a unipotent flow `G`.
Running one stage after another, `f = Ψ T Ψ⁻¹` commutes with `g = Ψ G Ψ⁻¹`, and `g` equals `G_{r^n}` at the
beginning of stage `n`, so that `g` tends to the identity exponentially fast in `n`, while the block
length grows polynomially.  Hence both maps are `C²` at the origin.
-/

/-! ## part K1 -/
section
open scoped ContDiff Topology
namespace Kop

section Bounds
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- chain rule bound at a point, only using derivatives of positive order of the outer map -/
lemma comp_bd {g : F → G} {f : E → F} {n : ℕ} {x : E} (hn : 1 ≤ n)
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x) {C D : ℝ}
    (hC : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 le_rfl hn)
  obtain ⟨t₀, ht₀, hgt⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s₀, hs₀, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, htt, hto, hxt⟩ := mem_nhds_iff.1 ht₀
  obtain ⟨s, hss, hso, hxs⟩ := mem_nhds_iff.1
    (Filter.inter_mem hs₀ (hf.continuousAt.preimage_mem_nhds (hto.mem_nhds hxt)))
  let g' : F → G := fun y => g y - g (f x)
  have hg' : ContDiffOn ℝ n g' t := (hgt.mono htt).sub contDiffOn_const
  have key := norm_iteratedFDerivWithin_comp_le (n := n) (N := n) (g := g') (f := f) (s := s)
    (t := t) (x := x) (C := C) (D := D) hg' (hfs.mono fun y hy => (hss hy).1) le_rfl
    hto.uniqueDiffOn hso.uniqueDiffOn (fun y hy => (hss hy).2) hxs ?_ ?_
  · rw [iteratedFDerivWithin_of_isOpen _ hso hxs] at key
    have e : iteratedFDeriv ℝ n (g' ∘ f) x = iteratedFDeriv ℝ n (g ∘ f) x := by
      have : g' ∘ f = fun y => (g ∘ f) y - g (f x) := rfl
      have h2 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (x := x) (f := g ∘ f)
        (g := fun _ => g (f x)) (hg.comp x hf) contDiffAt_const
      rw [show (g' ∘ f) = (g ∘ f) - fun _ => g (f x) from rfl, h2,
        iteratedFDeriv_const_of_ne (by omega)]
      simp
    rwa [e] at key
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ hto hxt]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simpa [g'] using hC0
    · have h2 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (x := f x) (f := g)
        (g := fun _ => g (f x)) (hg.of_le (by exact_mod_cast hi)) contDiffAt_const
      rw [show g' = g - fun _ => g (f x) from rfl, h2, iteratedFDeriv_const_of_ne (by omega)]
      simpa using hC i h0 hi
  · intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen _ hso hxs]
    exact hD i h1 hi

lemma mul_bd {f g : E → ℝ} {n : ℕ} {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    {A B : ℝ} (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 2 ^ n * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  obtain ⟨t₀, ht₀, hgt⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s₀, hs₀, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨s, hss, hso, hxs⟩ := mem_nhds_iff.1 (Filter.inter_mem hs₀ ht₀)
  have key := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := n) (n := n) (s := s) (x := x)
    (hfs.mono fun y hy => (hss hy).1) (hgt.mono fun y hy => (hss hy).2) hso.uniqueDiffOn hxs
    le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hso hxs] at key
  refine key.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen _ hso hxs, iteratedFDerivWithin_of_isOpen _ hso hxs,
          mul_assoc]
        gcongr
        · exact hA i hi'
        · exact hB _ (Nat.sub_le _ _)
    _ = 2 ^ n * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n

lemma add_bd {f g : E → F} {n : ℕ} {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    {A B : ℝ} (hA : ‖iteratedFDeriv ℝ n f x‖ ≤ A) (hB : ‖iteratedFDeriv ℝ n g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => f y + g y) x‖ ≤ A + B := by
  rw [show (fun y => f y + g y) = f + g from rfl, iteratedFDeriv_add_apply hf hg]
  exact (norm_add_le _ _).trans (add_le_add hA hB)

lemma pair_bd {f : E → F} {g : E → G} {n : ℕ} {x : E} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) {A : ℝ} (hA : ‖iteratedFDeriv ℝ n f x‖ ≤ A)
    (hB : ‖iteratedFDeriv ℝ n g x‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (fun y => (f y, g y)) x‖ ≤ A := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl, ContinuousMultilinearMap.opNorm_prod]
  exact max_le hA hB

/-- composing with a continuous linear map on the left -/
lemma clm_left_bd (L : F →L[ℝ] G) {f : E → F} {n : ℕ} {x : E} (hf : ContDiffAt ℝ n f x) :
    ‖iteratedFDeriv ℝ n (fun y => L (f y)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n f x‖ :=
  L.norm_iteratedFDeriv_comp_left hf le_rfl

/-- positive derivatives of a map of the form L y + c -/
lemma aff_bd (L : E →L[ℝ] F) (c : F) {n : ℕ} (hn : 1 ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => L y + c) x‖ ≤ ‖L‖ := by
  rw [show (fun y => L y + c) = (fun y => L y) + fun _ => c from rfl,
    iteratedFDeriv_add_apply L.contDiff.contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega)]
  simp only [Pi.zero_apply, add_zero]
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [norm_iteratedFDeriv_one, show fderiv ℝ (fun y => L y) x = L from L.fderiv]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have : (fderiv ℝ fun y => L y) = fun _ => L := by ext1 y; exact L.fderiv
    rw [this, iteratedFDeriv_const_of_ne (by omega)]
    simp

/-- mean value in a parameter: `φ (0,·) = 0` and a bound for one more derivative give smallness -/
lemma mv_bd {φ : ℝ × E → F} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ y, φ (0, y) = 0) {n : ℕ} {s Λ : ℝ}
    {y : E} (hb : ∀ s' : ℝ, |s'| ≤ |s| → ‖iteratedFDeriv ℝ (n + 1) φ (s', y)‖ ≤ Λ) :
    ‖iteratedFDeriv ℝ n (fun y => φ (s, y)) y‖ ≤ Λ * |s| := by
  -- derivative in y as derivative of φ composed with the inclusion
  let L : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have e : ∀ s' : ℝ, iteratedFDeriv ℝ n (fun y => φ (s', y)) y =
      (iteratedFDeriv ℝ n φ (s', y)).compContinuousLinearMap fun _ => L := by
    intro s'
    have h1 : (fun y => φ (s', y)) = (fun p => φ ((s', 0) + p)) ∘ L := by
      ext y; simp [L]
    rw [h1, L.iteratedFDeriv_comp_right (f := fun p => φ ((s', 0) + p))
      (hφ.comp (contDiff_const.add contDiff_id)) y (i := n) (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    simp [L]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ E
  let ψ : ℝ × E → _ := iteratedFDeriv ℝ n φ
  have hd : ∀ z, DifferentiableAt ℝ ψ z := fun z =>
    (hφ.differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top n)) z
  have hmv : ‖ψ (s, y) - ψ (0, y)‖ ≤ Λ * ‖((s, y) : ℝ × E) - (0, y)‖ := by
    refine (convex_segment ((0:ℝ), y) (s, y)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hd z) ?_ (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    rintro z ⟨a, b, ha, hb', hab, rfl⟩
    have : a • ((0:ℝ), y) + b • (s, y) = (b * s, y) := by
      ext <;> simp [← add_smul, hab]
    rw [this, norm_fderiv_iteratedFDeriv]
    apply hb
    rw [abs_mul, abs_of_nonneg hb']
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h00 : iteratedFDeriv ℝ n (fun y => φ (0, y)) y = 0 := by
    have : (fun y => φ (0, y)) = fun _ => (0:F) := funext h0
    rw [this]; simp
  have : iteratedFDeriv ℝ n (fun y => φ (s, y)) y =
      (ψ (s, y) - ψ (0, y)).compContinuousLinearMap fun _ => L := by
    rw [e s, ← sub_zero (ContinuousMultilinearMap.compContinuousLinearMap _ _), ← h00, e 0]
    ext v; simp [ψ]
  rw [this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc _ ≤ ‖ψ (s, y) - ψ (0, y)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
    _ ≤ _ := by
        rw [mul_one]; refine hmv.trans_eq ?_
        simp [Prod.norm_def]
end Bounds
end Kop

end

/-! ## part K2 -/
section
open scoped ContDiff Topology
namespace Kop

/-- a set of admissible growth rates -/
structure Sc (S : Set (ℕ → ℝ)) : Prop where
  one_le : ∀ s ∈ S, ∀ n, 1 ≤ s n
  const : ∀ C : ℝ, ∃ s ∈ S, ∀ n, C ≤ s n
  mul : ∀ s ∈ S, ∀ t ∈ S, ∃ u ∈ S, ∀ n, s n * t n ≤ u n

def S1 : Set (ℕ → ℝ) := {s | ∃ C : ℝ, 1 ≤ C ∧ s = fun _ => C}
def SP : Set (ℕ → ℝ) := {s | ∃ C : ℝ, ∃ m : ℕ, 1 ≤ C ∧ s = fun n : ℕ => C * ((n:ℝ) + 1) ^ m}

lemma sc1 : Sc S1 where
  one_le := by rintro _ ⟨C, h, rfl⟩ n; exact h
  const C := ⟨_, ⟨max C 1, le_max_right _ _, rfl⟩, fun _ => le_max_left _ _⟩
  mul := by
    rintro _ ⟨C, h, rfl⟩ _ ⟨D, h', rfl⟩
    exact ⟨_, ⟨C * D, one_le_mul_of_one_le_of_one_le h h', rfl⟩, fun _ => le_rfl⟩

lemma scP : Sc SP where
  one_le := by
    rintro _ ⟨C, m, h, rfl⟩ n
    exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)]))
  const C := ⟨_, ⟨max C 1, 0, le_max_right _ _, rfl⟩, fun _ => by simp⟩
  mul := by
    rintro _ ⟨C, m, h, rfl⟩ _ ⟨D, m', h', rfl⟩
    exact ⟨_, ⟨C * D, m + m', one_le_mul_of_one_le_of_one_le h h', rfl⟩, fun n =>
      le_of_eq (by ring)⟩

namespace Sc
variable {S : Set (ℕ → ℝ)} (hS : Sc S)
include hS
lemma sup {s t} (hs : s ∈ S) (ht : t ∈ S) : ∃ u ∈ S, ∀ n, s n ≤ u n ∧ t n ≤ u n := by
  obtain ⟨u, hu, h⟩ := hS.mul s hs t ht
  refine ⟨u, hu, fun n => ⟨?_, ?_⟩⟩
  · exact (le_mul_of_one_le_right (by linarith [hS.one_le s hs n]) (hS.one_le t ht n)).trans (h n)
  · exact (le_mul_of_one_le_left (by linarith [hS.one_le t ht n]) (hS.one_le s hs n)).trans (h n)
lemma cmul (C : ℝ) {s} (hs : s ∈ S) : ∃ u ∈ S, ∀ n, C * s n ≤ u n := by
  obtain ⟨t, ht, h⟩ := hS.const C
  obtain ⟨u, hu, h'⟩ := hS.mul t ht s hs
  exact ⟨u, hu, fun n => (mul_le_mul_of_nonneg_right (h n)
    (by linarith [hS.one_le s hs n])).trans (h' n)⟩
lemma add {s t} (hs : s ∈ S) (ht : t ∈ S) : ∃ u ∈ S, ∀ n, s n + t n ≤ u n := by
  obtain ⟨u, hu, h⟩ := hS.sup hs ht
  obtain ⟨v, hv, h'⟩ := hS.cmul 2 hu
  exact ⟨v, hv, fun n => by linarith [h' n, (h n).1, (h n).2]⟩
lemma pow {s} (hs : s ∈ S) (k : ℕ) : ∃ u ∈ S, ∀ n, s n ^ k ≤ u n := by
  induction k with
  | zero => obtain ⟨t, ht, h⟩ := hS.const 1; exact ⟨t, ht, fun n => by simpa using h n⟩
  | succ k ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨v, hv, h'⟩ := hS.mul u hu s hs
    exact ⟨v, hv, fun n => by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (h n) (by linarith [hS.one_le s hs n])).trans (h' n)⟩
/-- uniformise finitely many bounds -/
lemma unif {p : ℕ → (ℕ → ℝ) → Prop} (hp : ∀ i s t, p i s → (∀ n, s n ≤ t n) → p i t)
    (h : ∀ k, ∃ s ∈ S, p k s) (K : ℕ) : ∃ s ∈ S, ∀ k ≤ K, p k s := by
  induction K with
  | zero =>
    obtain ⟨s, hs, h'⟩ := h 0
    exact ⟨s, hs, fun k hk => by rwa [Nat.le_zero.1 hk]⟩
  | succ K ih =>
    obtain ⟨s, hs, h1⟩ := ih
    obtain ⟨t, ht, h2⟩ := h (K+1)
    obtain ⟨u, hu, h3⟩ := hS.sup hs ht
    refine ⟨u, hu, fun k hk => ?_⟩
    rcases Nat.lt_or_ge K k with hh | hh
    · obtain rfl : k = K + 1 := by omega
      exact hp _ _ _ h2 fun n => (h3 n).2
    · exact hp _ _ _ (h1 k hh) fun n => (h3 n).1
end Sc

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set (ℕ → ℝ)}

/-- derivatives of positive order have admissible growth -/
def Bd (S : Set (ℕ → ℝ)) (f : ℕ → E → F) : Prop :=
  (∀ n, ContDiff ℝ ∞ (f n)) ∧
    ∀ k, 1 ≤ k → k ≤ 4 → ∃ s ∈ S, ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ s n

def Bd0 (S : Set (ℕ → ℝ)) (f : ℕ → E → F) : Prop :=
  Bd S f ∧ ∃ s ∈ S, ∀ n x, ‖f n x‖ ≤ s n

/-- all derivatives are `O(ε)` -/
def Sm (ε : ℕ → ℝ) (f : ℕ → E → F) : Prop :=
  (∀ n, ContDiff ℝ ∞ (f n)) ∧ ∀ k ≤ 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C * ε n

lemma cda {f : E → F} (h : ContDiff ℝ ∞ f) (n : ℕ) (x : E) : ContDiffAt ℝ n f x :=
  h.contDiffAt.of_le (by exact_mod_cast le_top)

lemma Bd.unif (hS : Sc S) {f : ℕ → E → F} (h : Bd S f) :
    ∃ s ∈ S, ∀ k, 1 ≤ k → k ≤ 4 → ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ s n := by
  obtain ⟨s, hs, h'⟩ := hS.unif (p := fun k s => 1 ≤ k ∧ k ≤ 4 → ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ s n)
    (fun i s t h1 h2 h3 n x => (h1 h3 n x).trans (h2 n)) (fun k => by
      by_cases hk : 1 ≤ k ∧ k ≤ 4
      · obtain ⟨s, hs, h1⟩ := h.2 k hk.1 hk.2; exact ⟨s, hs, fun _ => h1⟩
      · obtain ⟨s, hs, _⟩ := hS.const 0; exact ⟨s, hs, fun h => absurd h hk⟩) 4
  exact ⟨s, hs, fun k h1 h2 => h' k h2 ⟨h1, h2⟩⟩

lemma Bd0.unif (hS : Sc S) {f : ℕ → E → F} (h : Bd0 S f) :
    ∃ s ∈ S, ∀ k ≤ 4, ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ s n := by
  obtain ⟨s, hs, h1⟩ := h.1.unif hS
  obtain ⟨t, ht, h2⟩ := h.2
  obtain ⟨u, hu, h3⟩ := hS.sup hs ht
  refine ⟨u, hu, fun k hk n x => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [norm_iteratedFDeriv_zero]; exact (h2 n x).trans (h3 n).2
  · exact (h1 k h0 hk n x).trans (h3 n).1

lemma Bd.comp_gen (hS : Sc S) {g : ℕ → F → G} {f : ℕ → E → F} (hf : Bd S f)
    (hgs : ∀ n x, ContDiffAt ℝ ∞ (g n) (f n x))
    (hg : ∀ k, 1 ≤ k → k ≤ 4 → ∃ s ∈ S, ∀ n x, ‖iteratedFDeriv ℝ k (g n) (f n x)‖ ≤ s n) :
    Bd S (fun n x => g n (f n x)) := by
  refine ⟨fun n => contDiff_iff_contDiffAt.2 fun x => (hgs n x).comp x (hf.1 n).contDiffAt,
    fun k hk hk4 => ?_⟩
  obtain ⟨s, hs, h1⟩ := hS.unif
    (p := fun k s => 1 ≤ k ∧ k ≤ 4 → ∀ n x, ‖iteratedFDeriv ℝ k (g n) (f n x)‖ ≤ s n)
    (fun i s t h1 h2 h3 n x => (h1 h3 n x).trans (h2 n)) (fun k => by
      by_cases hk : 1 ≤ k ∧ k ≤ 4
      · obtain ⟨s, hs, h1⟩ := hg k hk.1 hk.2; exact ⟨s, hs, fun _ => h1⟩
      · obtain ⟨s, hs, _⟩ := hS.const 0; exact ⟨s, hs, fun h => absurd h hk⟩) k
  obtain ⟨t, ht, h2⟩ := hf.unif hS
  obtain ⟨t', ht', h3⟩ := hS.pow ht k
  obtain ⟨u, hu, h4⟩ := hS.mul s hs t' ht'
  obtain ⟨v, hv, h5⟩ := hS.cmul k.factorial hu
  refine ⟨v, hv, fun n x => ?_⟩
  have hs1 := hS.one_le s hs n
  have ht1 := hS.one_le t ht n
  refine (comp_bd (g := g n) (f := f n) (C := s n) (D := t n) hk
    ((hgs n x).of_le (by exact_mod_cast le_top)) (cda (hf.1 n) k x) (fun i h h' => h1 i h' ⟨h, by omega⟩ n x)
    fun i h h' => (h2 i h (by omega) n x).trans (le_self_pow₀ ht1 (by omega))).trans ?_
  refine le_trans ?_ (h5 n)
  rw [mul_assoc]
  gcongr
  exact (mul_le_mul_of_nonneg_left (h3 n) (by linarith)).trans (h4 n)

lemma Bd.comp (hS : Sc S) {g : ℕ → F → G} {f : ℕ → E → F} (hg : Bd S g) (hf : Bd S f) :
    Bd S (fun n x => g n (f n x)) :=
  hf.comp_gen hS (fun n x => (hg.1 n).contDiffAt) fun k hk hk4 => by
    obtain ⟨s, hs, h⟩ := hg.2 k hk hk4; exact ⟨s, hs, fun n x => h n _⟩

lemma Bd0.comp (hS : Sc S) {g : ℕ → F → G} {f : ℕ → E → F} (hg : Bd0 S g) (hf : Bd S f) :
    Bd0 S (fun n x => g n (f n x)) :=
  ⟨hg.1.comp hS hf, by obtain ⟨s, hs, h⟩ := hg.2; exact ⟨s, hs, fun n x => h n _⟩⟩

lemma Bd.add (hS : Sc S) {f g : ℕ → E → F} (hf : Bd S f) (hg : Bd S g) :
    Bd S (fun n x => f n x + g n x) :=
  ⟨fun n => (hf.1 n).add (hg.1 n), fun k hk hk4 => by
    obtain ⟨s, hs, h1⟩ := hf.2 k hk hk4
    obtain ⟨t, ht, h2⟩ := hg.2 k hk hk4
    obtain ⟨u, hu, h3⟩ := hS.add hs ht
    exact ⟨u, hu, fun n x => (add_bd (cda (hf.1 n) k x) (cda (hg.1 n) k x) (h1 n x)
      (h2 n x)).trans (h3 n)⟩⟩

lemma Bd0.add (hS : Sc S) {f g : ℕ → E → F} (hf : Bd0 S f) (hg : Bd0 S g) :
    Bd0 S (fun n x => f n x + g n x) :=
  ⟨hf.1.add hS hg.1, by
    obtain ⟨s, hs, h1⟩ := hf.2
    obtain ⟨t, ht, h2⟩ := hg.2
    obtain ⟨u, hu, h3⟩ := hS.add hs ht
    exact ⟨u, hu, fun n x => (norm_add_le _ _).trans ((add_le_add (h1 n x) (h2 n x)).trans (h3 n))⟩⟩

lemma Bd.pair (hS : Sc S) {f : ℕ → E → F} {g : ℕ → E → G} (hf : Bd S f) (hg : Bd S g) :
    Bd S (fun n x => (f n x, g n x)) :=
  ⟨fun n => (hf.1 n).prodMk (hg.1 n), fun k hk hk4 => by
    obtain ⟨s, hs, h1⟩ := hf.2 k hk hk4
    obtain ⟨t, ht, h2⟩ := hg.2 k hk hk4
    obtain ⟨u, hu, h3⟩ := hS.sup hs ht
    exact ⟨u, hu, fun n x => pair_bd (cda (hf.1 n) k x) (cda (hg.1 n) k x) ((h1 n x).trans (h3 n).1)
      ((h2 n x).trans (h3 n).2)⟩⟩

lemma Bd0.mul (hS : Sc S) {f g : ℕ → E → ℝ} (hf : Bd0 S f) (hg : Bd0 S g) :
    Bd0 S (fun n x => f n x * g n x) := by
  have key : ∀ k ≤ 4, ∃ u ∈ S, ∀ n x, ‖iteratedFDeriv ℝ k (fun x => f n x * g n x) x‖ ≤ u n := by
    intro k hk4
    obtain ⟨s, hs, h1⟩ := hf.unif hS
    obtain ⟨t, ht, h2⟩ := hg.unif hS
    obtain ⟨u, hu, h3⟩ := hS.mul s hs t ht
    obtain ⟨v, hv, h4⟩ := hS.cmul (2 ^ k) hu
    exact ⟨v, hv, fun n x => (mul_bd (cda (hf.1.1 n) k x) (cda (hg.1.1 n) k x)
      (fun i hi => h1 i (by omega) n x) (fun i hi => h2 i (by omega) n x)).trans
      ((mul_le_mul_of_nonneg_left (h3 n) (by positivity)).trans (h4 n))⟩
  refine ⟨⟨fun n => (hf.1.1 n).mul (hg.1.1 n), fun k _ => key k⟩, ?_⟩
  simpa using key 0 (by omega)

lemma Bd.affine (hS : Sc S) (L : ℕ → E →L[ℝ] F) (c : ℕ → F) (C : ℝ) (h : ∀ n, ‖L n‖ ≤ C) :
    Bd S (fun n x => L n x + c n) :=
  ⟨fun n => (L n).contDiff.add contDiff_const, fun k hk _ => by
    obtain ⟨s, hs, h1⟩ := hS.const C
    exact ⟨s, hs, fun n x => (aff_bd (L n) (c n) hk x).trans ((h n).trans (h1 n))⟩⟩

lemma Bd.id (hS : Sc S) : Bd S (fun _ (x : E) => x) := by
  simpa using Bd.affine hS (fun _ => ContinuousLinearMap.id ℝ E) (fun _ => 0) 1
    fun _ => ContinuousLinearMap.norm_id_le

lemma Bd.fst (hS : Sc S) {f : ℕ → E → F × G} (hf : Bd S f) : Bd S (fun n x => (f n x).1) :=
  by
  have h : Bd S (fun _ (x : F × G) => x.1) := by
    simpa using Bd.affine hS (fun _ => ContinuousLinearMap.fst ℝ F G) (fun _ => 0) 1
      fun _ => ContinuousLinearMap.norm_fst_le ..
  exact h.comp hS hf

lemma Bd.snd (hS : Sc S) {f : ℕ → E → F × G} (hf : Bd S f) : Bd S (fun n x => (f n x).2) :=
  by
  have h : Bd S (fun _ (x : F × G) => x.2) := by
    simpa using Bd.affine hS (fun _ => ContinuousLinearMap.snd ℝ F G) (fun _ => 0) 1
      fun _ => ContinuousLinearMap.norm_snd_le ..
  exact h.comp hS hf

lemma Bd0.const (hS : Sc S) (c : F) : Bd0 S (fun _ (_ : E) => c) :=
  ⟨⟨fun _ => contDiff_const, fun k hk _ => by
    obtain ⟨s, hs, h1⟩ := hS.const 0
    exact ⟨s, hs, fun n x => by
      rw [iteratedFDeriv_const_of_ne (by omega)]; simpa using h1 n⟩⟩,
    by obtain ⟨s, hs, h1⟩ := hS.const ‖c‖; exact ⟨s, hs, fun n x => h1 n⟩⟩

lemma Bd.mono {f : ℕ → E → F} (hS : Sc S) (h : Bd S1 f) : Bd S f :=
  ⟨h.1, fun k hk hk4 => by
    obtain ⟨_, ⟨C, h1, rfl⟩, h2⟩ := h.2 k hk hk4
    obtain ⟨s, hs, h3⟩ := hS.const C
    exact ⟨s, hs, fun n x => (h2 n x).trans (h3 n)⟩⟩
lemma Bd0.mono {f : ℕ → E → F} (hS : Sc S) (h : Bd0 S1 f) : Bd0 S f :=
  ⟨h.1.mono hS, by
    obtain ⟨_, ⟨C, h1, rfl⟩, h2⟩ := h.2
    obtain ⟨s, hs, h3⟩ := hS.const C
    exact ⟨s, hs, fun n x => (h2 n x).trans (h3 n)⟩⟩

lemma Bd0.inv (hS : Sc S) {f : ℕ → E → ℝ} (hf : Bd S f) {s : ℕ → ℝ} (hs : s ∈ S)
    (h : ∀ n x, 1 ≤ s n * f n x) : Bd0 S (fun n x => (f n x)⁻¹) := by
  have pos : ∀ n x, 0 < f n x := fun n x => by
    by_contra! hh
    nlinarith [h n x, hS.one_le s hs n]
  have bd : ∀ n x, (f n x)⁻¹ ≤ s n := fun n x => by
    rw [inv_le_iff_one_le_mul₀ (pos n x)]; exact h n x
  refine ⟨hf.comp_gen hS (g := fun _ y => y⁻¹) (fun n x => contDiffAt_inv ℝ (pos n x).ne')
    fun k hk _ => ?_, ⟨s, hs, fun n x => ?_⟩⟩
  · obtain ⟨t, ht, h1⟩ := hS.pow hs (k + 1)
    obtain ⟨u, hu, h2⟩ := hS.cmul k.factorial ht
    refine ⟨u, hu, fun n x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      show (fun y : ℝ => y⁻¹) = Inv.inv from rfl, iter_deriv_inv]
    refine le_trans ?_ (h2 n)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity)]
    gcongr
    refine le_trans ?_ (h1 n)
    rw [show (-1 - (k:ℤ)) = -((k+1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, ← inv_pow,
      norm_pow, Real.norm_of_nonneg (inv_pos.2 (pos n x)).le]
    exact pow_le_pow_left₀ (inv_pos.2 (pos n x)).le (bd n x) _
  · rw [Real.norm_of_nonneg (inv_pos.2 (pos n x)).le]; exact bd n x

/-! small families -/
lemma Sm.unif {ε : ℕ → ℝ} {f : ℕ → E → F} (h : Sm ε f) (hε : ∀ n, 0 ≤ ε n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ 4, ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C * ε n := by
  have h' : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ (k ≤ 4 → ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C * ε n) := by
    intro k
    by_cases hk : k ≤ 4
    · obtain ⟨C, hC, h1⟩ := h.2 k hk; exact ⟨C, hC, fun _ => h1⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose C hC h1 using h'
  refine ⟨1 + ∑ i ∈ Finset.range (4+1), C i, by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (4+1)) => hC i], fun k hk n x => ?_⟩
  refine (h1 k hk n x).trans (mul_le_mul_of_nonneg_right ?_ (hε n))
  linarith [Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))]

lemma Sm.add {ε : ℕ → ℝ} {f g : ℕ → E → F} (hf : Sm ε f) (hg : Sm ε g) :
    Sm ε (fun n x => f n x + g n x) :=
  ⟨fun n => (hf.1 n).add (hg.1 n), fun k hk4 => by
    obtain ⟨C, hC, h1⟩ := hf.2 k hk4
    obtain ⟨D, hD, h2⟩ := hg.2 k hk4
    exact ⟨C + D, by positivity, fun n x => (add_bd (cda (hf.1 n) k x) (cda (hg.1 n) k x) (h1 n x)
      (h2 n x)).trans_eq (by ring)⟩⟩

lemma Sm.pair {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) {f : ℕ → E → F} {g : ℕ → E → G} (hf : Sm ε f)
    (hg : Sm ε g) : Sm ε (fun n x => (f n x, g n x)) :=
  ⟨fun n => (hf.1 n).prodMk (hg.1 n), fun k hk4 => by
    obtain ⟨C, hC, h1⟩ := hf.2 k hk4
    obtain ⟨D, hD, h2⟩ := hg.2 k hk4
    exact ⟨C + D, by positivity, fun n x => pair_bd (cda (hf.1 n) k x) (cda (hg.1 n) k x)
      ((h1 n x).trans (by nlinarith [hε n])) ((h2 n x).trans (by nlinarith [hε n]))⟩⟩

lemma Sm.mul {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) {f g : ℕ → E → ℝ} (hf : Sm ε f) (hg : Bd0 S1 g) :
    Sm ε (fun n x => f n x * g n x) :=
  ⟨fun n => (hf.1 n).mul (hg.1.1 n), fun k hk4 => by
    obtain ⟨C, hC, h1⟩ := hf.unif hε
    obtain ⟨_, ⟨D, hD, rfl⟩, h2⟩ := hg.unif sc1
    refine ⟨2 ^ k * (C * D), by positivity, fun n x => (mul_bd (cda (hf.1 n) k x)
      (cda (hg.1.1 n) k x) (fun i hi => h1 i (by omega) n x) (fun i hi => h2 i (by omega) n x)).trans_eq (by ring)⟩⟩

lemma Sm.comp {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) {g : ℕ → F → G} {f : ℕ → E → F} (hg : Sm ε g)
    (hf : Bd S1 f) : Sm ε (fun n x => g n (f n x)) :=
  ⟨fun n => (hg.1 n).comp (hf.1 n), fun k hk4 => by
    obtain ⟨C, hC, h1⟩ := hg.unif hε
    obtain ⟨_, ⟨D, hD, rfl⟩, h2⟩ := hf.unif sc1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨C, by linarith, fun n x => by simpa using h1 0 (by omega) n (f n x)⟩
    refine ⟨k.factorial * C * D ^ k, by positivity, fun n x => ?_⟩
    refine (comp_bd (g := g n) (f := f n) (C := C * ε n) (D := D) hk (cda (hg.1 n) k _)
      (cda (hf.1 n) k x) (fun i _ h' => h1 i (by omega) n _)
      fun i h h' => (h2 i h (by omega) n x).trans (le_self_pow₀ hD (by omega))).trans_eq (by ring)⟩

lemma Sm.bd0 {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n ≤ 1) {f : ℕ → E → F} (hf : Sm ε f) :
    Bd0 S1 f := by
  have key : ∀ k ≤ 4, ∃ u ∈ S1, ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ u n := fun k hk4 => by
    obtain ⟨C, hC, h⟩ := hf.unif hε
    exact ⟨_, ⟨C, hC, rfl⟩, fun n x => (h k hk4 n x).trans
      (mul_le_of_le_one_right (by linarith) (hε1 n))⟩
  exact ⟨⟨hf.1, fun k _ => key k⟩, by simpa using key 0 (by omega)⟩
end
end Kop

end

/-! ## part K3 -/
section
open scoped ContDiff Topology
namespace Kop
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma shift_deriv {f : E → F} {q h : E} {c : F} (H : ∀ᶠ z in 𝓝 q, f (z + h) = f z + c)
    (hf : ContDiff ℝ ∞ f) {k : ℕ} (hk : 1 ≤ k) :
    iteratedFDeriv ℝ k f (q + h) = iteratedFDeriv ℝ k f q := by
  have H' : (fun z => f (z + h)) =ᶠ[𝓝 q] (f + fun _ : E => c) := H
  rw [← iteratedFDeriv_comp_add_right k h q, (H'.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_add_apply (cda hf k q) contDiffAt_const, iteratedFDeriv_const_of_ne (by omega)]
  simp

/-- bounded derivatives by reduction to a compact set -/
lemma redBd_raw {f : E → F} (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K)
    (H : ∀ x, ∃ q ∈ K, ∃ h c, x = q + h ∧ ∀ᶠ z in 𝓝 q, f (z + h) = f z + c) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ k f) (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  refine ⟨max C 1, le_max_right _ _, fun x => ?_⟩
  obtain ⟨q, hq, h, c, rfl, H'⟩ := H x
  rw [shift_deriv H' hf hk]
  exact (hC q hq).trans (le_max_left _ _)

lemma redBd {f : E → F} (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K)
    (H : ∀ x, ∃ q ∈ K, ∃ h c, x = q + h ∧ ∀ᶠ z in 𝓝 q, f (z + h) = f z + c) :
    Bd S1 (fun _ => f) :=
  ⟨fun _ => hf, fun k hk _ => by
    obtain ⟨C, hC, h⟩ := redBd_raw hf hK H k hk
    exact ⟨_, ⟨C, hC, rfl⟩, fun _ => h⟩⟩

lemma perBd {f : ℝ → F} (hf : ContDiff ℝ ∞ f) {T : ℝ} (hT : 0 < T) (h : ∀ x, f (x + T) = f x) :
    Bd0 S1 (fun _ => f) := by
  have hp : Function.Periodic f T := h
  have red : ∀ x, ∃ q ∈ Set.Icc 0 T, ∃ h, x = q + h ∧ ∀ z, f (z + h) = f z := fun x => by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hT x 0
    rw [zero_add] at hn
    refine ⟨x + n • T, Set.Ico_subset_Icc_self hn, -(n • T), by abel, fun z => ?_⟩
    rw [← sub_eq_add_neg]; exact hp.sub_zsmul_eq n
  constructor
  · refine redBd hf (isCompact_Icc (a := 0) (b := T)) fun x => ?_
    obtain ⟨q, hq, h, hx, H⟩ := red x
    exact ⟨q, hq, h, 0, hx, .of_forall fun z => by rw [H, add_zero]⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
      hf.continuous.continuousOn
    refine ⟨_, ⟨max C 1, le_max_right _ _, rfl⟩, fun _ x => ?_⟩
    obtain ⟨q, hq, h, rfl, H⟩ := red x
    change ‖f (q + h)‖ ≤ _
    rw [H]; exact (hC q hq).trans (le_max_left _ _)

lemma bd_cos (c : ℝ) (hc : 0 < c) : Bd0 S1 (fun _ x => Real.cos (c * x)) :=
  perBd (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) (T := 2 * Real.pi / c)
    (by positivity) fun x => by
      rw [show c * (x + 2 * Real.pi / c) = c * x + 2 * Real.pi by field_simp, Real.cos_add_two_pi]
lemma bd_sin (c : ℝ) (hc : 0 < c) : Bd0 S1 (fun _ x => Real.sin (c * x)) :=
  perBd (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)) (T := 2 * Real.pi / c)
    (by positivity) fun x => by
      rw [show c * (x + 2 * Real.pi / c) = c * x + 2 * Real.pi by field_simp, Real.sin_add_two_pi]

lemma bd_arctan : Bd S1 (fun _ => Real.arctan) := by
  let G : ℝ → ℝ := fun y => 1 / 2 + Real.cos (2 * y) * (1 / 2)
  have hG : Bd0 S1 (fun _ => G) :=
    (Bd0.const sc1 _).add sc1 ((bd_cos 2 two_pos).mul sc1 (Bd0.const sc1 _))
  have hd : deriv Real.arctan = G ∘ Real.arctan := by
    ext x
    rw [Real.deriv_arctan]
    simp only [G, Function.comp, Real.cos_two_mul, Real.cos_sq_arctan]
    ring
  refine ⟨fun _ => Real.contDiff_arctan, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hk4
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e : ∀ x, ‖iteratedFDeriv ℝ (m+1) Real.arctan x‖ = ‖iteratedFDeriv ℝ m (G ∘ Real.arctan) x‖ := by
      intro x
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_succ', hd]
    obtain ⟨_, ⟨C, hC, rfl⟩, h1⟩ := hG.unif sc1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨_, ⟨C, hC, rfl⟩, fun _ x => by rw [e]; simpa using h1 0 (by omega) 0 (Real.arctan x)⟩
    have : ∀ i, ∃ s ∈ S1, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i Real.arctan x‖ ≤ s 0 := by
      intro i
      by_cases hi : 1 ≤ i ∧ i ≤ m
      · obtain ⟨s, hs, h⟩ := ih i (by omega) hi.1 (by omega)
        exact ⟨s, hs, fun _ _ x => h 0 x⟩
      · obtain ⟨s, hs, _⟩ := sc1.const 0
        exact ⟨s, hs, fun a b => absurd ⟨a, b⟩ hi⟩
    obtain ⟨_, ⟨D, hD, rfl⟩, h2⟩ := sc1.unif
      (p := fun i s => 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i Real.arctan x‖ ≤ s 0)
      (fun i s t h1 h2 a b x => (h1 a b x).trans (h2 0)) this m
    refine ⟨_, ⟨m.factorial * C * D ^ m, ?_, rfl⟩, fun _ x => ?_⟩
    · have : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hC) (one_le_pow₀ hD)
    rw [e]
    exact comp_bd hm (cda (hG.1.1 0) m _) (cda Real.contDiff_arctan m x)
      (fun i _ h => h1 i (by omega) 0 _) fun i h h' => (h2 i h' h h' x).trans (le_self_pow₀ hD (by omega))

/-- the inverse of a smooth bijection with invertible derivatives is smooth -/
lemma symm_smooth [CompleteSpace E] {n : ℕ∞ω} (hn : n ≠ 0) (Φ : E ≃ F) {x : E}
    (h : ContDiffAt ℝ n Φ x) (e : E ≃L[ℝ] F) (he : HasFDerivAt Φ (e : E →L[ℝ] F) x) :
    ContDiffAt ℝ n Φ.symm (Φ x) := by
  refine (h.to_localInverse he hn).congr_of_eventuallyEq ?_
  have h1 := (h.hasStrictFDerivAt' he hn).eventually_right_inverse
  filter_upwards [h1] with y hy
  rw [Equiv.symm_apply_eq]
  exact hy.symm

/-- the standard ramp, 0 for v ≤ 1/4, 1 for v ≥ 3/4 -/
noncomputable def η (v : ℝ) : ℝ := Real.smoothTransition (2 * v - 1 / 2)
lemma η_smooth : ContDiff ℝ ∞ η :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
lemma η_zero {v : ℝ} (h : v ≤ 1/4) : η v = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma η_one {v : ℝ} (h : 3/4 ≤ v) : η v = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma η_nonneg (v : ℝ) : 0 ≤ η v := Real.smoothTransition.nonneg _
lemma η_le (v : ℝ) : η v ≤ 1 := Real.smoothTransition.le_one _

lemma η_red (x : ℝ) : ∃ q ∈ Set.Icc (0:ℝ) 1, ∃ h c, x = q + h ∧
    ∀ᶠ z in 𝓝 q, η (z + h) = η z + c := by
  rcases le_total x 0 with h | h
  · refine ⟨0, by simp, x, 0, by simp, ?_⟩
    filter_upwards [Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num)] with z hz
    have hz : z < 1/4 := hz
    rw [η_zero (by linarith), η_zero hz.le, add_zero]
  rcases le_total x 1 with h' | h'
  · exact ⟨x, ⟨h, h'⟩, 0, 0, by simp, .of_forall fun z => by simp⟩
  · refine ⟨1, by simp, x - 1, 0, by simp, ?_⟩
    filter_upwards [Ioi_mem_nhds (show (3/4:ℝ) < 1 by norm_num)] with z hz
    have hz : 3/4 < z := hz
    rw [η_one (by linarith), η_one hz.le, add_zero]

lemma bd_η : Bd0 S1 (fun _ => η) :=
  ⟨redBd η_smooth (isCompact_Icc (a := (0:ℝ)) (b := 1)) η_red,
    ⟨_, ⟨1, le_rfl, rfl⟩, fun _ x => by rw [Real.norm_of_nonneg (η_nonneg x)]; exact η_le x⟩⟩
end
end Kop

end

/-! ## part K4 -/
section
open scoped ContDiff Topology
namespace Kop
abbrev P := ℝ × ℝ
section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- a fixed smooth outer function with `Φ 0 = 0` keeps smallness -/
lemma Sm.outer' [ProperSpace F] {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n ≤ 1) {Φ : F → G}
    (hΦ : ContDiff ℝ ∞ Φ) (h0 : Φ 0 = 0) {f : ℕ → E → F} (hf : Sm ε f) :
    Sm ε (fun n x => Φ (f n x)) := by
  obtain ⟨R, hR, hfR⟩ := hf.2 0 (by omega)
  have hball : ∀ n x, f n x ∈ Metric.closedBall (0:F) R := fun n x => by
    have := hfR n x
    rw [norm_iteratedFDeriv_zero] at this
    rw [mem_closedBall_zero_iff]
    exact this.trans (mul_le_of_le_one_right hR (hε1 n))
  have hb : ∀ k, ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ k, ∀ y ∈ Metric.closedBall (0:F) R,
      ‖iteratedFDeriv ℝ i Φ y‖ ≤ D := by
    intro k
    have : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall (0:F) R, ‖iteratedFDeriv ℝ i Φ y‖ ≤ C := by
      intro i
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0:F) R).exists_bound_of_continuousOn
        (f := iteratedFDeriv ℝ i Φ)
        (hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
      exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩
    choose C hC h1 using this
    refine ⟨1 + ∑ i ∈ Finset.range (k+1), C i, by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (k+1)) => hC i], fun i hi y hy => ?_⟩
    refine (h1 i y hy).trans ?_
    linarith [Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))]
  refine ⟨fun n => hΦ.comp (hf.1 n), fun k hk4 => ?_⟩
  obtain ⟨C, hC, h1⟩ := hf.unif hε
  obtain ⟨D, hD, h2⟩ := hb (k + 1)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨D * C, by positivity, fun n x => ?_⟩
    have := (convex_closedBall (0:F) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := Φ) (C := D) (fun z _ => (hΦ.differentiable (by simp)) z)
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact h2 1 (by omega) z hz)
      (Metric.mem_closedBall_self hR) (hball n x)
    rw [h0, sub_zero, sub_zero] at this
    have h3 := h1 0 (by omega) n x
    rw [norm_iteratedFDeriv_zero] at h3 ⊢
    calc _ ≤ D * ‖f n x‖ := this
      _ ≤ D * (C * ε n) := by gcongr
      _ = _ := by ring
  refine ⟨k.factorial * D * C ^ k, by positivity, fun n x => ?_⟩
  have hk' : (k:ℝ) ≠ 0 := by positivity
  refine (comp_bd (g := Φ) (f := f n) (C := D) (D := C * ε n ^ ((k:ℝ)⁻¹)) hk (cda hΦ k _)
    (cda (hf.1 n) k x) (fun i h h' => h2 i (by omega) _ (hball n x)) fun i h h' => ?_).trans_eq ?_
  · refine (h1 i (by omega) n x).trans ?_
    rw [mul_pow, ← Real.rpow_natCast (ε n ^ _), ← Real.rpow_mul (hε n)]
    refine mul_le_mul (le_self_pow₀ hC (by omega)) ?_ (hε n) (by positivity)
    rcases (hε n).eq_or_lt with h0 | h0
    · rw [← h0]; exact Real.rpow_nonneg le_rfl _
    · refine Real.self_le_rpow_of_le_one h0.le (hε1 n) ?_
      rw [inv_mul_le_iff₀ (by positivity)]; simpa using h'
  · rw [mul_pow, ← Real.rpow_natCast (ε n ^ _), ← Real.rpow_mul (hε n), inv_mul_cancel₀ hk',
      Real.rpow_one]; ring
end

/-- one-parameter groups of circle maps, `α + β e^{-2πiθ}` with `α = a + i b`, `β = c + i d` -/
structure Flow where
  (a b c d : ℝ → ℝ)
  Dom : ℝ → Prop
  sm : ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ d
  bd : ∀ k, ∃ C : ℝ, ∀ κ, ‖iteratedFDeriv ℝ k a κ‖ ≤ C * Real.exp |κ| ∧
    ‖iteratedFDeriv ℝ k b κ‖ ≤ C * Real.exp |κ| ∧ ‖iteratedFDeriv ℝ k c κ‖ ≤ C * Real.exp |κ| ∧
    ‖iteratedFDeriv ℝ k d κ‖ ≤ C * Real.exp |κ|
  zero : b 0 = 0 ∧ c 0 = 0 ∧ d 0 = 0
  lower : ∀ κ θ, Dom κ → Real.exp (-|κ|) / 2 ≤
    a κ + c κ * Real.cos (2 * Real.pi * θ) + d κ * Real.sin (2 * Real.pi * θ)

namespace Flow
variable (Z : Flow)
noncomputable def re (κ θ : ℝ) : ℝ :=
  Z.a κ + Z.c κ * Real.cos (2 * Real.pi * θ) + Z.d κ * Real.sin (2 * Real.pi * θ)
noncomputable def im (κ θ : ℝ) : ℝ :=
  Z.b κ + Z.d κ * Real.cos (2 * Real.pi * θ) + -1 * (Z.c κ * Real.sin (2 * Real.pi * θ))
noncomputable def disp (κ θ : ℝ) : ℝ := Real.arctan (Z.im κ θ * (Z.re κ θ)⁻¹) * (Real.pi)⁻¹
/-- the lifted action -/
noncomputable def act (κ θ : ℝ) : ℝ := θ + Z.disp κ θ

lemma act_add_one (κ θ : ℝ) : Z.act κ (θ + 1) = Z.act κ θ + 1 := by
  have : 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi := by ring
  simp only [act, disp, re, im, this, Real.cos_add_two_pi, Real.sin_add_two_pi]; ring

lemma disp_lt (κ θ : ℝ) : |Z.disp κ θ| < 1 / 2 := by
  have h1 := Real.arctan_lt_pi_div_two (Z.im κ θ * (Z.re κ θ)⁻¹)
  have h2 := Real.neg_pi_div_two_lt_arctan (Z.im κ θ * (Z.re κ θ)⁻¹)
  have hp := Real.pi_pos
  rw [disp, ← div_eq_mul_inv, abs_lt]
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

section
variable {S : Set (ℕ → ℝ)} (hS : Sc S)
lemma cosb : Bd0 S1 (fun (_:ℕ) (x : P) => Real.cos (2 * Real.pi * x.2)) :=
  (bd_cos _ (by positivity)).comp sc1 (Bd.snd sc1 (Bd.id sc1))
lemma sinb : Bd0 S1 (fun (_:ℕ) (x : P) => Real.sin (2 * Real.pi * x.2)) :=
  (bd_sin _ (by positivity)).comp sc1 (Bd.snd sc1 (Bd.id sc1))

include hS in
lemma coef {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ k, ∃ C : ℝ, ∀ κ, ‖iteratedFDeriv ℝ k g κ‖ ≤ C * Real.exp |κ|)
    {κ : ℕ → P → ℝ} (h1 : Bd S κ) {s : ℕ → ℝ} (hs : s ∈ S) (h2 : ∀ n x, Real.exp |κ n x| ≤ s n) :
    Bd0 S (fun n x => g (κ n x)) := by
  have key : ∀ k, ∃ u ∈ S, ∀ n x, ‖iteratedFDeriv ℝ k g (κ n x)‖ ≤ u n := by
    intro k
    obtain ⟨C, hC⟩ := hb k
    obtain ⟨u, hu, h⟩ := hS.cmul |C| hs
    refine ⟨u, hu, fun n x => (hC _).trans (le_trans ?_ (h n))⟩
    exact mul_le_mul (le_abs_self C) (h2 n x) (Real.exp_pos _).le (abs_nonneg _)
  exact ⟨h1.comp_gen hS (g := fun _ => g) (fun _ _ => hg.contDiffAt) fun k _ _ => key k,
    by simpa using key 0⟩

include hS in
lemma re_bd {κ : ℕ → P → ℝ} (h1 : Bd S κ) {s : ℕ → ℝ} (hs : s ∈ S)
    (h2 : ∀ n x, Real.exp |κ n x| ≤ s n) : Bd0 S (fun n x => Z.re (κ n x) x.2) := by
  have ha := coef hS Z.sm.1 (fun k => (Z.bd k).imp fun C h κ => (h κ).1) h1 hs h2
  have hc := coef hS Z.sm.2.2.1 (fun k => (Z.bd k).imp fun C h κ => (h κ).2.2.1) h1 hs h2
  have hd := coef hS Z.sm.2.2.2 (fun k => (Z.bd k).imp fun C h κ => (h κ).2.2.2) h1 hs h2
  exact (ha.add hS (hc.mul hS (cosb.mono hS))).add hS (hd.mul hS (sinb.mono hS))

include hS in
lemma im_bd {κ : ℕ → P → ℝ} (h1 : Bd S κ) {s : ℕ → ℝ} (hs : s ∈ S)
    (h2 : ∀ n x, Real.exp |κ n x| ≤ s n) : Bd0 S (fun n x => Z.im (κ n x) x.2) := by
  have ha := coef hS Z.sm.2.1 (fun k => (Z.bd k).imp fun C h κ => (h κ).2.1) h1 hs h2
  have hc := coef hS Z.sm.2.2.1 (fun k => (Z.bd k).imp fun C h κ => (h κ).2.2.1) h1 hs h2
  have hd := coef hS Z.sm.2.2.2 (fun k => (Z.bd k).imp fun C h κ => (h κ).2.2.2) h1 hs h2
  exact (ha.add hS (hd.mul hS (cosb.mono hS))).add hS
    ((Bd0.const hS (-1)).mul hS (hc.mul hS (sinb.mono hS)))

include hS in
lemma inv_bd {κ : ℕ → P → ℝ} (h1 : Bd S κ) {s : ℕ → ℝ} (hs : s ∈ S)
    (h2 : ∀ n x, Real.exp |κ n x| ≤ s n) (hD : ∀ n x, Z.Dom (κ n x)) :
    Bd0 S (fun n x => (Z.re (κ n x) x.2)⁻¹) := by
  obtain ⟨u, hu, h⟩ := hS.cmul 2 hs
  refine Bd0.inv hS (Z.re_bd hS h1 hs h2).1 hu fun n x => ?_
  have h3 := Z.lower (κ n x) x.2 (hD n x)
  have h4 := h2 n x
  have h5 : Real.exp |κ n x| * Real.exp (-|κ n x|) = 1 := by rw [← Real.exp_add]; simp
  have h6 := Real.exp_pos (-|κ n x|)
  have h7 := hS.one_le s hs n
  calc 1 = Real.exp |κ n x| * Real.exp (-|κ n x|) := h5.symm
    _ ≤ s n * Real.exp (-|κ n x|) := by gcongr
    _ = (2 * s n) * (Real.exp (-|κ n x|) / 2) := by ring
    _ ≤ u n * Z.re (κ n x) x.2 := mul_le_mul (h n) h3 (by positivity) (by linarith [h n])

include hS in
lemma disp_bd {κ : ℕ → P → ℝ} (h1 : Bd S κ) {s : ℕ → ℝ} (hs : s ∈ S)
    (h2 : ∀ n x, Real.exp |κ n x| ≤ s n) (hD : ∀ n x, Z.Dom (κ n x)) :
    Bd S (fun n x => Z.disp (κ n x) x.2) := by
  have h := (bd_arctan.mono hS).comp hS
    ((Z.im_bd hS h1 hs h2).mul hS (Z.inv_bd hS h1 hs h2 hD)).1
  have h' : Bd0 S (fun n (x:P) => Real.arctan (Z.im (κ n x) x.2 * (Z.re (κ n x) x.2)⁻¹)) := by
    refine ⟨h, ?_⟩
    obtain ⟨u, hu, h3⟩ := hS.const (Real.pi / 2)
    refine ⟨u, hu, fun n x => le_trans ?_ (h3 n)⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  exact (h'.mul hS (Bd0.const hS _)).1

/-- smallness of the displacement for a small parameter -/
lemma disp_sm {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n ≤ 1) {κ : ℕ → P → ℝ}
    (h1 : Sm ε κ) (hD : ∀ n x, Z.Dom (κ n x)) : Sm ε (fun n x => Z.disp (κ n x) x.2) := by
  have hb := h1.bd0 hε hε1
  obtain ⟨_, ⟨C, hC, rfl⟩, h3⟩ := hb.2
  have hs : (fun _ : ℕ => Real.exp C) ∈ S1 := ⟨_, Real.one_le_exp (by linarith), rfl⟩
  have h2 : ∀ n x, Real.exp |κ n x| ≤ Real.exp C := fun n x => Real.exp_le_exp.2 (h3 n x)
  have hi := Z.inv_bd sc1 hb.1 hs h2 hD
  have B : Sm ε (fun n (x:P) => Z.b (κ n x)) := h1.outer' hε hε1 Z.sm.2.1 Z.zero.1
  have C' : Sm ε (fun n (x:P) => Z.c (κ n x)) := h1.outer' hε hε1 Z.sm.2.2.1 Z.zero.2.1
  have D' : Sm ε (fun n (x:P) => Z.d (κ n x)) := h1.outer' hε hε1 Z.sm.2.2.2 Z.zero.2.2
  have I : Sm ε (fun n (x:P) => Z.im (κ n x) x.2) := by
    have := ((C'.mul hε sinb).mul hε (Bd0.const sc1 (-1)))
    have := (B.add (D'.mul hε cosb)).add this
    refine (iff_of_eq ?_).1 this
    congr 1; ext n x; simp only [im]; ring
  have := (I.mul hε hi).outer' hε hε1 Real.contDiff_arctan Real.arctan_zero
  exact this.mul hε (Bd0.const sc1 _)
end
end Flow
end Kop

end

/-! ## part K5 -/
section
open scoped ContDiff Topology
namespace Kop
section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
lemma Bd0.const' {S : Set (ℕ → ℝ)} (hS : Sc S) {c : ℕ → F} {s : ℕ → ℝ} (hs : s ∈ S)
    (h : ∀ n, ‖c n‖ ≤ s n) : Bd0 S (fun n (_ : E) => c n) :=
  ⟨⟨fun _ => contDiff_const, fun k hk _ => by
    obtain ⟨s, hs, h1⟩ := hS.const 0
    exact ⟨s, hs, fun n x => by
      rw [iteratedFDeriv_const_of_ne (by omega)]; simpa using h1 n⟩⟩, ⟨s, hs, fun n _ => h n⟩⟩
lemma Sm.const {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) {c : ℕ → F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖c n‖ ≤ C * ε n) : Sm ε (fun n (_ : E) => c n) :=
  ⟨fun _ => contDiff_const, fun k _ => ⟨C, hC, fun n x => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h n
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simpa using mul_nonneg hC (hε n)⟩⟩
end

lemma exists_N : ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ K q n, f K q n = K * (n + 1) ^ q := ⟨_, fun _ _ _ => rfl⟩
/-- the block length `K (n+1)^q` (through `choose`, so that it does not unfold) -/
noncomputable def N : ℕ → ℕ → ℕ → ℕ := exists_N.choose
lemma N_def (K q n : ℕ) : N K q n = K * (n + 1) ^ q := exists_N.choose_spec K q n
noncomputable def ep (K q n : ℕ) : ℝ := ((n:ℝ) + 1) / N K q n

section
variable {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q)
include hK in
lemma N_pos (n : ℕ) : 0 < N K q n := by rw [N_def]; exact Nat.mul_pos hK (pow_pos n.succ_pos _)
include hK in
lemma N_ge (n : ℕ) : (1:ℝ) ≤ N K q n := by exact_mod_cast N_pos hK n
lemma K_le_N (n : ℕ) : K ≤ N K q n := by rw [N_def]; exact Nat.le_mul_of_pos_right _ (pow_pos n.succ_pos _)
include hK hq in
lemma n_le_N (n : ℕ) : n + 1 ≤ N K q n := by
  rw [N_def]; exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ hK)
lemma ep_nonneg (n : ℕ) : 0 ≤ ep K q n := by unfold ep; positivity
include hK hq in
lemma ep_le (n : ℕ) : ep K q n ≤ 1 := by
  unfold ep
  rw [div_le_one (by linarith [N_ge (q := q) hK n])]
  exact_mod_cast n_le_N hK hq n
include hK in
lemma inv_le_ep (n : ℕ) : (N K q n : ℝ)⁻¹ ≤ ep K q n := by
  unfold ep
  rw [inv_eq_one_div]
  gcongr
  linarith [n.cast_nonneg (α := ℝ)]
end

/-- the unit translation -/
def T : Equiv.Perm P := Equiv.addRight ((1, 0) : P)
lemma T_apply (x : P) : T x = (x.1 + 1, x.2) := by simp [T, Prod.ext_iff]

/-- displacement in the block variable -/
noncomputable def scl (N : ℝ) (F : P → P) (x : P) : P :=
  (((F (N * x.1, x.2)).1 - N * x.1) / N, (F (N * x.1, x.2)).2 - x.2)

noncomputable def ff (Ψ : ℕ → Equiv.Perm P) (n : ℕ) : Equiv.Perm P := Ψ n * T * (Ψ n)⁻¹

structure IsStage (K q l : ℕ) (w Ψ : ℕ → Equiv.Perm P) : Prop where
  h1 : Bd SP (fun n => ⇑(Ψ n))
  h2 : Bd SP (fun n => ⇑(Ψ n)⁻¹)
  h3 : ∀ n x, Ψ n (x + (0, 1)) = Ψ n x + (0, 1)
  h4 : ∀ n x, |(Ψ n x).1 - x.1| ≤ l
  h5 : ∀ n x, x.1 ≤ (N K q n : ℝ) / 4 → Ψ n x = x
  h6 : ∀ n x, ((l:ℝ) - 1 / 4) * N K q n + l ≤ x.1 → Ψ n x = w n x
  h7 : Sm (ep K q) (fun n => scl (N K q n) (ff Ψ n))
  h8 : ∀ n x, |(ff Ψ n x).1 - x.1 - 1| ≤ 1 / 2
  hw : ∀ n x, w n (x + (1, 0)) = w n x + (1, 0)

/-- a flow satisfying the group law on its domain -/
structure GFlow extends Flow where
  add : ∀ κ κ' θ, Dom κ → Dom κ' → Dom (κ + κ') →
    toFlow.act κ (toFlow.act κ' θ) = toFlow.act (κ + κ') θ
  smul : ∀ κ r, |r| ≤ 1 → Dom κ → Dom (r * κ)

namespace GFlow
variable (Z : GFlow)
lemma act_zero (θ : ℝ) : Z.act 0 θ = θ := by
  simp [Flow.act, Flow.disp, Flow.im, Z.zero]
lemma neg {κ : ℝ} (h : Z.Dom κ) : Z.Dom (-κ) := by simpa using Z.smul κ (-1) (by simp) h
lemma cancel {κ : ℝ} (h : Z.Dom κ) (θ : ℝ) : Z.act κ (Z.act (-κ) θ) = θ := by
  rw [Z.add _ _ _ h (Z.neg h) (by simpa using Z.smul κ 0 (by simp) h), add_neg_cancel, Z.act_zero]
lemma cancel' {κ : ℝ} (h : Z.Dom κ) (θ : ℝ) : Z.act (-κ) (Z.act κ θ) = θ := by
  simpa using Z.cancel (Z.neg h) θ

/-- fibrewise circle map -/
noncomputable def E (κ : ℝ → ℝ) (h : ∀ t, Z.Dom (κ t)) : Equiv.Perm P where
  toFun x := (x.1, Z.act (κ x.1) x.2)
  invFun x := (x.1, Z.act (-κ x.1) x.2)
  left_inv x := by simp [Z.cancel' (h _)]
  right_inv x := by simp [Z.cancel (h _)]

theorem stage {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) (c : ℕ → ℝ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ t, φ (t + 1) = φ t) (hD : ∀ n t, Z.Dom (c n * φ t))
    {s : ℕ → ℝ} (hs : s ∈ SP) (hc : ∀ n, |c n| ≤ s n) (he : ∀ n t, Real.exp |c n * φ t| ≤ s n)
    (hsm : Sm (ep K q) (fun n (x : P) =>
      c n * φ (N K q n * x.1) * (η (x.1 + (N K q n : ℝ)⁻¹) - η x.1))) :
    ∃ Ψ, IsStage K q 1 (fun n => Z.E (fun t => c n * φ t) (hD n)) Ψ := by
  have hDη : ∀ n t, Z.Dom (η (t / N K q n) * (c n * φ t)) := fun n t =>
    Z.smul _ _ (by rw [abs_of_nonneg (η_nonneg _)]; exact η_le _) (hD n t)
  have N0 : ∀ n, (0:ℝ) < N K q n := fun n => by exact_mod_cast N_pos hK n
  let κ : ℕ → P → ℝ := fun n x => η (x.1 / N K q n) * (c n * φ x.1)
  have hκ : Bd SP κ := by
    have a1 : Bd S1 (fun n (x : P) => x.1 / N K q n) := by
      have := Bd.affine sc1 (fun n => ((N K q n : ℝ)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (fun _ => 0) 1 fun n => by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (N0 n)).le]
          exact mul_le_one₀ (inv_le_one_of_one_le₀ (N_ge hK n)) (norm_nonneg _)
            (ContinuousLinearMap.norm_fst_le ..)
      refine (iff_of_eq ?_).1 this
      congr 1; ext n x; simp [div_eq_inv_mul]
    have a2 := (bd_η.comp sc1 a1).mono scP
    have a3 := ((perBd hφ one_pos hφ1).comp sc1 (Bd.fst sc1 (Bd.id sc1 (E := P)))).mono scP
    exact (a2.mul scP ((Bd0.const' scP hs hc).mul scP a3)).1
  have hκe : ∀ n x, Real.exp |κ n x| ≤ s n := fun n x => by
    refine le_trans (Real.exp_le_exp.2 ?_) (he n x.1)
    simp only [κ]
    rw [abs_mul, abs_of_nonneg (η_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (η_le _)
  have hκn : Bd SP (fun n x => -κ n x) := by
    have := ((Bd0.const scP (-1:ℝ) (E := ℝ)).mul scP (Bd0.const scP (1:ℝ))).1
    have h2 : Bd SP (fun _ (y : ℝ) => -y) := by
      have := Bd.affine scP (fun _ => -ContinuousLinearMap.id ℝ ℝ) (fun _ => (0:ℝ)) 1
        fun _ => by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
      simpa using this
    exact h2.comp scP hκ
  let Ψ : ℕ → Equiv.Perm P := fun n => Z.E (fun t => η (t / N K q n) * (c n * φ t)) (hDη n)
  have idf := Bd.fst scP (Bd.id scP (E := P))
  have ids := Bd.snd scP (Bd.id scP (E := P))
  have fform : ∀ n x, ff Ψ n x = (x.1 + 1, Z.act (c n * φ x.1 *
      (η (x.1 / N K q n + (N K q n : ℝ)⁻¹) - η (x.1 / N K q n))) x.2) := by
    intro n x
    have e0 : ff Ψ n x = (x.1 + 1, Z.act (η ((x.1 + 1) / N K q n) * (c n * φ (x.1 + 1)))
        (Z.act (-(η (x.1 / N K q n) * (c n * φ x.1))) x.2)) := by
      rw [ff, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, T_apply]; rfl
    have e1 : η ((x.1 + 1) / N K q n) * (c n * φ (x.1 + 1)) +
        -(η (x.1 / N K q n) * (c n * φ x.1)) =
        (η (x.1 / N K q n + (N K q n : ℝ)⁻¹) - η (x.1 / N K q n)) * (c n * φ x.1) := by
      rw [hφ1, add_div, one_div]; ring
    rw [e0, Z.add _ _ _ (hDη n _) (Z.neg (hDη n _)), e1, mul_comm (_ - _)]
    rw [e1]
    refine Z.smul _ _ ?_ (hD n _)
    rw [abs_le]
    constructor <;> linarith [η_nonneg (x.1 / N K q n), η_le (x.1 / N K q n),
      η_nonneg (x.1 / N K q n + (N K q n : ℝ)⁻¹), η_le (x.1 / N K q n + (N K q n : ℝ)⁻¹)]
  refine ⟨Ψ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact idf.pair scP (ids.add scP (Z.disp_bd scP hκ hs hκe fun n x => hDη n _))
  · exact idf.pair scP (ids.add scP (Z.disp_bd scP hκn hs (fun n x => by rw [abs_neg]; exact hκe n x)
      fun n x => Z.neg (hDη n _)))
  · intro n x
    change (_, _) = (_, _) + _
    simp [Z.act_add_one]
  · intro n x
    change |x.1 - x.1| ≤ _
    simp
  · intro n x hx
    change (x.1, Z.act (η (x.1 / N K q n) * _) x.2) = x
    rw [η_zero (by rw [div_le_iff₀ (N0 n)]; linarith), zero_mul, Z.act_zero]
  · intro n x hx
    change (x.1, Z.act (η (x.1 / N K q n) * _) x.2) = (x.1, Z.act _ x.2)
    rw [η_one (by rw [le_div_iff₀ (N0 n)]; push_cast at hx; linarith), one_mul]
  · have h := Z.disp_sm (ep_nonneg (K := K) (q := q)) (ep_le hK hq) hsm (fun n x => by
      rw [mul_comm]
      refine Z.smul _ _ ?_ (hD n _)
      rw [abs_le]
      constructor <;> linarith [η_nonneg x.1, η_le x.1,
        η_nonneg (x.1 + (N K q n : ℝ)⁻¹), η_le (x.1 + (N K q n : ℝ)⁻¹)])
    have h' := (Sm.const (E := P) (ep_nonneg (K := K) (q := q)) (c := fun n => (N K q n : ℝ)⁻¹)
      zero_le_one fun n => by
        rw [Real.norm_of_nonneg (inv_pos.2 (N0 n)).le, one_mul]; exact inv_le_ep hK n).pair
      (ep_nonneg (K := K) (q := q)) h
    refine (iff_of_eq ?_).1 h'
    congr 1; ext1 n; ext1 x
    simp only [scl, fform, mul_div_cancel_left₀ _ (N0 n).ne']
    ext
    · simp
    · simp [Flow.act]
  · intro n x
    rw [fform]; simp
  · intro n x
    change (_, _) = (_, _) + _
    simp [hφ1]
end GFlow
end Kop

end

/-! ## part K6 -/
section
open scoped ContDiff Topology
namespace Kop
section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma Bd.affine' {S : Set (ℕ → ℝ)} (hS : Sc S) (L : ℕ → E →L[ℝ] F) (c : ℕ → F) {s : ℕ → ℝ}
    (hs : s ∈ S) (h : ∀ n, ‖L n‖ ≤ s n) : Bd S (fun n x => L n x + c n) :=
  ⟨fun n => (L n).contDiff.add contDiff_const, fun k hk _ =>
    ⟨s, hs, fun n x => (aff_bd (L n) (c n) hk x).trans (h n)⟩⟩
end

lemma η_lip : ∃ B : ℝ, 1 ≤ B ∧ (∀ v, |deriv η v| ≤ B) ∧ ∀ u v, |η u - η v| ≤ B * |u - v| := by
  obtain ⟨_, ⟨B, hB, rfl⟩, h⟩ := bd_η.1.2 1 le_rfl (by omega)
  have h' : ∀ v, ‖deriv η v‖ ≤ B := fun v => by
    have := h 0 v
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at this
  refine ⟨B, hB, h', fun u v => ?_⟩
  exact (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun z _ => (η_smooth.differentiable (by simp)) z) (fun z _ => h' z) (Set.mem_univ v)
    (Set.mem_univ u)

/-- the vertical shear -/
def vert (a : ℝ → ℝ) : Equiv.Perm P where
  toFun x := (x.1 + a x.2, x.2)
  invFun x := (x.1 - a x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

section
variable (a : ℝ → ℝ) (c₀ : ℝ)
noncomputable def uu (x : ℝ × P) : ℝ := c₀ * Real.sin x.1 * a x.2.2 * η x.2.1
noncomputable def Φ₀ (x : ℝ × P) : ℝ × P := (x.1, (x.2.1 + uu a c₀ x, x.2.2))
variable {a c₀} (ha : ContDiff ℝ ∞ a) (ha1 : ∀ θ, a (θ + 1) = a θ) (hab : ∀ θ, |a θ| ≤ 1)
  {B : ℝ} (hB : 1 ≤ B) (hB1 : ∀ v, |deriv η v| ≤ B) (hB2 : ∀ u v, |η u - η v| ≤ B * |u - v|)
  (hc : 0 < c₀) (hcB : c₀ * B ≤ 1 / 2)

include hab hc in
lemma kap_le (e θ : ℝ) : |c₀ * Real.sin e * a θ| ≤ c₀ := by
  rw [abs_mul, abs_mul, abs_of_pos hc]
  have := mul_le_mul (Real.abs_sin_le_one e) (hab θ) (abs_nonneg _) zero_le_one
  nlinarith

include hab hc hB hcB in
lemma uu_le (x : ℝ × P) : |uu a c₀ x| ≤ 1 / 2 := by
  rw [uu, abs_mul, abs_of_nonneg (η_nonneg _)]
  have := kap_le hab hc x.1 x.2.2
  have h2 := η_le x.2.1
  have h3 := η_nonneg x.2.1
  nlinarith [abs_nonneg (c₀ * Real.sin x.1 * a x.2.2)]

include ha in
lemma uu_smooth : ContDiff ℝ ∞ (uu a c₀) := by
  unfold uu
  have h1 : ContDiff ℝ ∞ (fun x : ℝ × P => a x.2.2) := ha.comp (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ × P => η x.2.1) :=
    η_smooth.comp (contDiff_fst.comp contDiff_snd)
  exact ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul h1).mul h2

include ha in
lemma Φ₀_smooth : ContDiff ℝ ∞ (Φ₀ a c₀) :=
  contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).add (uu_smooth ha)).prodMk
    (contDiff_snd.comp contDiff_snd))

include ha hab hc hB hcB hB2 in
lemma Φ₀_bij : Function.Bijective (Φ₀ a c₀) := by
  constructor
  · rintro ⟨e, v, θ⟩ ⟨e', v', θ'⟩ h
    simp only [Φ₀, Prod.mk.injEq] at h
    obtain ⟨rfl, h1, rfl⟩ := h
    have h2 := kap_le hab hc e θ
    have h3 := hB2 v v'
    simp only [uu] at h1
    have h4 : v - v' = (c₀ * Real.sin e * a θ) * (η v' - η v) := by linarith
    have h5 : |v - v'| ≤ c₀ * (B * |v - v'|) := by
      nth_rw 1 [h4]
      rw [abs_mul, abs_sub_comm (η v')]
      exact mul_le_mul h2 h3 (abs_nonneg _) hc.le
    have : |v - v'| ≤ 0 := by nlinarith [abs_nonneg (v - v')]
    have : v = v' := by linarith [abs_nonpos_iff.1 this]
    rw [this]
  · rintro ⟨e, y, θ⟩
    have hcont : Continuous fun v : ℝ => v + uu a c₀ (e, (v, θ)) :=
      continuous_id.add ((uu_smooth ha).continuous.comp (by fun_prop))
    obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hcont (c := y)
      ⟨y - 1, by have := abs_le.1 (uu_le hab hB hc hcB (e, (y - 1, θ))); linarith [this.2]⟩
      ⟨y + 1, by have := abs_le.1 (uu_le hab hB hc hcB (e, (y + 1, θ))); linarith [this.1]⟩
    exact ⟨(e, (v, θ)), by simp only [Φ₀]; rw [show v + uu a c₀ (e, (v, θ)) = y from hv]⟩

include ha hab hc hcB hB1 in
lemma Φ₀_deriv (x : ℝ × P) : ∃ e : (ℝ × P) ≃L[ℝ] (ℝ × P), HasFDerivAt (Φ₀ a c₀) (e : _ →L[ℝ] _) x := by
  have hu : HasFDerivAt (uu a c₀) (fderiv ℝ (uu a c₀) x) x :=
    ((uu_smooth ha).differentiable (by simp) x).hasFDerivAt
  set D := fderiv ℝ (uu a c₀) x
  let i : ℝ →L[ℝ] ℝ × P := (ContinuousLinearMap.inr ℝ ℝ P).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hΦ : HasFDerivAt (Φ₀ a c₀) (ContinuousLinearMap.id ℝ _ + i.comp D) x := by
    have := (hasFDerivAt_id (𝕜 := ℝ) x).add (i.hasFDerivAt.comp x hu)
    refine this.congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp [Φ₀, i, Prod.ext_iff]
  have hDi : ∀ k : ℝ, D (i k) = c₀ * Real.sin x.1 * a x.2.2 * deriv η x.2.1 * k := by
    intro k
    have h1 : HasDerivAt (fun s : ℝ => x + s • i k) (i k) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (i k)).const_add x
    have h2 : HasDerivAt (fun s : ℝ => uu a c₀ (x + s • i k)) (D (i k)) 0 := by
      have hu' : HasFDerivAt (uu a c₀) D (x + (0:ℝ) • i k) := by simpa using hu
      exact hu'.comp_hasDerivAt (0:ℝ) h1
    have h3 : HasDerivAt (fun s : ℝ => c₀ * Real.sin x.1 * a x.2.2 * η (x.2.1 + s * k))
        (c₀ * Real.sin x.1 * a x.2.2 * (deriv η x.2.1 * k)) 0 := by
      have h4 : HasDerivAt (fun s : ℝ => x.2.1 + s * k) k 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const k).const_add x.2.1
      have h5 : HasDerivAt η (deriv η x.2.1) (x.2.1 + 0 * k) := by
        simpa using (η_smooth.differentiable (by simp) x.2.1).hasDerivAt
      exact (h5.comp (0:ℝ) h4).const_mul _
    have e1 : (fun s : ℝ => uu a c₀ (x + s • i k)) =
        fun s : ℝ => c₀ * Real.sin x.1 * a x.2.2 * η (x.2.1 + s * k) := by
      ext s; simp [uu, i]
    rw [e1] at h2
    rw [h2.unique h3]; ring
  have hinj : Function.Injective (ContinuousLinearMap.id ℝ (ℝ × P) + i.comp D) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have h1 : h + i (D h) = 0 := by simpa using hh
    have h2 : h = i (-D h) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h1
    set k := -D h with hk
    have h3 : k + D (i k) = 0 := by rw [← h2, hk]; ring
    rw [hDi] at h3
    have h4 := kap_le hab hc x.1 x.2.2
    have h5 : |c₀ * Real.sin x.1 * a x.2.2 * deriv η x.2.1| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul h4 (hB1 _) (abs_nonneg _) hc.le).trans hcB
    have h6 := abs_le.1 h5
    have h7 : k = 0 := by
      have : k * (1 + c₀ * Real.sin x.1 * a x.2.2 * deriv η x.2.1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    rw [h2, h7, map_zero]
  let e := (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.id ℝ (ℝ × P) + i.comp D).toLinearMap
    hinj).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  have : (e : (ℝ × P) →L[ℝ] (ℝ × P)) = ContinuousLinearMap.id ℝ (ℝ × P) + i.comp D := by
    exact ContinuousLinearMap.ext fun z => rfl
  rw [this]; exact hΦ

include ha ha1 hab hB hB1 hB2 hc hcB in
/-- the parametrised vertical ramp has an inverse with bounded derivatives -/
lemma exists_inv : ∃ Φ : Equiv.Perm (ℝ × P), (∀ x, Φ x = Φ₀ a c₀ x) ∧ Bd S1 (fun _ => ⇑Φ.symm) := by
  let Φ : Equiv.Perm (ℝ × P) := Equiv.ofBijective _ (Φ₀_bij ha hab hB hB2 hc hcB)
  have hΦ : ∀ x, Φ x = Φ₀ a c₀ x := fun x => rfl
  have sm : ContDiff ℝ ∞ Φ.symm := contDiff_iff_contDiffAt.2 fun y => by
    obtain ⟨e, he⟩ := Φ₀_deriv ha hab hB1 hc hcB (Φ.symm y)
    have := symm_smooth (n := ∞) (by simp) Φ (x := Φ.symm y) (Φ₀_smooth ha).contDiffAt e he
    rwa [Φ.apply_symm_apply] at this
  have hv : ∀ z, |(Φ.symm z).2.1 - z.2.1| ≤ 1 / 2 := fun z => by
    have h := uu_le hab hB hc hcB (Φ.symm z)
    have h2 : (Φ₀ a c₀ (Φ.symm z)).2.1 = z.2.1 := by rw [← hΦ, Φ.apply_symm_apply]
    simp only [Φ₀] at h2
    rw [← h2, sub_add_cancel_left, abs_neg]; exact h
  refine ⟨Φ, hΦ, redBd sm ((isCompact_Icc (a := (0:ℝ)) (b := 2 * Real.pi)).prod
    ((isCompact_Icc (a := (-1:ℝ)) (b := 2)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))) ?_⟩
  rintro ⟨e, y, θ⟩
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos e 0
  obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos θ 0
  rw [zero_add] at hm hl
  have ha' : Function.Periodic a 1 := ha1
  have key : ∀ y' : ℝ, y' ∈ Set.Icc (-1:ℝ) 2 → (∀ᶠ z : ℝ × P in 𝓝 (e + m • (2 * Real.pi), (y', θ + l • (1:ℝ))),
      η ((Φ.symm z).2.1 + (y - y')) = η (Φ.symm z).2.1) → ∃ q ∈ Set.Icc 0 (2 * Real.pi) ×ˢ
      Set.Icc (-1:ℝ) 2 ×ˢ Set.Icc (0:ℝ) 1, ∃ h c, (e, y, θ) = q + h ∧
      ∀ᶠ z in 𝓝 q, Φ.symm (z + h) = Φ.symm z + c := by
    intro y' hy' hev
    refine ⟨(e + m • (2 * Real.pi), (y', θ + l • (1:ℝ))),
      ⟨Set.Ico_subset_Icc_self hm, hy', Set.Ico_subset_Icc_self hl⟩,
      (-(m • (2 * Real.pi)), (y - y', -(l • (1:ℝ)))), (-(m • (2 * Real.pi)), (y - y', -(l • (1:ℝ)))),
      by ext <;> simp, ?_⟩
    filter_upwards [hev] with z hz
    rw [Equiv.symm_apply_eq]
    set w := Φ.symm z with hw
    have hz' : z = Φ₀ a c₀ w := by rw [← hΦ, hw, Φ.apply_symm_apply]
    rw [hΦ, hz']
    have h1 : Real.sin (w.1 + -(m • (2 * Real.pi))) = Real.sin w.1 := by
      rw [← sub_eq_add_neg]; exact Real.sin_periodic.sub_zsmul_eq m
    have h2 : a (w.2.2 + -(l • (1:ℝ))) = a w.2.2 := by
      rw [← sub_eq_add_neg]; exact ha'.sub_zsmul_eq l
    simp only [Φ₀, uu, Prod.fst_add, Prod.snd_add, h1, h2, hz, Prod.mk_add_mk]
    ext <;> simp; ring
  rcases lt_or_ge y (-1) with h | h
  · refine key (-1) (by norm_num) ?_
    have : ∀ᶠ z : ℝ × P in 𝓝 (e + m • (2 * Real.pi), ((-1:ℝ), θ + l • (1:ℝ))), z.2.1 < -3/4 :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (by simp; norm_num)
    filter_upwards [this] with z hz
    have := abs_le.1 (hv z)
    rw [η_zero (by linarith), η_zero (by linarith)]
  rcases le_or_gt y 2 with h' | h'
  · exact key y ⟨h, h'⟩ (.of_forall fun z => by simp)
  · refine key 2 (by norm_num) ?_
    have : ∀ᶠ z : ℝ × P in 𝓝 (e + m • (2 * Real.pi), ((2:ℝ), θ + l • (1:ℝ))), 7/4 < z.2.1 :=
      continuousAt_const.eventually_lt (continuous_fst.comp continuous_snd).continuousAt
        (by simp; norm_num)
    filter_upwards [this] with z hz
    have := abs_le.1 (hv z)
    rw [η_one (by linarith), η_one (by linarith)]

include ha ha1 hab hB hB1 hB2 hc hcB in
theorem vert_stage {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) (hKc : 1 ≤ c₀ * K) :
    ∃ Ψ, IsStage K q 1 (fun _ => (vert a)) Ψ := by
  obtain ⟨Φ, hΦ, hΦb⟩ := exists_inv ha ha1 hab hB hB1 hB2 hc hcB
  have N0 : ∀ n, (0:ℝ) < N K q n := fun n => by exact_mod_cast N_pos hK n
  have hcN : ∀ n, 1 ≤ c₀ * N K q n := fun n => hKc.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast K_le_N n) hc.le)
  let e : ℕ → ℝ := fun n => Real.arcsin ((c₀ * N K q n)⁻¹)
  have he : ∀ n, c₀ * Real.sin (e n) = (N K q n : ℝ)⁻¹ := fun n => by
    have h1 : 0 < (c₀ * N K q n)⁻¹ := by have := N0 n; positivity
    rw [Real.sin_arcsin (by linarith) (inv_le_one_of_one_le₀ (hcN n)), mul_inv,
      mul_inv_cancel_left₀ hc.ne']
  -- the inverse in the block variable
  let Y : ℕ → P → P := fun n x => (Φ.symm (e n, x)).2
  have hYb : Bd S1 Y := by
    have h1 : Bd S1 (fun n (x : P) => (e n, x)) := by
      have := Bd.affine sc1 (fun _ => ContinuousLinearMap.inr ℝ ℝ P) (fun n => (e n, 0)) 1
        fun _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ P
      refine (iff_of_eq ?_).1 this
      congr 1; ext n x <;> simp
    exact Bd.snd sc1 (hΦb.comp sc1 h1)
  have hY1 : ∀ n x, (Φ.symm (e n, x)).1 = e n := fun n x => by
    have h2 : (Φ₀ a c₀ (Φ.symm (e n, x))).1 = e n := by rw [← hΦ, Φ.apply_symm_apply]
    exact h2
  have hY : ∀ n x, (Y n x).2 = x.2 ∧ (Y n x).1 + (N K q n : ℝ)⁻¹ * a x.2 * η (Y n x).1 = x.1 := by
    intro n x
    have h2 : Φ₀ a c₀ (Φ.symm (e n, x)) = (e n, x) := by rw [← hΦ, Φ.apply_symm_apply]
    simp only [Φ₀, uu, hY1, he, Prod.ext_iff] at h2
    obtain ⟨-, h3, h4⟩ := h2
    refine ⟨h4, ?_⟩
    rw [h4] at h3; exact h3
  have hY' : ∀ n (v θ : ℝ), Y n (v + (N K q n : ℝ)⁻¹ * a θ * η v, θ) = (v, θ) := by
    intro n v θ
    have : Φ.symm (e n, (v + (N K q n : ℝ)⁻¹ * a θ * η v, θ)) = (e n, (v, θ)) := by
      rw [Equiv.symm_apply_eq, hΦ]; simp only [Φ₀, uu, he]
    simp only [Y, this]
  let Ψ : ℕ → Equiv.Perm P := fun n =>
    { toFun := fun x => (x.1 + a x.2 * η (x.1 / N K q n), x.2)
      invFun := fun x => (N K q n * (Y n (x.1 / N K q n, x.2)).1, x.2)
      left_inv := fun x => by
        have := hY' n (x.1 / N K q n) x.2
        simp only
        rw [show (x.1 + a x.2 * η (x.1 / N K q n)) / N K q n = x.1 / N K q n +
          (N K q n : ℝ)⁻¹ * a x.2 * η (x.1 / N K q n) by ring, this]
        ext <;> simp [mul_div_cancel₀ _ (N0 n).ne']
      right_inv := fun x => by
        have h := (hY n (x.1 / N K q n, x.2)).2
        simp only at h ⊢
        ext
        · simp only
          rw [mul_div_cancel_left₀ _ (N0 n).ne']
          have h3 := congrArg (fun z => (N K q n : ℝ) * z) h
          simp only [mul_add, mul_div_cancel₀ _ (N0 n).ne'] at h3
          have h5 : (N K q n : ℝ) * ((N K q n : ℝ)⁻¹ * a x.2 * η (Y n (x.1 / N K q n, x.2)).1) =
              a x.2 * η (Y n (x.1 / N K q n, x.2)).1 := by
            rw [mul_assoc, mul_inv_cancel_left₀ (N0 n).ne']
          linarith
        · rfl }
  have hΨ : ∀ n x, Ψ n x = (x.1 + a x.2 * η (x.1 / N K q n), x.2) := fun _ _ => rfl
  have hΨi : ∀ n x, (Ψ n)⁻¹ x = (N K q n * (Y n (x.1 / N K q n, x.2)).1, x.2) := fun _ _ => rfl
  have fform : ∀ n x, ff Ψ n (N K q n * x.1, x.2) = (N K q n * x.1 + (1 + a x.2 *
      (η ((Y n x).1 + (N K q n : ℝ)⁻¹) + -1 * η (Y n x).1)), x.2) := by
    intro n x
    have h := (hY n x).2
    have h3 := congrArg (fun z => (N K q n : ℝ) * z) h
    have h4 : (N K q n : ℝ) * (Y n x).1 + a x.2 * η (Y n x).1 = N K q n * x.1 := by
      have h5 : (N K q n : ℝ) * ((N K q n : ℝ)⁻¹ * a x.2 * η (Y n x).1) = a x.2 * η (Y n x).1 := by
        rw [mul_assoc, mul_inv_cancel_left₀ (N0 n).ne']
      rw [← h5, ← mul_add]; exact h3
    rw [ff, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hΨi, T_apply, hΨ]
    simp only [mul_div_cancel_left₀ _ (N0 n).ne', add_div, one_div]
    ext
    · simp only; linarith
    · rfl
  have idf := Bd.fst sc1 (Bd.id sc1 (E := P))
  have ids := Bd.snd sc1 (Bd.id sc1 (E := P))
  have hab' : Bd0 S1 (fun (_ : ℕ) (x : P) => a x.2) := (perBd ha one_pos ha1).comp sc1 ids
  have a1 : ∀ (r : ℕ → ℝ), (∀ n, 0 ≤ r n) → ∀ {s : ℕ → ℝ}, s ∈ SP → (∀ n, r n ≤ s n) → (∀ n, 1 ≤ s n) →
      Bd SP (fun n (x : P) => (r n * x.1, x.2)) := by
    intro r hr s hs hrs hs1
    have := Bd.affine' scP (fun n => (r n • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (fun _ => 0) hs fun n => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [hs1 n]) fun x => ?_
      rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
      refine max_le ?_ ?_
      · simp only [smul_apply, ContinuousLinearMap.coe_fst', norm_smul]
        rw [Real.norm_of_nonneg (hr n)]
        exact mul_le_mul (hrs n) (norm_fst_le x) (norm_nonneg _) (by linarith [hs1 n])
      · simp only [ContinuousLinearMap.coe_snd']
        exact (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) (hs1 n))
    refine (iff_of_eq ?_).1 this
    congr 1; ext n x <;> simp
  have hNS : (fun n => (N K q n : ℝ)) ∈ SP := ⟨K, q, by exact_mod_cast hK, by
    ext n; simp [N_def]⟩
  have inv1 : ∀ n, (N K q n : ℝ)⁻¹ ≤ 1 := fun n => inv_le_one_of_one_le₀ (N_ge hK n)
  have aN := a1 (fun n => (N K q n : ℝ)⁻¹) (fun n => (inv_pos.2 (N0 n)).le)
    (s := fun _ => 1) ⟨1, 0, le_rfl, by simp⟩ inv1 fun _ => le_rfl
  have eta1 := bd_η.mono scP
  refine ⟨Ψ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h1 := ((hab'.mono scP).mul scP (eta1.comp scP (Bd.fst scP aN))).1
    have := ((idf.mono scP).add scP h1).pair scP (ids.mono scP)
    refine (iff_of_eq ?_).1 this
    congr 1; ext n x <;> simp [hΨ, div_eq_inv_mul]
  · have h1 := (hYb.mono scP).comp scP aN
    have h2 := (a1 _ (fun n => (N0 n).le) hNS (fun _ => le_rfl) (N_ge hK)).comp scP h1
    have := (Bd.fst scP h2).pair scP (ids.mono scP)
    refine (iff_of_eq ?_).1 this
    congr 1; ext n x <;> simp [hΨi, div_eq_inv_mul]
  · intro n x; simp [hΨ, ha1]
  · intro n x
    rw [hΨ]; simp only [add_sub_cancel_left, Nat.cast_one, abs_mul, abs_of_nonneg (η_nonneg _)]
    exact mul_le_one₀ (hab _) (η_nonneg _) (η_le _)
  · intro n x hx
    rw [hΨ, η_zero (by rw [div_le_iff₀ (N0 n)]; linarith)]; simp
  · intro n x hx
    rw [hΨ, η_one (by rw [le_div_iff₀ (N0 n)]; push_cast at hx; linarith)]; simp [vert]
  · have c1 : Sm (ep K q) (fun n (_ : P) => (N K q n : ℝ)⁻¹) :=
      Sm.const (ep_nonneg (K := K) (q := q)) zero_le_one fun n => by
        rw [Real.norm_of_nonneg (inv_pos.2 (N0 n)).le, one_mul]; exact inv_le_ep hK n
    have Y1 := Bd.fst sc1 hYb
    have Y2 : Bd S1 (fun n x => (Y n x).1 + (N K q n : ℝ)⁻¹) :=
      Y1.add sc1 (Bd0.const' sc1 (s := fun _ => 1) ⟨1, le_rfl, rfl⟩ fun n => by
        rw [Real.norm_of_nonneg (inv_pos.2 (N0 n)).le]; exact inv1 n).1
    have b1 := (Bd0.const sc1 (1:ℝ) (E := P)).add sc1 (hab'.mul sc1
      ((bd_η.comp sc1 Y2).add sc1 ((Bd0.const sc1 (-1:ℝ)).mul sc1 (bd_η.comp sc1 Y1))))
    have := (c1.mul (ep_nonneg (K := K) (q := q)) b1).pair (ep_nonneg (K := K) (q := q))
      (Sm.const (E := P) (F := ℝ) (ep_nonneg (K := K) (q := q)) (c := fun _ => 0) le_rfl (by simp))
    refine (iff_of_eq ?_).1 this
    congr 1; ext n x
    · simp only [scl, fform]; rw [add_sub_cancel_left, div_eq_inv_mul]
    · simp [scl, fform]
  · intro n x
    have hx : x = (N K q n * (x.1 / N K q n, x.2).1, (x.1 / N K q n, x.2).2) := by
      simp [mul_div_cancel₀ _ (N0 n).ne']
    set z : P := (x.1 / N K q n, x.2)
    rw [hx, fform]
    simp only
    have h1 := hB2 ((Y n z).1 + (N K q n : ℝ)⁻¹) (Y n z).1
    rw [add_sub_cancel_left, abs_of_pos (inv_pos.2 (N0 n))] at h1
    have h2 : B * (N K q n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (N0 n)]
      have := mul_le_mul_of_nonneg_left (hcN n) (by linarith : (0:ℝ) ≤ B)
      have := mul_le_mul_of_nonneg_right hcB (N0 n).le
      nlinarith
    rw [show N K q n * z.1 + (1 + a z.2 * (η ((Y n z).1 + (N K q n : ℝ)⁻¹) + -1 * η (Y n z).1)) -
      N K q n * z.1 - 1 = a z.2 * (η ((Y n z).1 + (N K q n : ℝ)⁻¹) - η (Y n z).1) by ring, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hab _)).trans (h1.trans h2)
  · intro n x; simp [vert]; ring
end
end Kop

end

/-! ## part K7 -/
section
open scoped ContDiff Topology
namespace Kop

lemma ff_apply (Ψ : ℕ → Equiv.Perm P) (n : ℕ) (x : P) : ff Ψ n x = Ψ n (T ((Ψ n)⁻¹ x)) := rfl

lemma pinv (f : Equiv.Perm P) (x : P) : f (f⁻¹ x) = x := f.apply_symm_apply x

lemma comm_nat {w : P → P} (h : ∀ x, w (x + (1, 0)) = w x + (1, 0)) (m : ℕ) (x : P) :
    w (x + ((m:ℝ), 0)) = w x + ((m:ℝ), 0) := by
  induction m with
  | zero =>
    have : ((((0:ℕ):ℝ), 0) : P) = 0 := by simp
    rw [this, add_zero, add_zero]
  | succ m ih =>
    have : ((((m+1 : ℕ):ℝ), 0) : P) = ((m:ℝ), 0) + (1, 0) := by simp
    rw [this, ← add_assoc, h, ih, add_assoc]

theorem comp_stage {K q l₁ l₂ : ℕ} (hK : 16 * (l₁ + l₂) + 16 ≤ K) {w₁ w₂ Ψ₁ Ψ₂ : ℕ → Equiv.Perm P}
    (s₁ : IsStage K q l₁ w₁ Ψ₁) (s₂ : IsStage K q l₂ w₂ Ψ₂) :
    ∃ Ψ, IsStage K q (l₁ + l₂) (fun n => w₂ n * w₁ n) Ψ := by
  have hN : ∀ n, 16 * ((l₁:ℝ) + l₂) + 16 ≤ N K q n := fun n => by
    exact_mod_cast hK.trans (K_le_N n)
  have N0 : ∀ n, (0:ℝ) < N K q n := fun n => lt_of_lt_of_le (by positivity) (hN n)
  have hl1 : (0:ℝ) ≤ l₁ := Nat.cast_nonneg _
  have hl2 : (0:ℝ) ≤ l₂ := Nat.cast_nonneg _
  let A : ℕ → P := fun n => (((l₁ * N K q n : ℕ) : ℝ), 0)
  have hA1 : ∀ n, (A n).1 = l₁ * N K q n := fun n => by simp [A]
  have hA2 : ∀ n, (A n).2 = 0 := fun n => rfl
  let Ψ : ℕ → Equiv.Perm P := fun n =>
    Equiv.addRight (A n) * Ψ₂ n * (Equiv.addRight (A n))⁻¹ * Ψ₁ n
  have hΨ : ∀ n x, Ψ n x = Ψ₂ n (Ψ₁ n x - A n) + A n := fun n x => by
    simp [Ψ, Equiv.Perm.mul_apply, sub_eq_add_neg]
  have hΨi : ∀ n x, (Ψ n)⁻¹ x = (Ψ₁ n)⁻¹ ((Ψ₂ n)⁻¹ (x - A n) + A n) := fun n x => by
    rw [Equiv.Perm.inv_eq_iff_eq, hΨ]
    simp
  have T_sub : ∀ n x, T x - A n = T (x - A n) := fun n x => by
    simp only [T, Equiv.coe_addRight]; abel
  -- local forms of the composite first map
  have cA : ∀ n (x : P), x.1 < l₁ * N K q n + N K q n / 8 → ff Ψ n x = ff Ψ₁ n x := by
    intro n x hx
    have h0 := hN n
    have h1 : (Ψ n)⁻¹ x = (Ψ₁ n)⁻¹ x := by
      rw [Equiv.Perm.inv_eq_iff_eq, hΨ, pinv, s₂.h5, sub_add_cancel]
      rw [Prod.fst_sub, hA1]; linarith
    rw [ff_apply, h1, hΨ, ← ff_apply, s₂.h5, sub_add_cancel]
    have := (abs_le.1 (s₁.h8 n x)).2
    rw [Prod.fst_sub, hA1]; linarith
  have cB : ∀ n (x : P), l₁ * N K q n - (N K q n : ℝ) / 8 < x.1 →
      ff Ψ n x = ff Ψ₂ n (x - A n) + A n := by
    intro n x hx
    have h0 := hN n
    set v : P := (Ψ₂ n)⁻¹ (x - A n) + A n with hv
    set u : P := (Ψ₁ n)⁻¹ v with hu
    have h1 : (Ψ n)⁻¹ x = u := by rw [hΨi]
    have h2 : Ψ₁ n u = v := by rw [hu, pinv]
    have h3 : |x.1 - v.1| ≤ l₂ := by
      have := s₂.h4 n ((Ψ₂ n)⁻¹ (x - A n))
      rw [pinv] at this
      rw [hv, Prod.fst_add]; rw [Prod.fst_sub] at this
      convert this using 2; ring
    have h4 : |v.1 - u.1| ≤ l₁ := by rw [← h2]; exact s₁.h4 n u
    have h3' := abs_le.1 h3
    have h4' := abs_le.1 h4
    have h5 : ((l₁:ℝ) - 1 / 4) * N K q n + l₁ ≤ u.1 := by linarith [h3'.2, h4'.2]
    have h6 : w₁ n u = v := by rw [← s₁.h6 n u h5, h2]
    have h7 : Ψ₁ n (T u) = T v := by
      rw [s₁.h6 n _ (by rw [T_apply]; simp only; linarith)]
      simp only [T, Equiv.coe_addRight]
      rw [s₁.hw, h6]
    rw [ff_apply, h1, hΨ, h7, T_sub, hv, add_sub_cancel_right, ← ff_apply]
  have bA : Bd SP (fun n (x : P) => x + A n) := by
    simpa using Bd.affine scP (fun _ => ContinuousLinearMap.id ℝ P) A 1
      fun _ => ContinuousLinearMap.norm_id_le
  have bA' : Bd SP (fun n (x : P) => x - A n) := by
    simpa [sub_eq_add_neg] using Bd.affine scP (fun _ => ContinuousLinearMap.id ℝ P)
      (fun n => -A n) 1 fun _ => ContinuousLinearMap.norm_id_le
  refine ⟨Ψ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine (iff_of_eq ?_).1 (bA.comp scP (s₂.h1.comp scP (bA'.comp scP s₁.h1)))
    congr 1
  · refine (iff_of_eq ?_).1 (s₁.h2.comp scP (bA.comp scP (s₂.h2.comp scP bA')))
    congr 1
  · intro n x
    rw [hΨ, hΨ, s₁.h3, add_sub_right_comm, s₂.h3]; abel
  · intro n x
    have h1 := abs_le.1 (s₁.h4 n x)
    have h2 := abs_le.1 (s₂.h4 n (Ψ₁ n x - A n))
    rw [hΨ, Prod.fst_add, abs_le]
    rw [Prod.fst_sub] at h2
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro n x hx
    have h0 := hN n
    rw [hΨ, s₁.h5 n x hx, s₂.h5, sub_add_cancel]
    rw [Prod.fst_sub, hA1]
    have := mul_nonneg hl1 (N0 n).le
    linarith
  · intro n x hx
    have h0 := hN n
    push_cast at hx
    have h3 := mul_nonneg hl2 (N0 n).le
    have h4 := abs_le.1 (s₁.h4 n x)
    have h5 : Ψ₁ n x = w₁ n x := s₁.h6 n x (by linarith)
    rw [hΨ, s₂.h6, Equiv.Perm.mul_apply, ← h5]
    · have := comm_nat (s₂.hw n) (l₁ * N K q n) (Ψ₁ n x - A n)
      rw [← this]; congr 1
      exact sub_add_cancel _ _
    · rw [Prod.fst_sub, hA1]; linarith [h4.1]
  · -- smallness, by locality
    have loc : ∀ n (x : P), (scl (N K q n) (ff Ψ n) =ᶠ[𝓝 x] scl (N K q n) (ff Ψ₁ n)) ∨
        (scl (N K q n) (ff Ψ n) =ᶠ[𝓝 x]
          fun z => scl (N K q n) (ff Ψ₂ n) (z + (-(l₁:ℝ), 0))) := by
      intro n x
      rcases lt_or_ge x.1 (l₁ + 1 / 16) with h | h
      · left
        filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const h] with z hz
        have : N K q n * z.1 < l₁ * N K q n + N K q n / 8 := by nlinarith [N0 n]
        simp only [scl]; rw [cA n _ this]
      · right
        have h' : (l₁:ℝ) - 1 / 16 < x.1 := by linarith
        filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt h'] with z hz
        have : l₁ * N K q n - (N K q n : ℝ) / 8 < N K q n * z.1 := by nlinarith [N0 n]
        simp only [scl]; rw [cB n _ this]
        have e : ((N K q n : ℝ) * z.1, z.2) - A n =
            ((N K q n : ℝ) * (z + (-(l₁:ℝ), 0)).1, (z + (-(l₁:ℝ), 0)).2) := by
          ext
          · simp [hA1]; ring
          · simp [hA2]
        rw [e]
        ext
        · simp [hA1]; ring
        · simp [hA2]
    have sh : ∀ n, ContDiff ℝ ∞ (fun z : P => scl (N K q n) (ff Ψ₂ n) (z + (-(l₁:ℝ), 0))) :=
      fun n => (s₂.h7.1 n).comp (contDiff_id.add contDiff_const)
    refine ⟨fun n => contDiff_iff_contDiffAt.2 fun x => ?_, fun k hk4 => ?_⟩
    · rcases loc n x with h | h
      · exact (s₁.h7.1 n).contDiffAt.congr_of_eventuallyEq h
      · exact (sh n).contDiffAt.congr_of_eventuallyEq h
    · obtain ⟨C, hC, h1⟩ := s₁.h7.2 k hk4
      obtain ⟨D, hD, h2⟩ := s₂.h7.2 k hk4
      refine ⟨C + D, by positivity, fun n x => ?_⟩
      have := ep_nonneg (K := K) (q := q) n
      rcases loc n x with h | h
      · rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
        exact (h1 n x).trans (by nlinarith)
      · rw [(h.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_comp_add_right]
        exact (h2 n _).trans (by nlinarith)
  · intro n x
    rcases lt_or_ge x.1 (l₁ * N K q n + N K q n / 8) with h | h
    · rw [cA n x h]; exact s₁.h8 n x
    · rw [cB n x (by linarith [N0 n])]
      have := s₂.h8 n (x - A n)
      rw [Prod.fst_sub] at this
      rw [Prod.fst_add]; convert this using 2; ring
  · intro n x
    simp only [Equiv.Perm.mul_apply]; rw [s₁.hw, s₂.hw]
end Kop

end

/-! ## part K8 -/
section
open scoped ContDiff Topology ComplexConjugate
namespace Kop
open Complex (I)

noncomputable def om (θ : ℝ) : ℂ := Complex.exp ((Real.pi * θ : ℝ) * I)
lemma om_norm (θ : ℝ) : ‖om θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma om_eq (θ : ℝ) : om θ = (Real.cos (Real.pi * θ) : ℂ) + (Real.sin (Real.pi * θ) : ℂ) * I := by
  rw [om, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
lemma om_add (x y : ℝ) : om (x + y) = om x * om y := by
  rw [om, om, om, ← Complex.exp_add]; congr 1; push_cast; ring

/-- equality of lifts -/
lemma lift_eq {x y r : ℝ} (hr : 0 < r) (h : om x = r * om y) (hd : |x - y| < 2) : x = y := by
  have h1 : r = 1 := by
    have := congrArg norm h
    rw [norm_mul, om_norm, om_norm, Complex.norm_real, Real.norm_of_nonneg hr.le] at this
    linarith
  rw [h1, Complex.ofReal_one, one_mul, om, om, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (Real.pi * x : ℝ) = Real.pi * y + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h3 : x - y = 2 * n := by
    have := Real.pi_pos
    field_simp at h2; linarith
  rw [h3, abs_mul, abs_two] at hd
  have : |(n:ℝ)| < 1 := by linarith
  have h4 : |n| < 1 := by exact_mod_cast this
  rw [Int.abs_lt_one_iff.1 h4] at h3
  simp at h3; linarith

/-- the real linear map `z ↦ αz + β z̄` -/
noncomputable def Flow.A (Z : Flow) (κ : ℝ) (z : ℂ) : ℂ :=
  (Z.a κ + Z.b κ * I) * z + (Z.c κ + Z.d κ * I) * conj z
lemma Flow.A_real (Z : Flow) (κ r : ℝ) (z : ℂ) : Z.A κ (r * z) = r * Z.A κ z := by
  simp only [A, map_mul, Complex.conj_ofReal]; ring

lemma Flow.act_om (Z : Flow) (κ θ : ℝ) (h : 0 < Z.re κ θ) :
    ∃ r : ℝ, 0 < r ∧ om (Z.act κ θ) = r * Z.A κ (om θ) := by
  set x := Z.re κ θ with hx
  set y := Z.im κ θ with hy
  have e1 : Z.A κ (om θ) = om θ * (x + y * I) := by
    have h2 : (Real.cos (Real.pi * θ) : ℂ) ^ 2 + (Real.sin (Real.pi * θ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq _
    have hc : Real.cos (2 * Real.pi * θ) = 2 * Real.cos (Real.pi * θ) ^ 2 - 1 := by
      rw [mul_assoc, Real.cos_two_mul]
    have hs : Real.sin (2 * Real.pi * θ) = 2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) := by
      rw [mul_assoc, Real.sin_two_mul]
    rw [hx, hy, Flow.A, om_eq]
    simp only [Flow.re, Flow.im, hc, hs, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    set c := (Complex.cos (Real.pi * θ))
    set s := (Complex.sin (Real.pi * θ))
    have h2 : c ^ 2 + s ^ 2 = 1 := by simpa [c, s] using h2
    have hI : I ^ 2 = -1 := Complex.I_sq
    linear_combination (-2 * c * (Z.c κ + Z.d κ * I)) * h2 +
      (-2 * c ^ 2 * s * Z.d κ + 2 * c * s ^ 2 * Z.c κ) * hI
  have hs : 0 < Real.sqrt (1 + (y * x⁻¹) ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨(Real.sqrt (1 + (y * x⁻¹) ^ 2))⁻¹ * x⁻¹, by positivity, ?_⟩
  have e2 : om (Z.disp κ θ) = ((Real.sqrt (1 + (y * x⁻¹) ^ 2))⁻¹ * x⁻¹ : ℝ) * (x + y * I) := by
    have : Real.pi * Z.disp κ θ = Real.arctan (y * x⁻¹) := by
      rw [Flow.disp, ← hx, ← hy]; field_simp
    rw [om_eq, this, Real.cos_arctan, Real.sin_arctan]
    push_cast
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
  rw [Flow.act, om_add, e2, e1]; ring

lemma Flow.pos (Z : Flow) {κ θ : ℝ} (h : Z.Dom κ) : 0 < Z.re κ θ :=
  lt_of_lt_of_le (by positivity) (Z.lower κ θ h)

/-- criterion for the group law -/
lemma Flow.add_of (Z : Flow) (hA : ∀ κ κ' z, Z.A κ (Z.A κ' z) = Z.A (κ + κ') z) (κ κ' θ : ℝ)
    (h1 : Z.Dom κ) (h2 : Z.Dom κ') (h3 : Z.Dom (κ + κ')) :
    Z.act κ (Z.act κ' θ) = Z.act (κ + κ') θ := by
  obtain ⟨r, hr, e1⟩ := Z.act_om κ (Z.act κ' θ) (Z.pos h1)
  obtain ⟨r', hr', e2⟩ := Z.act_om κ' θ (Z.pos h2)
  obtain ⟨r₃, hr₃, e3⟩ := Z.act_om (κ + κ') θ (Z.pos h3)
  refine lift_eq (r := r * r' * r₃⁻¹) (by positivity) ?_ ?_
  · rw [e1, e2, e3, Flow.A_real, hA]
    have : (r₃:ℂ) ≠ 0 := by exact_mod_cast hr₃.ne'
    push_cast; field_simp
  · have a1 := abs_lt.1 (Z.disp_lt κ (Z.act κ' θ))
    have a2 := abs_lt.1 (Z.disp_lt κ' θ)
    have a3 := abs_lt.1 (Z.disp_lt (κ + κ') θ)
    have b1 : Z.act κ (Z.act κ' θ) = Z.act κ' θ + Z.disp κ (Z.act κ' θ) := rfl
    have b2 : Z.act κ' θ = θ + Z.disp κ' θ := rfl
    have b3 : Z.act (κ + κ') θ = θ + Z.disp (κ + κ') θ := rfl
    rw [b1, b2, b3, abs_lt]
    rw [b2] at a1
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

lemma hyp_deriv (k : ℕ) : (iteratedDeriv k Real.cosh = Real.cosh ∨ iteratedDeriv k Real.cosh = Real.sinh) ∧
    (iteratedDeriv k Real.sinh = Real.cosh ∨ iteratedDeriv k Real.sinh = Real.sinh) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [iteratedDeriv_succ', Real.deriv_cosh, Real.deriv_sinh]; exact ⟨ih.2, ih.1⟩
lemma cosh_le_exp (x : ℝ) : |Real.cosh x| ≤ Real.exp |x| := by
  rw [abs_of_pos (Real.cosh_pos x), ← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_le_exp.2 (show -|x| ≤ |x| by linarith [abs_nonneg x]); linarith
lemma sinh_le_exp (x : ℝ) : |Real.sinh x| ≤ Real.exp |x| :=
  le_trans (abs_le.2 ⟨by linarith [Real.sinh_neg x ▸ Real.sinh_lt_cosh (-x), Real.cosh_neg x],
    (Real.sinh_lt_cosh x).le⟩) ((le_abs_self _).trans (cosh_le_exp x))
lemma cosh_bd (k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k Real.cosh x‖ ≤ Real.exp |x| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases (hyp_deriv k).1 with h | h <;> rw [h]
  exacts [cosh_le_exp x, sinh_le_exp x]
lemma sinh_bd (k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k Real.sinh x‖ ≤ Real.exp |x| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases (hyp_deriv k).2 with h | h <;> rw [h]
  exacts [cosh_le_exp x, sinh_le_exp x]
lemma const_bd (c : ℝ) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (fun _ : ℝ => c) x‖ ≤ |c| * Real.exp |x| := by
  have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using le_mul_of_one_le_right (abs_nonneg c) h1
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp; positivity
lemma lin_bd (c : ℝ) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (fun x : ℝ => c * x) x‖ ≤ |c| * Real.exp |x| := by
  have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [norm_iteratedFDeriv_zero, norm_mul, Real.norm_eq_abs]
    gcongr; linarith [Real.add_one_le_exp |x|]
  · have := aff_bd (c • ContinuousLinearMap.id ℝ ℝ) (0:ℝ) hk x
    simp only [add_zero, norm_smul, Real.norm_eq_abs] at this
    refine (this.trans (mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le)).trans ?_
    exact le_mul_of_one_le_right (abs_nonneg c) h1

noncomputable def fD : Flow where
  a := Real.cosh
  b := fun _ => 0
  c := Real.sinh
  d := fun _ => 0
  Dom := fun _ => True
  sm := ⟨Real.contDiff_cosh, contDiff_const, Real.contDiff_sinh, contDiff_const⟩
  bd k := ⟨1, fun κ => ⟨by simpa using cosh_bd k κ,
    (const_bd 0 k κ).trans (by simp; positivity), by simpa using sinh_bd k κ,
    (const_bd 0 k κ).trans (by simp; positivity)⟩⟩
  zero := by simp
  lower κ θ _ := by
    have h1 := Real.neg_one_le_cos (2 * Real.pi * θ)
    have h2 := Real.cos_le_one (2 * Real.pi * θ)
    have h3 : |Real.sinh κ| = Real.sinh |κ| := by rw [Real.abs_sinh]
    have h4 : Real.cosh κ = Real.cosh |κ| := (Real.cosh_abs κ).symm
    have h5 : |Real.sinh κ * Real.cos (2 * Real.pi * θ)| ≤ Real.sinh |κ| := by
      rw [abs_mul, h3]
      exact mul_le_of_le_one_right (Real.sinh_nonneg_iff.2 (abs_nonneg _)) (Real.abs_cos_le_one _)
    have h6 := (abs_le.1 h5).1
    have h7 := Real.cosh_sub_sinh |κ|
    have h8 := Real.exp_pos (-|κ|)
    rw [h4]; linarith

lemma half_lower {κ s : ℝ} (h : |κ| ≤ 1) (hs : |s| ≤ 1) : Real.exp (-|κ|) / 2 ≤ 1 + κ / 2 * s := by
  have h1 : Real.exp (-|κ|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg κ])
  have h2 : |κ * s| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ h (abs_nonneg _) hs
  linarith [(abs_le.1 h2).1]

noncomputable def fU : Flow where
  a := fun _ => 1
  b := fun κ => -1 / 2 * κ
  c := fun _ => 0
  d := fun κ => 1 / 2 * κ
  Dom := fun κ => |κ| ≤ 1
  sm := ⟨contDiff_const, contDiff_const.mul contDiff_id, contDiff_const, contDiff_const.mul contDiff_id⟩
  bd k := ⟨1, fun κ => ⟨by simpa using const_bd 1 k κ, (lin_bd _ k κ).trans (by gcongr; norm_num [abs_div]),
    (const_bd 0 k κ).trans (by simp; positivity), (lin_bd _ k κ).trans (by gcongr; norm_num [abs_div])⟩⟩
  zero := by simp
  lower κ θ h := by
    have := half_lower h (Real.abs_sin_le_one (2 * Real.pi * θ)); linarith

noncomputable def fL : Flow where
  a := fun _ => 1
  b := fun κ => 1 / 2 * κ
  c := fun _ => 0
  d := fun κ => 1 / 2 * κ
  Dom := fun κ => |κ| ≤ 1
  sm := ⟨contDiff_const, contDiff_const.mul contDiff_id, contDiff_const, contDiff_const.mul contDiff_id⟩
  bd k := ⟨1, fun κ => ⟨by simpa using const_bd 1 k κ, (lin_bd _ k κ).trans (by gcongr; norm_num [abs_div]),
    (const_bd 0 k κ).trans (by simp; positivity), (lin_bd _ k κ).trans (by gcongr; norm_num [abs_div])⟩⟩
  zero := by simp
  lower κ θ h := by
    have := half_lower h (Real.abs_sin_le_one (2 * Real.pi * θ)); linarith

/-! real forms -/
lemma AD (κ x y : ℝ) : fD.A κ (x + y * I) = (Real.exp κ * x : ℝ) + (Real.exp (-κ) * y : ℝ) * I := by
  have h1 := Real.cosh_add_sinh κ
  have h2 := Real.cosh_sub_sinh κ
  apply Complex.ext <;>
    simp [Flow.A, fD, ← h1, ← h2, -Real.cosh_add_sinh, -Real.cosh_sub_sinh,
      -Complex.ofReal_cosh, -Complex.ofReal_sinh, Complex.cosh_ofReal_re, Complex.sinh_ofReal_re] <;> ring
lemma AU (κ x y : ℝ) : fU.A κ (x + y * I) = (x + κ * y : ℝ) + y * I := by
  apply Complex.ext <;> simp [Flow.A, fU] <;> ring
lemma AL (κ x y : ℝ) : fL.A κ (x + y * I) = x + (y + κ * x : ℝ) * I := by
  apply Complex.ext <;> simp [Flow.A, fL] <;> ring
lemma zri (z : ℂ) : ∃ x y : ℝ, z = x + y * I := ⟨z.re, z.im, (Complex.re_add_im z).symm⟩

noncomputable def D : GFlow where
  toFlow := fD
  add := fD.add_of fun κ κ' z => by
    obtain ⟨x, y, rfl⟩ := zri z
    rw [AD, AD, AD, Real.exp_add, neg_add, Real.exp_add]; push_cast; ring
  smul _ _ _ _ := trivial
noncomputable def U : GFlow where
  toFlow := fU
  add := fU.add_of fun κ κ' z => by
    obtain ⟨x, y, rfl⟩ := zri z
    rw [AU, AU, AU]; push_cast; ring
  smul κ r hr h := by
    change |r * κ| ≤ 1; rw [abs_mul]; exact mul_le_one₀ hr (abs_nonneg _) h
noncomputable def L : GFlow where
  toFlow := fL
  add := fL.add_of fun κ κ' z => by
    obtain ⟨x, y, rfl⟩ := zri z
    rw [AL, AL, AL]; push_cast; ring
  smul κ r hr h := by
    change |r * κ| ≤ 1; rw [abs_mul]; exact mul_le_one₀ hr (abs_nonneg _) h

lemma U_pos {κ : ℝ} (h : |κ| < 2) (θ : ℝ) : 0 < fU.re κ θ := by
  have h1 := Real.abs_sin_le_one (2 * Real.pi * θ)
  have h2 : |κ * Real.sin (2 * Real.pi * θ)| < 2 := by
    rw [abs_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h1) h
  simp only [Flow.re, fU]; linarith [(abs_lt.1 h2).1]
lemma L_pos {κ : ℝ} (h : |κ| < 2) (θ : ℝ) : 0 < fL.re κ θ := U_pos h θ

/-- amplification -/
lemma amp_U {κ c : ℝ} (hκ : 0 ≤ κ) (hc : |c| < 2) (θ : ℝ) :
    fD.act κ (fU.act (Real.exp (-(2*κ)) * c) (fD.act (-κ) θ)) = fU.act c θ := by
  have hc' : |Real.exp (-(2*κ)) * c| < 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.2 (by linarith))) hc
  obtain ⟨r1, h1, e1⟩ := fD.act_om (-κ) θ (fD.pos trivial)
  obtain ⟨r2, h2, e2⟩ := fU.act_om _ (fD.act (-κ) θ) (U_pos hc' _)
  obtain ⟨r3, h3, e3⟩ := fD.act_om κ (fU.act (Real.exp (-(2*κ)) * c) (fD.act (-κ) θ)) (fD.pos trivial)
  obtain ⟨r4, h4, e4⟩ := fU.act_om c θ (U_pos hc _)
  refine lift_eq (r := r3 * r2 * r1 * r4⁻¹) (by positivity) ?_ ?_
  · rw [e3, e2, e1, e4, Flow.A_real, Flow.A_real, Flow.A_real]
    obtain ⟨x, y, hz⟩ := zri (om θ)
    have : (r4:ℂ) ≠ 0 := by exact_mod_cast h4.ne'
    rw [hz, AD, AU, AD, AU, neg_neg]
    have e : Real.exp κ * (Real.exp (-κ) * x + Real.exp (-(2*κ)) * c * (Real.exp κ * y)) = x + c * y := by
      have a : Real.exp κ * Real.exp (-κ) = 1 := by rw [← Real.exp_add]; simp
      have b : Real.exp κ * Real.exp (-(2*κ)) * Real.exp κ = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
      linear_combination x * a + c * y * b
    have e' : Real.exp (-κ) * (Real.exp κ * y) = y := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [e, e']; push_cast; field_simp
  · have a1 := abs_lt.1 (fD.disp_lt (-κ) θ)
    have a2 := abs_lt.1 (fU.disp_lt (Real.exp (-(2*κ)) * c) (fD.act (-κ) θ))
    have a3 := abs_lt.1 (fD.disp_lt κ (fU.act (Real.exp (-(2*κ)) * c) (fD.act (-κ) θ)))
    have a4 := abs_lt.1 (fU.disp_lt c θ)
    have b1 : fD.act κ (fU.act (Real.exp (-(2*κ)) * c) (fD.act (-κ) θ)) - fU.act c θ =
      fD.disp κ (fU.act (Real.exp (-(2*κ)) * c) (fD.act (-κ) θ)) +
      fU.disp (Real.exp (-(2*κ)) * c) (fD.act (-κ) θ) + fD.disp (-κ) θ - fU.disp c θ := by
      simp only [Flow.act]; ring
    rw [b1, abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

lemma amp_L {κ c : ℝ} (hκ : 0 ≤ κ) (hc : |c| < 2) (θ : ℝ) :
    fD.act (-κ) (fL.act (Real.exp (-(2*κ)) * c) (fD.act κ θ)) = fL.act c θ := by
  have hc' : |Real.exp (-(2*κ)) * c| < 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.2 (by linarith))) hc
  obtain ⟨r1, h1, e1⟩ := fD.act_om κ θ (fD.pos trivial)
  obtain ⟨r2, h2, e2⟩ := fL.act_om _ (fD.act κ θ) (L_pos hc' _)
  obtain ⟨r3, h3, e3⟩ := fD.act_om (-κ) (fL.act (Real.exp (-(2*κ)) * c) (fD.act κ θ)) (fD.pos trivial)
  obtain ⟨r4, h4, e4⟩ := fL.act_om c θ (L_pos hc _)
  refine lift_eq (r := r3 * r2 * r1 * r4⁻¹) (by positivity) ?_ ?_
  · rw [e3, e2, e1, e4, Flow.A_real, Flow.A_real, Flow.A_real]
    obtain ⟨x, y, hz⟩ := zri (om θ)
    have : (r4:ℂ) ≠ 0 := by exact_mod_cast h4.ne'
    rw [hz, AD, AL, AD, AL, neg_neg]
    have e : Real.exp κ * (Real.exp (-κ) * y + Real.exp (-(2*κ)) * c * (Real.exp κ * x)) = y + c * x := by
      have a : Real.exp κ * Real.exp (-κ) = 1 := by rw [← Real.exp_add]; simp
      have b : Real.exp κ * Real.exp (-(2*κ)) * Real.exp κ = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
      linear_combination y * a + c * x * b
    have e' : Real.exp (-κ) * (Real.exp κ * x) = x := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [e, e']; push_cast; field_simp
  · have a1 := abs_lt.1 (fD.disp_lt κ θ)
    have a2 := abs_lt.1 (fL.disp_lt (Real.exp (-(2*κ)) * c) (fD.act κ θ))
    have a3 := abs_lt.1 (fD.disp_lt (-κ) (fL.act (Real.exp (-(2*κ)) * c) (fD.act κ θ)))
    have a4 := abs_lt.1 (fL.disp_lt c θ)
    have b1 : fD.act (-κ) (fL.act (Real.exp (-(2*κ)) * c) (fD.act κ θ)) - fL.act c θ =
      fD.disp (-κ) (fL.act (Real.exp (-(2*κ)) * c) (fD.act κ θ)) +
      fL.disp (Real.exp (-(2*κ)) * c) (fD.act κ θ) + fD.disp κ θ - fL.disp c θ := by
      simp only [Flow.act]; ring
    rw [b1, abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
end Kop

end

/-! ## part K9 -/
section
open scoped ContDiff Topology ComplexConjugate
namespace Kop
open Complex (I)

noncomputable abbrev κ₀ : ℝ := Real.log (10 / 11)
lemma exp_κ₀ : Real.exp κ₀ = 10 / 11 := Real.exp_log (by norm_num)
lemma ch_κ₀ : Real.cosh κ₀ = 221 / 220 := by
  rw [Real.cosh_eq, Real.exp_neg, exp_κ₀]; norm_num
lemma sh_κ₀ : Real.sinh κ₀ = -21 / 220 := by
  rw [Real.sinh_eq, Real.exp_neg, exp_κ₀]; norm_num

/-- `h` -/
noncomputable abbrev hh (s : ℝ) : ℝ := fD.act κ₀ s
noncomputable abbrev hi (s : ℝ) : ℝ := fD.act (-κ₀) s
lemma hh_hi (s : ℝ) : hh (hi s) = s := D.cancel (κ := κ₀) trivial s
lemma hi_hh (s : ℝ) : hi (hh s) = s := D.cancel' (κ := κ₀) trivial s

lemma small_disp (Z : Flow) {κ θ q : ℝ} (h : 0 < Z.re κ θ) (hq : |Z.im κ θ| ≤ q * Z.re κ θ) :
    |Z.disp κ θ| ≤ q / 3 := by
  have h1 : |Z.im κ θ * (Z.re κ θ)⁻¹| ≤ q := by
    rw [abs_mul, abs_of_pos (inv_pos.2 h), ← div_eq_mul_inv, div_le_iff₀ h]; exact hq
  have h2 : |Real.arctan (Z.im κ θ * (Z.re κ θ)⁻¹)| ≤ |Z.im κ θ * (Z.re κ θ)⁻¹| := by
    have key : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := fun x hx => by
      have h1 : 0 ≤ Real.arctan x := Real.arctan_nonneg.2 hx
      have := Real.le_tan h1 (Real.arctan_lt_pi_div_two x)
      rwa [Real.tan_arctan] at this
    generalize Z.im κ θ * (Z.re κ θ)⁻¹ = x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arctan_nonneg.2 hx)]; exact key x hx
    · have := key (-x) (by linarith)
      rw [Real.arctan_neg] at this
      rw [abs_of_nonpos hx, abs_of_nonpos (by
        have := Real.arctan_nonneg.2 (neg_nonneg.2 hx); rw [Real.arctan_neg] at this; linarith)]
      exact this
  rw [Flow.disp, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos), ← div_eq_mul_inv]
  have hq0 : 0 ≤ q := (abs_nonneg _).trans h1
  rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
  have := Real.pi_gt_three
  nlinarith [h2.trans h1]

lemma hh_near (ε s : ℝ) (hε : ε = 1 ∨ ε = -1) : |fD.act (ε * κ₀) s - s| ≤ 1 / 20 := by
  have e : fD.act (ε * κ₀) s - s = fD.disp (ε * κ₀) s := by simp [Flow.act]
  rw [e]
  have h1 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
  have h2 := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * s))
  have c1 : Real.cosh (ε * κ₀) = 221 / 220 := by
    rcases hε with rfl | rfl <;> simp only [one_mul, neg_mul, Real.cosh_neg, ch_κ₀]
  have s1 : Real.sinh (ε * κ₀) = ε * (-21 / 220) := by
    rcases hε with rfl | rfl <;> simp only [one_mul, neg_mul, Real.sinh_neg, sh_κ₀]
  refine (small_disp fD (q := 3/20) (fD.pos trivial) ?_).trans (by norm_num)
  simp only [Flow.im, Flow.re, fD, c1, s1, abs_le]
  rcases hε with rfl | rfl <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
lemma hh_near1 (s : ℝ) : |hh s - s| ≤ 1 / 20 := by simpa using hh_near 1 s (.inl rfl)
lemma hi_near1 (s : ℝ) : |hi s - s| ≤ 1 / 20 := by simpa using hh_near (-1) s (.inr rfl)

lemma act_add_int (Z : Flow) (κ θ : ℝ) (k : ℤ) : Z.act κ (θ + k) = Z.act κ θ + k := by
  have : 2 * Real.pi * (θ + k) = 2 * Real.pi * θ + k * (2 * Real.pi) := by ring
  simp only [Flow.act, Flow.disp, Flow.re, Flow.im, this, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]; ring

/-- a half turn reverses the hyperbolic flow -/
lemma half_turn (κ θ : ℝ) : fD.act (-κ) (θ + 1 / 2) = fD.act κ θ + 1 / 2 := by
  have : 2 * Real.pi * (θ + 1 / 2) = 2 * Real.pi * θ + Real.pi := by ring
  simp only [Flow.act, Flow.disp, Flow.re, Flow.im, fD, this, Real.cos_add_pi, Real.sin_add_pi,
    Real.cosh_neg, Real.sinh_neg]
  ring_nf

/-! ### the chart lemma -/
noncomputable def Hf (x : P) : P := (x.1, hh (x.1 + x.2) - x.1)
noncomputable def Hi (x : P) : P := (x.1, hi (x.1 + x.2) - x.1)
def Vf (a : ℝ → ℝ) (x : P) : P := (x.1 + a x.2, x.2)
lemma Hi_Hf (x : P) : Hi (Hf x) = x := by
  simp only [Hf, Hi, add_sub_cancel, hi_hh]; simp
lemma Hf_Hi (x : P) : Hf (Hi x) = x := by
  simp only [Hf, Hi, add_sub_cancel, hh_hi]; simp

noncomputable def CH (b a : ℝ → ℝ) (x : P) : P :=
  Vf b (Hi (Vf a (Hf (Vf (fun t => -b t) x))))

lemma chart {b a : ℝ → ℝ} (h : ∀ ϑ, a ϑ ≠ 0 → ∃ k : ℤ, ∀ t, |t - ϑ| ≤ 1 / 20 → b t = t - k)
    (s θ : ℝ) : CH b a (s, θ) = (hi (hh s + a (θ + hh s - s)),
      θ + hh s - s - (hh s + a (θ + hh s - s)) + hi (hh s + a (θ + hh s - s))) := by
  set ϑ := θ + hh s - s with hϑ
  -- the good case
  have good : ∀ k : ℤ, b θ = θ - k → hh (s + -b θ + θ) - (s + -b θ) = ϑ := by
    intro k hk
    rw [hk, show s + -(θ - (k:ℝ)) + θ = s + k by ring, hh, act_add_int]; rw [hϑ]; ring
  by_cases ha : a ϑ = 0
  · have key : a (hh (s + -b θ + θ) - (s + -b θ)) = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := h _ hne
      have h1 : b θ = θ - k := by
        refine hk θ ?_
        have := hh_near1 (s + -b θ + θ)
        rw [abs_sub_comm]; convert this using 2; ring
      rw [good k h1] at hne
      exact hne ha
    have e : Vf a (Hf (Vf (fun t => -b t) (s, θ))) = Hf (Vf (fun t => -b t) (s, θ)) := by
      simp only [Vf, Hf, key, add_zero]
    rw [CH, e, Hi_Hf, ha, add_zero, hi_hh]
    simp only [Vf, hϑ]
    ext
    · simp only; ring
    · simp only; ring
  · obtain ⟨k, hk⟩ := h ϑ ha
    have h1 : b θ = θ - k := by
      refine hk θ ?_
      have := hh_near1 s
      rw [hϑ, abs_sub_comm]; convert this using 2; ring
    have h2 := good k h1
    set σ := hh s + a ϑ with hσ
    have h3 : hi (s + -b θ + a ϑ + ϑ) = hi σ + k := by
      rw [h1, show s + -(θ - (k:ℝ)) + a ϑ + ϑ = σ + k by rw [hσ, hϑ]; ring, hi, act_add_int]
    have h4 : b (hi σ + k - (s + -b θ + a ϑ)) = hi σ + k - (s + -b θ + a ϑ) - k := by
      refine hk _ ?_
      have := hi_near1 σ
      rw [h1]; convert this using 2; rw [hσ, hϑ]; ring
    simp only [CH, Vf, Hf, Hi, h2, h3, h4]
    rw [h1]
    ext
    · simp only; ring
    · simp only; rw [hσ, hϑ]; ring

/-- the contraction obtained from two charts -/
lemma word_eq {b₁ a₁ b₂ a₂ : ℝ → ℝ}
    (h₁ : ∀ ϑ, a₁ ϑ ≠ 0 → ∃ k : ℤ, ∀ t, |t - ϑ| ≤ 1 / 20 → b₁ t = t - k)
    (h₂ : ∀ ϑ, a₂ ϑ ≠ 0 → ∃ k : ℤ, ∀ t, |t - ϑ| ≤ 1 / 20 → b₂ t = t - k)
    (hs : ∀ ϑ, a₁ ϑ + a₂ ϑ = 1 / 2) (x : P) :
    Vf (fun _ => -1/2) (CH b₂ a₂ (CH b₁ a₁ x)) =
      (fD.act (2 * κ₀) x.1, x.2 + (fD.act (2 * κ₀) x.1 - x.1)) := by
  obtain ⟨s, θ⟩ := x
  rw [chart h₁, chart h₂]
  set ϑ := θ + hh s - s with hϑ
  have e1 : ϑ - (hh s + a₁ ϑ) + hi (hh s + a₁ ϑ) + hh (hi (hh s + a₁ ϑ)) - hi (hh s + a₁ ϑ) = ϑ := by
    rw [hh_hi]; ring
  have e2 : fD.act (2 * κ₀) s = hh (hh s) := by
    rw [two_mul]; exact (D.add κ₀ κ₀ s trivial trivial trivial).symm
  have e3 : hi (hh s + a₁ ϑ + a₂ ϑ) = hh (hh s) + 1 / 2 := by
    rw [add_assoc, hs, hi, half_turn]
  simp only [e1]
  simp only [hh_hi, e3, e2, Vf]
  ext
  · simp only; ring
  · simp only; rw [add_assoc (hh s), hs, hϑ]; ring

/-! ### unipotent factorisation of `Hf` -/
noncomputable def dd (s : ℝ) : ℝ := 221 / 220 + 21 / 220 * Real.cos (2 * Real.pi * s)
noncomputable def bb (s : ℝ) : ℝ := 21 / 220 * Real.sin (2 * Real.pi * s)
noncomputable def cx (s : ℝ) : ℝ := (bb s + 1) * (dd s)⁻¹ - 1
noncomputable def cz (s : ℝ) : ℝ := dd s - 1
noncomputable def cw (s : ℝ) : ℝ := (bb s - 1) * (dd s)⁻¹

lemma dd_bd (s : ℝ) : 200 / 220 ≤ dd s ∧ dd s ≤ 242 / 220 := by
  have h1 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
  unfold dd; constructor <;> linarith [h1.1, h1.2]
lemma bb_bd (s : ℝ) : |bb s| ≤ 21 / 220 := by
  rw [bb, abs_mul, abs_of_pos (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
lemma cx_bd (s : ℝ) : |cx s| ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := dd_bd s
  have h3 := abs_le.1 (bb_bd s)
  have hd : 0 < dd s := by linarith
  rw [cx, abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← div_eq_mul_inv, le_div_iff₀ hd]; linarith [h3.1]
  · rw [sub_le_iff_le_add, ← div_eq_mul_inv, div_le_iff₀ hd]; linarith [h3.2]
lemma cz_bd (s : ℝ) : |cz s| ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := dd_bd s
  rw [cz, abs_le]; constructor <;> linarith
lemma cw_bd (s : ℝ) : |cw s| ≤ 3 / 2 := by
  obtain ⟨h1, h2⟩ := dd_bd s
  have h3 := abs_le.1 (bb_bd s)
  have hd : 0 < dd s := by linarith
  rw [cw, abs_le]
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ hd]; linarith [h3.1]
  · rw [← div_eq_mul_inv, div_le_iff₀ hd]; linarith [h3.2]

lemma U_small {κ θ : ℝ} (h : |κ| ≤ 1 / 4) : |fU.disp κ θ| ≤ 1 / 4 := by
  have h1 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * θ))
  have h2 := U_pos (κ := κ) (by linarith) θ
  refine (small_disp fU (q := 3 / 4) h2 ?_).trans (by norm_num)
  have h3 : |κ * Real.cos (2 * Real.pi * θ)| ≤ 1 / 4 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h
  have h4 : |κ * Real.sin (2 * Real.pi * θ)| ≤ 1 / 4 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h
  have h := abs_le.1 h
  have h3 := abs_le.1 h3
  have h4 := abs_le.1 h4
  simp only [Flow.im, Flow.re, fU, abs_le]
  constructor <;> linarith [h.1, h.2, h3.1, h3.2, h4.1, h4.2]

lemma H_fact (s θ : ℝ) :
    fU.act (cx s) (fL.act 1 (fU.act (cz s) (fL.act (cw s) θ))) = hh (s + θ) - s := by
  have q1 : |cw s| < 2 := by linarith [cw_bd s]
  have q2 : |cz s| < 2 := by linarith [cz_bd s]
  have q3 : |cx s| < 2 := by linarith [cx_bd s]
  set t1 := fL.act (cw s) θ with ht1
  set t2 := fU.act (cz s) t1 with ht2
  set t3 := fL.act 1 t2 with ht3
  obtain ⟨r1, h1, e1⟩ := fL.act_om (cw s) θ (L_pos q1 _)
  obtain ⟨r2, h2, e2⟩ := fU.act_om (cz s) t1 (U_pos q2 _)
  obtain ⟨r3, h3, e3⟩ := fL.act_om 1 t2 (L_pos (by norm_num) _)
  obtain ⟨r4, h4, e4⟩ := fU.act_om (cx s) t3 (U_pos q3 _)
  obtain ⟨r5, h5, e5⟩ := fD.act_om κ₀ (s + θ) (fD.pos trivial)
  have hd : dd s ≠ 0 := by linarith [(dd_bd s).1]
  refine lift_eq (r := r4 * r3 * r2 * r1 * (dd s)⁻¹ * (dd s) * r5⁻¹) (by
    have := (dd_bd s).1
    have : 0 < dd s := by linarith
    positivity) ?_ ?_
  · rw [e4, ht3, e3, ht2, e2, ht1, e1, sub_eq_add_neg, om_add, e5]
    simp only [Flow.A_real]
    obtain ⟨X, Y, hz⟩ := zri (om θ)
    have hr5 : (r5:ℂ) ≠ 0 := by exact_mod_cast h5.ne'
    have e6 : om (-s) = (Real.cos (Real.pi * s) : ℂ) + ((-Real.sin (Real.pi * s) : ℝ) : ℂ) * I := by
      rw [om_eq, mul_neg, Real.cos_neg, Real.sin_neg]
    set c := Real.cos (Real.pi * s) with hc
    set σ := Real.sin (Real.pi * s) with hσ
    have e7 : om (s + θ) = ((c * X - σ * Y : ℝ) : ℂ) + ((σ * X + c * Y : ℝ) : ℂ) * I := by
      rw [om_add, hz, om_eq, ← hc, ← hσ]
      push_cast
      linear_combination ((σ : ℂ) * Y) * Complex.I_sq
    have hcs : c ^ 2 + σ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hC : Real.cos (2 * Real.pi * s) = 2 * c ^ 2 - 1 := by rw [mul_assoc, Real.cos_two_mul]
    have hS : Real.sin (2 * Real.pi * s) = 2 * σ * c := by rw [mul_assoc, Real.sin_two_mul]
    rw [e7, hz, AL, AU, AL, AU, AD, Real.exp_neg, exp_κ₀, e6]
    -- real identities
    have w1 : dd s * cw s = bb s - 1 := by unfold cw; field_simp
    have w2 : dd s * cx s = bb s + 1 - dd s := by unfold cx; field_simp
    have db : dd s = 221 / 220 + 21 / 220 * (2 * c ^ 2 - 1) := by rw [dd, hC]
    have bb' : bb s = 21 / 220 * (2 * σ * c) := by rw [bb, hS]
    set Y1 := Y + cw s * X
    set X2 := X + cz s * Y1 with hX2
    set Y3 := Y1 + 1 * X2 with hY3
    set X4 := X2 + cx s * Y3 with hX4
    have f1 : Y3 = bb s * X + dd s * Y := by
      simp only [hY3, hX2, cz, Y1]; linear_combination X * w1
    have f2 : X4 = (221 / 220 + 21 / 220 * (1 - 2 * c ^ 2)) * X + bb s * Y := by
      have hdet : dd s * (221 / 220 + 21 / 220 * (1 - 2 * c ^ 2)) - bb s ^ 2 = 1 := by
        rw [db, bb']; nlinarith [hcs, congrArg (fun z => z * c ^ 2) hcs]
      apply mul_left_cancel₀ hd
      have : dd s * X4 = dd s * X2 + (dd s * cx s) * Y3 := by rw [hX4]; ring
      rw [this, w2, f1]
      have g1 : dd s * X2 = dd s * X + (dd s - 1) * (dd s * Y + (dd s * cw s) * X) := by
        simp only [hX2, cz, Y1]; ring
      rw [g1, w1]
      linear_combination (-X) * hdet
    have g2 : c * (10 / 11 * (c * X - σ * Y)) + σ * ((10 / 11 : ℝ)⁻¹ * (σ * X + c * Y)) = X4 := by
      rw [f2, bb']; norm_num; linear_combination (11/10 * X) * hcs
    have g3 : c * ((10 / 11 : ℝ)⁻¹ * (σ * X + c * Y)) - σ * (10 / 11 * (c * X - σ * Y)) = Y3 := by
      rw [f1, bb', db]; norm_num; linear_combination (10/11 * Y) * hcs
    have hdc : (dd s : ℂ) ≠ 0 := by exact_mod_cast hd
    have e8 : ∀ p q : ℝ, ((c:ℂ) + ((-σ : ℝ) : ℂ) * I) * ((p:ℂ) + (q:ℂ) * I) =
        ((c * p + σ * q : ℝ) : ℂ) + ((c * q - σ * p : ℝ) : ℂ) * I := by
      intro p q; push_cast; linear_combination (-(σ:ℂ) * q) * Complex.I_sq
    rw [← g3, ← g2, ← e8]
    push_cast
    field_simp
  · have a1 := abs_lt.1 (fL.disp_lt (cw s) θ)
    have a2 := abs_le.1 (U_small (θ := t1) (cz_bd s))
    have a3 := abs_lt.1 (fL.disp_lt 1 t2)
    have a4 := abs_le.1 (U_small (θ := t3) (cx_bd s))
    have a5 := abs_le.1 (hh_near1 (s + θ))
    have b1 : t1 = θ + fL.disp (cw s) θ := rfl
    have b2 : t2 = t1 + fU.disp (cz s) t1 := rfl
    have b3 : t3 = t2 + fL.disp 1 t2 := rfl
    have b4 : fU.act (cx s) t3 = t3 + fU.disp (cx s) t3 := rfl
    rw [b4, abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

lemma cancel_of (Z : Flow) (hA : ∀ κ z, Z.A κ (Z.A (-κ) z) = z) {κ : ℝ}
    (h : ∀ θ, 0 < Z.re κ θ) (h' : ∀ θ, 0 < Z.re (-κ) θ) (θ : ℝ) : Z.act κ (Z.act (-κ) θ) = θ := by
  obtain ⟨r, hr, e1⟩ := Z.act_om κ (Z.act (-κ) θ) (h _)
  obtain ⟨r', hr', e2⟩ := Z.act_om (-κ) θ (h' _)
  refine lift_eq (r := r * r') (by positivity) ?_ ?_
  · rw [e1, e2, Flow.A_real, hA]; push_cast; ring
  · have a1 := abs_lt.1 (Z.disp_lt κ (Z.act (-κ) θ))
    have a2 := abs_lt.1 (Z.disp_lt (-κ) θ)
    have b1 : Z.act κ (Z.act (-κ) θ) = Z.act (-κ) θ + Z.disp κ (Z.act (-κ) θ) := rfl
    have b2 : Z.act (-κ) θ = θ + Z.disp (-κ) θ := rfl
    rw [b1, abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
lemma U_cancel {κ : ℝ} (h : |κ| < 2) (θ : ℝ) : fU.act κ (fU.act (-κ) θ) = θ :=
  cancel_of fU (fun κ z => by obtain ⟨x, y, rfl⟩ := zri z; rw [AU, AU]; push_cast; ring)
    (U_pos h) (U_pos (by rwa [abs_neg])) θ
lemma L_cancel {κ : ℝ} (h : |κ| < 2) (θ : ℝ) : fL.act κ (fL.act (-κ) θ) = θ :=
  cancel_of fL (fun κ z => by obtain ⟨x, y, rfl⟩ := zri z; rw [AL, AL]; push_cast; ring)
    (L_pos h) (L_pos (by rwa [abs_neg])) θ

lemma Hi_fact (s θ : ℝ) :
    fL.act (-cw s) (fU.act (-cz s) (fL.act (-1) (fU.act (-cx s) θ))) = hi (s + θ) - s := by
  have q1 : |cw s| < 2 := by linarith [cw_bd s]
  have q2 : |cz s| < 2 := by linarith [cz_bd s]
  have q3 : |cx s| < 2 := by linarith [cx_bd s]
  have h := H_fact s (fL.act (-cw s) (fU.act (-cz s) (fL.act (-1) (fU.act (-cx s) θ))))
  rw [L_cancel q1, U_cancel q2, L_cancel (by norm_num), U_cancel q3] at h
  rw [show s + θ = hh (s + fL.act (-cw s) (fU.act (-cz s) (fL.act (-1) (fU.act (-cx s) θ)))) by
    linarith, hi_hh]; ring
end Kop

end

/-! ## part K10 -/
section
open scoped ContDiff Topology
namespace Kop

/-- smallness of the increments of the ramp -/
lemma dη_bd : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ 4, ∀ (r : ℝ) (x : P),
    ‖iteratedFDeriv ℝ k (fun x : P => η (x.1 + r) - η x.1) x‖ ≤ C * |r| := by
  have h0 : ∀ k, ∃ C : ℝ, 1 ≤ C ∧ (1 ≤ k → ∀ x, ‖iteratedFDeriv ℝ k η x‖ ≤ C) := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨C, hC, h⟩ := redBd_raw η_smooth (isCompact_Icc (a := (0:ℝ)) (b := 1)) η_red k hk
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨1, le_rfl, fun h => absurd h hk⟩
  choose C hC h1 using h0
  let B := ∑ i ∈ Finset.range 6, C i
  have hB : ∀ i, 1 ≤ i → i ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ i η x‖ ≤ B := fun i hi h5 x =>
    (h1 i hi x).trans (Finset.single_le_sum (f := C) (fun j _ => by linarith [hC j])
      (Finset.mem_range.2 (by omega)))
  have hB1 : 1 ≤ B := (hC 0).trans (Finset.single_le_sum (f := C) (fun j _ => by linarith [hC j])
      (Finset.mem_range.2 (by omega)))
  let L₁ : ℝ × P →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ P) +
    ContinuousLinearMap.fst ℝ ℝ P
  let L₂ : ℝ × P →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ P)
  have hL : ∀ L : ℝ × P →L[ℝ] ℝ, ‖L‖ ≤ 2 → ∀ k, 1 ≤ k → k ≤ 5 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun x => η (L x)) x‖ ≤ 120 * B * 2 ^ 5 := by
    intro L hL k hk hk5 x
    refine (comp_bd (g := η) (f := L) (C := B) (D := 2) hk (cda η_smooth k _)
      L.contDiff.contDiffAt (fun i hi hik => hB i hi (by omega) _) fun i hi hik => ?_).trans ?_
    · have := aff_bd L 0 hi x
      simp only [add_zero] at this
      exact this.trans (hL.trans (le_self_pow₀ (by norm_num) (by omega)))
    · have a : (k.factorial : ℝ) ≤ 120 := by
        have := Nat.factorial_le hk5; exact_mod_cast this
      have b : (2:ℝ) ^ k ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hk5
      gcongr
  have n1 : ‖ContinuousLinearMap.fst ℝ ℝ P‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have n2 : ‖L₂‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_one₀ (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ..)
  refine ⟨2 * (120 * B * 2 ^ 5), by nlinarith, fun k hk r x => ?_⟩
  have s1 : ContDiff ℝ ∞ fun x : ℝ × P => η (L₁ x) := η_smooth.comp L₁.contDiff
  have s2 : ContDiff ℝ ∞ fun x : ℝ × P => η (L₂ x) := η_smooth.comp L₂.contDiff
  have := mv_bd (φ := fun x : ℝ × P => η (L₁ x) - η (L₂ x)) (s1.sub s2)
    (fun y => by simp [L₁, L₂]) (n := k) (s := r) (y := x) (Λ := 2 * (120 * B * 2 ^ 5)) ?_
  · simpa [L₁, L₂] using this
  · intro s' _
    rw [show (fun x : ℝ × P => η (L₁ x) - η (L₂ x)) = (fun x => η (L₁ x)) - fun x => η (L₂ x) from rfl,
      iteratedFDeriv_sub_apply (cda s1 _ _) (cda s2 _ _)]
    refine (norm_sub_le _ _).trans ?_
    have e1 := hL L₁ ((norm_add_le _ _).trans (by linarith)) (k+1) (by omega) (by omega) (s', x)
    have e2 := hL L₂ (by linarith) (k+1) (by omega) (by omega) (s', x)
    linarith

def Im (K q l : ℕ) (F : P → P) : Prop := ∃ w Ψ, (∀ n x, w n x = F x) ∧ IsStage K q l w Ψ

lemma Im.comp {K q l₁ l₂ : ℕ} {F₁ F₂ : P → P} (h₂ : Im K q l₂ F₂) (h₁ : Im K q l₁ F₁)
    (hK : 16 * (l₁ + l₂) + 16 ≤ K) : Im K q (l₁ + l₂) (F₂ ∘ F₁) := by
  obtain ⟨w₁, Ψ₁, e₁, s₁⟩ := h₁
  obtain ⟨w₂, Ψ₂, e₂, s₂⟩ := h₂
  obtain ⟨Ψ, h⟩ := comp_stage hK s₁ s₂
  exact ⟨_, Ψ, fun n x => by rw [Equiv.Perm.mul_apply, e₁, e₂]; rfl, h⟩

lemma im_V : ∃ K₀ : ℕ, ∀ K q : ℕ, K₀ ≤ K → 1 ≤ q → ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a →
    (∀ θ, a (θ + 1) = a θ) → (∀ θ, |a θ| ≤ 1) → Im K q 1 (Vf a) := by
  obtain ⟨B, hB, h1, h2⟩ := η_lip
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (2 * B)
  refine ⟨K₀, fun K q hK hq a ha ha1 hab => ?_⟩
  have hK' : 2 * B ≤ K := hK₀.trans (by exact_mod_cast hK)
  have hK1 : 1 ≤ K := by
    have : (1:ℝ) ≤ K := by linarith
    exact_mod_cast this
  obtain ⟨Ψ, h⟩ := vert_stage ha ha1 hab hB h1 h2 (c₀ := 1 / (2 * B)) (by positivity)
    (by field_simp; norm_num) hK1 hq (by rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith)
  exact ⟨_, Ψ, fun n x => rfl, h⟩

section letters
variable {K q : ℕ} (hK : 2 ≤ K) (hq : 1 ≤ q)

lemma NS (hK : 1 ≤ K) : (fun n => (N K q n : ℝ)) ∈ SP := ⟨K, q, by exact_mod_cast hK, by ext n; simp [N_def]⟩

lemma log_bd (hK : 1 ≤ K) (n : ℕ) : Real.log (N K q n) ≤ ((K:ℝ) + q) * (n + 1) := by
  have h1 : (0:ℝ) < K := by exact_mod_cast hK
  have h2 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  rw [N_def, Nat.cast_mul, Nat.cast_pow, Real.log_mul h1.ne' (by positivity), Real.log_pow]
  push_cast
  have a := Real.log_le_self h1.le
  have b := Real.log_le_self h2.le
  have c : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have d : (q:ℝ) * Real.log ((n:ℝ)+1) ≤ q * (n + 1) := by gcongr
  nlinarith

include hK hq in
/-- dilation letters, `σ = ±1` -/
lemma im_D (σ : ℝ) (hσ : |σ| ≤ 1) : ∃ Ψ, IsStage K q 1
    (fun n => D.E (fun _ => σ * (2 * Real.log (N K q n)) * 1) (fun _ => trivial)) Ψ := by
  have hK1 : 1 ≤ K := by omega
  have N1 := N_ge (q := q) hK1
  have l0 : ∀ n, 0 ≤ Real.log (N K q n) := fun n => Real.log_nonneg (N1 n)
  have cb : ∀ n, |σ * (2 * Real.log (N K q n))| ≤ 2 * Real.log (N K q n) := fun n => by
    rw [abs_mul, abs_of_nonneg (by linarith [l0 n] : 0 ≤ 2 * Real.log (N K q n))]
    exact mul_le_of_le_one_left (by linarith [l0 n]) hσ
  obtain ⟨u, hu, hu1⟩ := scP.pow (NS (q := q) hK1) 2
  obtain ⟨s, hs, hs1⟩ := scP.cmul 2 hu
  have hN2 : ∀ n, (N K q n : ℝ) ≤ (N K q n : ℝ) ^ 2 := fun n => le_self_pow₀ (N1 n) (by norm_num)
  refine D.stage hK1 hq (fun n => σ * (2 * Real.log (N K q n))) (fun _ => 1) contDiff_const
    (fun _ => rfl) (fun _ _ => trivial) hs (fun n => (cb n).trans ?_) (fun n t => ?_) ?_
  · have := Real.log_le_self (by linarith [N1 n] : (0:ℝ) ≤ N K q n)
    linarith [hs1 n, hu1 n, hN2 n]
  · have : Real.exp (2 * Real.log (N K q n)) = (N K q n : ℝ) ^ 2 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith [N1 n])]; norm_num
    refine (Real.exp_le_exp.2 (show |σ * (2 * Real.log (N K q n)) * 1| ≤ 2 * Real.log (N K q n) by
      rw [mul_one]; exact cb n)).trans ?_
    rw [this]
    have := hs1 n; have := hu1 n; nlinarith [sq_nonneg (N K q n : ℝ)]
  · obtain ⟨C, hC, h⟩ := dη_bd
    refine ⟨fun n => contDiff_const.mul ((η_smooth.comp (contDiff_fst.add contDiff_const)).sub
      (η_smooth.comp contDiff_fst)), fun k hk => ⟨2 ^ k * (2 * (K + q) * C), by positivity, fun n x => ?_⟩⟩
    refine (mul_bd (f := fun _ => σ * (2 * Real.log (N K q n)) * 1) contDiffAt_const
      (cda ((η_smooth.comp (contDiff_fst.add contDiff_const)).sub (η_smooth.comp contDiff_fst)) k x)
      (A := 2 * Real.log (N K q n)) (fun i _ => ?_) (fun i hi => h i (by omega) _ x)).trans ?_
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · simpa using cb n
      · rw [iteratedFDeriv_const_of_ne (by omega)]; simpa using l0 n
    · have hN0 : (0:ℝ) < N K q n := by linarith [N1 n]
      rw [abs_of_pos (inv_pos.2 hN0), ep, mul_assoc (2 ^ k)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := log_bd (q := q) hK1 n
      calc 2 * Real.log (N K q n) * (C * (N K q n : ℝ)⁻¹)
          ≤ 2 * (((K:ℝ) + q) * (n + 1)) * (C * (N K q n : ℝ)⁻¹) := by gcongr
        _ = _ := by rw [div_eq_mul_inv]; ring

include hK hq in
/-- tiny shears -/
lemma im_tiny (Z : GFlow) (hZ : ∀ κ, |κ| ≤ 1 → Z.Dom κ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ1 : ∀ t, φ (t + 1) = φ t) (hφ2 : ∀ t, |φ t| ≤ 2) :
    ∃ (Ψ : ℕ → Equiv.Perm P) (h : ∀ n t, Z.Dom (((N K q n : ℝ) ^ 4)⁻¹ * φ t)), IsStage K q 1 (fun n => Z.E (fun t => ((N K q n : ℝ) ^ 4)⁻¹ * φ t) (h n)) Ψ := by
  have hK1 : 1 ≤ K := by omega
  have N1 := N_ge (q := q) hK1
  have N2 : ∀ n, (2:ℝ) ≤ N K q n := fun n => by exact_mod_cast hK.trans (K_le_N n)
  have N4 : ∀ n, (2:ℝ) ≤ (N K q n : ℝ) ^ 4 := fun n =>
    (N2 n).trans (le_self_pow₀ (N1 n) (by norm_num))
  have cφ : ∀ n t, |((N K q n : ℝ) ^ 4)⁻¹ * φ t| ≤ 1 := fun n t => by
    have := N4 n
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_eq_div, div_le_one (by positivity)]
    exact (hφ2 t).trans (N4 n)
  obtain ⟨s, hs, hs1⟩ := scP.const (Real.exp 1)
  have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have := Z.stage hK1 hq (fun n => ((N K q n : ℝ) ^ 4)⁻¹) φ hφ hφ1 (fun n t => hZ _ (cφ n t)) hs
    (fun n => by
      rw [abs_of_pos (by have := N4 n; positivity)]
      exact (inv_le_one_of_one_le₀ (by linarith [N4 n])).trans (e1.trans (hs1 n)))
    (fun n t => (Real.exp_le_exp.2 (cφ n t)).trans (hs1 n)) ?_
  · obtain ⟨Ψ, h⟩ := this; exact ⟨Ψ, _, h⟩
  obtain ⟨C, hC, h⟩ := dη_bd
  obtain ⟨_, ⟨B, hB, rfl⟩, hb⟩ := (perBd hφ one_pos hφ1).unif sc1
  have sm1 : ∀ n, ContDiff ℝ ∞ (fun x : P => ((N K q n : ℝ) ^ 4)⁻¹ * φ (N K q n * x.1)) :=
    fun n => contDiff_const.mul (hφ.comp (contDiff_const.mul contDiff_fst))
  have sm2 : ∀ n, ContDiff ℝ ∞ (fun x : P => η (x.1 + (N K q n : ℝ)⁻¹) - η x.1) := fun n =>
    (η_smooth.comp (contDiff_fst.add contDiff_const)).sub (η_smooth.comp contDiff_fst)
  have b1 : ∀ n, ∀ k ≤ 4, ∀ x : P,
      ‖iteratedFDeriv ℝ k (fun x : P => ((N K q n : ℝ) ^ 4)⁻¹ * φ (N K q n * x.1)) x‖ ≤ 24 * B := by
    intro n k hk x
    have hN0 : (0:ℝ) < N K q n := by linarith [N1 n]
    have e : (fun x : P => ((N K q n : ℝ) ^ 4)⁻¹ * φ (N K q n * x.1)) =
        ((N K q n : ℝ) ^ 4)⁻¹ • fun x : P => φ (N K q n * x.1) := rfl
    have sm3 : ContDiff ℝ ∞ (fun x : P => φ (N K q n * x.1)) :=
      hφ.comp (contDiff_const.mul contDiff_fst)
    rw [e, iteratedFDeriv_const_smul_apply (cda sm3 k x), norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · have h3 := hb 0 (by omega) 0 (N K q n * x.1)
      rw [norm_iteratedFDeriv_zero] at h3 ⊢
      nlinarith [N4 n]
    · let L : P →L[ℝ] ℝ := (N K q n : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
      have hL : ‖L‖ ≤ N K q n := by
        rw [norm_smul, Real.norm_of_nonneg hN0.le]
        exact mul_le_of_le_one_right hN0.le (ContinuousLinearMap.norm_fst_le ..)
      have := comp_bd (g := φ) (f := L) (C := B) (D := N K q n) (x := x) h0 (cda hφ k _)
        L.contDiff.contDiffAt (fun i _ hi => hb i (by omega) 0 _) fun i hi hik => by
          have := aff_bd L 0 hi x
          simp only [add_zero] at this
          exact this.trans (hL.trans (le_self_pow₀ (N1 n) (by omega)))
      refine (show _ ≤ _ from this).trans ?_
      have a : (k.factorial : ℝ) ≤ 24 := by
        have := Nat.factorial_le hk; exact_mod_cast this
      have b : (N K q n : ℝ) ^ k ≤ (N K q n : ℝ) ^ 4 := pow_le_pow_right₀ (N1 n) hk
      calc _ ≤ 24 * B * (N K q n : ℝ) ^ 4 := by gcongr
        _ = _ := by ring
  refine ⟨fun n => (sm1 n).mul (sm2 n), fun k hk => ⟨2 ^ k * (24 * B * C), by positivity, fun n x => ?_⟩⟩
  refine (mul_bd (cda (sm1 n) k x) (cda (sm2 n) k x) (fun i hi => b1 n i (by omega) x)
    (fun i hi => h i (by omega) _ x)).trans ?_
  have hN0 : (0:ℝ) < N K q n := by linarith [N1 n]
  rw [abs_of_pos (inv_pos.2 hN0), mul_assoc (2 ^ k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := inv_le_ep (q := q) hK1 n
  calc 24 * B * (C * (N K q n : ℝ)⁻¹) ≤ 24 * B * (C * ep K q n) := by gcongr
    _ = _ := by ring

include hK hq in
lemma im_U (hK' : 64 ≤ K) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ t, φ (t + 1) = φ t)
    (hφ2 : ∀ t, |φ t| < 2) : Im K q 3 (fun x => (x.1, fU.act (φ x.1) x.2)) := by
  obtain ⟨Ψ₁, s₁⟩ := im_D hK hq (-1) (by simp)
  obtain ⟨Ψ₂, h, s₂⟩ := im_tiny hK hq U (fun _ h => h) hφ hφ1 fun t => (hφ2 t).le
  obtain ⟨Ψ₃, s₃⟩ := im_D hK hq 1 (by simp)
  obtain ⟨Ψ, s⟩ := comp_stage (by omega) s₁ s₂
  obtain ⟨Ψ', s'⟩ := comp_stage (by omega) s s₃
  refine ⟨_, Ψ', fun n x => ?_, s'⟩
  have N1 : (1:ℝ) ≤ N K q n := N_ge (by omega) n
  have l0 : 0 ≤ Real.log (N K q n) := Real.log_nonneg N1
  have := amp_U (κ := 2 * Real.log (N K q n)) (by linarith) (hφ2 x.1) x.2
  have e : Real.exp (-(2 * (2 * Real.log (N K q n)))) = ((N K q n : ℝ) ^ 4)⁻¹ := by
    rw [Real.exp_neg, show 2 * (2 * Real.log (N K q n)) = Real.log (N K q n) * 4 by ring,
      Real.exp_mul, Real.exp_log (by linarith)]; norm_num
  rw [e] at this
  refine Prod.ext rfl (Eq.trans ?_ this)
  change fD.act (1 * (2 * Real.log (N K q n)) * 1) (fU.act _
    (fD.act ((-1) * (2 * Real.log (N K q n)) * 1) x.2)) = _
  rw [show (1:ℝ) * (2 * Real.log (N K q n)) * 1 = (2 * Real.log (N K q n)) by ring,
    show ((-1):ℝ) * (2 * Real.log (N K q n)) * 1 = -(2 * Real.log (N K q n)) by ring]
  rfl

include hK hq in
lemma im_L (hK' : 64 ≤ K) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ t, φ (t + 1) = φ t)
    (hφ2 : ∀ t, |φ t| < 2) : Im K q 3 (fun x => (x.1, fL.act (φ x.1) x.2)) := by
  obtain ⟨Ψ₁, s₁⟩ := im_D hK hq 1 (by simp)
  obtain ⟨Ψ₂, h, s₂⟩ := im_tiny hK hq L (fun _ h => h) hφ hφ1 fun t => (hφ2 t).le
  obtain ⟨Ψ₃, s₃⟩ := im_D hK hq (-1) (by simp)
  obtain ⟨Ψ, s⟩ := comp_stage (by omega) s₁ s₂
  obtain ⟨Ψ', s'⟩ := comp_stage (by omega) s s₃
  refine ⟨_, Ψ', fun n x => ?_, s'⟩
  have N1 : (1:ℝ) ≤ N K q n := N_ge (by omega) n
  have l0 : 0 ≤ Real.log (N K q n) := Real.log_nonneg N1
  have := amp_L (κ := 2 * Real.log (N K q n)) (by linarith) (hφ2 x.1) x.2
  have e : Real.exp (-(2 * (2 * Real.log (N K q n)))) = ((N K q n : ℝ) ^ 4)⁻¹ := by
    rw [Real.exp_neg, show 2 * (2 * Real.log (N K q n)) = Real.log (N K q n) * 4 by ring,
      Real.exp_mul, Real.exp_log (by linarith)]; norm_num
  rw [e] at this
  refine Prod.ext rfl (Eq.trans ?_ this)
  change fD.act ((-1) * (2 * Real.log (N K q n)) * 1) (fL.act _
    (fD.act (1 * (2 * Real.log (N K q n)) * 1) x.2)) = _
  rw [show ((-1):ℝ) * (2 * Real.log (N K q n)) * 1 = -(2 * Real.log (N K q n)) by ring,
    show (1:ℝ) * (2 * Real.log (N K q n)) * 1 = (2 * Real.log (N K q n)) by ring]
  rfl

lemma dd_smooth : ContDiff ℝ ∞ dd :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
lemma bb_smooth : ContDiff ℝ ∞ bb :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
lemma ddi_smooth : ContDiff ℝ ∞ fun s => (dd s)⁻¹ :=
  dd_smooth.inv fun s => by have := (dd_bd s).1; linarith
lemma cx_smooth : ContDiff ℝ ∞ cx := ((bb_smooth.add contDiff_const).mul ddi_smooth).sub contDiff_const
lemma cz_smooth : ContDiff ℝ ∞ cz := dd_smooth.sub contDiff_const
lemma cw_smooth : ContDiff ℝ ∞ cw := (bb_smooth.sub contDiff_const).mul ddi_smooth
lemma dd_per (s : ℝ) : dd (s + 1) = dd s := by
  rw [dd, dd, mul_add, mul_one, Real.cos_add_two_pi]
lemma bb_per (s : ℝ) : bb (s + 1) = bb s := by
  rw [bb, bb, mul_add, mul_one, Real.sin_add_two_pi]

include hK hq in
lemma im_H (hK' : 256 ≤ K) : Im K q 12 Hf := by
  have h1 := im_L hK hq (by omega) cw_smooth (fun t => by simp only [cw, dd_per, bb_per])
    fun t => by linarith [cw_bd t]
  have h2 := im_U hK hq (by omega) cz_smooth (fun t => by simp only [cz, dd_per])
    fun t => by linarith [cz_bd t]
  have h3 := im_L hK hq (by omega) (φ := fun _ => 1) contDiff_const (fun t => rfl)
    fun t => by norm_num
  have h4 := im_U hK hq (by omega) cx_smooth (fun t => by simp only [cx, dd_per, bb_per])
    fun t => by linarith [cx_bd t]
  have := h4.comp (h3.comp (h2.comp h1 (by omega)) (by omega)) (by omega)
  refine (iff_of_eq ?_).1 this
  congr 1; ext1 x
  simp only [Function.comp, H_fact, Hf]

include hK hq in
lemma im_Hi (hK' : 256 ≤ K) : Im K q 12 Hi := by
  have h1 := im_U hK hq (by omega) cx_smooth.neg (fun t => by simp only [cx, dd_per, bb_per])
    fun t => by rw [abs_neg]; linarith [cx_bd t]
  have h2 := im_L hK hq (by omega) (φ := fun _ => -1) contDiff_const (fun t => rfl)
    fun t => by norm_num
  have h3 := im_U hK hq (by omega) cz_smooth.neg (fun t => by simp only [cz, dd_per])
    fun t => by rw [abs_neg]; linarith [cz_bd t]
  have h4 := im_L hK hq (by omega) cw_smooth.neg (fun t => by simp only [cw, dd_per, bb_per])
    fun t => by rw [abs_neg]; linarith [cw_bd t]
  have := h4.comp (h3.comp (h2.comp h1 (by omega)) (by omega)) (by omega)
  refine (iff_of_eq ?_).1 this
  congr 1; ext1 x
  simp only [Function.comp, Hi_fact, Hi]
end letters

/-! ### charts -/
noncomputable def st1 (c : ℝ) : ℝ := Real.smoothTransition (200 * (1 + c) - 1)
/-- denominators `1 + c`, modified near `c = -1` -/
noncomputable def mm (c : ℝ) : ℝ := (1 + c) * st1 c + (1 - st1 c)
/-- a periodic function equal to `θ` mod 1 on most of the circle -/
noncomputable def ang (θ : ℝ) : ℝ :=
  Real.arctan (Real.sin (2 * Real.pi * θ) * (mm (Real.cos (2 * Real.pi * θ)))⁻¹) * Real.pi⁻¹

lemma mm_pos {c : ℝ} (hc : -1 ≤ c) : 0 < mm c := by
  have h1 := Real.smoothTransition.nonneg (200 * (1 + c) - 1)
  have h2 := Real.smoothTransition.le_one (200 * (1 + c) - 1)
  unfold mm st1
  rcases eq_or_lt_of_le hc with h | h
  · rw [← h, Real.smoothTransition.zero_of_nonpos (by norm_num)]; norm_num
  · rcases eq_or_lt_of_le h2 with h3 | h3
    · rw [h3]; linarith
    · have := mul_nonneg (by linarith : 0 ≤ 1 + c) h1; linarith

lemma ang_smooth : ContDiff ℝ ∞ ang := by
  have hc : ContDiff ℝ ∞ fun θ : ℝ => Real.cos (2 * Real.pi * θ) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hs : ContDiff ℝ ∞ fun θ : ℝ => Real.sin (2 * Real.pi * θ) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have h1 : ContDiff ℝ ∞ st1 := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_const.add contDiff_id)).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ mm := ((contDiff_const.add contDiff_id).mul h1).add (contDiff_const.sub h1)
  exact (Real.contDiff_arctan.comp (hs.mul ((h2.comp hc).inv fun θ =>
    (mm_pos (Real.neg_one_le_cos _)).ne'))).mul contDiff_const

lemma ang_per (θ : ℝ) : ang (θ + 1) = ang θ := by
  simp only [ang, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma ang_lt (θ : ℝ) : |ang θ| < 1 / 2 := by
  have h1 := Real.arctan_lt_pi_div_two (Real.sin (2 * Real.pi * θ) * (mm (Real.cos (2 * Real.pi * θ)))⁻¹)
  have h2 := Real.neg_pi_div_two_lt_arctan
    (Real.sin (2 * Real.pi * θ) * (mm (Real.cos (2 * Real.pi * θ)))⁻¹)
  have hp := Real.pi_pos
  rw [ang, ← div_eq_mul_inv, abs_lt]
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

lemma ang_eq {x : ℝ} (hx : |x| ≤ 9 / 20) : ang x = x := by
  have hp := Real.pi_pos
  have h0 := abs_le.1 hx
  have hc : -(99/100) ≤ Real.cos (2 * Real.pi * x) := by
    have h1 : Real.cos (Real.pi - Real.pi / 10) ≤ Real.cos (2 * Real.pi * |x|) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
      nlinarith
    rw [Real.cos_pi_sub] at h1
    have h2 : Real.cos (2 * Real.pi * |x|) = Real.cos (2 * Real.pi * x) := by
      rw [← Real.cos_abs (2 * Real.pi * x), abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h3 : Real.cos (Real.pi / 10) ^ 2 = 1 / 2 + Real.cos (Real.pi / 5) / 2 := by
      rw [Real.cos_sq]; congr 3; ring
    rw [Real.cos_pi_div_five] at h3
    have h5 : √5 ≤ 2.24 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h4 : Real.cos (Real.pi / 10) ≤ 99 / 100 := by
      by_contra! h; nlinarith
    linarith
  have h1 : mm (Real.cos (2 * Real.pi * x)) = 1 + Real.cos (2 * Real.pi * x) := by
    rw [mm, st1, Real.smoothTransition.one_of_one_le (by linarith)]; ring
  have hcos : 0 < Real.cos (Real.pi * x) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have h2 : Real.sin (2 * Real.pi * x) * (1 + Real.cos (2 * Real.pi * x))⁻¹ = Real.tan (Real.pi * x) := by
    rw [mul_assoc, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]; field_simp; ring
  rw [ang, h1, h2, Real.arctan_tan (by nlinarith) (by nlinarith)]; field_simp

lemma ang_chart {ϑ : ℝ} (h : -(4/5) ≤ Real.cos (2 * Real.pi * ϑ)) :
    ∃ k : ℤ, ∀ t, |t - ϑ| ≤ 1 / 20 → ang t = t - k := by
  have hp := Real.pi_pos
  refine ⟨round ϑ, fun t ht => ?_⟩
  have h1 : |ϑ - round ϑ| ≤ 2 / 5 := by
    by_contra! hh
    have h2 := abs_sub_round ϑ
    have h3 : Real.cos (2 * Real.pi * ϑ) = Real.cos (2 * Real.pi * |ϑ - round ϑ|) := by
      rw [← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_mul, Real.cos_abs,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_sub,
        show 2 * Real.pi * (round ϑ : ℝ) = (round ϑ : ℤ) * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi]
    have h4 : Real.cos (2 * Real.pi * |ϑ - round ϑ|) ≤ Real.cos (Real.pi - Real.pi / 5) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith) (by nlinarith)
    rw [Real.cos_pi_sub, Real.cos_pi_div_five] at h4
    have h5 : 2.23 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h2 : ang t = ang (t - round ϑ) := by
    have : Function.Periodic ang 1 := ang_per
    have := this.sub_zsmul_eq (round ϑ) (x := t)
    simpa using this.symm
  rw [h2, ang_eq]
  have := abs_le.1 h1; have := abs_le.1 ht
  rw [abs_le]; constructor <;> linarith

noncomputable def a₁ (θ : ℝ) : ℝ :=
  1 / 2 * Real.smoothTransition (Real.cos (2 * Real.pi * θ) + 1 / 2)
noncomputable def a₂ (θ : ℝ) : ℝ := 1 / 2 - a₁ θ
noncomputable def b₂ (θ : ℝ) : ℝ := ang (θ + 1 / 2) + 1 / 2

lemma chart1 (ϑ : ℝ) (h : a₁ ϑ ≠ 0) : ∃ k : ℤ, ∀ t, |t - ϑ| ≤ 1 / 20 → ang t = t - k := by
  apply ang_chart
  by_contra! hh
  exact h (by rw [a₁, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero])
lemma chart2 (ϑ : ℝ) (h : a₂ ϑ ≠ 0) : ∃ k : ℤ, ∀ t, |t - ϑ| ≤ 1 / 20 → b₂ t = t - k := by
  have : -(4/5) ≤ Real.cos (2 * Real.pi * (ϑ + 1 / 2)) := by
    rw [show 2 * Real.pi * (ϑ + 1 / 2) = 2 * Real.pi * ϑ + Real.pi by ring, Real.cos_add_pi]
    by_contra! hh
    exact h (by rw [a₂, a₁, Real.smoothTransition.one_of_one_le (by linarith)]; norm_num)
  obtain ⟨k, hk⟩ := ang_chart this
  refine ⟨k - 1, fun t ht => ?_⟩
  rw [b₂, hk _ (by convert ht using 2; ring)]; push_cast; ring

lemma a₁_smooth : ContDiff ℝ ∞ a₁ := contDiff_const.mul (Real.smoothTransition.contDiff.comp
  ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add contDiff_const))
lemma a₁_per (θ : ℝ) : a₁ (θ + 1) = a₁ θ := by
  simp only [a₁, mul_add, mul_one, Real.cos_add_two_pi]
lemma a₁_bd (θ : ℝ) : 0 ≤ a₁ θ ∧ a₁ θ ≤ 1 / 2 := by
  have h1 := Real.smoothTransition.nonneg (Real.cos (2 * Real.pi * θ) + 1 / 2)
  have h2 := Real.smoothTransition.le_one (Real.cos (2 * Real.pi * θ) + 1 / 2)
  unfold a₁; constructor <;> linarith

/-- the contraction of the torus -/
noncomputable def RR (x : P) : P := (fD.act (2 * κ₀) x.1, x.2 + (fD.act (2 * κ₀) x.1 - x.1))

/-- **The contraction can be realised by an almost flat stage.** -/
theorem stage_RR : ∃ K₀ : ℕ, ∀ K q : ℕ, K₀ ≤ K → 1 ≤ q → Im K q 55 RR := by
  obtain ⟨K₀, h⟩ := im_V
  refine ⟨K₀ + 1000, fun K q hK hq => ?_⟩
  have hV := h K q (by omega) hq
  have hH := im_H (K := K) (q := q) (by omega) hq (by omega)
  have hHi := im_Hi (K := K) (q := q) (by omega) hq (by omega)
  have ch : ∀ b a : ℝ → ℝ, ContDiff ℝ ∞ b → ContDiff ℝ ∞ a → (∀ t, b (t + 1) = b t) →
      (∀ t, a (t + 1) = a t) → (∀ t, |b t| ≤ 1) → (∀ t, |a t| ≤ 1) → Im K q 27 (CH b a) := by
    intro b a hb ha hb1 ha1 hb2 ha2
    exact (hV b hb hb1 hb2).comp (hHi.comp ((hV a ha ha1 ha2).comp (hH.comp
      (hV (fun t => -b t) hb.neg (fun t => by rw [hb1]) (fun t => by rw [abs_neg]; exact hb2 t))
      (by omega)) (by omega)) (by omega)) (by omega)
  have c1 := ch ang a₁ ang_smooth a₁_smooth ang_per a₁_per (fun t => by linarith [ang_lt t])
    (fun t => by rw [abs_le]; constructor <;> linarith [(a₁_bd t).1, (a₁_bd t).2])
  have c2 := ch b₂ a₂ ((ang_smooth.comp (contDiff_id.add contDiff_const)).add contDiff_const)
    (contDiff_const.sub a₁_smooth) (fun t => by
      rw [b₂, b₂, show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring, ang_per])
    (fun t => by rw [a₂, a₂, a₁_per])
    (fun t => by
      have := abs_lt.1 (ang_lt (t + 1 / 2))
      rw [b₂, abs_le]; constructor <;> linarith [this.1, this.2])
    (fun t => by rw [a₂, abs_le]; constructor <;> linarith [(a₁_bd t).1, (a₁_bd t).2])
  have c3 := hV (fun _ => -1/2) contDiff_const (fun _ => rfl) (fun _ => by norm_num [abs_div])
  have := c3.comp (c2.comp c1 (by omega)) (by omega)
  refine (iff_of_eq ?_).1 this
  congr 1; ext1 x
  exact word_eq chart1 chart2 (fun ϑ => by rw [a₂]; ring) x
end Kop

end

/-! ## part K11 -/
section
open scoped ContDiff Topology
namespace Kop

/-! ### gluing -/
section glue
variable (m : ℕ → ℝ) (W : ℝ)
/-- the region where the k-th local map is used -/
def Reg (k : ℕ) (x : P) : Prop := (∀ j < k, m j - W ≤ x.1) ∧ x.1 ≤ m k + W
variable {m W} (hW : 0 < W) (hm : ∀ k, m k + 2 * W < m (k + 1)) (hu : ∀ t, ∃ k, t < m k)

include hW hm in
lemma m_mono : StrictMono m := strictMono_nat_of_lt_succ fun k => by linarith [hm k]

open Classical in
noncomputable def idx (hu : ∀ t, ∃ k, t < m k) (t : ℝ) : ℕ := Nat.find (hu t)

include hW hm in
lemma idx_reg (x y : P) (h : |y.1 - x.1| ≤ W) : Reg m W (idx hu x.1) y := by
  classical
  have h1 := abs_le.1 h
  have h2 : x.1 < m (idx hu x.1) := Nat.find_spec (hu x.1)
  refine ⟨fun j hj => ?_, by linarith⟩
  have := not_lt.1 (Nat.find_min (hu x.1) hj)
  linarith

include hW hm in
lemma glue_eq {L : ℕ → P → P} (hL : ∀ k x, |x.1 - m k| ≤ W → L k x = L (k + 1) x) {k : ℕ} {x : P}
    (h : Reg m W k x) : L (idx hu x.1) x = L k x := by
  classical
  set i := idx hu x.1 with hi
  have h2 : x.1 < m i := Nat.find_spec (hu x.1)
  have mono := (m_mono hW hm).monotone
  rcases lt_trichotomy i k with hik | hik | hik
  · have h3 := h.1 i hik
    have e : L i x = L (i + 1) x := hL i x (by rw [abs_le]; constructor <;> linarith)
    rcases Nat.lt_or_ge (i + 1) k with h4 | h4
    · have := h.1 (i + 1) h4; have := hm i; linarith
    · rw [e]; congr 1; omega
  · rw [hik]
  · have h3 : ∀ j < i, m j ≤ x.1 := fun j hj => not_lt.1 (Nat.find_min (hu x.1) hj)
    have h4 := h3 k hik
    have h5 := h.2
    rcases Nat.lt_or_ge (k + 1) i with h6 | h6
    · have := h3 (k + 1) h6; have := hm k; linarith
    · rw [hL k x (by rw [abs_le]; constructor <;> linarith)]; congr 1; omega

include hW hm hu in
lemma glue (L : ℕ → Equiv.Perm P) (hd : ∀ k x, |(L k x).1 - x.1| ≤ W)
    (hL : ∀ k x, |x.1 - m k| ≤ 2 * W → L k x = L (k + 1) x) :
    ∃ G : Equiv.Perm P, ∀ k x, Reg m W k x → G x = L k x ∧ G⁻¹ x = (L k)⁻¹ x := by
  have hd' : ∀ k x, |((L k)⁻¹ x).1 - x.1| ≤ W := fun k x => by
    have := hd k ((L k)⁻¹ x); rw [pinv] at this; rwa [abs_sub_comm]
  have hL1 : ∀ k x, |x.1 - m k| ≤ W → L k x = L (k + 1) x := fun k x h => hL k x (by linarith)
  have hL2 : ∀ k x, |x.1 - m k| ≤ W → (L k)⁻¹ x = (L (k + 1))⁻¹ x := fun k x h => by
    symm
    rw [Equiv.Perm.inv_eq_iff_eq, ← hL, pinv]
    have := abs_le.1 (hd' k x); have := abs_le.1 h
    rw [abs_le]; constructor <;> linarith
  have e1 := fun k x (h : Reg m W k x) => glue_eq hW hm hu (L := fun k => L k) hL1 h
  have e2 := fun k x (h : Reg m W k x) => glue_eq hW hm hu (L := fun k => ⇑(L k)⁻¹) hL2 h
  refine ⟨⟨fun x => L (idx hu x.1) x, fun x => (L (idx hu x.1))⁻¹ x, fun x => ?_, fun x => ?_⟩, ?_⟩
  · beta_reduce; rw [e2 _ _ (idx_reg hW hm hu x _ (hd _ x))]; exact (L _).symm_apply_apply x
  · beta_reduce; rw [e1 _ _ (idx_reg hW hm hu x _ (hd' _ x)), pinv]
  · intro k x h; exact ⟨e1 k x h, e2 k x h⟩
end glue

/-! ### the slow motion -/
noncomputable def r₀ : ℝ := (10 / 11) ^ 4
noncomputable def Gf (c : ℝ) (x : P) : P := (fU.act (-c) x.1, x.2 + (fU.act (-c) x.1 - x.1))

lemma Gf_inv {c : ℝ} (h : |c| ≤ 1) (x : P) : Gf (-c) (Gf c x) = x := by
  have := U_cancel (κ := c) (by linarith) x.1
  simp only [Gf, neg_neg, this]; ext <;> simp; ring
noncomputable def GG (c : ℝ) (h : |c| ≤ 1) : Equiv.Perm P where
  toFun := Gf c
  invFun := Gf (-c)
  left_inv := Gf_inv h
  right_inv x := by simpa using Gf_inv (c := -c) (by rwa [abs_neg]) x

lemma exp4 : Real.exp (-(2 * (-(2 * κ₀)))) = r₀ := by
  rw [show -(2 * (-(2 * κ₀))) = κ₀ * 4 by ring, Real.exp_mul, exp_κ₀, r₀]; norm_num

lemma RR_Gf {c : ℝ} (h : |c| ≤ 1) (x : P) : RR (Gf c x) = Gf (r₀ * c) (RR x) := by
  have hneg : (0:ℝ) ≤ -(2 * κ₀) := by
    have : κ₀ ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have key := amp_U (κ := -(2 * κ₀)) (c := -c) hneg (by rw [abs_neg]; linarith) x.1
  rw [exp4, neg_neg] at key
  have k2 : fU.act (r₀ * -c) (fD.act (2 * κ₀) x.1) = fD.act (2 * κ₀) (fU.act (-c) x.1) := by
    rw [← key]; exact (D.cancel (κ := 2 * κ₀) trivial _).symm
  simp only [RR, Gf]
  rw [← k2, mul_neg]
  ext <;> simp; ring

lemma r₀_pos : 0 < r₀ := by unfold r₀; positivity
lemma r₀_lt : r₀ < 1 := by unfold r₀; norm_num
lemma cn_le (n : ℕ) : |r₀ ^ n| ≤ 1 := by
  rw [abs_of_pos (pow_pos r₀_pos n)]; exact pow_le_one₀ r₀_pos.le r₀_lt.le

lemma Gf_disp (c : ℝ) (x : P) : |(Gf c x).1 - x.1| ≤ 1 := by
  have := fU.disp_lt (-c) x.1
  simp only [Gf, Flow.act, add_sub_cancel_left]; linarith

lemma Gf_T (c : ℝ) (x : P) : Gf c (T x) = T (Gf c x) := by
  have := fU.act_add_one (-c) x.1
  simp only [Gf, T_apply, this]; ext <;> simp
lemma Gf_Z (c : ℝ) (x : P) : Gf c (x + (0, 1)) = Gf c x + (0, 1) := by
  simp only [Gf]; ext <;> simp; ring

/-- the family in the parameter `σ`, `c = sin σ` -/
lemma Gf_bd : Bd S1 (fun (_:ℕ) (y : ℝ × P) => Gf (Real.sin y.1) y.2) := by
  have i1 := Bd.fst sc1 (Bd.id sc1 (E := ℝ × P))
  have i2 := Bd.snd sc1 (Bd.id sc1 (E := ℝ × P))
  have h1 : Bd0 S1 (fun (_:ℕ) (x : P) => -1 * Real.sin (1 * x.1)) :=
    (Bd0.const sc1 _).mul sc1 ((bd_sin 1 one_pos).comp sc1 (Bd.fst sc1 (Bd.id sc1)))
  have hs : ∀ (n : ℕ) (x : P), |-1 * Real.sin (1 * x.1)| ≤ 1 := fun n x => by
    simpa using Real.abs_sin_le_one x.1
  have h2 := fU.disp_bd sc1 h1.1 (s := fun _ => Real.exp 1) ⟨_, Real.one_le_exp zero_le_one, rfl⟩
    (fun n x => Real.exp_le_exp.2 (hs n x)) (fun n x => hs n x)
  have h3 := h2.comp sc1 (i1.pair sc1 (Bd.fst sc1 i2))
  have := ((Bd.fst sc1 i2).add sc1 h3).pair sc1 ((Bd.snd sc1 i2).add sc1 h3)
  refine (iff_of_eq ?_).1 this
  congr 1; ext n y
  · simp [Gf, Flow.act]
  · simp [Gf, Flow.act]

lemma poly_exp (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ((n:ℝ) + 1) ^ m * r₀ ^ n ≤ B := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one m (r := r₀)
    (by rw [abs_of_pos r₀_pos]; exact r₀_lt)
  obtain ⟨B, hB⟩ := h.bddAbove_range
  have hB0 : ∀ n : ℕ, (n:ℝ) ^ m * r₀ ^ n ≤ B := fun n => hB ⟨n, rfl⟩
  have hr := r₀_pos
  refine ⟨|B| / r₀, by positivity, fun n => ?_⟩
  rw [le_div_iff₀ r₀_pos]
  have := hB0 (n + 1)
  push_cast at this
  calc _ = ((n:ℝ) + 1) ^ m * r₀ ^ (n+1) := by ring
    _ ≤ |B| := this.trans (le_abs_self B)

/-- the conjugated slow motion is tiny in the block variable -/
theorem slow_small {K q l : ℕ} (hK : 1 ≤ K) {w Ψ : ℕ → Equiv.Perm P} (h : IsStage K q l w Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 2, ∀ n x, ‖iteratedFDeriv ℝ k
      (scl (N K q n) (fun y => Ψ n (Gf (r₀ ^ n) ((Ψ n)⁻¹ y)))) x‖ ≤ C * ep K q n := by
  let Λ : ℕ → ℝ × P → P := fun n y => Ψ n (Gf (Real.sin y.1) ((Ψ n)⁻¹ y.2))
  have i1 := Bd.fst scP (Bd.id scP (E := ℝ × P))
  have i2 := Bd.snd scP (Bd.id scP (E := ℝ × P))
  have hΛ : Bd SP Λ := h.h1.comp scP ((Gf_bd.mono scP).comp scP (i1.pair scP (h.h2.comp scP i2)))
  let φ : ℕ → ℝ × P → P := fun n y => Λ n y - y.2
  have hφ : Bd SP φ := by
    have := hΛ.add scP (Bd.affine scP (fun _ => -ContinuousLinearMap.snd ℝ ℝ P) (fun _ => 0) 1
      fun _ => by rw [norm_neg]; exact ContinuousLinearMap.norm_snd_le ..)
    refine (iff_of_eq ?_).1 this
    congr 1; ext1 n; ext1 y; simp [φ, sub_eq_add_neg]
  have h0 : ∀ n y, φ n (0, y) = 0 := fun n y => by
    have : Gf 0 ((Ψ n)⁻¹ y) = (Ψ n)⁻¹ y := by
      have := U.act_zero ((Ψ n)⁻¹ y).1
      have : fU.act 0 ((Ψ n)⁻¹ y).1 = ((Ψ n)⁻¹ y).1 := this
      simp only [Gf, neg_zero, this]; ext <;> simp
    simp only [φ, Λ, Real.sin_zero, this, pinv, sub_self]
  obtain ⟨_, ⟨A, m, hA, rfl⟩, hs⟩ := hφ.unif scP
  let σ : ℕ → ℝ := fun n => Real.arcsin (r₀ ^ n)
  have rn : ∀ n, 0 < r₀ ^ n := fun n => pow_pos r₀_pos n
  have rn1 : ∀ n, r₀ ^ n ≤ 1 := fun n => pow_le_one₀ r₀_pos.le r₀_lt.le
  have hσ : ∀ n, Real.sin (σ n) = r₀ ^ n := fun n =>
    Real.sin_arcsin (by linarith [rn n]) (rn1 n)
  have hσ1 : ∀ n, |σ n| ≤ 2 * r₀ ^ n := fun n => by
    have a := Real.arcsin_nonneg.2 (rn n).le
    have b := Real.mul_le_sin a (Real.arcsin_le_pi_div_two _)
    rw [show Real.sin (Real.arcsin (r₀ ^ n)) = r₀ ^ n from hσ n] at b
    rw [abs_of_nonneg a]
    have hp := Real.pi_pos
    have hp4 := Real.pi_le_four
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at b
    nlinarith [rn n]
  -- derivatives of the displacement
  have hd : ∀ k ≤ 2, ∀ n x, ‖iteratedFDeriv ℝ k (fun y => φ n (σ n, y)) x‖ ≤
      A * ((n:ℝ) + 1) ^ m * (2 * r₀ ^ n) := fun k hk n x => by
    refine (mv_bd (hφ.1 n) (h0 n) (Λ := A * ((n:ℝ) + 1) ^ m)
      (fun s' _ => hs (k + 1) (by omega) (by omega) n _)).trans ?_
    exact mul_le_mul_of_nonneg_left (hσ1 n) (by positivity)
  obtain ⟨B, hB, hB1⟩ := poly_exp (m + 3 * q)
  have hK0 : (1:ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨4 * A * K ^ 3 * B, by positivity, fun k hk n x => ?_⟩
  have N1 := N_ge (q := q) hK n
  have N0 : (0:ℝ) < N K q n := by linarith
  -- scaling
  let L : P →L[ℝ] P := ((N K q n : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L' : P →L[ℝ] P := ((N K q n : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have nL : ∀ r : ℝ, 0 ≤ r → ∀ s : ℝ, r ≤ s → 1 ≤ s → ‖(r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ s := fun r hr s hs hs1 => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [smul_apply, ContinuousLinearMap.coe_fst', norm_smul]
      rw [Real.norm_of_nonneg hr]
      exact mul_le_mul hs (norm_fst_le x) (norm_nonneg _) (by linarith)
    · simp only [ContinuousLinearMap.coe_snd']
      exact (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) hs1)
  have hL : ‖L‖ ≤ N K q n := nL _ N0.le _ le_rfl N1
  have hL' : ‖L'‖ ≤ 1 := nL _ (inv_pos.2 N0).le _ (inv_le_one_of_one_le₀ N1) le_rfl
  have e : scl (N K q n) (fun y => Ψ n (Gf (r₀ ^ n) ((Ψ n)⁻¹ y))) =
      fun x => L' (((fun y => φ n (σ n, y)) ∘ L) x) := by
    ext x
    · simp [scl, φ, Λ, L, L', hσ]; ring
    · simp [scl, φ, Λ, L, L', hσ]
  have sm : ContDiff ℝ ∞ (fun y => φ n (σ n, y)) := (hφ.1 n).comp (contDiff_const.prodMk contDiff_id)
  have b1 : ‖iteratedFDeriv ℝ k ((fun y => φ n (σ n, y)) ∘ L) x‖ ≤
      2 * (A * ((n:ℝ) + 1) ^ m * (2 * r₀ ^ n)) * (N K q n : ℝ) ^ 2 := by
    have hP : 0 ≤ A * ((n:ℝ) + 1) ^ m * (2 * r₀ ^ n) := by have := rn n; positivity
    have hN2 : (1:ℝ) ≤ (N K q n : ℝ) ^ 2 := one_le_pow₀ N1
    rcases Nat.eq_zero_or_pos k with rfl | h0k
    · have := hd 0 (by omega) n (L x)
      rw [norm_iteratedFDeriv_zero] at this ⊢
      refine (show _ ≤ _ from this).trans ?_
      nlinarith
    · refine (comp_bd (D := (N K q n : ℝ)) h0k (cda sm k _) L.contDiff.contDiffAt (fun i _ hi => hd i (by omega) n _)
        fun i hi hik => ?_).trans ?_
      · have := aff_bd L 0 hi x
        simp only [add_zero] at this
        exact this.trans (hL.trans (le_self_pow₀ N1 (by omega)))
      · have a : (k.factorial : ℝ) ≤ 2 := by
          have := Nat.factorial_le hk; exact_mod_cast this
        have b : (N K q n : ℝ) ^ k ≤ (N K q n : ℝ) ^ 2 := pow_le_pow_right₀ N1 hk
        gcongr
  rw [e]
  refine (clm_left_bd L' ((sm.comp L.contDiff).contDiffAt.of_le (by exact_mod_cast le_top))).trans ?_
  refine (mul_le_mul hL' b1 (norm_nonneg _) zero_le_one).trans ?_
  have c1 := hB1 n
  have c2 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have c3 : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  rw [ep, ← mul_div_assoc, le_div_iff₀ N0]
  have c4 : (N K q n : ℝ) ^ 3 = K ^ 3 * ((n:ℝ) + 1) ^ (3 * q) := by
    simp only [N_def]; push_cast; ring
  calc _ = 4 * A * (((n:ℝ) + 1) ^ m * r₀ ^ n * (N K q n : ℝ) ^ 3) := by ring
    _ = 4 * A * K ^ 3 * (((n:ℝ) + 1) ^ (m + 3 * q) * r₀ ^ n) := by rw [c4]; ring
    _ ≤ 4 * A * K ^ 3 * B := by gcongr
    _ ≤ 4 * A * K ^ 3 * B * ((n:ℝ) + 1) := le_mul_of_one_le_right (by positivity) c3
end Kop

end

/-! ## part K12 -/
section
open scoped ContDiff Topology
namespace Kop
lemma exists_M : ∃ f : ℕ → ℕ → ℕ, ∀ K n, f K n = K * (n + 1) ^ 56 := ⟨_, fun _ _ => rfl⟩
/-- the start of block `n` -/
noncomputable def M : ℕ → ℕ → ℕ := exists_M.choose
lemma M_def (K n : ℕ) : M K n = K * (n + 1) ^ 56 := exists_M.choose_spec K n

lemma pow_gap (a n : ℕ) : a ^ (n+1) + (n+1) * a ^ n ≤ (a+1) ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (a+1) ^ (n+1+1) = (a+1) * (a+1) ^ (n+1) := by ring
    have h2 := Nat.mul_le_mul_left (a+1) ih
    have h3 : (a+1) * (a ^ (n+1) + (n+1) * a ^ n) =
      a ^ (n+1+1) + (n+1+1) * a ^ (n+1) + (n+1) * a ^ n := by ring
    rw [h1]; rw [h3] at h2; omega

lemma M_gap (K n : ℕ) : (M K n : ℝ) + 56 * N K 55 n ≤ M K (n+1) := by
  have := Nat.mul_le_mul_left K (pow_gap (n+1) 55)
  have h : M K n + 56 * N K 55 n ≤ M K (n+1) := by
    simp only [M_def, N_def]
    calc _ = K * ((n+1)^(55+1) + (55+1) * (n+1)^55) := by ring
      _ ≤ _ := this
  exact_mod_cast h

lemma pinv' (f : Equiv.Perm P) (x : P) : f⁻¹ (f x) = x := f.symm_apply_apply x
lemma M_zero (K : ℕ) : (M K 0 : ℝ) = K := by simp [M_def]
lemma M_eq (K n : ℕ) : (M K n : ℝ) = K * ((n:ℝ) + 1) ^ 56 := by rw [M_def]; push_cast; ring
lemma N_eq (K n : ℕ) : (N K 55 n : ℝ) = K * ((n:ℝ) + 1) ^ 55 := by rw [N_def]; push_cast; ring
lemma M_big {K : ℕ} (hK : 1 ≤ K) (k : ℕ) : k ≤ M K (k+1) := by
  rw [M_def]
  calc k ≤ k+1+1 := by omega
    _ ≤ (k+1+1)^56 := Nat.le_self_pow (by norm_num) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
lemma M_one (K : ℕ) : K ≤ M K 1 := by rw [M_def]; exact Nat.le_mul_of_pos_right _ (by positivity)

/-- the estimate on a lift, block by block -/
def Small (K : ℕ) (F : P → P) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℕ → P → P,
  (∀ n, ContDiff ℝ ∞ (A n)) ∧ (∀ k ≤ 2, ∀ n x, ‖iteratedFDeriv ℝ k (A n) x‖ ≤ C * ep K 55 n) ∧
  ∀ n x, (M K n : ℝ) - 120 ≤ x.1 → x.1 ≤ (M K (n+1) : ℝ) + 120 →
    F x = (x.1 + N K 55 n * (A n ((x.1 - M K n) / N K 55 n, x.2)).1,
      x.2 + (A n ((x.1 - M K n) / N K 55 n, x.2)).2)

/-- conjugation by a translation -/
def tc (a : P) (A : Equiv.Perm P) : Equiv.Perm P where
  toFun x := A (x - a) + a
  invFun x := A⁻¹ (x - a) + a
  left_inv x := by
    simp only [add_sub_cancel_right]
    rw [show A⁻¹ (A (x - a)) = x - a from A.symm_apply_apply _]; abel
  right_inv x := by simp only [add_sub_cancel_right, pinv]; abel
lemma tc_apply (a : P) (A : Equiv.Perm P) (x : P) : tc a A x = A (x - a) + a := rfl
lemma tc_inv (a : P) (A : Equiv.Perm P) (x : P) : (tc a A)⁻¹ x = A⁻¹ (x - a) + a := rfl

lemma unscl {N : ℝ} (hN : 0 < N) (m : ℝ) (A : P → P) (x : P) :
    A (x - (m, 0)) + (m, 0) = (x.1 + N * (scl N A ((x.1 - m) / N, x.2)).1,
      x.2 + (scl N A ((x.1 - m) / N, x.2)).2) := by
  have e : ((N * ((x.1 - m) / N), x.2) : P) = x - (m, 0) := by
    ext
    · simp; field_simp
    · simp
  have e1 : N * ((x.1 - m) / N) = x.1 - m := by field_simp
  simp only [scl]
  rw [e, e1]
  ext
  · simp only [Prod.fst_add]
    rw [mul_div_cancel₀ _ hN.ne']; ring
  · simp

lemma T_tr (x a : P) : T (x - a) + a = T x := by
  rw [T_apply, T_apply]; ext <;> simp
  ring

structure Lift (K : ℕ) (F G : Equiv.Perm P) : Prop where
  comm : ∀ x, F (G x) = G (F x)
  perF : ∀ x, F (x + (0, 1)) = F x + (0, 1)
  perG : ∀ x, G (x + (0, 1)) = G x + (0, 1)
  smF : ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ ⇑F⁻¹
  smG : ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ ⇑G⁻¹
  dF : ∀ x, |(F x).1 - x.1 - 1| ≤ 1 / 2
  dG : ∀ x, |(G x).1 - x.1| ≤ 111
  F0 : ∀ x, x.1 ≤ (K:ℝ) → F x = T x
  G0 : ∀ x, x.1 ≤ (K:ℝ) → G x = Gf 1 x
  sF : Small K F
  sG : Small K G

set_option maxHeartbeats 2000000 in
theorem lift_pair : ∃ K : ℕ, 4000 ≤ K ∧ ∃ F G : Equiv.Perm P, Lift K F G := by
  obtain ⟨K₀, h₀⟩ := stage_RR
  obtain ⟨K, hK, hK'⟩ : ∃ K, K₀ ≤ K ∧ 4000 ≤ K := ⟨max K₀ 4000, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨w, Ψ, hw, st⟩ := h₀ K 55 hK (by norm_num)
  refine ⟨K, hK', ?_⟩
  have hN : ∀ n, (4000:ℝ) ≤ N K 55 n := fun n => by exact_mod_cast hK'.trans (K_le_N n)
  have h4' : ∀ n x, |((Ψ n)⁻¹ x).1 - x.1| ≤ 55 := fun n x => by
    have := st.h4 n ((Ψ n)⁻¹ x); rw [pinv, abs_sub_comm] at this; exact_mod_cast this
  have h4 : ∀ n x, |(Ψ n x).1 - x.1| ≤ 55 := fun n x => by exact_mod_cast st.h4 n x
  have h3' : ∀ n x, (Ψ n)⁻¹ (x + (0, 1)) = (Ψ n)⁻¹ x + (0, 1) := fun n x => by
    rw [Equiv.Perm.inv_eq_iff_eq, st.h3, pinv]
  let gg : ℕ → Equiv.Perm P := fun n => Ψ n * GG (r₀ ^ n) (cn_le n) * (Ψ n)⁻¹
  have gga : ∀ n x, gg n x = Ψ n (Gf (r₀ ^ n) ((Ψ n)⁻¹ x)) := fun n x => rfl
  have ggi : ∀ n x, (gg n)⁻¹ x = Ψ n (Gf (-r₀ ^ n) ((Ψ n)⁻¹ x)) := fun n x => rfl
  have ffi : ∀ n x, (ff Ψ n)⁻¹ x = Ψ n (T⁻¹ ((Ψ n)⁻¹ x)) := fun n x => rfl
  have loc_comm : ∀ n x, ff Ψ n (gg n x) = gg n (ff Ψ n x) := fun n x => by
    rw [gga, gga, ff_apply, ff_apply, pinv', pinv', Gf_T]
  have dgg : ∀ n x, |(gg n x).1 - x.1| ≤ 111 := fun n x => by
    have a := abs_le.1 (h4' n x)
    have b := abs_le.1 (Gf_disp (r₀ ^ n) ((Ψ n)⁻¹ x))
    have c := abs_le.1 (h4 n (Gf (r₀ ^ n) ((Ψ n)⁻¹ x)))
    rw [gga, abs_le]; constructor <;> linarith
  -- early and late behaviour
  have early : ∀ n u, u.1 ≤ (N K 55 n : ℝ) / 4 - 2 → ff Ψ n u = T u ∧ gg n u = Gf (r₀ ^ n) u := by
    intro n u hu
    have a : (Ψ n)⁻¹ u = u := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (st.h5 n u (by linarith)).symm
    rw [ff_apply, gga, a]
    have b := abs_le.1 (Gf_disp (r₀ ^ n) u)
    exact ⟨st.h5 n _ (by rw [T_apply]; simp only; linarith), st.h5 n _ (by linarith)⟩
  have late : ∀ n u, (55 - 1/4) * (N K 55 n : ℝ) + 112 ≤ u.1 →
      ff Ψ n u = T u ∧ gg n u = Gf (r₀ ^ (n+1)) u := by
    intro n u hu
    have a := abs_le.1 (h4' n u)
    set y := (Ψ n)⁻¹ u with hy
    have yu : Ψ n y = u := pinv _ _
    have b := abs_le.1 (Gf_disp (r₀ ^ n) y)
    have e1 : w n y = u := by
      rw [← st.h6 n y (by push_cast; linarith), yu]
    rw [ff_apply, gga, ← hy]
    constructor
    · rw [st.h6 n _ (by rw [T_apply]; push_cast; linarith)]
      have := st.hw n y
      rw [e1] at this
      exact this
    · rw [st.h6 n _ (by push_cast; linarith), hw, RR_Gf (cn_le n), ← hw n, e1, pow_succ']
  -- the local pairs
  obtain ⟨a, ha⟩ : ∃ a : ℕ → P, ∀ n, a n = ((M K n : ℝ), 0) := ⟨_, fun _ => rfl⟩
  let LF : ℕ → Equiv.Perm P := fun n => tc (a n) (ff Ψ n)
  let LG : ℕ → Equiv.Perm P := fun n => tc (a n) (gg n)
  have trT : ∀ n x, T (x - a n) + a n = T x := fun n x => T_tr x (a n)
  have trG : ∀ c n x, Gf c (x - a n) + a n = Gf c x := fun c n x => by
    have := comm_nat (w := Gf c) (fun x => Gf_T c x) (M K n) (x - a n)
    rw [← ha] at this
    rw [← this, sub_add_cancel]
  have LFd : ∀ n x, |(LF n x).1 - x.1 - 1| ≤ 1/2 := fun n x => by
    have := st.h8 n (x - a n)
    rw [show (LF n x).1 - x.1 - 1 = (ff Ψ n (x - a n)).1 - (x - a n).1 - 1 by
      simp only [LF, tc_apply, Prod.fst_add, Prod.fst_sub]; ring]
    exact this
  have LGd : ∀ n x, |(LG n x).1 - x.1| ≤ 111 := fun n x => by
    have := dgg n (x - a n)
    rw [show (LG n x).1 - x.1 = (gg n (x - a n)).1 - (x - a n).1 by
      simp only [LG, tc_apply, Prod.fst_add, Prod.fst_sub]; ring]
    exact this
  have a1 : ∀ n (x : P), (x - a n).1 = x.1 - M K n := fun n x => by
    rw [Prod.fst_sub, ha]
  have agree : ∀ (n : ℕ) (x : P), |x.1 - (M K (n+1) : ℝ)| ≤ 2 * 120 → LF n x = LF (n+1) x ∧ LG n x = LG (n+1) x := by
    intro n x hx
    have hx' := abs_le.1 hx
    have g := M_gap K n
    have n1 := hN n
    have n2 := hN (n+1)
    have l := late n (x - a n) (by rw [a1]; linarith)
    have e := early (n+1) (x - a (n+1)) (by rw [a1]; linarith)
    simp only [LF, LG, tc_apply]
    rw [l.1, l.2, e.1, e.2, trT, trT, trG, trG]; exact ⟨rfl, rfl⟩
  have hm : ∀ k, (fun k => (M K (k+1) : ℝ)) k + 2 * 120 < (fun k => (M K (k+1) : ℝ)) (k+1) := fun k => by
    have := M_gap K (k+1); have := hN (k+1); simp only; linarith
  have hu : ∀ t : ℝ, ∃ k, t < (fun k => (M K (k+1) : ℝ)) k := fun t => by
    obtain ⟨k, hk⟩ := exists_nat_gt t
    refine ⟨k, hk.trans_le ?_⟩
    have := M_big (show 1 ≤ K by omega) k
    show (k:ℝ) ≤ (M K (k+1) : ℝ)
    exact_mod_cast this
  have W0 : (0:ℝ) < 120 := by norm_num
  obtain ⟨F, hF⟩ := glue W0 hm hu LF (fun k x => by
    have := abs_le.1 (LFd k x); rw [abs_le]; constructor <;> linarith) fun k x h => (agree k x h).1
  obtain ⟨G, hG⟩ := glue W0 hm hu LG (fun k x => (LGd k x).trans (by norm_num))
    fun k x h => (agree k x h).2
  have reg := fun x : P => fun y => idx_reg W0 hm hu x y
  have smooth : ∀ (H : P → P) (L : ℕ → P → P), (∀ n, ContDiff ℝ ∞ (L n)) →
      (∀ k x, Reg (fun k => (M K (k+1) : ℝ)) 120 k x → H x = L k x) → ContDiff ℝ ∞ H := by
    intro H L hL h
    refine contDiff_iff_contDiffAt.2 fun x => ((hL (idx hu x.1)).contDiffAt).congr_of_eventuallyEq ?_
    have : {y : P | |y.1 - x.1| < (120:ℝ)} ∈ 𝓝 x :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [this] with y hy
    exact h _ _ (reg x y (le_of_lt hy))
  have reg0 : ∀ x : P, x.1 ≤ (K:ℝ) → Reg (fun k => (M K (k+1) : ℝ)) 120 0 x := fun x hx =>
    ⟨fun j hj => absurd hj (by omega), by
      have : (K:ℝ) ≤ M K 1 := by exact_mod_cast M_one K
      simp only [zero_add]; linarith⟩
  have M0 := M_zero K
  have Mmono : Monotone (fun n => (M K n : ℝ)) := monotone_nat_of_le_succ fun n => by
    have := M_gap K n; have := hN n; linarith
  have regn : ∀ n (x : P), (M K n : ℝ) - 120 ≤ x.1 → x.1 ≤ (M K (n+1) : ℝ) + 120 →
      Reg (fun k => (M K (k+1) : ℝ)) 120 n x := fun n x h1 h2 =>
    ⟨fun j hj => by have := Mmono (show j+1 ≤ n by omega); simp only at this ⊢; linarith, h2⟩
  have smT : ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ ⇑T⁻¹ :=
    ⟨contDiff_id.add contDiff_const, contDiff_id.add (contDiff_const (c := -((1,0):P)))⟩
  have smGf : ∀ c : ℝ, |c| ≤ 1 → ContDiff ℝ ∞ (Gf c) := fun c hc => by
    have h := (Gf_bd.1 0).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun x : P => (Real.arcsin c, x))
    have hc' := abs_le.1 hc
    have e : (fun y : ℝ × P => Gf (Real.sin y.1) y.2) ∘ (fun x : P => (Real.arcsin c, x)) = Gf c := by
      ext1 x; simp only [Function.comp]; rw [Real.sin_arcsin hc'.1 hc'.2]
    rwa [e] at h
  have smt : ∀ (b : P) (A : P → P), ContDiff ℝ ∞ A → ContDiff ℝ ∞ fun x => A (x - b) + b :=
    fun b A hA => (hA.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  refine ⟨F, G, ?_⟩
  constructor
  · intro x
    have r0 := reg x x (by simp)
    have r1 := hF _ _ r0
    have r2 := hG _ _ r0
    have d1 := LFd (idx hu x.1) x
    have d2 := LGd (idx hu x.1) x
    have d1' := abs_le.1 d1
    rw [r1.1, r2.1, (hF _ _ (reg x _ (d2.trans (by norm_num)))).1,
      (hG _ _ (reg x _ (by rw [abs_le]; constructor <;> linarith))).1]
    simp only [LF, LG, tc_apply, add_sub_cancel_right, loc_comm]
  · intro x
    rw [(hF _ _ (reg x x (by simp))).1, (hF _ _ (reg x (x + (0,1)) (by simp))).1]
    simp only [LF, tc_apply, ff_apply]
    rw [show x + (0,1) - a (idx hu x.1) = (x - a (idx hu x.1)) + (0,1) by abel, h3',
      show T ((Ψ (idx hu x.1))⁻¹ (x - a (idx hu x.1)) + (0,1)) =
        T ((Ψ (idx hu x.1))⁻¹ (x - a (idx hu x.1))) + (0,1) by
        rw [T_apply, T_apply]; ext <;> simp, st.h3]
    abel
  · intro x
    rw [(hG _ _ (reg x x (by simp))).1, (hG _ _ (reg x (x + (0,1)) (by simp))).1]
    simp only [LG, tc_apply, gga]
    rw [show x + (0,1) - a (idx hu x.1) = (x - a (idx hu x.1)) + (0,1) by abel, h3', Gf_Z, st.h3]
    abel
  · exact ⟨smooth _ (fun n => LF n) (fun n => smt _ _ ((st.h1.1 n).comp (smT.1.comp (st.h2.1 n))))
        fun k x h => (hF k x h).1,
      smooth _ (fun n => ⇑(LF n)⁻¹) (fun n => smt _ _ ((st.h1.1 n).comp (smT.2.comp (st.h2.1 n))))
        fun k x h => (hF k x h).2⟩
  · exact ⟨smooth _ (fun n => LG n)
        (fun n => smt _ _ ((st.h1.1 n).comp ((smGf _ (cn_le n)).comp (st.h2.1 n))))
        fun k x h => (hG k x h).1,
      smooth _ (fun n => ⇑(LG n)⁻¹)
        (fun n => smt _ _ ((st.h1.1 n).comp ((smGf _ (by rw [abs_neg]; exact cn_le n)).comp (st.h2.1 n))))
        fun k x h => (hG k x h).2⟩
  · intro x; rw [(hF _ _ (reg x x (by simp))).1]; exact LFd _ x
  · intro x; rw [(hG _ _ (reg x x (by simp))).1]; exact LGd _ x
  · intro x hx
    rw [(hF 0 x (reg0 x hx)).1]
    simp only [LF, tc_apply]
    rw [(early 0 _ (by rw [a1, M0]; have := hN 0; linarith)).1, trT]
  · intro x hx
    rw [(hG 0 x (reg0 x hx)).1]
    simp only [LG, tc_apply]
    rw [(early 0 _ (by rw [a1, M0]; have := hN 0; linarith)).2, trG, pow_zero]
  · obtain ⟨C, hC, h⟩ := st.h7.unif ep_nonneg
    refine ⟨C, by linarith, fun n => scl (N K 55 n) (ff Ψ n), st.h7.1, fun k hk n x => h k (by omega) n x, ?_⟩
    intro n x h1 h2
    rw [(hF n x (regn n x h1 h2)).1]
    simp only [LF, tc_apply, ha]
    exact unscl (by linarith [hN n]) _ _ _
  · obtain ⟨C, hC, h⟩ := slow_small (by omega : 1 ≤ K) st
    refine ⟨C, hC, fun n => scl (N K 55 n) (gg n), fun n => ?_, h, ?_⟩
    · have hs : ContDiff ℝ ∞ (gg n) := (st.h1.1 n).comp ((smGf _ (cn_le n)).comp (st.h2.1 n))
      have hl : ContDiff ℝ ∞ fun x : P => (((N K 55 n : ℝ) * x.1, x.2) : P) :=
        (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
      have hc := hs.comp hl
      exact (((contDiff_fst.comp hc).sub (contDiff_const.mul contDiff_fst)).div_const _).prodMk
        ((contDiff_snd.comp hc).sub contDiff_snd)
    · intro n x h1 h2
      rw [(hG n x (regn n x h1 h2)).1]
      simp only [LG, tc_apply, ha]
      exact unscl (by linarith [hN n]) _ _ _
end Kop

end

/-! ## part J2 -/
section
open scoped ContDiff Topology
namespace Kop2
open Kop

/-- a set of admissible growth rates -/
structure Sc (S : Set (ℕ → ℝ)) : Prop where
  one_le : ∀ s ∈ S, ∀ n, 1 ≤ s n
  const : ∀ C : ℝ, ∃ s ∈ S, ∀ n, C ≤ s n
  mul : ∀ s ∈ S, ∀ t ∈ S, ∃ u ∈ S, ∀ n, s n * t n ≤ u n

def S1 : Set (ℕ → ℝ) := {s | ∃ C : ℝ, 1 ≤ C ∧ s = fun _ => C}
def SP : Set (ℕ → ℝ) := {s | ∃ C : ℝ, ∃ m : ℕ, 1 ≤ C ∧ s = fun n : ℕ => C * ((n:ℝ) + 1) ^ m}

lemma sc1 : Sc S1 where
  one_le := by rintro _ ⟨C, h, rfl⟩ n; exact h
  const C := ⟨_, ⟨max C 1, le_max_right _ _, rfl⟩, fun _ => le_max_left _ _⟩
  mul := by
    rintro _ ⟨C, h, rfl⟩ _ ⟨D, h', rfl⟩
    exact ⟨_, ⟨C * D, one_le_mul_of_one_le_of_one_le h h', rfl⟩, fun _ => le_rfl⟩

lemma scP : Sc SP where
  one_le := by
    rintro _ ⟨C, m, h, rfl⟩ n
    exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)]))
  const C := ⟨_, ⟨max C 1, 0, le_max_right _ _, rfl⟩, fun _ => by simp⟩
  mul := by
    rintro _ ⟨C, m, h, rfl⟩ _ ⟨D, m', h', rfl⟩
    exact ⟨_, ⟨C * D, m + m', one_le_mul_of_one_le_of_one_le h h', rfl⟩, fun n =>
      le_of_eq (by ring)⟩

namespace Sc
variable {S : Set (ℕ → ℝ)} (hS : Sc S)
include hS
lemma sup {s t} (hs : s ∈ S) (ht : t ∈ S) : ∃ u ∈ S, ∀ n, s n ≤ u n ∧ t n ≤ u n := by
  obtain ⟨u, hu, h⟩ := hS.mul s hs t ht
  refine ⟨u, hu, fun n => ⟨?_, ?_⟩⟩
  · exact (le_mul_of_one_le_right (by linarith [hS.one_le s hs n]) (hS.one_le t ht n)).trans (h n)
  · exact (le_mul_of_one_le_left (by linarith [hS.one_le t ht n]) (hS.one_le s hs n)).trans (h n)
lemma cmul (C : ℝ) {s} (hs : s ∈ S) : ∃ u ∈ S, ∀ n, C * s n ≤ u n := by
  obtain ⟨t, ht, h⟩ := hS.const C
  obtain ⟨u, hu, h'⟩ := hS.mul t ht s hs
  exact ⟨u, hu, fun n => (mul_le_mul_of_nonneg_right (h n)
    (by linarith [hS.one_le s hs n])).trans (h' n)⟩
lemma add {s t} (hs : s ∈ S) (ht : t ∈ S) : ∃ u ∈ S, ∀ n, s n + t n ≤ u n := by
  obtain ⟨u, hu, h⟩ := hS.sup hs ht
  obtain ⟨v, hv, h'⟩ := hS.cmul 2 hu
  exact ⟨v, hv, fun n => by linarith [h' n, (h n).1, (h n).2]⟩
lemma pow {s} (hs : s ∈ S) (k : ℕ) : ∃ u ∈ S, ∀ n, s n ^ k ≤ u n := by
  induction k with
  | zero => obtain ⟨t, ht, h⟩ := hS.const 1; exact ⟨t, ht, fun n => by simpa using h n⟩
  | succ k ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨v, hv, h'⟩ := hS.mul u hu s hs
    exact ⟨v, hv, fun n => by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (h n) (by linarith [hS.one_le s hs n])).trans (h' n)⟩
/-- uniformise finitely many bounds -/
lemma unif {p : ℕ → (ℕ → ℝ) → Prop} (hp : ∀ i s t, p i s → (∀ n, s n ≤ t n) → p i t)
    (h : ∀ k, ∃ s ∈ S, p k s) (K : ℕ) : ∃ s ∈ S, ∀ k ≤ K, p k s := by
  induction K with
  | zero =>
    obtain ⟨s, hs, h'⟩ := h 0
    exact ⟨s, hs, fun k hk => by rwa [Nat.le_zero.1 hk]⟩
  | succ K ih =>
    obtain ⟨s, hs, h1⟩ := ih
    obtain ⟨t, ht, h2⟩ := h (K+1)
    obtain ⟨u, hu, h3⟩ := hS.sup hs ht
    refine ⟨u, hu, fun k hk => ?_⟩
    rcases Nat.lt_or_ge K k with hh | hh
    · obtain rfl : k = K + 1 := by omega
      exact hp _ _ _ h2 fun n => (h3 n).2
    · exact hp _ _ _ (h1 k hh) fun n => (h3 n).1
end Sc

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set (ℕ → ℝ)}

/-- derivatives of positive order have admissible growth -/
def Bd (S : Set (ℕ → ℝ)) (f : ℕ → E → F) : Prop :=
  (∀ n, ContDiff ℝ ∞ (f n)) ∧
    ∀ k, 1 ≤ k → k ≤ 2 → ∃ s ∈ S, ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ s n

def Bd0 (S : Set (ℕ → ℝ)) (f : ℕ → E → F) : Prop :=
  Bd S f ∧ ∃ s ∈ S, ∀ n x, ‖f n x‖ ≤ s n

/-- all derivatives are `O(ε)` -/
def Sm (ε : ℕ → ℝ) (f : ℕ → E → F) : Prop :=
  (∀ n, ContDiff ℝ ∞ (f n)) ∧ ∀ k ≤ 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C * ε n

lemma cda {f : E → F} (h : ContDiff ℝ ∞ f) (n : ℕ) (x : E) : ContDiffAt ℝ n f x :=
  h.contDiffAt.of_le (by exact_mod_cast le_top)

lemma Bd.unif (hS : Sc S) {f : ℕ → E → F} (h : Bd S f) :
    ∃ s ∈ S, ∀ k, 1 ≤ k → k ≤ 2 → ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ s n := by
  obtain ⟨s, hs, h'⟩ := hS.unif (p := fun k s => 1 ≤ k ∧ k ≤ 2 → ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ s n)
    (fun i s t h1 h2 h3 n x => (h1 h3 n x).trans (h2 n)) (fun k => by
      by_cases hk : 1 ≤ k ∧ k ≤ 2
      · obtain ⟨s, hs, h1⟩ := h.2 k hk.1 hk.2; exact ⟨s, hs, fun _ => h1⟩
      · obtain ⟨s, hs, _⟩ := hS.const 0; exact ⟨s, hs, fun h => absurd h hk⟩) 2
  exact ⟨s, hs, fun k h1 h2 => h' k h2 ⟨h1, h2⟩⟩

lemma Bd0.unif (hS : Sc S) {f : ℕ → E → F} (h : Bd0 S f) :
    ∃ s ∈ S, ∀ k ≤ 2, ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ s n := by
  obtain ⟨s, hs, h1⟩ := h.1.unif hS
  obtain ⟨t, ht, h2⟩ := h.2
  obtain ⟨u, hu, h3⟩ := hS.sup hs ht
  refine ⟨u, hu, fun k hk n x => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [norm_iteratedFDeriv_zero]; exact (h2 n x).trans (h3 n).2
  · exact (h1 k h0 hk n x).trans (h3 n).1

lemma Bd.comp_gen (hS : Sc S) {g : ℕ → F → G} {f : ℕ → E → F} (hf : Bd S f)
    (hgs : ∀ n x, ContDiffAt ℝ ∞ (g n) (f n x))
    (hg : ∀ k, 1 ≤ k → k ≤ 2 → ∃ s ∈ S, ∀ n x, ‖iteratedFDeriv ℝ k (g n) (f n x)‖ ≤ s n) :
    Bd S (fun n x => g n (f n x)) := by
  refine ⟨fun n => contDiff_iff_contDiffAt.2 fun x => (hgs n x).comp x (hf.1 n).contDiffAt,
    fun k hk hk4 => ?_⟩
  obtain ⟨s, hs, h1⟩ := hS.unif
    (p := fun k s => 1 ≤ k ∧ k ≤ 2 → ∀ n x, ‖iteratedFDeriv ℝ k (g n) (f n x)‖ ≤ s n)
    (fun i s t h1 h2 h3 n x => (h1 h3 n x).trans (h2 n)) (fun k => by
      by_cases hk : 1 ≤ k ∧ k ≤ 2
      · obtain ⟨s, hs, h1⟩ := hg k hk.1 hk.2; exact ⟨s, hs, fun _ => h1⟩
      · obtain ⟨s, hs, _⟩ := hS.const 0; exact ⟨s, hs, fun h => absurd h hk⟩) k
  obtain ⟨t, ht, h2⟩ := hf.unif hS
  obtain ⟨t', ht', h3⟩ := hS.pow ht k
  obtain ⟨u, hu, h4⟩ := hS.mul s hs t' ht'
  obtain ⟨v, hv, h5⟩ := hS.cmul k.factorial hu
  refine ⟨v, hv, fun n x => ?_⟩
  have hs1 := hS.one_le s hs n
  have ht1 := hS.one_le t ht n
  refine (comp_bd (g := g n) (f := f n) (C := s n) (D := t n) hk
    ((hgs n x).of_le (by exact_mod_cast le_top)) (cda (hf.1 n) k x) (fun i h h' => h1 i h' ⟨h, by omega⟩ n x)
    fun i h h' => (h2 i h (by omega) n x).trans (le_self_pow₀ ht1 (by omega))).trans ?_
  refine le_trans ?_ (h5 n)
  rw [mul_assoc]
  gcongr
  exact (mul_le_mul_of_nonneg_left (h3 n) (by linarith)).trans (h4 n)

lemma Bd.comp (hS : Sc S) {g : ℕ → F → G} {f : ℕ → E → F} (hg : Bd S g) (hf : Bd S f) :
    Bd S (fun n x => g n (f n x)) :=
  hf.comp_gen hS (fun n x => (hg.1 n).contDiffAt) fun k hk hk4 => by
    obtain ⟨s, hs, h⟩ := hg.2 k hk hk4; exact ⟨s, hs, fun n x => h n _⟩

lemma Bd0.comp (hS : Sc S) {g : ℕ → F → G} {f : ℕ → E → F} (hg : Bd0 S g) (hf : Bd S f) :
    Bd0 S (fun n x => g n (f n x)) :=
  ⟨hg.1.comp hS hf, by obtain ⟨s, hs, h⟩ := hg.2; exact ⟨s, hs, fun n x => h n _⟩⟩

lemma Bd.add (hS : Sc S) {f g : ℕ → E → F} (hf : Bd S f) (hg : Bd S g) :
    Bd S (fun n x => f n x + g n x) :=
  ⟨fun n => (hf.1 n).add (hg.1 n), fun k hk hk4 => by
    obtain ⟨s, hs, h1⟩ := hf.2 k hk hk4
    obtain ⟨t, ht, h2⟩ := hg.2 k hk hk4
    obtain ⟨u, hu, h3⟩ := hS.add hs ht
    exact ⟨u, hu, fun n x => (add_bd (cda (hf.1 n) k x) (cda (hg.1 n) k x) (h1 n x)
      (h2 n x)).trans (h3 n)⟩⟩

lemma Bd0.add (hS : Sc S) {f g : ℕ → E → F} (hf : Bd0 S f) (hg : Bd0 S g) :
    Bd0 S (fun n x => f n x + g n x) :=
  ⟨hf.1.add hS hg.1, by
    obtain ⟨s, hs, h1⟩ := hf.2
    obtain ⟨t, ht, h2⟩ := hg.2
    obtain ⟨u, hu, h3⟩ := hS.add hs ht
    exact ⟨u, hu, fun n x => (norm_add_le _ _).trans ((add_le_add (h1 n x) (h2 n x)).trans (h3 n))⟩⟩

lemma Bd.pair (hS : Sc S) {f : ℕ → E → F} {g : ℕ → E → G} (hf : Bd S f) (hg : Bd S g) :
    Bd S (fun n x => (f n x, g n x)) :=
  ⟨fun n => (hf.1 n).prodMk (hg.1 n), fun k hk hk4 => by
    obtain ⟨s, hs, h1⟩ := hf.2 k hk hk4
    obtain ⟨t, ht, h2⟩ := hg.2 k hk hk4
    obtain ⟨u, hu, h3⟩ := hS.sup hs ht
    exact ⟨u, hu, fun n x => pair_bd (cda (hf.1 n) k x) (cda (hg.1 n) k x) ((h1 n x).trans (h3 n).1)
      ((h2 n x).trans (h3 n).2)⟩⟩

lemma Bd0.mul (hS : Sc S) {f g : ℕ → E → ℝ} (hf : Bd0 S f) (hg : Bd0 S g) :
    Bd0 S (fun n x => f n x * g n x) := by
  have key : ∀ k ≤ 2, ∃ u ∈ S, ∀ n x, ‖iteratedFDeriv ℝ k (fun x => f n x * g n x) x‖ ≤ u n := by
    intro k hk4
    obtain ⟨s, hs, h1⟩ := hf.unif hS
    obtain ⟨t, ht, h2⟩ := hg.unif hS
    obtain ⟨u, hu, h3⟩ := hS.mul s hs t ht
    obtain ⟨v, hv, h4⟩ := hS.cmul (2 ^ k) hu
    exact ⟨v, hv, fun n x => (mul_bd (cda (hf.1.1 n) k x) (cda (hg.1.1 n) k x)
      (fun i hi => h1 i (by omega) n x) (fun i hi => h2 i (by omega) n x)).trans
      ((mul_le_mul_of_nonneg_left (h3 n) (by positivity)).trans (h4 n))⟩
  refine ⟨⟨fun n => (hf.1.1 n).mul (hg.1.1 n), fun k _ => key k⟩, ?_⟩
  simpa using key 0 (by omega)

lemma Bd.affine (hS : Sc S) (L : ℕ → E →L[ℝ] F) (c : ℕ → F) (C : ℝ) (h : ∀ n, ‖L n‖ ≤ C) :
    Bd S (fun n x => L n x + c n) :=
  ⟨fun n => (L n).contDiff.add contDiff_const, fun k hk _ => by
    obtain ⟨s, hs, h1⟩ := hS.const C
    exact ⟨s, hs, fun n x => (aff_bd (L n) (c n) hk x).trans ((h n).trans (h1 n))⟩⟩

lemma Bd.id (hS : Sc S) : Bd S (fun _ (x : E) => x) := by
  simpa using Bd.affine hS (fun _ => ContinuousLinearMap.id ℝ E) (fun _ => 0) 1
    fun _ => ContinuousLinearMap.norm_id_le

lemma Bd.fst (hS : Sc S) {f : ℕ → E → F × G} (hf : Bd S f) : Bd S (fun n x => (f n x).1) :=
  by
  have h : Bd S (fun _ (x : F × G) => x.1) := by
    simpa using Bd.affine hS (fun _ => ContinuousLinearMap.fst ℝ F G) (fun _ => 0) 1
      fun _ => ContinuousLinearMap.norm_fst_le ..
  exact h.comp hS hf

lemma Bd.snd (hS : Sc S) {f : ℕ → E → F × G} (hf : Bd S f) : Bd S (fun n x => (f n x).2) :=
  by
  have h : Bd S (fun _ (x : F × G) => x.2) := by
    simpa using Bd.affine hS (fun _ => ContinuousLinearMap.snd ℝ F G) (fun _ => 0) 1
      fun _ => ContinuousLinearMap.norm_snd_le ..
  exact h.comp hS hf

lemma Bd0.const (hS : Sc S) (c : F) : Bd0 S (fun _ (_ : E) => c) :=
  ⟨⟨fun _ => contDiff_const, fun k hk _ => by
    obtain ⟨s, hs, h1⟩ := hS.const 0
    exact ⟨s, hs, fun n x => by
      rw [iteratedFDeriv_const_of_ne (by omega)]; simpa using h1 n⟩⟩,
    by obtain ⟨s, hs, h1⟩ := hS.const ‖c‖; exact ⟨s, hs, fun n x => h1 n⟩⟩

lemma Bd.mono {f : ℕ → E → F} (hS : Sc S) (h : Bd S1 f) : Bd S f :=
  ⟨h.1, fun k hk hk4 => by
    obtain ⟨_, ⟨C, h1, rfl⟩, h2⟩ := h.2 k hk hk4
    obtain ⟨s, hs, h3⟩ := hS.const C
    exact ⟨s, hs, fun n x => (h2 n x).trans (h3 n)⟩⟩
lemma Bd0.mono {f : ℕ → E → F} (hS : Sc S) (h : Bd0 S1 f) : Bd0 S f :=
  ⟨h.1.mono hS, by
    obtain ⟨_, ⟨C, h1, rfl⟩, h2⟩ := h.2
    obtain ⟨s, hs, h3⟩ := hS.const C
    exact ⟨s, hs, fun n x => (h2 n x).trans (h3 n)⟩⟩

lemma Bd0.inv (hS : Sc S) {f : ℕ → E → ℝ} (hf : Bd S f) {s : ℕ → ℝ} (hs : s ∈ S)
    (h : ∀ n x, 1 ≤ s n * f n x) : Bd0 S (fun n x => (f n x)⁻¹) := by
  have pos : ∀ n x, 0 < f n x := fun n x => by
    by_contra! hh
    nlinarith [h n x, hS.one_le s hs n]
  have bd : ∀ n x, (f n x)⁻¹ ≤ s n := fun n x => by
    rw [inv_le_iff_one_le_mul₀ (pos n x)]; exact h n x
  refine ⟨hf.comp_gen hS (g := fun _ y => y⁻¹) (fun n x => contDiffAt_inv ℝ (pos n x).ne')
    fun k hk _ => ?_, ⟨s, hs, fun n x => ?_⟩⟩
  · obtain ⟨t, ht, h1⟩ := hS.pow hs (k + 1)
    obtain ⟨u, hu, h2⟩ := hS.cmul k.factorial ht
    refine ⟨u, hu, fun n x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      show (fun y : ℝ => y⁻¹) = Inv.inv from rfl, iter_deriv_inv]
    refine le_trans ?_ (h2 n)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity)]
    gcongr
    refine le_trans ?_ (h1 n)
    rw [show (-1 - (k:ℤ)) = -((k+1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, ← inv_pow,
      norm_pow, Real.norm_of_nonneg (inv_pos.2 (pos n x)).le]
    exact pow_le_pow_left₀ (inv_pos.2 (pos n x)).le (bd n x) _
  · rw [Real.norm_of_nonneg (inv_pos.2 (pos n x)).le]; exact bd n x

/-! small families -/
lemma Sm.unif {ε : ℕ → ℝ} {f : ℕ → E → F} (h : Sm ε f) (hε : ∀ n, 0 ≤ ε n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ 2, ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C * ε n := by
  have h' : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ (k ≤ 2 → ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C * ε n) := by
    intro k
    by_cases hk : k ≤ 2
    · obtain ⟨C, hC, h1⟩ := h.2 k hk; exact ⟨C, hC, fun _ => h1⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose C hC h1 using h'
  refine ⟨1 + ∑ i ∈ Finset.range (2+1), C i, by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (2+1)) => hC i], fun k hk n x => ?_⟩
  refine (h1 k hk n x).trans (mul_le_mul_of_nonneg_right ?_ (hε n))
  linarith [Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))]

lemma Sm.add {ε : ℕ → ℝ} {f g : ℕ → E → F} (hf : Sm ε f) (hg : Sm ε g) :
    Sm ε (fun n x => f n x + g n x) :=
  ⟨fun n => (hf.1 n).add (hg.1 n), fun k hk4 => by
    obtain ⟨C, hC, h1⟩ := hf.2 k hk4
    obtain ⟨D, hD, h2⟩ := hg.2 k hk4
    exact ⟨C + D, by positivity, fun n x => (add_bd (cda (hf.1 n) k x) (cda (hg.1 n) k x) (h1 n x)
      (h2 n x)).trans_eq (by ring)⟩⟩

lemma Sm.pair {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) {f : ℕ → E → F} {g : ℕ → E → G} (hf : Sm ε f)
    (hg : Sm ε g) : Sm ε (fun n x => (f n x, g n x)) :=
  ⟨fun n => (hf.1 n).prodMk (hg.1 n), fun k hk4 => by
    obtain ⟨C, hC, h1⟩ := hf.2 k hk4
    obtain ⟨D, hD, h2⟩ := hg.2 k hk4
    exact ⟨C + D, by positivity, fun n x => pair_bd (cda (hf.1 n) k x) (cda (hg.1 n) k x)
      ((h1 n x).trans (by nlinarith [hε n])) ((h2 n x).trans (by nlinarith [hε n]))⟩⟩

lemma Sm.mul {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) {f g : ℕ → E → ℝ} (hf : Sm ε f) (hg : Bd0 S1 g) :
    Sm ε (fun n x => f n x * g n x) :=
  ⟨fun n => (hf.1 n).mul (hg.1.1 n), fun k hk4 => by
    obtain ⟨C, hC, h1⟩ := hf.unif hε
    obtain ⟨_, ⟨D, hD, rfl⟩, h2⟩ := hg.unif sc1
    refine ⟨2 ^ k * (C * D), by positivity, fun n x => (mul_bd (cda (hf.1 n) k x)
      (cda (hg.1.1 n) k x) (fun i hi => h1 i (by omega) n x) (fun i hi => h2 i (by omega) n x)).trans_eq (by ring)⟩⟩

lemma Sm.comp {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) {g : ℕ → F → G} {f : ℕ → E → F} (hg : Sm ε g)
    (hf : Bd S1 f) : Sm ε (fun n x => g n (f n x)) :=
  ⟨fun n => (hg.1 n).comp (hf.1 n), fun k hk4 => by
    obtain ⟨C, hC, h1⟩ := hg.unif hε
    obtain ⟨_, ⟨D, hD, rfl⟩, h2⟩ := hf.unif sc1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨C, by linarith, fun n x => by simpa using h1 0 (by omega) n (f n x)⟩
    refine ⟨k.factorial * C * D ^ k, by positivity, fun n x => ?_⟩
    refine (comp_bd (g := g n) (f := f n) (C := C * ε n) (D := D) hk (cda (hg.1 n) k _)
      (cda (hf.1 n) k x) (fun i _ h' => h1 i (by omega) n _)
      fun i h h' => (h2 i h (by omega) n x).trans (le_self_pow₀ hD (by omega))).trans_eq (by ring)⟩

lemma Sm.bd0 {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n ≤ 1) {f : ℕ → E → F} (hf : Sm ε f) :
    Bd0 S1 f := by
  have key : ∀ k ≤ 2, ∃ u ∈ S1, ∀ n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ u n := fun k hk4 => by
    obtain ⟨C, hC, h⟩ := hf.unif hε
    exact ⟨_, ⟨C, hC, rfl⟩, fun n x => (h k hk4 n x).trans
      (mul_le_of_le_one_right (by linarith) (hε1 n))⟩
  exact ⟨⟨hf.1, fun k _ => key k⟩, by simpa using key 0 (by omega)⟩
end
end Kop2

namespace Kop2
open Kop
section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- a fixed smooth outer function with `Φ 0 = 0` keeps smallness -/
lemma Sm.outer' [ProperSpace F] {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n ≤ 1) {Φ : F → G}
    (hΦ : ContDiff ℝ ∞ Φ) (h0 : Φ 0 = 0) {f : ℕ → E → F} (hf : Sm ε f) :
    Sm ε (fun n x => Φ (f n x)) := by
  obtain ⟨R, hR, hfR⟩ := hf.2 0 (by omega)
  have hball : ∀ n x, f n x ∈ Metric.closedBall (0:F) R := fun n x => by
    have := hfR n x
    rw [norm_iteratedFDeriv_zero] at this
    rw [mem_closedBall_zero_iff]
    exact this.trans (mul_le_of_le_one_right hR (hε1 n))
  have hb : ∀ k, ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ k, ∀ y ∈ Metric.closedBall (0:F) R,
      ‖iteratedFDeriv ℝ i Φ y‖ ≤ D := by
    intro k
    have : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall (0:F) R, ‖iteratedFDeriv ℝ i Φ y‖ ≤ C := by
      intro i
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0:F) R).exists_bound_of_continuousOn
        (f := iteratedFDeriv ℝ i Φ)
        (hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
      exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩
    choose C hC h1 using this
    refine ⟨1 + ∑ i ∈ Finset.range (k+1), C i, by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (k+1)) => hC i], fun i hi y hy => ?_⟩
    refine (h1 i y hy).trans ?_
    linarith [Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))]
  refine ⟨fun n => hΦ.comp (hf.1 n), fun k hk4 => ?_⟩
  obtain ⟨C, hC, h1⟩ := hf.unif hε
  obtain ⟨D, hD, h2⟩ := hb (k + 1)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨D * C, by positivity, fun n x => ?_⟩
    have := (convex_closedBall (0:F) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := Φ) (C := D) (fun z _ => (hΦ.differentiable (by simp)) z)
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact h2 1 (by omega) z hz)
      (Metric.mem_closedBall_self hR) (hball n x)
    rw [h0, sub_zero, sub_zero] at this
    have h3 := h1 0 (by omega) n x
    rw [norm_iteratedFDeriv_zero] at h3 ⊢
    calc _ ≤ D * ‖f n x‖ := this
      _ ≤ D * (C * ε n) := by gcongr
      _ = _ := by ring
  refine ⟨k.factorial * D * C ^ k, by positivity, fun n x => ?_⟩
  have hk' : (k:ℝ) ≠ 0 := by positivity
  refine (comp_bd (g := Φ) (f := f n) (C := D) (D := C * ε n ^ ((k:ℝ)⁻¹)) hk (cda hΦ k _)
    (cda (hf.1 n) k x) (fun i h h' => h2 i (by omega) _ (hball n x)) fun i h h' => ?_).trans_eq ?_
  · refine (h1 i (by omega) n x).trans ?_
    rw [mul_pow, ← Real.rpow_natCast (ε n ^ _), ← Real.rpow_mul (hε n)]
    refine mul_le_mul (le_self_pow₀ hC (by omega)) ?_ (hε n) (by positivity)
    rcases (hε n).eq_or_lt with h0 | h0
    · rw [← h0]; exact Real.rpow_nonneg le_rfl _
    · refine Real.self_le_rpow_of_le_one h0.le (hε1 n) ?_
      rw [inv_mul_le_iff₀ (by positivity)]; simpa using h'
  · rw [mul_pow, ← Real.rpow_natCast (ε n ^ _), ← Real.rpow_mul (hε n), inv_mul_cancel₀ hk',
      Real.rpow_one]; ring
end

end Kop2

namespace Kop2
open Kop
/-- smooth and affine outside a compact set -/
lemma bd_aff {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h1 : ∀ v < -3/4, h v = 1) (h2 : ∀ v > -1/4, h v = v + 1) :
    Bd S1 (fun _ => h) := ⟨fun _ => hh, fun k hk _ => by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 0)).exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ k h) (hh.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  refine ⟨_, ⟨max C 1, le_max_right _ _, rfl⟩, fun _ x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-1:ℝ) 0
  · exact (hC x hx).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right C 1)
    rcases lt_or_ge x (-1) with h3 | h3
    · have e : h =ᶠ[𝓝 x] fun y => (0 : ℝ →L[ℝ] ℝ) y + 1 := by
        filter_upwards [Iio_mem_nhds (show x < -3/4 by linarith)] with y hy
        rw [h1 y hy]; simp
      rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
      exact (aff_bd _ _ hk x).trans (by simp)
    · have h4 : 0 < x := by by_contra! h5; exact hx ⟨h3, h5⟩
      have e : h =ᶠ[𝓝 x] fun y => (ContinuousLinearMap.id ℝ ℝ) y + 1 := by
        filter_upwards [Ioi_mem_nhds (show -1/4 < x by linarith)] with y hy
        rw [h2 y hy]; simp
      rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
      exact (aff_bd _ _ hk x).trans ContinuousLinearMap.norm_id_le⟩

noncomputable def χ (v : ℝ) : ℝ := 1 + v * η (v + 1)
lemma χ_smooth : ContDiff ℝ ∞ χ :=
  contDiff_const.add (contDiff_id.mul (η_smooth.comp (contDiff_id.add contDiff_const)))
lemma χ_big {v : ℝ} (h : -1/4 ≤ v) : χ v = v + 1 := by
  rw [χ, η_one (by linarith)]; ring
lemma χ_pos (v : ℝ) : 1/4 ≤ χ v := by
  rcases le_total v (-3/4) with h | h
  · rw [χ, η_zero (by linarith)]; norm_num
  · have h1 := η_nonneg (v+1); have h2 := η_le (v+1)
    rw [χ]; nlinarith
lemma bd_χ : Bd S1 (fun _ => χ) := bd_aff χ_smooth
  (fun v h => by rw [χ, η_zero (by linarith)]; ring) (fun v h => χ_big (by linarith))
/-- the inverse of block time -/
lemma bd_inv : Bd0 S1 (fun (n:ℕ) (x : ℝ × ℝ) => ((n:ℝ) + χ x.1)⁻¹) := by
  have h1 : Bd S1 (fun (n:ℕ) (x : ℝ × ℝ) => (0 : ℝ × ℝ →L[ℝ] ℝ) x + (n:ℝ)) :=
    Bd.affine sc1 (fun _ => 0) (fun n => (n:ℝ)) 0 (by simp)
  have h2 := h1.add sc1 (bd_χ.comp sc1 (Bd.fst sc1 (Bd.id sc1 (E := ℝ × ℝ))))
  simp only [zero_apply, zero_add] at h2
  exact Bd0.inv sc1 h2 (s := fun _ => 4) ⟨4, by norm_num, rfl⟩ fun n x => by
    have := χ_pos x.1
    have := n.cast_nonneg (α := ℝ)
    linarith
end Kop2

end

/-! ## part Q1 -/
section
open scoped ContDiff Topology
namespace Kop
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- C¹ extension across a point -/
lemma ext_one {u : E → F} (h0 : u 0 = 0) (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ 1 u x) {C ρ : ℝ}
    (hρ : 0 < ρ) (h1 : ∀ x, x ≠ 0 → ‖x‖ < ρ → ‖u x‖ ≤ C * ‖x‖ ^ 2)
    (h2 : ∀ x, x ≠ 0 → ‖x‖ < ρ → ‖fderiv ℝ u x‖ ≤ C * ‖x‖) :
    ContDiff ℝ 1 u ∧ fderiv ℝ u 0 = 0 := by
  have hball : ∀ᶠ x : E in 𝓝 0, ‖x‖ < ρ := by
    filter_upwards [Metric.ball_mem_nhds (0:E) hρ] with x hx
    simpa using hx
  have hd0 : HasFDerivAt u (0 : E →L[ℝ] F) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, h0, sub_zero, zero_apply]
    have : (fun x : E => u x) =O[𝓝 0] fun x => ‖x‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [hball] with x hx
      by_cases h : x = 0
      · simp [h, h0]
      · simpa using h1 x h hx
    refine this.trans_isLittleO ?_
    have := (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto
      (tendsto_norm_zero (E := E))
    exact Asymptotics.isLittleO_norm_right.1 this
  have hdiff : Differentiable ℝ u := fun x => by
    by_cases h : x = 0
    · rw [h]; exact hd0.differentiableAt
    · exact (hs x h).differentiableAt (by simp)
  refine ⟨contDiff_one_iff_fderiv.2 ⟨hdiff, continuous_iff_continuousAt.2 fun x => ?_⟩, hd0.fderiv⟩
  by_cases h : x = 0
  · subst h
    rw [ContinuousAt, hd0.fderiv]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hC : Filter.Tendsto (fun x : E => |C| * ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_norm_zero (E := E)).const_mul |C|
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hC
    filter_upwards [hball] with x hx
    by_cases h : x = 0
    · simp [h, hd0.fderiv]
    · exact (h2 x h hx).trans (by gcongr; exact le_abs_self C)
  · exact ((hs x h).fderiv_right (m := 0) (by simp)).continuousAt

/-- C² extension across a point -/
lemma ext_two {e : E → F} (h0 : e 0 = 0) (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 e x) {C ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ k ≤ 2, ∀ x, x ≠ 0 → ‖x‖ < ρ → ‖iteratedFDeriv ℝ k e x‖ ≤ C * ‖x‖ ^ 2) :
    ContDiff ℝ 2 e ∧ fderiv ℝ e 0 = 0 := by
  have hle : ∀ x : E, x ≠ 0 → ‖x‖ < ρ → C * ‖x‖ ^ 2 ≤ C * ‖x‖ := fun x hx hxρ => by
    have hp : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
    have hC : 0 ≤ C := by
      by_contra! hC
      have := (norm_nonneg _).trans (h 0 (by omega) x hx hxρ)
      nlinarith
    gcongr
    rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) (hxρ.le.trans hρ1)
  have h1 := ext_one h0 (fun x hx => (hs x hx).of_le (by norm_num)) hρ
    (fun x hx hxρ => by simpa using h 0 (by omega) x hx hxρ) (fun x hx hxρ => by
      rw [← norm_iteratedFDeriv_one]; exact (h 1 (by omega) x hx hxρ).trans (hle x hx hxρ))
  refine ⟨?_, h1.2⟩
  have h2 := ext_one (u := fderiv ℝ e) h1.2
    (fun x hx => (hs x hx).fderiv_right (m := 1) (by norm_num)) hρ
    (fun x hx hxρ => by rw [← norm_iteratedFDeriv_one]; exact h 1 (by omega) x hx hxρ)
    (fun x hx hxρ => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (h 2 le_rfl x hx hxρ).trans (hle x hx hxρ))
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  exact ⟨h1.1.differentiable (by simp), by simp, h2.1⟩
end
end Kop

end

/-! ## part Q2 -/
section
open scoped ContDiff Topology
namespace Kop
abbrev P' := ℝ × ℝ
lemma two_le : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 (le_top : ((2:ℕ∞)) ≤ ⊤)
section
variable (K : ℝ) (p : ℕ)
/-- time as a function of `log |z|` -/
noncomputable def T0 (l : ℝ) : ℝ := K * Real.exp (-(p * l)) - l * Real.smoothTransition l
variable {K p} (hK : 0 < K) (hp : 1 ≤ p)
lemma lst_mono : Monotone fun l : ℝ => l * Real.smoothTransition l := by
  intro a b h
  simp only
  rcases le_total a 0 with ha | ha
  · rw [Real.smoothTransition.zero_of_nonpos ha, mul_zero]
    rcases le_total b 0 with hb | hb
    · rw [Real.smoothTransition.zero_of_nonpos hb, mul_zero]
    · exact mul_nonneg hb (Real.smoothTransition.nonneg _)
  · exact mul_le_mul h (Real.smoothTransition.monotone h) (Real.smoothTransition.nonneg _) (ha.trans h)
lemma T0_smooth : ContDiff ℝ ∞ (T0 K p) :=
  (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)).sub
    (contDiff_id.mul Real.smoothTransition.contDiff)
include hK hp in
lemma T0_deriv (l : ℝ) : ∃ d : ℝ, d < 0 ∧ HasDerivAt (T0 K p) d l := by
  have h1 : HasDerivAt (fun l : ℝ => l * Real.smoothTransition l)
      (deriv (fun l : ℝ => l * Real.smoothTransition l) l) l :=
    ((contDiff_id.mul Real.smoothTransition.contDiff (n := (⊤:ℕ∞))).differentiable (by simp) l).hasDerivAt
  have h2 : 0 ≤ deriv (fun l : ℝ => l * Real.smoothTransition l) l := lst_mono.deriv_nonneg
  have h3 : HasDerivAt (fun l : ℝ => K * Real.exp (-(p * l))) (K * (Real.exp (-(p * l)) * -(p * 1))) l :=
    ((((hasDerivAt_id l).const_mul (p:ℝ)).neg).exp).const_mul K
  refine ⟨_, ?_, h3.sub h1⟩
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have : 0 < K * (Real.exp (-(p * l)) * p) := by have := Real.exp_pos (-(p * l)); positivity
  linarith
include hK hp in
lemma T0_anti : StrictAnti (T0 K p) := by
  intro a b h
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1 := lst_mono h.le
  have h2 : Real.exp (-(p * b)) < Real.exp (-(p * a)) := Real.exp_lt_exp.2 (by nlinarith)
  simp only [T0] at h1 ⊢
  nlinarith
lemma T0_neg {l : ℝ} (h : l ≤ 0) : T0 K p l = K * Real.exp (-(p * l)) := by
  rw [T0, Real.smoothTransition.zero_of_nonpos h]; ring
include hK hp in
lemma T0_surj : Function.Surjective (T0 K p) := by
  intro y
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  refine mem_range_of_exists_le_of_exists_ge T0_smooth.continuous ⟨|y| + K + 1, ?_⟩
    ⟨-(|y| / K), ?_⟩
  · have h0 := abs_nonneg y
    rw [T0, Real.smoothTransition.one_of_one_le (by linarith)]
    have : Real.exp (-(p * (|y| + K + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ (p:ℝ) * (|y| + K + 1) := by positivity
      linarith)
    nlinarith [neg_abs_le y]
  · have h0 : 0 ≤ |y| / K := by positivity
    rw [T0_neg (by linarith)]
    have h1 := Real.add_one_le_exp (-(p * -(|y| / K)))
    have h2 : |y| / K ≤ -(p * -(|y| / K)) := by nlinarith
    calc y ≤ |y| := le_abs_self y
      _ = K * (|y| / K) := by field_simp
      _ ≤ _ := by gcongr; linarith

noncomputable def T0e (hK : 0 < K) (hp : 1 ≤ p) : ℝ ≃ ℝ :=
  Equiv.ofBijective (T0 K p) ⟨(T0_anti hK hp).injective, T0_surj hK hp⟩
/-- `log |z|` as a function of time -/
noncomputable def lam (hK : 0 < K) (hp : 1 ≤ p) : ℝ → ℝ := (T0e hK hp).symm
lemma T0_lam (t : ℝ) : T0 K p (lam hK hp t) = t := (T0e hK hp).apply_symm_apply t
lemma lam_T0 (l : ℝ) : lam hK hp (T0 K p l) = l := (T0e hK hp).symm_apply_apply l
lemma lam_smooth : ContDiff ℝ ∞ (lam hK hp) := contDiff_iff_contDiffAt.2 fun t => by
  obtain ⟨d, hd, h⟩ := T0_deriv hK hp (lam hK hp t)
  have := symm_smooth (n := ∞) (by simp) (T0e hK hp) (x := lam hK hp t) T0_smooth.contDiffAt
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd.ne)) (h.hasFDerivAt_equiv hd.ne)
  rwa [show T0e hK hp (lam hK hp t) = t from T0_lam hK hp t] at this
lemma lam_log {t : ℝ} (ht : K ≤ t) : lam hK hp t = -(Real.log (t / K) / p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have ht0 : 0 < t := lt_of_lt_of_le hK ht
  have h1 : 0 ≤ Real.log (t / K) := Real.log_nonneg (by rwa [le_div_iff₀ hK, one_mul])
  have h2 : T0 K p (-(Real.log (t / K) / p)) = t := by
    rw [T0_neg (by have : 0 ≤ Real.log (t / K) / p := by positivity
                   linarith)]
    rw [show -((p:ℝ) * -(Real.log (t / K) / p)) = Real.log (t / K) by field_simp,
      Real.exp_log (by positivity)]; field_simp
  conv_lhs => rw [← h2]
  exact lam_T0 hK hp _
lemma lam_anti : StrictAnti (lam hK hp) := by
  intro a b h
  by_contra! hh
  have := (T0_anti hK hp).antitone hh
  rw [T0_lam, T0_lam] at this; linarith

open Complex in
noncomputable def pr (x : P') : ℂ := Complex.exp ((lam hK hp x.1 : ℝ) + ((2 * Real.pi * x.2 : ℝ) : ℂ) * I)
lemma pr_ne (x : P') : pr hK hp x ≠ 0 := Complex.exp_ne_zero _
lemma pr_norm (x : P') : ‖pr hK hp x‖ = Real.exp (lam hK hp x.1) := by
  rw [pr, Complex.norm_exp]; simp
lemma pr_smooth : ContDiff ℝ ∞ (pr hK hp) := by
  have h1 : ContDiff ℝ ∞ fun x : P' => ((lam hK hp x.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((lam_smooth hK hp).comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun x : P' => ((2 * Real.pi * x.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
  exact (h1.add (h2.mul contDiff_const)).cexp
lemma pr_per (x : P') (k : ℤ) : pr hK hp (x + (0, (k:ℝ))) = pr hK hp x := by
  rw [pr, pr, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, add_zero]; push_cast; ring
lemma pr_inj {x y : P'} (h : pr hK hp x = pr hK hp y) : ∃ k : ℤ, x = y + (0, (k:ℝ)) := by
  have h1 : x.1 = y.1 := by
    have := congrArg norm h
    rw [pr_norm, pr_norm, Real.exp_eq_exp] at this
    exact (lam_anti hK hp).injective this
  rw [pr, pr, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, Prod.ext (by simpa using h1) ?_⟩
  have := congrArg Complex.im hk
  simp at this
  have hp := Real.pi_pos
  simp only [Prod.snd_add]
  have : 2 * Real.pi * x.2 = 2 * Real.pi * (y.2 + k) := by linarith
  exact mul_left_cancel₀ (by positivity) this

/-- local section -/
noncomputable def sec (K : ℝ) (p : ℕ) (θ₀ : ℝ) (z₀ z : ℂ) : P' :=
  (T0 K p (Real.log ‖z‖), θ₀ + Complex.arg (z / z₀) / (2 * Real.pi))
lemma pr_sec (x₀ : P') {z : ℂ} (hz : z ≠ 0) : pr hK hp (sec K p x₀.2 (pr hK hp x₀) z) = z := by
  have h0 := pr_ne hK hp x₀
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (0:ℝ) < ‖z‖ := norm_pos_iff.2 hz
  have hz0 : z / pr hK hp x₀ ≠ 0 := div_ne_zero hz h0
  have e1 : Complex.exp ((2 * Real.pi * x₀.2 : ℝ) * Complex.I) = pr hK hp x₀ / ‖pr hK hp x₀‖ := by
    rw [pr_norm, pr, Complex.exp_add, ← Complex.ofReal_exp]
    have : ((Real.exp (lam hK hp x₀.1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    field_simp
  have e2 := Complex.norm_mul_exp_arg_mul_I (z / pr hK hp x₀)
  rw [pr, sec]
  simp only [lam_T0]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn,
    show ((2 * Real.pi * (x₀.2 + (z / pr hK hp x₀).arg / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * x₀.2 : ℝ) : ℂ) * Complex.I + ((z / pr hK hp x₀).arg : ℂ) * Complex.I by
      push_cast; field_simp, Complex.exp_add, e1]
  have h3 : (‖pr hK hp x₀‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h0).ne'
  have h4 : (‖z‖ : ℂ) = ‖z / pr hK hp x₀‖ * ‖pr hK hp x₀‖ := by
    rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ _ h0]
  rw [h4]
  calc _ = ((‖z / pr hK hp x₀‖ : ℂ) * Complex.exp ((z / pr hK hp x₀).arg * Complex.I)) *
        pr hK hp x₀ := by field_simp
    _ = z := by rw [e2, div_mul_cancel₀ _ h0]
lemma sec_smooth {z₀ z : ℂ} (hz : z ≠ 0) (h : z / z₀ ∈ Complex.slitPlane) (θ₀ : ℝ) :
    ContDiffAt ℝ ∞ (sec K p θ₀ z₀) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz
  have h2 := T0_smooth (K := K) (p := p) |>.contDiffAt.comp z (h1.log (norm_ne_zero_iff.2 hz))
  have h3 : ContDiffAt ℝ ∞ Complex.arg (z / z₀) := by
    have : Complex.arg = fun w => (Complex.log w).im := by ext w; exact (Complex.log_im w).symm
    rw [this]
    exact Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log h (n := ∞)).restrict_scalars ℝ)
  have h4 : ContDiffAt ℝ ∞ (fun z : ℂ => z / z₀) z := by
    simp only [div_eq_mul_inv]; exact contDiffAt_id.mul contDiffAt_const
  exact h2.prodMk (contDiffAt_const.add ((h3.comp z h4).div_const _))
lemma sec_self (x₀ : P') : sec K p x₀.2 (pr hK hp x₀) (pr hK hp x₀) = x₀ := by
  rw [sec, div_self (pr_ne hK hp x₀), pr_norm, Real.log_exp, T0_lam]; simp

lemma pr_surj {z : ℂ} (hz : z ≠ 0) : ∃ x, pr hK hp x = z := ⟨_, pr_sec hK hp (0, 0) hz⟩

/-- the plane map of a lift -/
noncomputable def pl (F : P' → P') (z : ℂ) : ℂ :=
  if z = 0 then 0 else pr hK hp (F (sec K p 0 (pr hK hp (0, 0)) z))
lemma pl_zero (F : P' → P') : pl hK hp F 0 = 0 := by simp [pl]
lemma F_int {F : P' → P'} (hF : ∀ x, F (x + (0, 1)) = F x + (0, 1)) (x : P') (k : ℤ) :
    F (x + (0, (k:ℝ))) = F x + (0, (k:ℝ)) := by
  induction k using Int.induction_on with
  | zero =>
    have : ((0:ℝ), ((0:ℤ):ℝ)) = 0 := by simp
    rw [this, add_zero, add_zero]
  | succ i ih =>
    have : ((0:ℝ), (((i:ℤ) + 1 : ℤ):ℝ)) = (0, ((i:ℤ):ℝ)) + (0, 1) := by simp
    rw [this, ← add_assoc, hF, ih, add_assoc]
  | pred i ih =>
    have : ((0:ℝ), ((-(i:ℤ) : ℤ):ℝ)) = (0, ((-(i:ℤ) - 1 : ℤ):ℝ)) + (0, 1) := by simp
    rw [this, ← add_assoc, hF, ← add_assoc] at ih
    exact add_right_cancel ih
lemma pl_pr {F : P' → P'} (hF : ∀ x, F (x + (0, 1)) = F x + (0, 1)) (x : P') :
    pl hK hp F (pr hK hp x) = pr hK hp (F x) := by
  rw [pl, if_neg (pr_ne hK hp x)]
  obtain ⟨k, hk⟩ := pr_inj hK hp (pr_sec hK hp (0, 0) (pr_ne hK hp x))
  simp only at hk
  rw [hk, F_int hF, pr_per]
lemma pl_smooth {F : P' → P'} (hF : ∀ x, F (x + (0, 1)) = F x + (0, 1)) (hF2 : ContDiff ℝ 2 F)
    {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ 2 (pl hK hp F) z := by
  obtain ⟨x, rfl⟩ := pr_surj hK hp hz
  have h1 : ContDiffAt ℝ 2 (fun z => pr hK hp (F (sec K p x.2 (pr hK hp x) z))) (pr hK hp x) :=
    ((pr_smooth hK hp).of_le two_le).contDiffAt.comp _
      (hF2.contDiffAt.comp _ ((sec_smooth hz (by rw [div_self hz]; simp) _).of_le
        two_le))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  conv_lhs => rw [← pr_sec hK hp x hw]
  exact pl_pr hK hp hF _
lemma pl_cont_zero {F : P' → P'} {W : ℝ} (hF1 : ∀ x, |(F x).1 - x.1| ≤ W) :
    ContinuousAt (pl hK hp F) 0 := by
  rw [ContinuousAt, pl_zero, Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨Real.exp (lam hK hp (T0 K p (Real.log ε) + W)), Real.exp_pos _, fun {z} hz => ?_⟩
  rw [dist_zero_right] at hz ⊢
  by_cases h : z = 0
  · rw [h, pl_zero, norm_zero]; exact hε
  rw [pl, if_neg h, pr_norm]
  set x := sec K p 0 (pr hK hp (0, 0)) z with hx
  have h1 : Real.log ‖z‖ < lam hK hp (T0 K p (Real.log ε) + W) := by
    rw [← Real.log_exp (lam hK hp _)]
    exact Real.log_lt_log (norm_pos_iff.2 h) hz
  have h2 : T0 K p (Real.log ε) + W < x.1 := by
    have := T0_anti hK hp h1
    rwa [T0_lam] at this
  have h3 := (abs_le.1 (hF1 x)).1
  have h4 : lam hK hp (F x).1 < Real.log ε := by
    have := lam_anti hK hp (show T0 K p (Real.log ε) < (F x).1 by linarith)
    rwa [lam_T0] at this
  calc _ < Real.exp (Real.log ε) := Real.exp_lt_exp.2 h4
    _ = ε := Real.exp_log hε

/-- the plane homeomorphism of a lift -/
noncomputable def plh (F : Equiv.Perm P') (hF : ∀ x, F (x + (0, 1)) = F x + (0, 1))
    (h1 : ContDiff ℝ 2 F) (h2 : ContDiff ℝ 2 ⇑F⁻¹) {W : ℝ} (hW : ∀ x, |(F x).1 - x.1| ≤ W) : ℂ ≃ₜ ℂ :=
  have hF' : ∀ x, F⁻¹ (x + (0, 1)) = F⁻¹ x + (0, 1) := fun x => by
    rw [Equiv.Perm.inv_eq_iff_eq, hF]; congr 1; exact (F.apply_symm_apply x).symm
  have hW' : ∀ x, |(F⁻¹ x).1 - x.1| ≤ W := fun x => by
    have := hW (F⁻¹ x)
    rw [show F (F⁻¹ x) = x from F.apply_symm_apply x] at this
    rwa [abs_sub_comm]
  { toFun := pl hK hp F
    invFun := pl hK hp ⇑F⁻¹
    left_inv := fun z => by
      by_cases h : z = 0
      · rw [h, pl_zero, pl_zero]
      · obtain ⟨x, rfl⟩ := pr_surj hK hp h
        rw [pl_pr hK hp hF, pl_pr hK hp hF']; congr 1; exact F.symm_apply_apply x
    right_inv := fun z => by
      by_cases h : z = 0
      · rw [h, pl_zero, pl_zero]
      · obtain ⟨x, rfl⟩ := pr_surj hK hp h
        rw [pl_pr hK hp hF', pl_pr hK hp hF]; congr 1; exact F.apply_symm_apply x
    continuous_toFun := continuous_iff_continuousAt.2 fun z => by
      by_cases h : z = 0
      · rw [h]; exact pl_cont_zero hK hp hW
      · exact (pl_smooth hK hp hF h1 h).continuousAt
    continuous_invFun := continuous_iff_continuousAt.2 fun z => by
      by_cases h : z = 0
      · rw [h]; exact pl_cont_zero hK hp hW'
      · exact (pl_smooth hK hp hF' h2 h).continuousAt }
end
end Kop

end

/-! ## part Q3 -/
section
open scoped ContDiff Topology
namespace Kop

lemma mul_bdC {f g : ℂ → ℂ} {n : ℕ} {x : ℂ} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    {A B : ℝ} (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 2 ^ n * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  obtain ⟨t₀, ht₀, hgt⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s₀, hs₀, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨s, hss, hso, hxs⟩ := mem_nhds_iff.1 (Filter.inter_mem hs₀ ht₀)
  have key := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := n) (n := n) (s := s) (x := x)
    (hfs.mono fun y hy => (hss hy).1) (hgt.mono fun y hy => (hss hy).2) hso.uniqueDiffOn hxs
    le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hso hxs] at key
  refine key.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen _ hso hxs, iteratedFDerivWithin_of_isOpen _ hso hxs,
          mul_assoc]
        gcongr
        · exact hA i hi'
        · exact hB _ (Nat.sub_le _ _)
    _ = 2 ^ n * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n

/-! ### the outer function -/
noncomputable def lamh : ℝ → ℝ := lam (K := 1/2) (p := 56) (by norm_num) (by norm_num)
noncomputable def Φo (y : P) : ℂ :=
  Complex.exp (((lamh (1 + y.1) - lamh 1 : ℝ) : ℂ) + ((2 * Real.pi * y.2 : ℝ) : ℂ) * Complex.I) - 1
lemma Φo_smooth : ContDiff ℝ ∞ Φo := by
  have h1 : ContDiff ℝ ∞ fun y : P => ((lamh (1 + y.1) - lamh 1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (((lam_smooth _ _).comp (contDiff_const.add contDiff_fst)).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun x : P => ((2 * Real.pi * x.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
  exact ((h1.add (h2.mul contDiff_const)).cexp).sub contDiff_const
lemma Φo_zero : Φo 0 = 0 := by simp [Φo]

lemma lam_diff {K : ℝ} (hK : 0 < K) {t t' : ℝ} (ht : K ≤ t) (ht' : K ≤ t') (h : t ≤ 2 * t') :
    lam (p := 56) hK (by norm_num) t' - lam (p := 56) hK (by norm_num) t =
      lamh (1 + (t' - t) / t) - lamh 1 := by
  have h0 : 0 < t := hK.trans_le ht
  have h0' : 0 < t' := hK.trans_le ht'
  have e : 1 + (t' - t) / t = t' / t := by field_simp; ring
  rw [e, lamh, lam_log hK _ ht, lam_log hK _ ht', lam_log _ _ (by norm_num : (1/2:ℝ) ≤ 1),
    lam_log _ _ (by rw [div_le_div_iff₀ two_pos h0]; linarith)]
  rw [Real.log_div h0.ne' hK.ne', Real.log_div h0'.ne' hK.ne',
    Real.log_div (by positivity) (by norm_num), Real.log_div h0'.ne' h0.ne',
    Real.log_div one_ne_zero (by norm_num), Real.log_one]
  ring

/-- the relative error in block coordinates -/
noncomputable def EE (A : ℕ → P → P) (n : ℕ) (y : P) : ℂ :=
  Φo ((A n y).1 * ((n:ℝ) + Kop2.χ y.1)⁻¹, (A n y).2)

lemma EE_sm {K : ℕ} (hK : 1 ≤ K) {A : ℕ → P → P} (h1 : ∀ n, ContDiff ℝ ∞ (A n)) {C : ℝ} (hC : 0 ≤ C)
    (h2 : ∀ k ≤ 2, ∀ n x, ‖iteratedFDeriv ℝ k (A n) x‖ ≤ C * ep K 55 n) :
    Kop2.Sm (ep K 55) (EE A) := by
  have e0 := ep_nonneg (K := K) (q := 55)
  have f1 : Kop2.Sm (ep K 55) (fun n y => (A n y).1) :=
    ⟨fun n => contDiff_fst.comp (h1 n), fun k hk => ⟨C, hC, fun n x =>
      (clm_left_bd (ContinuousLinearMap.fst ℝ ℝ ℝ) (cda (h1 n) k x)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans (h2 k hk n x))⟩⟩
  have f2 : Kop2.Sm (ep K 55) (fun n y => (A n y).2) :=
    ⟨fun n => contDiff_snd.comp (h1 n), fun k hk => ⟨C, hC, fun n x =>
      (clm_left_bd (ContinuousLinearMap.snd ℝ ℝ ℝ) (cda (h1 n) k x)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans (h2 k hk n x))⟩⟩
  exact ((f1.mul e0 Kop2.bd_inv).pair e0 f2).outer' e0 (ep_le hK (by norm_num)) Φo_smooth Φo_zero

/-! ### the chart -/
noncomputable def HH (w : ℂ) : P := (Real.exp (-(56 * Real.log ‖w‖)), Complex.arg w / (2 * Real.pi))
lemma HH_smooth : ContDiffAt ℝ ∞ HH 1 := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) 1 := contDiffAt_norm ℝ one_ne_zero
  have h3 : ContDiffAt ℝ ∞ Complex.arg 1 := by
    have : Complex.arg = fun w => (Complex.log w).im := by ext w; exact (Complex.log_im w).symm
    rw [this]
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log (by simp) (n := ∞)).restrict_scalars ℝ)
  exact ((contDiffAt_const.mul (h1.log (by simp))).neg.exp).prodMk (h3.div_const _)

noncomputable def yy (z₀ : ℂ) (τ : ℝ) (c : P) (z : ℂ) : P :=
  (((τ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (HH (z₀⁻¹ * z))) + c

lemma yy_smooth {z₀ : ℂ} (hz : z₀ ≠ 0) (τ : ℝ) (c : P) : ContDiffAt ℝ ∞ (yy z₀ τ c) z₀ := by
  have h : ContDiffAt ℝ ∞ (fun z => HH (z₀⁻¹ * z)) z₀ := by
    refine ContDiffAt.comp (g := HH) z₀ ?_ (contDiffAt_const.mul contDiffAt_id)
    rw [inv_mul_cancel₀ hz]; exact HH_smooth
  exact ((ContinuousLinearMap.contDiff _).contDiffAt.comp z₀ h).add contDiffAt_const

lemma yy_bd : ∃ B : ℝ, 1 ≤ B ∧ ∀ (z₀ : ℂ) (τ : ℝ) (c : P), z₀ ≠ 0 → ‖z₀‖ ≤ 1 → 0 ≤ τ →
    τ ≤ 2 ^ 55 * ‖z₀‖⁻¹ → ∀ i, 1 ≤ i → i ≤ 2 →
    ‖iteratedFDeriv ℝ i (yy z₀ τ c) z₀‖ ≤ (2 ^ 56 * B * ‖z₀‖⁻¹ ^ 2) ^ i := by
  let B := 1 + ‖iteratedFDeriv ℝ 1 HH 1‖ + ‖iteratedFDeriv ℝ 2 HH 1‖
  have hB : 1 ≤ B := by
    have := norm_nonneg (iteratedFDeriv ℝ 1 HH 1); have := norm_nonneg (iteratedFDeriv ℝ 2 HH 1)
    simp only [B]; linarith
  have hB1 : ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j HH 1‖ ≤ B := fun j h1 h2 => by
    have := norm_nonneg (iteratedFDeriv ℝ 1 HH 1); have := norm_nonneg (iteratedFDeriv ℝ 2 HH 1)
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · simp only [B]; linarith
    · simp only [B]; linarith
  refine ⟨B, hB, fun z₀ τ c hz hz1 hτ0 hτ i h1 h2 => ?_⟩
  set R := ‖z₀‖⁻¹ with hR
  have R1 : 1 ≤ R := (one_le_inv₀ (norm_pos_iff.2 hz)).2 hz1
  let l : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ z₀⁻¹
  have hl : ‖l‖ ≤ R := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
    simp [l, hR]
  let L := ((τ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hL : ‖L‖ ≤ 2 ^ 55 * R := by
    have h55 : (1:ℝ) ≤ 2 ^ 55 * R := by nlinarith [show (1:ℝ) ≤ 2 ^ 55 by norm_num]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [smul_apply, ContinuousLinearMap.coe_fst', norm_smul]
      rw [Real.norm_of_nonneg hτ0]
      exact mul_le_mul hτ (norm_fst_le x) (norm_nonneg _) (by linarith)
    · simp only [ContinuousLinearMap.coe_snd']
      exact (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) h55)
  have e1 : l z₀ = 1 := inv_mul_cancel₀ hz
  have hH : ContDiffAt ℝ ∞ HH (l z₀) := by rw [e1]; exact HH_smooth
  have hi : ((i:ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have s1 : ContDiffAt ℝ i (HH ∘ l) z₀ := (hH.of_le hi).comp z₀ l.contDiff.contDiffAt
  have b1 : ‖iteratedFDeriv ℝ i (HH ∘ l) z₀‖ ≤ i.factorial * B * R ^ i :=
    comp_bd (D := R) h1 (hH.of_le hi) l.contDiff.contDiffAt
      (fun j h3 h4 => by rw [e1]; exact hB1 j h3 (h4.trans h2)) fun j h3 h4 => by
        have := aff_bd l 0 h3 z₀
        simp only [add_zero] at this
        exact (this.trans hl).trans (le_self_pow₀ R1 (by omega))
  have b2 := clm_left_bd L s1
  have b3 : ‖iteratedFDeriv ℝ i (yy z₀ τ c) z₀‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i (HH ∘ l) z₀‖ + 0 :=
    add_bd (f := fun z => L ((HH ∘ l) z)) (g := fun _ => c) (L.contDiff.contDiffAt.comp z₀ s1)
      contDiffAt_const b2 (by rw [iteratedFDeriv_const_of_ne (by omega)]; simp)
  have hf : (i.factorial : ℝ) ≤ 2 := by have := Nat.factorial_le h2; exact_mod_cast this
  rw [add_zero] at b3
  calc _ ≤ 2 ^ 55 * R * (2 * B * R ^ i) := b3.trans (by gcongr; exact b1.trans (by gcongr))
    _ = 2 ^ 56 * B * R * R ^ i := by ring
    _ ≤ (2 ^ 56 * B * R ^ 2) ^ i := by
      have h5 : (1:ℝ) ≤ 2 ^ 56 * B := by nlinarith [show (1:ℝ) ≤ 2 ^ 56 by norm_num]
      obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      · exact le_of_eq (by ring)
      · calc _ = (2 ^ 56 * B) * R ^ 3 := by ring
          _ ≤ (2 ^ 56 * B) ^ 2 * R ^ 4 := by
            gcongr
            · exact le_self_pow₀ h5 (by norm_num)
            · norm_num
          _ = _ := by ring
end Kop

end

/-! ## part Q4 -/
section
open scoped ContDiff Topology
namespace Kop
lemma p56 : 1 ≤ 56 := by norm_num

set_option maxHeartbeats 1000000 in
theorem near_zero {K : ℕ} (hK : 4000 ≤ K) (h0 : (0:ℝ) < K) {F : P → P} (hS : Small K F)
    (hZ : ∀ x, F (x + (0, 1)) = F x + (0, 1)) (hd : ∀ x, |(F x).1 - x.1| ≤ 120) :
    ∃ C : ℝ, ∀ k ≤ 2, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 2 →
      ‖iteratedFDeriv ℝ k (fun z => pl h0 p56 F z - z) z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨C, hC, A, hA, hAb, hAF⟩ := hS
  obtain ⟨C', hC', hE⟩ := (EE_sm (by omega) hA hC hAb).unif ep_nonneg
  have hEs := (EE_sm (by omega) hA hC hAb).1
  obtain ⟨B, hB, hy⟩ := yy_bd
  refine ⟨8 * C' * (2 ^ 56 * B) ^ 2 * 64, fun k hk z₀ hz hz2 => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ‖z₀‖⁻¹ := ⟨_, rfl⟩
  have nz : 0 < ‖z₀‖ := norm_pos_iff.2 hz
  have R2 : 2 < R := by rw [hR, lt_inv_comm₀ two_pos nz]; linarith
  have K4 : (4000:ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (n:ℝ) + 1 ≤ R ∧ R ≤ n + 2 := by
    refine ⟨⌊R⌋₊ - 1, ?_⟩
    have h1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by push_cast; linarith)
    have h2 := Nat.floor_le (by linarith : 0 ≤ R)
    have h3 := Nat.lt_floor_add_one R
    rw [Nat.cast_sub h1]; push_cast; constructor <;> linarith
  have n0 : (0:ℝ) ≤ n := n.cast_nonneg
  have hT : ∀ z : ℂ, ‖z‖ ≤ 1 → T0 K 56 (Real.log ‖z‖) = K * Real.exp (-(56 * Real.log ‖z‖)) :=
    fun z hz1 => by rw [T0_neg (Real.log_nonpos (norm_nonneg _) hz1)]; norm_num
  have hexp : Real.exp (-(56 * Real.log ‖z₀‖)) = R ^ 56 := by
    rw [show -(56 * Real.log ‖z₀‖) = ((56:ℕ):ℝ) * Real.log R by
      rw [hR, Real.log_inv]; push_cast; ring, Real.exp_nat_mul, Real.exp_log (by linarith)]
  obtain ⟨t₀, ht₀'⟩ : ∃ t₀, t₀ = T0 K 56 (Real.log ‖z₀‖) := ⟨_, rfl⟩
  have ht₀ : t₀ = K * R ^ 56 := by rw [ht₀', hT _ (by linarith), hexp]
  obtain ⟨x₀, hx₀⟩ := pr_surj h0 p56 hz
  have sec_c : ContinuousAt (sec K 56 x₀.2 z₀) z₀ :=
    (sec_smooth hz (by rw [div_self hz]; simp) _).continuousAt
  have sec1 : ∀ᶠ z in 𝓝 z₀, |(sec K 56 x₀.2 z₀ z).1 - t₀| < 1 := by
    have h1 : ContinuousAt (fun z => |(sec K 56 x₀.2 z₀ z).1 - t₀|) z₀ :=
      ((continuous_fst.continuousAt.comp sec_c).sub continuousAt_const).abs
    refine h1.eventually_lt continuousAt_const ?_
    simp [sec, ← ht₀']
  obtain ⟨Nn, hNn⟩ : ∃ Nn : ℝ, Nn = N K 55 n := ⟨_, rfl⟩
  have hNK : Nn = K * ((n:ℝ) + 1) ^ 55 := by rw [hNn, N_eq]
  have Npos : 4000 ≤ Nn := by rw [hNn]; exact K4.trans (Nat.cast_le.2 (K_le_N (q := 55) n))
  have hMN : (M K n : ℝ) = (n + 1) * Nn := by rw [hNK, M_eq]; ring
  have tM : (M K n : ℝ) ≤ t₀ := by rw [ht₀, M_eq]; gcongr
  have tM' : t₀ ≤ M K (n+1) := by
    rw [ht₀, M_eq]; push_cast; gcongr; linarith
  have tbig : K * 2 ≤ t₀ := by
    rw [ht₀]; gcongr
    exact R2.le.trans (le_self_pow₀ (by linarith) (by norm_num))
  let c : P := (-((M K n : ℝ) / Nn), x₀.2)
  have key : (fun z => pl h0 p56 F z - z) =ᶠ[𝓝 z₀] fun z => z * EE A n (yy z₀ (t₀ / Nn) c z) := by
    have n1 : ∀ᶠ z : ℂ in 𝓝 z₀, ‖z‖ < 1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [isOpen_ne.mem_nhds hz, n1, sec1] with z hz' hz1 hs
    have e1 := pr_sec h0 p56 x₀ hz'
    rw [hx₀] at e1
    have ex1 : (sec K 56 x₀.2 z₀ z).1 = K * Real.exp (-(56 * Real.log ‖z‖)) := hT z hz1.le
    have ex2 : (sec K 56 x₀.2 z₀ z).2 = x₀.2 + Complex.arg (z / z₀) / (2 * Real.pi) := rfl
    obtain ⟨x, hx⟩ : ∃ x, x = sec K 56 x₀.2 z₀ z := ⟨_, rfl⟩
    rw [← hx] at e1 ex1 ex2 hs
    have hs' := abs_lt.1 hs
    have ex1' : x.1 = t₀ * Real.exp (-(56 * Real.log ‖z₀⁻¹ * z‖)) := by
      rw [ht₀, ← hexp, norm_mul, norm_inv, Real.log_mul (inv_ne_zero nz.ne') (norm_ne_zero_iff.2 hz'),
        Real.log_inv, mul_assoc, ← Real.exp_add, ex1]
      congr 2; ring
    have ey : yy z₀ (t₀ / Nn) c z = ((x.1 - M K n) / Nn, x.2) := by
      ext
      · simp [yy, HH, c]
        have : -(56 * (-Real.log ‖z₀‖ + Real.log ‖z‖)) = -(56 * Real.log ‖z₀⁻¹ * z‖) := by
          rw [norm_mul, norm_inv, Real.log_mul (inv_ne_zero nz.ne') (norm_ne_zero_iff.2 hz'),
            Real.log_inv]
        rw [ex1', norm_mul, norm_inv]; ring
      · simp only [yy, HH, c, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
          Prod.snd_add]
        rw [ex2, div_eq_inv_mul z z₀]; ring
    have hF := hAF n x (by linarith) (by linarith)
    rw [← hNn] at hF
    have t1 := congrArg Prod.fst hF
    have t2 := congrArg Prod.snd hF
    simp only at t1 t2
    have hdx := abs_le.1 (hd x)
    have ld := lam_diff h0 (t := x.1) (t' := (F x).1) (by linarith) (by linarith) (by linarith)
    have xp : 0 < x.1 := by linarith
    have hv : -1/4 ≤ (x.1 - M K n) / Nn := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have eq : (A n ((x.1 - M K n) / Nn, x.2)).1 * ((n:ℝ) + Kop2.χ ((x.1 - M K n) / Nn))⁻¹ =
        ((F x).1 - x.1) / x.1 := by
      have e3 : (n:ℝ) + Kop2.χ ((x.1 - M K n) / Nn) = x.1 / Nn := by
        rw [Kop2.χ_big hv, hMN]; field_simp; ring
      rw [e3, t1, inv_div]; field_simp; ring
    have e4 : pl h0 p56 F z - z = pr h0 p56 (F x) - pr h0 p56 x := by
      rw [← pl_pr h0 p56 hZ x, e1]
    rw [e4, ey, EE]
    simp only
    rw [eq, Φo]
    simp only
    rw [← ld]
    conv_rhs => rw [← e1]
    rw [mul_sub, mul_one]
    congr 1
    rw [pr, pr, ← Complex.exp_add, t2]
    congr 1
    push_cast; ring
  rw [(key.iteratedFDeriv ℝ k).eq_of_nhds]
  have hτ0 : 0 ≤ t₀ / Nn := div_nonneg (by linarith) (by linarith)
  have hR1 : R ≤ 2 * ((n:ℝ) + 1) := by linarith
  have R0 : 0 ≤ R := by linarith
  have hτ : t₀ / Nn ≤ 2 ^ 55 * ‖z₀‖⁻¹ := by
    rw [← hR, div_le_iff₀ (by linarith), ht₀, hNK]
    calc (K:ℝ) * R ^ 56 = K * R * R ^ 55 := by ring
      _ ≤ K * R * (2 * ((n:ℝ) + 1)) ^ 55 := by gcongr
      _ = _ := by ring
  have hyb := hy z₀ (t₀ / Nn) c hz (by linarith) hτ0 hτ
  rw [← hR] at hyb
  have ys := yy_smooth hz (t₀ / Nn) c
  have Q0 := ep_nonneg (K := K) (q := 55) n
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ 56 * B * R ^ 2 := ⟨_, rfl⟩
  rw [← hD] at hyb
  have D1 : 1 ≤ D := by
    rw [hD]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hB)
      (one_le_pow₀ (by linarith))
  have cd : ∀ i : ℕ, ContDiffAt ℝ i (yy z₀ (t₀ / Nn) c) z₀ := fun i =>
    ys.of_le (by exact_mod_cast le_top)
  have g1 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z : ℂ => z) z₀‖ ≤ 1 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [norm_iteratedFDeriv_zero]; linarith
    · have := aff_bd (ContinuousLinearMap.id ℝ ℂ) 0 h z₀
      simp only [add_zero] at this
      exact this.trans ContinuousLinearMap.norm_id_le
  have g2 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z => EE A n (yy z₀ (t₀ / Nn) c z)) z₀‖ ≤
      2 * (C' * ep K 55 n) * D ^ 2 := fun i hi => by
    have hC0 : 0 ≤ C' * ep K 55 n := mul_nonneg (by linarith) Q0
    rcases Nat.eq_zero_or_pos i with rfl | h
    · have := hE 0 (by omega) n (yy z₀ (t₀ / Nn) c z₀)
      rw [norm_iteratedFDeriv_zero] at this ⊢
      refine this.trans ?_
      nlinarith [one_le_pow₀ D1 (n := 2)]
    · refine (comp_bd (g := EE A n) (f := yy z₀ (t₀ / Nn) c) h (cda (hEs n) i _) (cd i)
        (fun j _ hj => hE j (by omega) n _) fun j h1 h2 => hyb j h1 (by omega)).trans ?_
      have : (i.factorial : ℝ) ≤ 2 := by
        have := Nat.factorial_le (hi.trans hk); exact_mod_cast this
      have : D ^ i ≤ D ^ 2 := pow_le_pow_right₀ D1 (by omega)
      gcongr
  refine (mul_bdC contDiffAt_id ((cda (hEs n) k _).comp z₀ (cd k)) g1 g2).trans ?_
  have e5 : ep K 55 n * R ^ 6 ≤ 64 := by
    rw [ep, ← hNn, hNK, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have n1 : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith
    calc ((n:ℝ) + 1) * R ^ 6 ≤ (n + 1) * (2 * ((n:ℝ) + 1)) ^ 6 := by gcongr
      _ = 64 * (1 * ((n:ℝ) + 1) ^ 7) := by ring
      _ ≤ 64 * (K * ((n:ℝ) + 1) ^ 55) := by
        gcongr
        · linarith
        · norm_num
  have e6 : ep K 55 n * R ^ 4 ≤ 64 * ‖z₀‖ ^ 2 := by
    have : R * ‖z₀‖ = 1 := by rw [hR]; exact inv_mul_cancel₀ nz.ne'
    calc ep K 55 n * R ^ 4 = ep K 55 n * R ^ 4 * (R * ‖z₀‖) ^ 2 := by rw [this]; ring
      _ = ep K 55 n * R ^ 6 * ‖z₀‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h2k : (2:ℝ) ^ k ≤ 4 := by
    calc (2:ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
      _ = 4 := by norm_num
  calc _ ≤ 4 * (1 * (2 * (C' * ep K 55 n) * D ^ 2)) := by gcongr
    _ = 8 * C' * (2 ^ 56 * B) ^ 2 * (ep K 55 n * R ^ 4) := by rw [hD]; ring
    _ ≤ 8 * C' * (2 ^ 56 * B) ^ 2 * (64 * ‖z₀‖ ^ 2) := by gcongr
    _ = _ := by ring

theorem plh_c2 {K : ℕ} (hK : 4000 ≤ K) (h0 : (0:ℝ) < K) {F : Equiv.Perm P} (hS : Small K F)
    (hZ : ∀ x, F (x + (0, 1)) = F x + (0, 1)) (h1 : ContDiff ℝ 2 F) (h2 : ContDiff ℝ 2 ⇑F⁻¹)
    (hd : ∀ x, |(F x).1 - x.1| ≤ 120) :
    ContDiff ℝ 2 (plh h0 p56 F hZ h1 h2 hd) ∧ ContDiff ℝ 2 (plh h0 p56 F hZ h1 h2 hd).symm := by
  obtain ⟨C, hC⟩ := near_zero hK h0 hS hZ hd
  have hZ' : ∀ x, F⁻¹ (x + (0, 1)) = F⁻¹ x + (0, 1) := fun x => by
    rw [Equiv.Perm.inv_eq_iff_eq, hZ, pinv]
  obtain ⟨q1, q2⟩ := ext_two (e := fun z => pl h0 p56 F z - z) (by simp [pl_zero])
    (fun z hz => (pl_smooth h0 p56 hZ h1 hz).sub contDiffAt_id) (C := C) (ρ := 1/2) (by norm_num)
    (by norm_num) hC
  have e : pl h0 p56 F = fun z => (pl h0 p56 F z - z) + z := by ext1 z; ring
  have s1 : ContDiff ℝ 2 (pl h0 p56 F) := by rw [e]; exact q1.add contDiff_id
  refine ⟨s1, contDiff_iff_contDiffAt.2 fun z => ?_⟩
  by_cases hz : z = 0
  · have d : HasFDerivAt (pl h0 p56 F) ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) 0 := by
      have d1 := ((q1.differentiable (by norm_num)) 0).hasFDerivAt
      rw [q2] at d1
      have d2 := d1.add (hasFDerivAt_id (𝕜 := ℝ) (0:ℂ))
      rw [zero_add] at d2
      rw [e]; exact d2
    have := symm_smooth (n := 2) (by norm_num) (plh h0 p56 F hZ h1 h2 hd).toEquiv (x := 0)
      s1.contDiffAt (ContinuousLinearEquiv.refl ℝ ℂ) d
    have e0 : (plh h0 p56 F hZ h1 h2 hd).toEquiv 0 = 0 := pl_zero h0 p56 F
    rw [e0] at this
    rw [hz]; exact this
  · exact pl_smooth h0 p56 hZ' h2 hz
end Kop

end

/-! ## the topological part -/
section
namespace KopWit
open OMA.S_mo_168550
def KopellClaim : Prop :=
    ∀ f g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 2 f → ContDiff ℝ 2 f.symm → ContDiff ℝ 2 g → ContDiff ℝ 2 g.symm →
      (∀ x, f (g x) = g (f x)) → f 0 = 0 → g 0 = 0 →
      ∀ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U → 0 ∈ U → closure (f '' U) ⊆ U →
        ⋂ n : ℕ, (⇑f)^[n] '' U = {0} →
      ∀ c₀ : Set (EuclideanSpace ℝ (Fin 2)), IsSimpleClosedCurve c₀ → c₀ ⊆ U → 0 ∈ inside c₀ →
        (∀ x ∈ c₀, g x = x) → f '' c₀ ⊆ inside c₀ →
      ∀ c : Set (EuclideanSpace ℝ (Fin 2)), IsSimpleClosedCurve c → 0 ∈ inside c →
        c ⊆ (c₀ ∪ inside c₀) \ inside (f '' c₀) →
          ¬ g '' c ⊆ inside c

open Metric
abbrev E := EuclideanSpace ℝ (Fin 2)

lemma round (r : ℝ) (hr : 0 < r) : IsSimpleClosedCurve (sphere (0:E) r) := by
  let e := Complex.orthonormalBasisOneI.repr
  refine ⟨fun z => r • e (z:ℂ), by fun_prop,
    ?_, ?_⟩
  · intro z w he
    exact Circle.coe_injective (e.injective ((smul_right_injective E hr.ne') he))
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, e.norm_map, Circle.norm_coe, mul_one]
    · intro hx
      have hn : ‖x‖ = r := by simpa [mem_sphere] using hx
      refine ⟨⟨e.symm (r⁻¹ • x), ?_⟩, ?_⟩
      · change e.symm (r⁻¹ • x) ∈ sphere (0:ℂ) 1
        simp [hn, abs_of_pos hr, hr.ne']
      · change r • e (e.symm (r⁻¹ • x)) = x
        rw [e.apply_symm_apply, smul_inv_smul₀ hr.ne']

lemma round_inside (r : ℝ) (hr : 0 < r) : inside (sphere (0:E) r) = ball 0 r := by
  ext x
  rw [mem_ball, dist_zero_right]
  constructor
  · rintro ⟨hx,hb⟩
    replace hx : ‖x‖ ≠ r := by simpa [mem_sphere] using hx
    by_contra! h
    have hgt := lt_of_le_of_ne h (Ne.symm hx)
    let ray := fun t : ℝ => t • x
    have hh : IsPreconnected (ray '' Set.Ici 1) :=
      isPreconnected_Ici.image ray (by unfold ray; fun_prop)
    have hsub : ray '' Set.Ici 1 ⊆ connectedComponentIn (sphere (0:E) r)ᶜ x := by
      refine hh.subset_connectedComponentIn ⟨1, by simp, one_smul _ _⟩ ?_
      rintro _ ⟨t,ht,rfl⟩
      change 1 ≤ t at ht
      have hp : r < t * ‖x‖ := hgt.trans_le (le_mul_of_one_le_left (norm_nonneg _) ht)
      simpa [Set.mem_compl_iff, mem_sphere, ray, norm_smul, abs_of_pos (show 0 < t by linarith)]
        using hp.ne'
    obtain ⟨M,hM⟩ := (hb.subset hsub).subset_closedBall (0:E)
    obtain ⟨t,htm⟩ := exists_gt (max (1:ℝ) (M/‖x‖))
    obtain ⟨ht,ht'⟩ := max_lt_iff.mp htm
    have hq := hM (show ray t ∈ ray '' Set.Ici 1 from ⟨t, ht.le,rfl⟩)
    rw [mem_closedBall, dist_zero_right] at hq
    simp only [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<t by linarith)] at hq
    exact (not_lt_of_ge hq) ((div_lt_iff₀ (hr.trans hgt)).mp ht')
  · intro hx
    have hnot : x ∉ sphere (0:E) r := by simpa [mem_sphere] using hx.ne
    refine ⟨hnot, (isBounded_ball (x := (0:E)) (r := r)).subset ?_⟩
    intro y hy
    rw [mem_ball, dist_zero_right]
    by_contra! h
    obtain ⟨z,hz,he⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hnot) hy continuous_norm.continuousOn (show r ∈ Set.Icc ‖x‖ ‖y‖ from ⟨hx.le,h⟩)
    exact connectedComponentIn_subset _ _ hz (by simpa [mem_sphere] using he)

theorem witness (f g : E ≃ₜ E)
    (hf : ContDiff ℝ 2 f) (hf' : ContDiff ℝ 2 f.symm)
    (hg : ContDiff ℝ 2 g) (hg' : ContDiff ℝ 2 g.symm)
    (hc : ∀ x, f (g x) = g (f x)) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hd : ∀ n, r (n+1) < r n)
    (hlim : ∀ ε > 0, ∃ n, r n < ε)
    (hstep : ∀ n x, ‖x‖ < r n → ‖f x‖ < r (n+1))
    (hbd : ∀ x, ‖x‖ = r 1 ↔ ‖f x‖ = r 2)
    (hfix : ∀ x, ‖x‖ = r 1 → g x = x)
    (a : ℝ) (ha : r 2 < a) (ha' : a < r 1)
    (hmove : ∀ x, ‖x‖ = a → ‖g x‖ < a) : ¬KopellClaim := by
  have hU : closure (f '' ball (0:E) (r 0)) ⊆ ball (0:E) (r 0) := by
    have hs : f '' ball (0:E) (r 0) ⊆ ball (0:E) (r 1) := by
      rintro _ ⟨x,hx,rfl⟩
      simpa [mem_ball] using hstep 0 x (by simpa [mem_ball] using hx)
    exact (closure_mono hs).trans (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (hd 0)))
  have hshrink : ⋂ n : ℕ, (⇑f)^[n] '' ball (0:E) (r 0) = {0} := by
    ext x
    rw [Set.mem_iInter,Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra! h
      obtain ⟨n,hn⟩ := hlim ‖x‖ (norm_pos_iff.mpr h)
      obtain ⟨y,hy,rfl⟩ := hx n
      have hB : ∀ i, ‖(⇑f)^[i] y‖ < r i := by
        intro i
        induction i with
        | zero => simpa [mem_ball] using hy
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact hstep j _ ih
      exact (hB n).not_ge hn.le
    · rintro rfl n
      exact ⟨0, mem_ball_self (hr 0), Function.iterate_fixed hf0 n⟩
  have hfs : f '' sphere (0:E) (r 1) = sphere (0:E) (r 2) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mem_sphere, dist_zero_right, ← hbd]
      simpa [mem_sphere] using hy
    · intro hx
      refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
      rw [mem_sphere, dist_zero_right,hbd,f.apply_symm_apply]
      simpa [mem_sphere] using hx
  have ha0 := (hr 2).trans ha
  intro h
  apply h f g hf hf' hg hg' hc hf0 hg0 _ isOpen_ball (mem_ball_self (hr 0)) hU hshrink _
    (round _ (hr 1)) (sphere_subset_ball (hd 0)) (by rw [round_inside _ (hr 1)]; exact mem_ball_self (hr 1))
    (fun x hx => hfix x (by simpa [mem_sphere] using hx))
    (by rw [hfs,round_inside _ (hr 1)];exact sphere_subset_ball (hd 1))
    _ (round _ ha0) (by rw [round_inside _ ha0];exact mem_ball_self ha0)
  swap
  · rw [round_inside _ ha0]
    rintro _ ⟨x,hx,rfl⟩
    simpa [mem_ball] using hmove x (by simpa [mem_sphere] using hx)
  · rw [round_inside _ (hr 1),hfs,round_inside _ (hr 2)]
    intro x hx
    exact ⟨Or.inr (sphere_subset_ball ha' hx), by
      rw [mem_ball,mem_sphere.mp hx]
      exact ha.not_gt⟩

end KopWit

end

/-! ## conclusion -/
section
open scoped ContDiff Topology
namespace Kop

lemma Gf_int (y : ℝ) (m : ℕ) : Gf 1 ((m:ℝ), y) = ((m:ℝ), y) := by
  have h0 : fU.act (-1) 0 = 0 := by
    simp [Flow.act, Flow.disp, Flow.im, Flow.re, fU]
    norm_num
  have h := act_add_int fU (-1) 0 m
  rw [h0, zero_add] at h
  have h' : fU.act (-1) (m:ℝ) = m := by simpa using h
  simp only [Gf, h']; ext <;> simp
lemma Gf_half (y : ℝ) (m : ℕ) : (m:ℝ) + 1/2 < (Gf 1 ((m:ℝ) + 1/2, y)).1 := by
  have h0 : fU.act (-1) (1/2) = 1/2 + 1/4 := by
    have e : 2 * Real.pi * (1/2) = Real.pi := by ring
    have h2 : Real.arctan (1:ℝ) = Real.pi / 4 := Real.arctan_one
    simp only [Flow.act, Flow.disp, Flow.im, Flow.re, fU, e, Real.cos_pi, Real.sin_pi]
    norm_num
    field_simp; norm_num
  have h := act_add_int fU (-1) (1/2) m
  have h' : fU.act (-1) ((m:ℝ) + 1/2) = 1/2 + 1/4 + m := by
    rw [add_comm (m:ℝ)]; rw [h0] at h; exact_mod_cast h
  simp only [Gf, h']; linarith

/-- the levels -/
noncomputable def lev (m : ℕ) : ℕ → ℝ
  | 0 => (m:ℝ) - 1
  | 1 => m
  | (k+2) => (m:ℝ) + 1 + k / 2

open KopWit in
theorem final : ¬ KopellClaim := by
  obtain ⟨K, hK, F, G, H⟩ := lift_pair
  have K4 : (4000:ℝ) ≤ K := by exact_mod_cast hK
  have h0 : (0:ℝ) < K := by linarith
  have dF : ∀ x, |(F x).1 - x.1| ≤ 120 := fun x => by
    have := abs_le.1 (H.dF x); rw [abs_le]; constructor <;> linarith
  have dG : ∀ x, |(G x).1 - x.1| ≤ 120 := fun x => (H.dG x).trans (by norm_num)
  have sF1 := H.smF.1.of_le two_le
  have sF2 := H.smF.2.of_le two_le
  have sG1 := H.smG.1.of_le two_le
  have sG2 := H.smG.2.of_le two_le
  obtain ⟨cF, cF'⟩ := plh_c2 hK h0 H.sF H.perF sF1 sF2 dF
  obtain ⟨cG, cG'⟩ := plh_c2 hK h0 H.sG H.perG sG1 sG2 dG
  set f := plh h0 p56 F H.perF sF1 sF2 dF with hf
  set g := plh h0 p56 G H.perG sG1 sG2 dG with hg
  have f0 : f 0 = 0 := pl_zero h0 p56 F
  have g0 : g 0 = 0 := pl_zero h0 p56 G
  have fp : ∀ x, f (pr h0 p56 x) = pr h0 p56 (F x) := pl_pr h0 p56 H.perF
  have gp : ∀ x, g (pr h0 p56 x) = pr h0 p56 (G x) := pl_pr h0 p56 H.perG
  let e := Complex.orthonormalBasisOneI.repr
  let ρ : ℝ → ℝ := fun t => Real.exp (lam h0 p56 t)
  have ρa : StrictAnti ρ := fun a b h => Real.exp_lt_exp.2 (lam_anti h0 p56 h)
  have ρp : ∀ t, 0 < ρ t := fun t => Real.exp_pos _
  have nr : ∀ x, ‖pr h0 p56 x‖ = ρ x.1 := pr_norm h0 p56
  -- polar decomposition
  have pol : ∀ z : ℂ, z = 0 ∨ ∃ x, z = pr h0 p56 x := fun z => by
    by_cases h : z = 0
    · exact Or.inl h
    · obtain ⟨x, hx⟩ := pr_surj h0 p56 h; exact Or.inr ⟨x, hx.symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 10 = K := ⟨K - 10, by omega⟩
  have hm' : (m:ℝ) + 10 = K := by exact_mod_cast hm
  have F1 : ∀ x : P, x.1 ≤ (K:ℝ) → (F x).1 = x.1 + 1 := fun x hx => by rw [H.F0 x hx, T_apply]
  have F2 : ∀ x : P, x.1 + 1/2 ≤ (F x).1 := fun x => by have := abs_le.1 (H.dF x); linarith
  have key : ∀ (n : ℕ) (z : ℂ), ‖z‖ < ρ (lev m n) → ‖f z‖ < ρ (lev m (n+1)) := by
    intro n z hz
    rcases pol z with rfl | ⟨x, rfl⟩
    · rw [f0, norm_zero]; exact ρp _
    rw [fp, nr]; rw [nr] at hz
    refine ρa ?_
    have hx := ρa.lt_iff_gt.1 hz
    have h2 := F2 x
    rcases n with _ | _ | k
    · simp only [lev] at hx ⊢
      rcases le_total x.1 K with h | h
      · rw [F1 x h]; linarith
      · linarith
    · simp only [lev, zero_add] at hx ⊢
      push_cast
      rcases le_total x.1 K with h | h
      · rw [F1 x h]; linarith
      · linarith
    · simp only [lev] at hx ⊢
      push_cast; linarith
  refine witness ((e.symm.toHomeomorph.trans f).trans e.toHomeomorph)
    ((e.symm.toHomeomorph.trans g).trans e.toHomeomorph)
    (e.contDiff.comp (cF.comp e.symm.contDiff)) (e.contDiff.comp (cF'.comp e.symm.contDiff))
    (e.contDiff.comp (cG.comp e.symm.contDiff)) (e.contDiff.comp (cG'.comp e.symm.contDiff))
    ?_ ?_ ?_ (fun n => ρ (lev m n)) (fun n => ρp _) ?_ ?_ ?_ ?_ ?_ (ρ (m + 1/2)) ?_ ?_ ?_
  · intro x
    change e (f (e.symm (e (g (e.symm x))))) = e (g (e.symm (e (f (e.symm x)))))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    congr 1
    rcases pol (e.symm x) with h | ⟨y, h⟩
    · rw [h, f0, g0, f0]
    · rw [h, gp, fp, fp, gp, H.comm]
  · change e (f (e.symm 0)) = 0
    rw [map_zero, f0, map_zero]
  · change e (g (e.symm 0)) = 0
    rw [map_zero, g0, map_zero]
  · intro n
    refine ρa ?_
    rcases n with _ | _ | k
    · simp only [lev]; linarith
    · simp only [lev]; push_cast; linarith
    · simp only [lev]; push_cast; linarith
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * T0 K 56 (Real.log ε))
    refine ⟨n + 2, ?_⟩
    have h1 : T0 K 56 (Real.log ε) < lev m (n+2) := by
      simp only [lev]; have := m.cast_nonneg (α := ℝ); linarith
    have h2 := lam_anti h0 p56 h1
    rw [lam_T0] at h2
    calc ρ _ < Real.exp (Real.log ε) := Real.exp_lt_exp.2 h2
      _ = ε := Real.exp_log hε
  · intro n x hx
    change ‖e (f (e.symm x))‖ < _
    rw [e.norm_map]
    exact key n _ (by rw [e.symm.norm_map]; exact hx)
  · intro x
    change _ ↔ ‖e (f (e.symm x))‖ = _
    rw [e.norm_map, ← e.symm.norm_map x]
    rcases pol (e.symm x) with h | ⟨y, h⟩
    · rw [h, f0, norm_zero]
      exact ⟨fun h => absurd h (ρp _).ne, fun h => absurd h (ρp _).ne⟩
    · rw [h, fp, nr, nr, ρa.injective.eq_iff, ρa.injective.eq_iff]
      have h2 := F2 y
      simp only [lev]
      rcases le_total y.1 K with h | h
      · rw [F1 y h]; push_cast; constructor <;> intro h <;> linarith
      · push_cast; constructor <;> intro h <;> linarith
  · intro x hx
    rw [← e.symm.norm_map x] at hx
    change e (g (e.symm x)) = x
    rcases pol (e.symm x) with h | ⟨y, h⟩
    · rw [h, g0, ← h, e.apply_symm_apply]
    · rw [h, nr, ρa.injective.eq_iff] at hx
      simp only [lev] at hx
      have : G y = y := by
        rw [H.G0 y (by linarith)]
        have := Gf_int y.2 m
        rwa [← hx] at this
      rw [h, gp, this, ← h, e.apply_symm_apply]
  · refine ρa ?_
    simp only [lev]; push_cast; linarith
  · refine ρa ?_
    simp only [lev]; linarith
  · intro x hx
    rw [← e.symm.norm_map x] at hx
    change ‖e (g (e.symm x))‖ < _
    rw [e.norm_map]
    rcases pol (e.symm x) with h | ⟨y, h⟩
    · rw [h, g0, norm_zero]; exact ρp _
    · rw [h, nr, ρa.injective.eq_iff] at hx
      rw [h, gp, nr]
      refine ρa ?_
      rw [H.G0 y (by linarith)]
      have := Gf_half y.2 m
      rw [← hx] at this ⊢
      exact this
end Kop

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168550.main) := Kop.final
