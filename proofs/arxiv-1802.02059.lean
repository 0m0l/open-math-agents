import OMAStatements.S_arxiv_1802_02059
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Almost Gibbsianness of the Schonmann projection

Question: S. A. Bethuelsen and D. Conache, "One-sided continuity properties for the Schonmann
projection", arXiv:1802.02059.

Outline. Existing results used: the four functions theorem (Ahlswede-Daykin; FKG/Holley), taken from
Mathlib, together with standard measure theory from Mathlib. Everything else is proved below.

Let `rp K`, `rm K` be the averages of `exp (-2 β σ(0,-1))` in the lower half box of size `K` below the
line, given the line configuration and plus, respectively minus, spins on the rest of the boundary.
`rp K` increases, `rm K` decreases, and the conditional odds of a minus spin at the origin are
`exp (..) * (lim rp K)^2`. Almost sure continuity follows from `lim rp K = lim rm K` a.s.

* `key_log`: entropy inequality. Take the plus phase, resample a slab `D` under the line with minus
  boundary. Test functions `∏ (1 + h φ_j)` on separated line sites have mean one for the Gibbs measure
  with that minus boundary, since its kernels at line sites are local.
* `stepB`: the entropy bound is Lipschitz in the line configuration, so by FKG the plus phase can be
  replaced by the plus state of a box.
* `stepC`, `G_mono`, `main_fin`: what is left is a difference of interface free energies of slabs of two
  heights. It is monotone in the height, so a telescoping sum over line heights makes it small.
* `star1`, `star2`: in the limit `E[1_+ e rp rm] ≤ P(σ_0 = -) ≤ E[1_+ e rp^2]`, hence `rm = rp` a.s.
-/

open OMA.S_arxiv_1802_02059

noncomputable section
namespace Sch
open Filter MeasureTheory
open scoped BigOperators Topology FinsetFamily
open Classical

private abbrev Cf := Site → Bool

private def sp (b : Bool) : ℝ := if b then 1 else -1

private lemma sp_abs (b : Bool) : |sp b| ≤ 1 := by cases b <;> simp [sp]

private def dirs : Finset Site := {(1,0),(0,1),(-1,0),(0,-1)}

private lemma neg_dirs {d : Site} (h : d ∈ dirs) : -d ∈ dirs := by
  simp only [dirs, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with h | h | h | h <;> subst h <;> simp

private def En (B : Finset Site) (σ : Cf) : ℝ := ∑ x ∈ B, ∑ d ∈ dirs, sp (σ x) * sp (σ (x + d))

private def W (b : ℝ) (B : Finset Site) (σ : Cf) : ℝ := Real.exp (b * En B σ)

private lemma W_pos (b B σ) : 0 < W b B σ := Real.exp_pos _

private lemma cfg_fin (Λ : Finset Site) (ξ : Cf) : {σ : Cf | ∀ x ∉ Λ, σ x = ξ x}.Finite := by
  apply Set.Finite.of_injOn (f := fun σ => (fun x : Λ => σ x.1)) (t := Set.univ)
  · intro _ _; trivial
  · intro σ hσ τ hτ h
    funext x
    by_cases hx : x ∈ Λ
    · exact congrFun h ⟨x, hx⟩
    · rw [hσ x hx, hτ x hx]
  · exact Set.finite_univ

private def cfg (Λ : Finset Site) (ξ : Cf) : Finset Cf := (cfg_fin Λ ξ).toFinset

private lemma mem_cfg {Λ : Finset Site} {ξ σ : Cf} : σ ∈ cfg Λ ξ ↔ ∀ x ∉ Λ, σ x = ξ x := by
  simp [cfg]

private lemma self_mem (Λ ξ) : ξ ∈ cfg Λ ξ := mem_cfg.2 fun _ _ => rfl

private lemma cfg_eq {Λ : Finset Site} {ξ σ : Cf} (h : σ ∈ cfg Λ ξ) : cfg Λ σ = cfg Λ ξ := by
  ext τ; rw [mem_cfg, mem_cfg]
  exact forall₂_congr fun x hx => by rw [mem_cfg.1 h x hx]

private lemma mem_symm {Λ : Finset Site} {ξ σ : Cf} (h : σ ∈ cfg Λ ξ) : ξ ∈ cfg Λ σ :=
  mem_cfg.2 fun x hx => (mem_cfg.1 h x hx).symm

private lemma cfg_mono {Λ Λ' : Finset Site} (hs : Λ ⊆ Λ') {ξ σ τ : Cf} (h : σ ∈ cfg Λ' ξ)
    (h2 : τ ∈ cfg Λ σ) : τ ∈ cfg Λ' ξ :=
  mem_cfg.2 fun x hx => by rw [mem_cfg.1 h2 x (fun h => hx (hs h)), mem_cfg.1 h x hx]

private def Z (b : ℝ) (B Λ : Finset Site) (ξ : Cf) : ℝ := ∑ σ ∈ cfg Λ ξ, W b B σ

private lemma Z_pos (b B Λ ξ) : 0 < Z b B Λ ξ :=
  Finset.sum_pos (fun _ _ => W_pos _ _ _) ⟨ξ, self_mem _ _⟩

private lemma Z_eq {b B Λ} {ξ σ : Cf} (h : σ ∈ cfg Λ ξ) : Z b B Λ σ = Z b B Λ ξ := by
  rw [Z, Z, cfg_eq h]

/-- average -/
private def av (b : ℝ) (B Λ : Finset Site) (ξ : Cf) (F : Cf → ℝ) : ℝ :=
  (∑ σ ∈ cfg Λ ξ, W b B σ * F σ) / Z b B Λ ξ

private lemma swap {b B Λ Λ'} (hs : Λ ⊆ Λ') (ξ : Cf) (F : Cf → ℝ) :
    ∑ σ ∈ cfg Λ' ξ, W b B σ * ((∑ τ ∈ cfg Λ σ, F τ) / Z b B Λ σ) = ∑ σ ∈ cfg Λ' ξ, F σ := by
  have h1 : ∀ σ ∈ cfg Λ' ξ, W b B σ * ((∑ τ ∈ cfg Λ σ, F τ) / Z b B Λ σ)
      = ∑ τ ∈ cfg Λ σ, W b B σ * (F τ / Z b B Λ τ) := by
    intro σ _
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ hτ => by rw [Z_eq hτ]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := cfg Λ' ξ) (s' := fun τ => cfg Λ τ)]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_mul]
    change Z b B Λ τ * _ = _
    field_simp [(Z_pos b B Λ τ).ne']
  · intro σ τ
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨mem_symm h2, cfg_mono hs h1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨cfg_mono hs h2 h1, mem_symm h1⟩

private lemma tower {b B Λ Λ'} (hs : Λ ⊆ Λ') (ξ : Cf) (F : Cf → ℝ) :
    av b B Λ' ξ (fun σ => av b B Λ σ F) = av b B Λ' ξ F := by
  unfold av; rw [swap hs ξ (fun τ => W b B τ * F τ)]

private lemma av_mono {b B Λ ξ} {F G : Cf → ℝ} (h : ∀ σ ∈ cfg Λ ξ, F σ ≤ G σ) :
    av b B Λ ξ F ≤ av b B Λ ξ G :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (h σ hσ) (W_pos _ _ _).le)
    (Z_pos _ _ _ _).le

private lemma av_congr {b B Λ ξ} {F G : Cf → ℝ} (h : ∀ σ ∈ cfg Λ ξ, F σ = G σ) :
    av b B Λ ξ F = av b B Λ ξ G := by
  unfold av; rw [Finset.sum_congr rfl fun σ hσ => by rw [h σ hσ]]

private lemma av_const (b B Λ ξ) (c : ℝ) : av b B Λ ξ (fun _ => c) = c := by
  unfold av; rw [← Finset.sum_mul]; change Z b B Λ ξ * c / _ = c
  field_simp [(Z_pos b B Λ ξ).ne']

private lemma av_add (b B Λ ξ) (F G : Cf → ℝ) :
    av b B Λ ξ (fun σ => F σ + G σ) = av b B Λ ξ F + av b B Λ ξ G := by
  unfold av; rw [← add_div, ← Finset.sum_add_distrib]; simp only [mul_add]

private lemma av_sub (b B Λ ξ) (F G : Cf → ℝ) :
    av b B Λ ξ (fun σ => F σ - G σ) = av b B Λ ξ F - av b B Λ ξ G := by
  unfold av; rw [← sub_div, ← Finset.sum_sub_distrib]; simp only [mul_sub]

private lemma av_mul (b B Λ ξ) (c : ℝ) (F : Cf → ℝ) :
    av b B Λ ξ (fun σ => c * F σ) = c * av b B Λ ξ F := by
  unfold av; rw [← mul_div_assoc, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma av_sum {ι : Type*} (b B Λ ξ) (s : Finset ι) (F : ι → Cf → ℝ) :
    av b B Λ ξ (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, av b B Λ ξ (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using av_const b B Λ ξ 0
  | insert a s ha ih => simp only [Finset.sum_insert ha, av_add, ih]

private lemma av_eq_of_mem {b B Λ} {ξ σ : Cf} (h : σ ∈ cfg Λ ξ) (F : Cf → ℝ) :
    av b B Λ σ F = av b B Λ ξ F := by unfold av; rw [cfg_eq h, Z_eq h]

/-! FKG -/
private lemma sp_super (a b c d : Bool) :
    sp a * sp b + sp c * sp d ≤ sp (a ⊓ c) * sp (b ⊓ d) + sp (a ⊔ c) * sp (b ⊔ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sp]

private lemma W_super {b : ℝ} (hb : 0 ≤ b) (B : Finset Site) (σ τ : Cf) :
    W b B σ * W b B τ ≤ W b B (σ ⊓ τ) * W b B (σ ⊔ τ) := by
  unfold W; rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hb
  unfold En; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => sp_super _ _ _ _

private lemma four {Λ : Finset Site} (ξ ξ' : Cf) {f₁ f₂ f₃ f₄ : Cf → ℝ} (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂)
    (h₃ : 0 ≤ f₃) (h₄ : 0 ≤ f₄) (h : ∀ a b, f₁ a * f₂ b ≤ f₃ (a ⊓ b) * f₄ (a ⊔ b)) :
    (∑ σ ∈ cfg Λ ξ, f₁ σ) * ∑ σ ∈ cfg Λ ξ', f₂ σ ≤
      (∑ σ ∈ cfg Λ (ξ ⊓ ξ'), f₃ σ) * ∑ σ ∈ cfg Λ (ξ ⊔ ξ'), f₄ σ := by
  refine (four_functions_theorem f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h (cfg Λ ξ) (cfg Λ ξ')).trans ?_
  refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => h₄ _) (Finset.sum_nonneg fun _ _ => h₃ _)
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => h₃ _
    intro σ hσ
    obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_infs.1 hσ
    exact mem_cfg.2 fun x hx => by
      simp only [Pi.inf_apply, mem_cfg.1 ha x hx, mem_cfg.1 hc x hx]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => h₄ _
    intro σ hσ
    obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_sups.1 hσ
    exact mem_cfg.2 fun x hx => by
      simp only [Pi.sup_apply, mem_cfg.1 ha x hx, mem_cfg.1 hc x hx]

private lemma Z_super {b : ℝ} (hb : 0 ≤ b) (B Λ : Finset Site) (ξ ξ' : Cf) :
    Z b B Λ ξ * Z b B Λ ξ' ≤ Z b B Λ (ξ ⊓ ξ') * Z b B Λ (ξ ⊔ ξ') :=
  four ξ ξ' (fun _ => (W_pos _ _ _).le) (fun _ => (W_pos _ _ _).le) (fun _ => (W_pos _ _ _).le)
    (fun _ => (W_pos _ _ _).le) (W_super hb B)

/-- monotonicity in the boundary condition, nonnegative increasing observable -/
private lemma av_bc0 {b : ℝ} (hb : 0 ≤ b) (B Λ : Finset Site) {ξ ξ' : Cf} (hx : ξ ≤ ξ') {F : Cf → ℝ}
    (hF : Monotone F) (h0 : 0 ≤ F) : av b B Λ ξ F ≤ av b B Λ ξ' F := by
  unfold av
  rw [div_le_div_iff₀ (Z_pos _ _ _ _) (Z_pos _ _ _ _)]
  have := four (Λ := Λ) ξ ξ' (f₁ := fun σ => W b B σ * F σ) (f₂ := W b B) (f₃ := W b B)
    (f₄ := fun σ => W b B σ * F σ) (fun σ => mul_nonneg (W_pos _ _ _).le (h0 σ))
    (fun _ => (W_pos _ _ _).le) (fun _ => (W_pos _ _ _).le)
    (fun σ => mul_nonneg (W_pos _ _ _).le (h0 σ)) (fun σ τ => by
      have h1 := W_super hb B σ τ
      have h2 : F σ ≤ F (σ ⊔ τ) := hF le_sup_left
      have h3 := h0 σ
      have h4 := mul_le_mul h1 h2 h3 (mul_nonneg (W_pos b B (σ ⊓ τ)).le (W_pos b B (σ ⊔ τ)).le)
      calc _ = W b B σ * W b B τ * F σ := by ring
        _ ≤ _ := h4
        _ = _ := by ring)
  rw [inf_eq_left.2 hx, sup_eq_right.2 hx] at this
  rw [mul_comm (∑ σ ∈ cfg Λ ξ', _)]; exact this

private lemma av_bc {b : ℝ} (hb : 0 ≤ b) (B Λ : Finset Site) {ξ ξ' : Cf} (hx : ξ ≤ ξ') {F : Cf → ℝ}
    (hF : Monotone F) (c : ℝ) (h0 : ∀ σ, c ≤ F σ) : av b B Λ ξ F ≤ av b B Λ ξ' F := by
  have := av_bc0 hb B Λ hx (F := fun σ => F σ - c) (fun _ _ h => sub_le_sub_right (hF h) c)
    (fun σ => sub_nonneg.2 (h0 σ))
  rw [av_sub, av_sub, av_const, av_const] at this; linarith

private lemma av_bc_anti {b : ℝ} (hb : 0 ≤ b) (B Λ : Finset Site) {ξ ξ' : Cf} (hx : ξ ≤ ξ') {F : Cf → ℝ}
    (hF : Antitone F) (c : ℝ) (h0 : ∀ σ, F σ ≤ c) : av b B Λ ξ' F ≤ av b B Λ ξ F := by
  have := av_bc0 hb B Λ hx (F := fun σ => c - F σ) (fun _ _ h => sub_le_sub_left (hF h) c)
    (fun σ => sub_nonneg.2 (h0 σ))
  rw [av_sub, av_sub, av_const, av_const] at this; linarith

/-! locality -/
private def cl (Λ : Finset Site) : Finset Site := Λ ∪ Λ.biUnion fun x => dirs.image (x + ·)

private lemma sub_cl (Λ) : Λ ⊆ cl Λ := Finset.subset_union_left

private lemma add_mem_cl {Λ : Finset Site} {x d : Site} (hx : x ∈ Λ) (hd : d ∈ dirs) : x + d ∈ cl Λ :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ hd⟩)

private lemma mem_cl_of_add {Λ : Finset Site} {x d : Site} (hx : x + d ∈ Λ) (hd : d ∈ dirs) : x ∈ cl Λ := by
  have := add_mem_cl hx (neg_dirs hd); simpa using this

private lemma mem_cl {Λ : Finset Site} {x : Site} :
    x ∈ cl Λ ↔ x ∈ Λ ∨ ∃ y ∈ Λ, ∃ d ∈ dirs, y + d = x := by
  simp only [cl, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]

private lemma cl_mono {Λ Λ' : Finset Site} (h : Λ ⊆ Λ') : cl Λ ⊆ cl Λ' := by
  intro x hx
  rcases mem_cl.1 hx with h1 | ⟨y, hy, d, hd, rfl⟩
  · exact sub_cl _ (h h1)
  · exact add_mem_cl (h hy) hd

private def glue (Λ : Finset Site) (ξ σ : Cf) : Cf := fun x => if x ∈ Λ then σ x else ξ x

private lemma glue_mem (Λ ξ σ) : glue Λ ξ σ ∈ cfg Λ ξ := mem_cfg.2 fun x hx => by simp [glue, hx]

private lemma glue_self {Λ ξ σ} (hσ : σ ∈ cfg Λ ξ) : glue Λ ξ σ = σ := by
  funext x; unfold glue; split_ifs with h
  · rfl
  · exact (mem_cfg.1 hσ x h).symm

private lemma En_diff {Λ B : Finset Site} (hB : cl Λ ⊆ B) {ξ σ : Cf} (h : σ ∈ cfg Λ ξ) :
    En B σ - En B ξ = ∑ x ∈ cl Λ, ∑ d ∈ dirs,
      (sp (σ x) * sp (σ (x + d)) - sp (ξ x) * sp (ξ (x + d))) := by
  unfold En; rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset hB fun x _ hx => Finset.sum_eq_zero fun d hd => ?_
  rw [mem_cfg.1 h x (fun h => hx (sub_cl _ h)),
    mem_cfg.1 h (x + d) (fun h => hx (mem_cl_of_add h hd)), sub_self]

private lemma En_loc {Λ B B' : Finset Site} (hB : cl Λ ⊆ B) (hB' : cl Λ ⊆ B') {ξ ξ' σ : Cf}
    (h : σ ∈ cfg Λ ξ) (hx : ∀ x ∈ cl Λ, ξ x = ξ' x) :
    En B σ - En B ξ = En B' (glue Λ ξ' σ) - En B' ξ' := by
  rw [En_diff hB h, En_diff hB' (glue_mem Λ ξ' σ)]
  refine Finset.sum_congr rfl fun x hx1 => Finset.sum_congr rfl fun d hd => ?_
  have key : ∀ y ∈ cl Λ, glue Λ ξ' σ y = σ y := fun y hy => by
    unfold glue; split_ifs with h1
    · rfl
    · rw [mem_cfg.1 h y h1, hx y hy]
  by_cases h1 : x ∈ Λ ∨ x + d ∈ Λ
  · have h2 : x + d ∈ cl Λ := by
      rcases h1 with h1 | h1
      · exact add_mem_cl h1 hd
      · exact sub_cl _ h1
    rw [key x hx1, key _ h2, hx x hx1, hx _ h2]
  · rw [not_or] at h1
    rw [mem_cfg.1 h x h1.1, mem_cfg.1 h _ h1.2]
    simp [glue, h1.1, h1.2]

private lemma av_loc {b : ℝ} {Λ B B' : Finset Site} (hB : cl Λ ⊆ B) (hB' : cl Λ ⊆ B') {ξ ξ' : Cf}
    (hx : ∀ x ∈ cl Λ, ξ x = ξ' x) {F : Cf → ℝ} (hF : ∀ σ ∈ cfg Λ ξ, F (glue Λ ξ' σ) = F σ) :
    av b B Λ ξ F = av b B' Λ ξ' F := by
  have hW : ∀ σ ∈ cfg Λ ξ, W b B' (glue Λ ξ' σ)
      = Real.exp (b * (En B' ξ' - En B ξ)) * W b B σ := by
    intro σ hσ
    unfold W; rw [← Real.exp_add, ← mul_add]; congr 2
    have := En_loc hB hB' hσ hx; linarith
  have hs : ∀ G : Cf → ℝ, (∀ σ ∈ cfg Λ ξ, G (glue Λ ξ' σ) = G σ) →
      ∑ σ ∈ cfg Λ ξ', W b B' σ * G σ
        = Real.exp (b * (En B' ξ' - En B ξ)) * ∑ σ ∈ cfg Λ ξ, W b B σ * G σ := by
    intro G hG
    rw [Finset.mul_sum]; symm
    refine Finset.sum_bij' (fun σ _ => glue Λ ξ' σ) (fun σ _ => glue Λ ξ σ)
      (fun σ _ => glue_mem _ _ _) (fun σ _ => glue_mem _ _ _) ?_ ?_ ?_
    · intro σ hσ; funext x; unfold glue; split_ifs with h
      · rfl
      · exact (mem_cfg.1 hσ x h).symm
    · intro σ hσ; funext x; unfold glue; split_ifs with h
      · rfl
      · exact (mem_cfg.1 hσ x h).symm
    · intro σ hσ; rw [hW σ hσ, hG σ hσ]; ring
  have h1 := hs F hF
  have h2 := hs (fun _ => 1) (fun _ _ => rfl)
  unfold av Z
  simp only [mul_one] at h2
  rw [h1, h2, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- average, canonical bonds -/
private def A (b : ℝ) (Λ : Finset Site) (ξ : Cf) (F : Cf → ℝ) : ℝ := av b (cl Λ) Λ ξ F

private lemma A_eq {b : ℝ} {Λ B : Finset Site} (hB : cl Λ ⊆ B) (ξ : Cf) (F : Cf → ℝ) :
    av b B Λ ξ F = A b Λ ξ F :=
  av_loc hB subset_rfl (fun _ _ => rfl) fun σ hσ => by rw [glue_self hσ]

private lemma A_tower {b Λ Λ'} (hs : Λ ⊆ Λ') (ξ : Cf) (F : Cf → ℝ) :
    A b Λ' ξ (fun σ => A b Λ σ F) = A b Λ' ξ F := by
  have := tower (b := b) (B := cl Λ') hs ξ F
  simp only [A_eq (cl_mono hs)] at this
  exact this

private lemma A_loc {b : ℝ} {Λ : Finset Site} {ξ ξ' : Cf} (hx : ∀ x ∈ cl Λ, ξ x = ξ' x) {F : Cf → ℝ}
    (hF : ∀ σ ∈ cfg Λ ξ, F (glue Λ ξ' σ) = F σ) : A b Λ ξ F = A b Λ ξ' F :=
  av_loc subset_rfl subset_rfl hx hF

/-- plus boundary: larger volume gives smaller averages of increasing functions -/
private lemma A_vol {b : ℝ} (hb : 0 ≤ b) {Λ Λ' : Finset Site} (hs : Λ ⊆ Λ') {F : Cf → ℝ}
    (hF : Monotone F) (c : ℝ) (h0 : ∀ σ, c ≤ F σ) : A b Λ' ⊤ F ≤ A b Λ ⊤ F := by
  rw [← A_tower hs]
  calc _ ≤ A b Λ' ⊤ (fun _ => A b Λ ⊤ F) := av_mono fun σ _ => av_bc hb _ _ le_top hF c h0
    _ = _ := av_const _ _ _ _ _

private lemma A_loc' {b : ℝ} {Λ : Finset Site} {ξ ξ' : Cf} (hx : ∀ x ∈ cl Λ, x ∉ Λ → ξ x = ξ' x)
    {F : Cf → ℝ} (hF : ∀ σ τ : Cf, (∀ x ∈ Λ, σ x = τ x) → F σ = F τ) :
    A b Λ ξ F = A b Λ ξ' F := by
  have h1 : A b Λ ξ F = A b Λ (glue Λ ξ ξ') F := (av_eq_of_mem (glue_mem Λ ξ ξ') F).symm
  rw [h1]
  refine A_loc (fun x h => ?_) fun σ _ => hF _ _ fun x h => by simp [glue, h]
  unfold glue; split_ifs with h2
  · rfl
  · exact hx x h h2

/-- Symmetries of the square grid preserving nearest neighbors of each Ising spin. -/
private structure Aut (φ : Site ≃ Site) : Prop where
  sum : ∀ (x : Site) (F : Site → ℝ), ∑ d ∈ dirs, F (φ x + d) = ∑ d ∈ dirs, F (φ (x + d))
  nb : ∀ x : Site, ∀ d ∈ dirs, ∃ d' ∈ dirs, φ x + d = φ (x + d')

private lemma aut_tr (v : Site) : Aut (Equiv.addRight v) := by
  constructor
  · intro x F
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Equiv.coe_addRight]; congr 1; abel
  · intro x d hd
    refine ⟨d, hd, ?_⟩
    simp only [Equiv.coe_addRight]; abel

private def refl2 : Site ≃ Site := (Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)

private lemma aut_refl : Aut refl2 := by
  constructor
  · rintro ⟨x, y⟩ F
    simp [dirs, refl2, Finset.sum_insert, add_comm, add_left_comm]
  · rintro ⟨x, y⟩ d hd
    simp only [dirs, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h | h <;> subst h
    · exact ⟨(1,0), by simp [dirs], by simp [refl2]⟩
    · exact ⟨(0,-1), by simp [dirs], by simp [refl2, add_comm]⟩
    · exact ⟨(-1,0), by simp [dirs], by simp [refl2]⟩
    · exact ⟨(0,1), by simp [dirs], by simp [refl2, add_comm]⟩

private lemma En_aut {φ : Site ≃ Site} (hφ : Aut φ) (B : Finset Site) (σ : Cf) :
    En (B.map φ.toEmbedding) σ = En B (σ ∘ φ) := by
  unfold En; rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact hφ.sum x fun y => sp (σ (φ x)) * sp (σ y)

private lemma A_aut (b : ℝ) {φ : Site ≃ Site} (hφ : Aut φ) (Λ : Finset Site) (ξ : Cf) (F : Cf → ℝ) :
    A b (Λ.map φ.toEmbedding) ξ (fun σ => F (σ ∘ φ)) = A b Λ (ξ ∘ φ) F := by
  have hB : cl (Λ.map φ.toEmbedding) ⊆ (cl Λ).map φ.toEmbedding := by
    intro x hx
    rcases mem_cl.1 hx with h1 | ⟨y, hy, d, hd, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h1
      exact Finset.mem_map_of_mem _ (sub_cl _ hy)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
      obtain ⟨d', hd', h⟩ := hφ.nb z d hd
      exact Finset.mem_map.2 ⟨z + d', add_mem_cl hz hd', h.symm⟩
  rw [← A_eq hB]
  have hs : ∀ G : Cf → ℝ, ∑ σ ∈ cfg (Λ.map φ.toEmbedding) ξ,
      W b ((cl Λ).map φ.toEmbedding) σ * G (σ ∘ φ)
      = ∑ σ ∈ cfg Λ (ξ ∘ φ), W b (cl Λ) σ * G σ := by
    intro G
    refine Finset.sum_bij' (fun σ _ => σ ∘ φ) (fun σ _ => σ ∘ φ.symm) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      refine mem_cfg.2 fun x hx => mem_cfg.1 hσ _ fun h => hx ?_
      obtain ⟨y, hy, h⟩ := Finset.mem_map.1 h
      rwa [← φ.injective h]
    · intro σ hσ
      refine mem_cfg.2 fun x hx => ?_
      have := mem_cfg.1 hσ (φ.symm x) fun h => hx (Finset.mem_map.2 ⟨_, h, by simp⟩)
      simpa using this
    · intro σ _; funext x; simp
    · intro σ _; funext x; simp
    · intro σ _; unfold W; rw [En_aut hφ]
  have h1 := hs F
  have h2 := hs (fun _ => 1)
  simp only [mul_one] at h2
  unfold A av Z; rw [h1, h2]

/-! set part of a configuration -/
private def lo (Q : Finset Site) (σ : Cf) : Cf := fun x => if x ∈ Q then false else σ x
private def hi (Q : Finset Site) (σ : Cf) : Cf := fun x => if x ∈ Q then true else σ x

private lemma lo_le (Q σ) : lo Q σ ≤ σ := fun x => by unfold lo; split_ifs <;> simp
private lemma le_hi (Q σ) : σ ≤ hi Q σ := fun x => by unfold hi; split_ifs <;> simp

private lemma sum_lo {Q Λ : Finset Site} (h : Disjoint Q Λ) (σ : Cf) (F : Cf → ℝ) :
    ∑ τ ∈ cfg Λ σ, F (lo Q τ) = ∑ τ ∈ cfg Λ (lo Q σ), F τ := by
  refine Finset.sum_bij' (fun τ _ => lo Q τ) (fun τ _ => glue Λ σ τ) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ; refine mem_cfg.2 fun x hx => ?_
    unfold lo; rw [mem_cfg.1 hτ x hx]
  · intro τ hτ; exact glue_mem _ _ _
  · intro τ hτ; funext x; unfold glue lo; split_ifs with h1 h2
    · exact absurd h1 (Finset.disjoint_left.1 h h2)
    · rfl
    · exact (mem_cfg.1 hτ x h1).symm
  · intro τ hτ; funext x
    by_cases h1 : x ∈ Q
    · have := mem_cfg.1 hτ x (Finset.disjoint_left.1 h h1); rw [this]; simp [lo, h1]
    · by_cases h2 : x ∈ Λ
      · simp [lo, glue, h1, h2]
      · have := mem_cfg.1 hτ x h2; rw [this]; simp [lo, glue, h1, h2]
  · intro τ _; rfl

/-! single site -/
private def g (b : ℝ) (j : Site) (σ : Cf) : ℝ := Real.exp (-(4 * b) * ∑ d ∈ dirs, sp (σ (j + d)))
private def ph (b : ℝ) (j : Site) (σ : Cf) : ℝ := if σ j = true then g b j σ else -1

private def st (j : Site) (v : Bool) (σ : Cf) : Cf := Function.update σ j v

private lemma cfg_single (j : Site) (σ : Cf) : cfg {j} σ = {st j true σ, st j false σ} := by
  ext τ; rw [mem_cfg, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have : τ = st j (τ j) σ := by
      funext x; unfold st
      by_cases hx : x = j
      · subst hx; simp
      · rw [Function.update_of_ne hx]; exact h x (by simpa using hx)
    cases h2 : τ j <;> rw [h2] at this
    · exact Or.inr this
    · exact Or.inl this
  · rintro (h | h) x hx <;> subst h <;>
      exact Function.update_of_ne (by simpa using hx) _ _

private lemma sp_t : sp true = 1 := by simp [sp]
private lemma sp_f : sp false = -1 := by simp [sp]

private lemma dirs_ne {d : Site} (hd : d ∈ dirs) : d ≠ 0 := by
  rintro rfl; revert hd; decide

private lemma sum_neg_dirs (F : Site → ℝ) : ∑ d ∈ dirs, F (-d) = ∑ d ∈ dirs, F d := by
  simp [dirs, Finset.sum_insert]; ring

private lemma En_flip {B : Finset Site} {j : Site} (hB : cl {j} ⊆ B) (σ : Cf) :
    En B (st j false σ) - En B (st j true σ) = -4 * ∑ d ∈ dirs, sp (σ (j + d)) := by
  have hj : j ∈ B := hB (sub_cl _ (Finset.mem_singleton_self j))
  have hterm : ∀ x ∈ B, ∀ d ∈ dirs,
      sp (st j false σ x) * sp (st j false σ (x + d)) - sp (st j true σ x) * sp (st j true σ (x + d))
      = (if x = j then -2 * sp (σ (j + d)) else 0) + (if x = j - d then -2 * sp (σ (j + -d)) else 0) := by
    intro x _ d hd
    have hd0 := dirs_ne hd
    by_cases h1 : x = j
    · subst h1
      have h2 : x + d ≠ x := by simpa using hd0
      have h3 : x ≠ x - d := fun h => hd0 (sub_eq_self.1 h.symm)
      simp only [st, Function.update_self, Function.update_of_ne h2, if_true, if_neg h3, sp_t, sp_f]
      ring
    · by_cases h2 : x = j - d
      · subst h2
        have h4 : j - d + d = j := by abel
        simp only [st, h4, Function.update_self, Function.update_of_ne h1, if_neg h1, if_true,
          ← sub_eq_add_neg, sp_t, sp_f]
        ring
      · have h3 : x + d ≠ j := fun h => h2 (by rw [← h]; abel)
        simp [st, Function.update_of_ne h1, Function.update_of_ne h3, h1, h2]
  unfold En; rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl (hterm x hx)]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := B)]
  have e1 : ∑ d ∈ dirs, ∑ x ∈ B, (if x = j then -2 * sp (σ (j + d)) else 0)
      = -2 * ∑ d ∈ dirs, sp (σ (j + d)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_ite_eq' B j]; simp [hj]
  have e2 : ∑ d ∈ dirs, ∑ x ∈ B, (if x = j - d then -2 * sp (σ (j + -d)) else 0)
      = -2 * ∑ d ∈ dirs, sp (σ (j + d)) := by
    rw [← sum_neg_dirs fun d => sp (σ (j + d)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : j - d ∈ B := hB (by
      rw [sub_eq_add_neg]; exact add_mem_cl (Finset.mem_singleton_self j) (neg_dirs hd))
    rw [Finset.sum_ite_eq' B (j - d)]; simp [this]
  rw [e1, e2]; ring

private lemma ph_zero {b : ℝ} {B : Finset Site} {j : Site} (hB : cl {j} ⊆ B) (σ : Cf) :
    av b B {j} σ (ph b j) = 0 := by
  have hne : st j true σ ≠ st j false σ := fun h => by
    have := congrFun h j; simp [st] at this
  have hw : W b B (st j false σ) = W b B (st j true σ) * g b j σ := by
    unfold W g; rw [← Real.exp_add]; congr 1
    have := En_flip hB σ
    linear_combination b * this
  have hg : g b j (st j true σ) = g b j σ := by
    unfold g; congr 2; refine Finset.sum_congr rfl fun d hd => ?_
    unfold st; rw [Function.update_of_ne (by simpa using dirs_ne hd)]
  unfold av; rw [cfg_single, Finset.sum_pair hne, hw]
  simp only [ph, hg]
  simp [st]

private lemma prod_one {b h : ℝ} {B Δ T : Finset Site} (hB : cl Δ ⊆ B) (hT : T ⊆ Δ)
    (hadj : ∀ i ∈ T, ∀ j ∈ T, ∀ d ∈ dirs, i + d ≠ j) (ξ : Cf) :
    av b B Δ ξ (fun σ => ∏ j ∈ T, (1 + h * ph b j σ)) = 1 := by
  induction T using Finset.induction_on with
  | empty => simpa using av_const b B Δ ξ 1
  | insert a s ha ih =>
    have h1 : ({a} : Finset Site) ⊆ Δ := by simpa using hT (Finset.mem_insert_self a s)
    rw [← tower h1]
    refine Eq.trans (av_congr fun σ _ => ?_) (ih (fun x hx => hT (Finset.mem_insert_of_mem hx))
      (fun i hi j hj => hadj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)))
    have h2 : ∀ τ ∈ cfg {a} σ, ∏ j ∈ insert a s, (1 + h * ph b j τ)
        = (∏ j ∈ s, (1 + h * ph b j σ)) * (1 + h * ph b a τ) := by
      intro τ hτ
      rw [Finset.prod_insert ha, mul_comm]; congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have e1 : τ j = σ j := mem_cfg.1 hτ j (by
        intro h; rw [Finset.mem_singleton.1 h] at hj; exact ha hj)
      have e2 : g b j τ = g b j σ := by
        unfold g; congr 2; refine Finset.sum_congr rfl fun d hd => ?_
        rw [mem_cfg.1 hτ (j + d) fun h => hadj j (Finset.mem_insert_of_mem hj) a
          (Finset.mem_insert_self a s) d hd (Finset.mem_singleton.1 h)]
      unfold ph; rw [e1, e2]
    rw [av_congr h2, av_mul, av_add, av_const, av_mul, ph_zero ((cl_mono h1).trans hB)]
    ring

/-! entropy step -/
private def ind (T : Finset Site) (σ : Cf) : ℝ := if ∀ j ∈ T, σ j = true then 1 else 0

private lemma lo_hi {Q T : Finset Site} (h : Disjoint Q T) (σ : Cf) : lo Q (hi T σ) = hi T (lo Q σ) := by
  funext x; unfold lo hi
  by_cases h1 : x ∈ Q
  · simp [h1, Finset.disjoint_left.1 h h1]
  · simp [h1]

private lemma av_ind {b : ℝ} {B D T : Finset Site} (hDT : Disjoint D T) (ξ : Cf) :
    av b B (D ∪ T) ξ (ind T) = Z b B D (hi T ξ) / Z b B (D ∪ T) ξ := by
  unfold av; congr 1
  have : cfg D (hi T ξ) = (cfg (D ∪ T) ξ).filter (fun σ => ∀ j ∈ T, σ j = true) := by
    ext σ; rw [Finset.mem_filter, mem_cfg, mem_cfg]
    constructor
    · intro h
      constructor
      · intro x hx
        rw [Finset.mem_union, not_or] at hx
        rw [h x hx.1]; simp [hi, hx.2]
      · intro j hj; rw [h j (Finset.disjoint_right.1 hDT hj)]; simp [hi, hj]
    · rintro ⟨h1, h2⟩ x hx
      by_cases hT : x ∈ T
      · rw [h2 x hT]; simp [hi, hT]
      · rw [h1 x (by simp [hx, hT])]; simp [hi, hT]
  unfold Z; rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold ind; split_ifs <;> simp

private lemma key_psi {b : ℝ} (hb : 0 ≤ b) {B D T Q : Finset Site} (hDT : Disjoint D T)
    (hQ : Disjoint Q (D ∪ T)) (σ : Cf) {ψ : Cf → ℝ} (h0 : ∀ τ, 0 ≤ ψ τ)
    (h1 : av b B (D ∪ T) (lo Q σ) ψ = 1) :
    av b B (D ∪ T) σ (fun τ => av b B D (lo Q τ) ψ) ≤
      av b B (D ∪ T) σ (ind T) / av b B (D ∪ T) (lo Q σ) (ind T) := by
  have hQD : Disjoint Q D := hQ.mono_right Finset.subset_union_left
  have hQT : Disjoint Q T := hQ.mono_right Finset.subset_union_right
  rw [av_ind hDT, av_ind hDT]
  set z1 := Z b B D (hi T σ)
  set z2 := Z b B D (hi T (lo Q σ))
  have p1 : 0 < z1 := Z_pos _ _ _ _
  have p2 : 0 < z2 := Z_pos _ _ _ _
  have p3 := Z_pos b B (D ∪ T) σ
  have p4 := Z_pos b B (D ∪ T) (lo Q σ)
  have hiT : ∀ α β : Cf, α ∈ cfg (D ∪ T) β → hi T α ∈ cfg D (hi T β) := fun α β h =>
    mem_cfg.2 fun x hx => by
      unfold hi; split_ifs with h2
      · rfl
      · exact mem_cfg.1 h x (by simp [hx, h2])
  have hbd : ∀ τ ∈ cfg (D ∪ T) σ, W b B τ * av b B D (lo Q τ) ψ ≤
      (z1 / z2) * (W b B τ * ((∑ ω ∈ cfg D τ, W b B (lo Q ω) * ψ (lo Q ω)) / Z b B D τ)) := by
    intro τ hτ
    have q1 := Z_pos b B D τ
    have q2 := Z_pos b B D (lo Q τ)
    have hs := Z_super hb B D τ (hi T (lo Q τ))
    have e1 : τ ⊓ hi T (lo Q τ) = lo Q τ := by
      funext x; simp only [Pi.inf_apply]; unfold hi lo
      by_cases hx : x ∈ T
      · simp [hx, Finset.disjoint_right.1 hQT hx]
      · by_cases hx2 : x ∈ Q <;> simp [hx, hx2]
    have e2 : τ ⊔ hi T (lo Q τ) = hi T τ := by
      funext x; simp only [Pi.sup_apply]; unfold hi lo
      by_cases hx : x ∈ T
      · simp [hx]
      · by_cases hx2 : x ∈ Q <;> simp [hx, hx2]
    have e3 : Z b B D (hi T τ) = z1 := Z_eq (hiT _ _ hτ)
    have e4 : Z b B D (hi T (lo Q τ)) = z2 := Z_eq (hiT _ _ (mem_cfg.2 fun x hx => by
      unfold lo; rw [mem_cfg.1 hτ x hx]))
    rw [e1, e2, e3, e4] at hs
    have hK : ∑ ω ∈ cfg D τ, W b B (lo Q ω) * ψ (lo Q ω)
        = ∑ ω ∈ cfg D (lo Q τ), W b B ω * ψ ω := sum_lo hQD τ fun ω => W b B ω * ψ ω
    rw [hK]; unfold av
    have hK0 : 0 ≤ ∑ ω ∈ cfg D (lo Q τ), W b B ω * ψ ω :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (W_pos _ _ _).le (h0 ω)
    set K := ∑ ω ∈ cfg D (lo Q τ), W b B ω * ψ ω
    have : K / Z b B D (lo Q τ) ≤ (z1 / z2) * (K / Z b B D τ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ q2 (mul_pos p2 q1)]
      nlinarith [mul_le_mul_of_nonneg_left hs hK0]
    calc _ ≤ W b B τ * ((z1 / z2) * (K / Z b B D τ)) :=
          mul_le_mul_of_nonneg_left this (W_pos _ _ _).le
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hbd
  rw [← Finset.mul_sum, swap Finset.subset_union_left σ (fun ω => W b B (lo Q ω) * ψ (lo Q ω)),
    sum_lo hQ σ (fun ω => W b B ω * ψ ω)] at hsum
  have h2 : ∑ ω ∈ cfg (D ∪ T) (lo Q σ), W b B ω * ψ ω = Z b B (D ∪ T) (lo Q σ) := by
    unfold av at h1; rwa [div_eq_one_iff_eq p4.ne'] at h1
  rw [h2] at hsum
  calc _ ≤ (z1 / z2 * Z b B (D ∪ T) (lo Q σ)) / Z b B (D ∪ T) σ :=
        div_le_div_of_nonneg_right hsum p3.le
    _ = _ := by field_simp

private lemma ind_pos {b : ℝ} {B D T : Finset Site} (hDT : Disjoint D T) (ξ : Cf) :
    0 < av b B (D ∪ T) ξ (ind T) := by
  rw [av_ind hDT]; exact div_pos (Z_pos _ _ _ _) (Z_pos _ _ _ _)

private lemma log_le_lin {x m : ℝ} (hx : 0 < x) (hm : 0 < m) : Real.log x ≤ x / m - 1 + Real.log m := by
  have := Real.log_le_sub_one_of_pos (div_pos hx hm)
  rw [Real.log_div hx.ne' hm.ne'] at this; linarith

private lemma av_log {b : ℝ} {B Λ : Finset Site} {ξ : Cf} {F : Cf → ℝ} {m : ℝ} (hm : 0 < m)
    (hF : ∀ σ ∈ cfg Λ ξ, 0 < F σ) (h : av b B Λ ξ F ≤ m) :
    av b B Λ ξ (fun σ => Real.log (F σ)) ≤ Real.log m := by
  calc _ ≤ av b B Λ ξ (fun σ => m⁻¹ * F σ + (-1 + Real.log m)) := av_mono fun σ hσ => by
        have := log_le_lin (hF σ hσ) hm
        rw [div_eq_inv_mul] at this; linarith
    _ = m⁻¹ * av b B Λ ξ F + (-1 + Real.log m) := by rw [av_add, av_mul, av_const]
    _ ≤ m⁻¹ * m + (-1 + Real.log m) := by gcongr
    _ = _ := by field_simp; ring

private lemma key_log {b h : ℝ} (hb : 0 ≤ b) {B D T Q : Finset Site} (hB : cl (D ∪ T) ⊆ B)
    (hDT : Disjoint D T) (hQ : Disjoint Q (D ∪ T))
    (hadj : ∀ i ∈ T, ∀ j ∈ T, ∀ d ∈ dirs, i + d ≠ j)
    (hh : ∀ j σ, 0 < 1 + h * ph b j σ) (σ : Cf) :
    av b B (D ∪ T) σ (fun τ => av b B D (lo Q τ) (fun ω => ∑ j ∈ T, Real.log (1 + h * ph b j ω))) ≤
      Real.log (av b B (D ∪ T) σ (ind T)) - Real.log (av b B (D ∪ T) (lo Q σ) (ind T)) := by
  have p1 := ind_pos (b := b) (B := B) hDT σ
  have p2 := ind_pos (b := b) (B := B) hDT (lo Q σ)
  rw [← Real.log_div p1.ne' p2.ne']
  have hpos : ∀ ω, 0 < ∏ j ∈ T, (1 + h * ph b j ω) := fun ω => Finset.prod_pos fun j _ => hh j ω
  have hk := key_psi hb hDT hQ σ (fun ω => (hpos ω).le)
    (prod_one (h := h) hB Finset.subset_union_right hadj (lo Q σ))
  have hav : ∀ ξ, 0 < av b B D ξ (fun ω => ∏ j ∈ T, (1 + h * ph b j ω)) := fun ξ =>
    div_pos (Finset.sum_pos (fun ω _ => mul_pos (W_pos _ _ _) (hpos ω)) ⟨ξ, self_mem _ _⟩)
      (Z_pos _ _ _ _)
  refine le_trans (av_mono fun τ _ => ?_) (av_log (div_pos p1 p2) (fun τ _ => hav (lo Q τ)) hk)
  have := av_log (b := b) (B := B) (Λ := D) (ξ := lo Q τ) (hav (lo Q τ)) (fun ω _ => hpos ω) le_rfl
  refine le_trans (le_of_eq (av_congr fun ω _ => ?_)) this
  exact (Real.log_prod fun j _ => (hh j ω).ne').symm

/-! Lipschitz bounds -/
private lemma En_lip (B P : Finset Site) {σ σ' : Cf} (h : ∀ x ∉ P, σ x = σ' x) :
    En B σ' - En B σ ≤ 16 * P.card := by
  have hi1 : ∀ d : Site, ∑ x ∈ B, (if x + d ∈ P then (1 : ℝ) else 0) ≤ P.card := by
    intro d
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card_of_injOn (fun x => x + d)
      (fun x hx => (Finset.mem_filter.1 hx).2) (fun x _ y _ hxy => add_right_cancel hxy)
  have key : En B σ' - En B σ ≤ ∑ x ∈ B, ∑ d ∈ dirs,
      (2 * (if x + 0 ∈ P then (1 : ℝ) else 0) + 2 * (if x + d ∈ P then (1 : ℝ) else 0)) := by
    unfold En; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    have b1 := abs_le.1 (sp_abs (σ x)); have b2 := abs_le.1 (sp_abs (σ (x + d)))
    have b3 := abs_le.1 (sp_abs (σ' x)); have b4 := abs_le.1 (sp_abs (σ' (x + d)))
    have c1 : sp (σ' x) * sp (σ' (x + d)) ≤ 1 := by nlinarith
    have c2 : -1 ≤ sp (σ x) * sp (σ (x + d)) := by nlinarith
    rw [add_zero]
    by_cases h1 : x ∈ P
    · rw [if_pos h1]; split_ifs <;> linarith
    · by_cases h2 : x + d ∈ P
      · rw [if_pos h2, if_neg h1]; linarith
      · rw [if_neg h1, if_neg h2, h x h1, h _ h2]; simp
  refine key.trans ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have e1 : ∑ d ∈ dirs, ∑ x ∈ B, (if x + 0 ∈ P then (1 : ℝ) else 0) ≤ 4 * P.card := by
    refine (Finset.sum_le_sum fun d _ => hi1 0).trans ?_
    rw [Finset.sum_const, show dirs.card = 4 by decide]; simp
  have e2 : ∑ d ∈ dirs, ∑ x ∈ B, (if x + d ∈ P then (1 : ℝ) else 0) ≤ 4 * P.card := by
    refine (Finset.sum_le_sum fun d _ => hi1 d).trans ?_
    rw [Finset.sum_const, show dirs.card = 4 by decide]; simp
  linarith

private lemma sum_lip {b : ℝ} (hb : 0 ≤ b) (B Λ P : Finset Site) {ξ ξ' : Cf} (h : ∀ x ∉ P, ξ x = ξ' x)
    {F : Cf → ℝ} (h0 : ∀ σ, 0 ≤ F σ) (hF : ∀ σ τ : Cf, (∀ x ∈ Λ, σ x = τ x) → F σ = F τ) :
    ∑ σ ∈ cfg Λ ξ', W b B σ * F σ ≤ Real.exp (16 * b * P.card) * ∑ σ ∈ cfg Λ ξ, W b B σ * F σ := by
  have : ∑ σ ∈ cfg Λ ξ', W b B σ * F σ = ∑ σ ∈ cfg Λ ξ, W b B (glue Λ ξ' σ) * F (glue Λ ξ' σ) := by
    symm
    refine Finset.sum_bij' (fun σ _ => glue Λ ξ' σ) (fun σ _ => glue Λ ξ σ)
      (fun σ _ => glue_mem _ _ _) (fun σ _ => glue_mem _ _ _) ?_ ?_ (fun _ _ => rfl)
    · intro σ hσ; funext x; unfold glue; split_ifs with h
      · rfl
      · exact (mem_cfg.1 hσ x h).symm
    · intro σ hσ; funext x; unfold glue; split_ifs with h
      · rfl
      · exact (mem_cfg.1 hσ x h).symm
  rw [this, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ hσ => ?_
  rw [hF (glue Λ ξ' σ) σ fun x hx => by simp [glue, hx], ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h0 σ)
  unfold W; rw [← Real.exp_add, Real.exp_le_exp]
  have := En_lip B P (σ := σ) (σ' := glue Λ ξ' σ) fun x hx => by
    unfold glue; split_ifs with h1
    · rfl
    · rw [mem_cfg.1 hσ x h1, h x hx]
  nlinarith [mul_le_mul_of_nonneg_left this hb]

private lemma Z_lip {b : ℝ} (hb : 0 ≤ b) (B Λ P : Finset Site) {ξ ξ' : Cf} (h : ∀ x ∉ P, ξ x = ξ' x) :
    Real.log (Z b B Λ ξ') ≤ 16 * b * P.card + Real.log (Z b B Λ ξ) := by
  have := sum_lip hb B Λ P h (F := fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => rfl)
  simp only [mul_one] at this
  have h2 : Real.log (Z b B Λ ξ') ≤ Real.log (Real.exp (16 * b * P.card) * Z b B Λ ξ) :=
    Real.log_le_log (Z_pos b B Λ ξ') this
  rwa [Real.log_mul (Real.exp_pos _).ne' (Z_pos b B Λ ξ).ne', Real.log_exp] at h2

private lemma av_lip {b : ℝ} (hb : 0 ≤ b) (B Λ P : Finset Site) {ξ ξ' : Cf} (h : ∀ x ∉ P, ξ x = ξ' x)
    {F : Cf → ℝ} (h0 : ∀ σ, 0 ≤ F σ) (hF : ∀ σ τ : Cf, (∀ x ∈ Λ, σ x = τ x) → F σ = F τ)
    (p : 0 < av b B Λ ξ F) (p' : 0 < av b B Λ ξ' F) :
    Real.log (av b B Λ ξ' F) ≤ 32 * b * P.card + Real.log (av b B Λ ξ F) := by
  have s1 : 0 < ∑ σ ∈ cfg Λ ξ, W b B σ * F σ := by
    unfold av at p; exact (div_pos_iff_of_pos_right (Z_pos b B Λ ξ)).1 p
  have s2 : 0 < ∑ σ ∈ cfg Λ ξ', W b B σ * F σ := by
    unfold av at p'; exact (div_pos_iff_of_pos_right (Z_pos b B Λ ξ')).1 p'
  have h1 := Real.log_le_log s2 (sum_lip hb B Λ P h h0 hF)
  rw [Real.log_mul (Real.exp_pos _).ne' s1.ne', Real.log_exp] at h1
  have h2 := Z_lip hb B Λ P (ξ := ξ') (ξ' := ξ) fun x hx => (h x hx).symm
  unfold av
  rw [Real.log_div s2.ne' (Z_pos b B Λ ξ').ne', Real.log_div s1.ne' (Z_pos b B Λ ξ).ne']
  linarith

private lemma ind_loc {T Λ : Finset Site} (hT : T ⊆ Λ) (σ τ : Cf) (h : ∀ x ∈ Λ, σ x = τ x) :
    ind T σ = ind T τ := by
  unfold ind; congr 1
  exact propext (forall₂_congr fun j hj => by rw [h j (hT hj)])

private lemma ind_nonneg (T σ) : 0 ≤ ind T σ := by unfold ind; split_ifs <;> simp

private lemma bt {c d : Bool} (h : c ≤ d) (hc : c = true) : d = true := by
  subst hc; cases d
  · exact absurd h (by decide)
  · rfl

private lemma ind_mono (T) : Monotone (ind T) := by
  intro σ τ h; unfold ind
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun j hj => bt (h j) (h1 j hj)) h2
  · simp
  · exact le_rfl

private def one (x : Site) (σ : Cf) : ℝ := if σ x = true then 1 else 0

/-- cost function -/
private def ell (b : ℝ) (D T Q : Finset Site) (σ : Cf) : ℝ :=
  Real.log (A b (D ∪ T) (hi Q σ) (ind T)) - Real.log (A b (D ∪ T) (lo Q σ) (ind T))

private lemma one_mono (x) : Monotone (one x) := by
  intro σ τ h; have h3 := bt (h x); unfold one
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h3 h1) h2
  · simp
  · exact le_rfl

private lemma ell_nonneg {b : ℝ} (hb : 0 ≤ b) {D T Q : Finset Site} (hDT : Disjoint D T) (σ : Cf) :
    0 ≤ ell b D T Q σ :=
  sub_nonneg.2 (Real.log_le_log (ind_pos hDT _)
    (av_bc hb _ _ ((lo_le Q σ).trans (le_hi Q σ)) (ind_mono T) 0 (ind_nonneg T)))

private lemma ell_mono {b : ℝ} (hb : 0 ≤ b) {D T Q : Finset Site} (hDT : Disjoint D T)
    {S : Finset Site} (hS : ∀ x ∈ cl (D ∪ T), x ∉ D ∪ T → x ∉ Q → x ∈ S) :
    Monotone fun σ => ell b D T Q σ + 64 * b * ∑ x ∈ S, one x σ := by
  intro σ σ' h
  set red : Cf → Cf := fun σ x => if x ∈ S then σ x else true with hred
  set P := S.filter fun x => σ x ≠ σ' x with hP
  have hTs : T ⊆ D ∪ T := Finset.subset_union_right
  have hh : ∀ σ, A b (D ∪ T) (hi Q σ) (ind T) = A b (D ∪ T) (hi Q (red σ)) (ind T) := fun σ =>
    A_loc' (fun x h1 h2 => by
      unfold hi; split_ifs with h3
      · rfl
      · simp [hred, hS x h1 h2 h3]) (ind_loc hTs)
  have hl : ∀ σ, A b (D ∪ T) (lo Q σ) (ind T) = A b (D ∪ T) (lo Q (red σ)) (ind T) := fun σ =>
    A_loc' (fun x h1 h2 => by
      unfold lo; split_ifs with h3
      · rfl
      · simp [hred, hS x h1 h2 h3]) (ind_loc hTs)
  have hag : ∀ x ∉ P, red σ x = red σ' x := fun x hx => by
    simp only [hred]; split_ifs with h1
    · by_contra h2; exact hx (Finset.mem_filter.2 ⟨h1, h2⟩)
    · rfl
  have h1 := av_lip hb (cl (D ∪ T)) (D ∪ T) P (ξ := hi Q (red σ')) (ξ' := hi Q (red σ))
    (fun x hx => by unfold hi; rw [hag x hx]) (ind_nonneg T) (ind_loc hTs)
    (ind_pos hDT _) (ind_pos hDT _)
  have h2 := av_lip hb (cl (D ∪ T)) (D ∪ T) P (ξ := lo Q (red σ)) (ξ' := lo Q (red σ'))
    (fun x hx => by unfold lo; rw [hag x hx]) (ind_nonneg T) (ind_loc hTs)
    (ind_pos hDT _) (ind_pos hDT _)
  have hc : (P.card : ℝ) = ∑ x ∈ S, one x σ' - ∑ x ∈ S, one x σ := by
    rw [← Finset.sum_sub_distrib, hP, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 := bt (h x); unfold one
    by_cases h1 : σ x = true
    · rw [h1, h3 h1]; simp
    · by_cases h2 : σ' x = true
      · rw [if_pos h2, if_neg h1, if_pos (by rw [h2]; exact h1)]; norm_num
      · rw [if_neg h2, if_neg h1, if_neg (by
          rw [Bool.not_eq_true] at h1 h2; rw [h1, h2]; simp)]; norm_num
  have e : ell b D T Q σ ≤ ell b D T Q σ' + 64 * b * P.card := by
    unfold ell; rw [hh σ, hh σ', hl σ, hl σ']; unfold A; linarith
  rw [hc] at e
  change ell b D T Q σ + _ ≤ ell b D T Q σ' + _
  linarith

private lemma stepB {b : ℝ} (hb : 0 ≤ b) {D T Q S V Λ : Finset Site} (hDT : Disjoint D T)
    (hS : ∀ x ∈ cl (D ∪ T), x ∉ D ∪ T → x ∉ Q → x ∈ S) (hV : V ⊆ Λ) :
    A b Λ ⊤ (ell b D T Q) ≤ A b V ⊤ (ell b D T Q)
      + 64 * b * ∑ x ∈ S, (A b V ⊤ (one x) - A b Λ ⊤ (one x)) := by
  have := A_vol hb hV (ell_mono hb hDT hS) 0 fun σ => add_nonneg (ell_nonneg hb hDT σ)
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun x _ => by unfold one; split_ifs <;> simp))
  unfold A at this ⊢
  rw [av_add, av_mul, av_sum, av_add, av_mul, av_sum] at this
  rw [Finset.sum_sub_distrib]; linarith

/-! free energy -/
private def G (b : ℝ) (B Q Λ : Finset Site) : ℝ :=
  Real.log (Z b B Λ (lo Q ⊤)) - Real.log (Z b B Λ ⊤)

private lemma Z_ratio {b : ℝ} {B Q Λ Λ' : Finset Site} (hs : Λ ⊆ Λ') (hQ : Disjoint Q Λ') (ξ : Cf) :
    av b B Λ' ξ (fun σ => Z b B Λ (lo Q σ) / Z b B Λ σ) = Z b B Λ' (lo Q ξ) / Z b B Λ' ξ := by
  unfold av; congr 1
  rw [show Z b B Λ' (lo Q ξ) = ∑ σ ∈ cfg Λ' ξ, W b B (lo Q σ) from (sum_lo hQ ξ (W b B)).symm,
    ← swap (b := b) (B := B) hs ξ (fun σ => W b B (lo Q σ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_lo (hQ.mono_right hs) σ (W b B)]; rfl

private lemma lo_inf (Q : Finset Site) (σ : Cf) : σ ⊓ lo Q ⊤ = lo Q σ := by
  funext x; simp only [Pi.inf_apply]; unfold lo; split_ifs <;> simp

private lemma sup_lo {Q Λ : Finset Site} (hQ : Disjoint Q Λ) {σ : Cf} (hσ : ∀ x ∈ Q, σ x = true) :
    σ ⊔ lo Q ⊤ = ⊤ := by
  funext x; simp only [Pi.sup_apply]; unfold lo; split_ifs with h
  · simp [hσ x h]
  · simp

private lemma G_mono {b : ℝ} (hb : 0 ≤ b) {B Q Λ Λ' : Finset Site} (hs : Λ ⊆ Λ') (hQ : Disjoint Q Λ') :
    G b B Q Λ ≤ G b B Q Λ' := by
  unfold G
  rw [← Real.log_div (Z_pos _ _ _ _).ne' (Z_pos _ _ _ _).ne',
    ← Real.log_div (Z_pos _ _ _ _).ne' (Z_pos _ _ _ _).ne']
  refine Real.log_le_log (div_pos (Z_pos _ _ _ _) (Z_pos _ _ _ _)) ?_
  rw [← Z_ratio hs hQ ⊤, ← av_const b B Λ' ⊤ (Z b B Λ (lo Q ⊤) / Z b B Λ ⊤)]
  refine av_mono fun σ hσ => ?_
  have := Z_super hb B Λ σ (lo Q ⊤)
  rw [lo_inf, sup_lo hQ fun x hx => mem_cfg.1 hσ x (Finset.disjoint_left.1 hQ hx)] at this
  rw [div_le_div_iff₀ (Z_pos _ _ _ _) (Z_pos _ _ _ _)]; linarith

private lemma stepC {b : ℝ} (hb : 0 ≤ b) {B D T Q V : Finset Site} (hB : cl V ⊆ B) (hDT : Disjoint D T)
    (hs : D ∪ T ⊆ V) (hQ : Disjoint Q V) :
    A b V ⊤ (ell b D T Q) ≤ G b B Q V - G b B Q D := by
  have hQT : Disjoint Q T := hQ.mono_right (Finset.subset_union_right.trans hs)
  set c := Z b B D ⊤ / Z b B D (lo Q ⊤) with hc
  have hc0 : 0 < c := div_pos (Z_pos _ _ _ _) (Z_pos _ _ _ _)
  have hr : ∀ σ, 0 < Z b B (D ∪ T) (lo Q σ) / Z b B (D ∪ T) σ := fun σ =>
    div_pos (Z_pos _ _ _ _) (Z_pos _ _ _ _)
  rw [← A_eq hB]
  have h1 : ∀ σ ∈ cfg V ⊤, ell b D T Q σ ≤
      Real.log c + Real.log (Z b B (D ∪ T) (lo Q σ) / Z b B (D ∪ T) σ) := by
    intro σ hσ
    have ht : ∀ x ∈ Q, σ x = true := fun x hx => mem_cfg.1 hσ x (Finset.disjoint_left.1 hQ hx)
    have hhi : hi Q σ = σ := by
      funext x; unfold hi; split_ifs with h
      · exact (ht x h).symm
      · rfl
    unfold ell
    rw [hhi, ← A_eq ((cl_mono hs).trans hB), ← A_eq ((cl_mono hs).trans hB), av_ind hDT, av_ind hDT,
      ← Real.log_mul hc0.ne' (hr σ).ne',
      ← Real.log_div (div_pos (Z_pos _ _ _ _) (Z_pos _ _ _ _)).ne'
        (div_pos (Z_pos _ _ _ _) (Z_pos _ _ _ _)).ne']
    refine Real.log_le_log (div_pos (div_pos (Z_pos _ _ _ _) (Z_pos _ _ _ _))
      (div_pos (Z_pos _ _ _ _) (Z_pos _ _ _ _))) ?_
    have hz := Z_super hb B D (hi T σ) (lo Q ⊤)
    rw [lo_inf, sup_lo hQ (σ := hi T σ) fun x hx => by
      unfold hi; split_ifs
      · rfl
      · exact ht x hx, lo_hi hQT] at hz
    have q1 := Z_pos b B D (hi T σ); have q2 := Z_pos b B D (hi T (lo Q σ))
    have q3 := Z_pos b B D ⊤; have q4 := Z_pos b B D (lo Q ⊤)
    have q5 := Z_pos b B (D ∪ T) σ; have q6 := Z_pos b B (D ∪ T) (lo Q σ)
    have hz2 : Z b B D (hi T σ) / Z b B D (hi T (lo Q σ)) ≤ c := by
      rw [hc, div_le_div_iff₀ q2 q4]; linarith
    calc _ = Z b B D (hi T σ) / Z b B D (hi T (lo Q σ)) *
          (Z b B (D ∪ T) (lo Q σ) / Z b B (D ∪ T) σ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hz2 (hr σ).le
  refine (av_mono h1).trans ?_
  rw [av_add, av_const]
  have h2 := av_log (b := b) (B := B) (Λ := V) (ξ := ⊤) (div_pos (Z_pos b B V (lo Q ⊤)) (Z_pos b B V ⊤))
    (fun σ _ => hr σ) (Z_ratio hs hQ ⊤).le
  unfold G
  rw [Real.log_div (Z_pos _ _ _ _).ne' (Z_pos _ _ _ _).ne'] at h2
  rw [hc, Real.log_div (Z_pos _ _ _ _).ne' (Z_pos _ _ _ _).ne']
  linarith

/-! geometry -/
private def tr (v : Site) (σ : Cf) : Cf := σ ∘ (Equiv.addRight v)
private lemma tr_ap (v x : Site) (σ : Cf) : tr v σ x = σ (x + v) := rfl

private def sh (v : Site) (Λ : Finset Site) : Finset Site := Λ.map (Equiv.addRight v).toEmbedding
private lemma mem_sh {v x : Site} {Λ : Finset Site} : x ∈ sh v Λ ↔ x - v ∈ Λ := by
  unfold sh; rw [Finset.mem_map_equiv, sub_eq_add_neg]; rfl

private lemma A_sh (b : ℝ) (v : Site) (Λ : Finset Site) (ξ : Cf) (F : Cf → ℝ) :
    A b (sh v Λ) ξ (fun σ => F (tr v σ)) = A b Λ (tr v ξ) F := A_aut b (aut_tr v) Λ ξ F

private def R (N p q : ℤ) : Finset Site := Finset.Icc (-N) N ×ˢ Finset.Ico p q
private def TT (n t : ℤ) : Finset Site := (Finset.Icc (-n) n).image fun i => (2 * i, t)
private def Q0 (N : ℤ) : Finset Site := Finset.Icc (-N) N ×ˢ {-1}
private def Qs (N t : ℤ) : Finset Site := {-(N+1), N+1} ×ˢ Finset.Ico 0 t
private def QQ (N t : ℤ) : Finset Site := Q0 N ∪ Qs N t
private def SS (N t : ℤ) : Finset Site := Finset.Icc (-N) N ×ˢ Finset.Icc t (t+1)

private lemma mem_R {N p q : ℤ} {x : Site} : x ∈ R N p q ↔ (-N ≤ x.1 ∧ x.1 ≤ N) ∧ p ≤ x.2 ∧ x.2 < q := by
  simp [R, Finset.mem_product]
private lemma mem_TT {n t : ℤ} {x : Site} : x ∈ TT n t ↔ ∃ i, (-n ≤ i ∧ i ≤ n) ∧ x = (2 * i, t) := by
  simp only [TT, Finset.mem_image, Finset.mem_Icc, eq_comm]
private lemma mem_Q0 {N : ℤ} {x : Site} : x ∈ Q0 N ↔ (-N ≤ x.1 ∧ x.1 ≤ N) ∧ x.2 = -1 := by
  simp only [Q0, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
private lemma mem_Qs {N t : ℤ} {x : Site} :
    x ∈ Qs N t ↔ (x.1 = -(N+1) ∨ x.1 = N+1) ∧ 0 ≤ x.2 ∧ x.2 < t := by
  simp only [Qs, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
private lemma mem_QQ {N t : ℤ} {x : Site} : x ∈ QQ N t ↔ ((-N ≤ x.1 ∧ x.1 ≤ N) ∧ x.2 = -1) ∨
    ((x.1 = -(N+1) ∨ x.1 = N+1) ∧ 0 ≤ x.2 ∧ x.2 < t) := by
  rw [QQ, Finset.mem_union, mem_Q0, mem_Qs]
private lemma mem_SS {N t : ℤ} {x : Site} :
    x ∈ SS N t ↔ (-N ≤ x.1 ∧ x.1 ≤ N) ∧ t ≤ x.2 ∧ x.2 ≤ t + 1 := by
  simp [SS, Finset.mem_product]
private lemma mem_dirs {d : Site} : d ∈ dirs ↔ d = (1,0) ∨ d = (0,1) ∨ d = (-1,0) ∨ d = (0,-1) := by
  simp only [dirs, Finset.mem_insert, Finset.mem_singleton]

section geo
variable {n k t : ℤ}

private lemma g_DT : Disjoint (R (2*n+1) 0 t) (TT n t) := by
  rw [Finset.disjoint_left]; intro x h1 h2
  rw [mem_R] at h1; obtain ⟨i, _, rfl⟩ := mem_TT.1 h2; simp at h1

private lemma g_sub (hk : 1 ≤ k) (ht : 0 ≤ t) : R (2*n+1) 0 t ∪ TT n t ⊆ R (2*n+1) 0 (t+k) := by
  intro x h
  rcases Finset.mem_union.1 h with h | h
  · rw [mem_R] at h ⊢; omega
  · obtain ⟨i, hi, rfl⟩ := mem_TT.1 h; rw [mem_R]; dsimp only; omega

private lemma g_Q (hk : 0 ≤ k) : Disjoint (QQ (2*n+1) t) (R (2*n+1) 0 (t+k)) := by
  rw [Finset.disjoint_left]; intro x h1 h2
  rw [mem_R] at h2; rw [mem_QQ] at h1; omega

private lemma g_adj : ∀ i ∈ TT n t, ∀ j ∈ TT n t, ∀ d ∈ dirs, i + d ≠ j := by
  intro i hi j hj d hd h
  obtain ⟨a, _, rfl⟩ := mem_TT.1 hi
  obtain ⟨c, _, rfl⟩ := mem_TT.1 hj
  rcases mem_dirs.1 hd with hd | hd | hd | hd <;> subst hd <;>
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h <;> omega

private lemma g_S (ht : 0 < t) : ∀ x ∈ cl (R (2*n+1) 0 t ∪ TT n t), x ∉ R (2*n+1) 0 t ∪ TT n t →
    x ∉ QQ (2*n+1) t → x ∈ SS (2*n+1) t := by
  intro x hx h1 h2
  rw [Finset.mem_union, not_or, mem_R] at h1
  rw [mem_QQ] at h2; rw [mem_SS]
  rcases mem_cl.1 hx with h | ⟨y, hy, d, hd, rfl⟩
  · exact absurd (Finset.mem_union.1 h) (by rw [mem_R]; tauto)
  · rcases Finset.mem_union.1 hy with h | h
    · rw [mem_R] at h
      rcases mem_dirs.1 hd with hd | hd | hd | hd <;> subst hd <;>
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2 ⊢ <;> omega
    · obtain ⟨a, ha, rfl⟩ := mem_TT.1 h
      rcases mem_dirs.1 hd with hd | hd | hd | hd <;> subst hd <;>
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2 ⊢ <;> omega
end geo

private lemma card_Qs (N : ℤ) (t : ℕ) : ((Qs N t).card : ℝ) ≤ 2 * t := by
  unfold Qs; rw [Finset.card_product]
  have h1 : (({-(N+1), N+1} : Finset ℤ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have h2 : ((Finset.Ico (0:ℤ) t).card : ℝ) = t := by simp
  push_cast; rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg t)

private lemma card_Q0 (n : ℕ) : ((Q0 (2*n+1)).card : ℝ) = 4 * n + 3 := by
  unfold Q0; rw [Finset.card_product]
  have : (Finset.Icc (-(2*(n:ℤ)+1)) (2*n+1)).card = 4 * n + 3 := by
    rw [Int.card_Icc]; omega
  rw [this]; simp

private lemma card_TT (n : ℕ) (t : ℤ) : (TT n t).card = 2 * n + 1 := by
  unfold TT
  rw [Finset.card_image_of_injective _ fun a c h => by simpa using h, Int.card_Icc]; omega

/-- change side boundary -/
private lemma G_side {b : ℝ} (hb : 0 ≤ b) (B Λ : Finset Site) (N : ℤ) (t : ℕ) :
    |G b B (QQ N t) Λ - G b B (Q0 N) Λ| ≤ 32 * b * t := by
  have hag : ∀ x ∉ Qs N t, lo (QQ N t) ⊤ x = lo (Q0 N) ⊤ x := fun x hx => by
    unfold lo QQ; simp only [Finset.mem_union, hx, or_false]
  have h1 := Z_lip hb B Λ (Qs N t) hag
  have h2 := Z_lip hb B Λ (Qs N t) fun x hx => (hag x hx).symm
  have h3 := mul_le_mul_of_nonneg_left (card_Qs N t) (show 0 ≤ 16 * b by linarith)
  unfold G; rw [abs_le]; constructor <;> linarith

private lemma G_abs {b : ℝ} (hb : 0 ≤ b) (B Λ : Finset Site) (n : ℕ) :
    |G b B (Q0 (2*n+1)) Λ| ≤ 16 * b * (4 * n + 3) := by
  have hag : ∀ x ∉ Q0 (2*(n:ℤ)+1), lo (Q0 (2*(n:ℤ)+1)) ⊤ x = (⊤ : Cf) x := fun x hx => by
    unfold lo; simp only [hx, if_false]
  have h1 := Z_lip hb B Λ _ hag
  have h2 := Z_lip hb B Λ _ fun x hx => (hag x hx).symm
  rw [card_Q0] at h1 h2
  unfold G; rw [abs_le]; constructor <;> linarith

/-! origin functions -/
private def dn (b : ℝ) (σ : Cf) : ℝ := Real.exp (-(4 * b) * sp (σ (0, -1)))
private def upf (b : ℝ) (σ : Cf) : ℝ := Real.exp (-(4 * b) * sp (σ (0, 1)))
private def sd (b : ℝ) (σ : Cf) : ℝ :=
  if σ (0, 0) = true then Real.exp (-(4 * b) * (sp (σ (1, 0)) + sp (σ (-1, 0)))) else 0
private def Lr (K : ℤ) : Finset Site := R K (-K) 0
private def Ur (K : ℤ) : Finset Site := R K 1 (K + 1)
private def bcm (σ : Cf) : Cf := fun x => if x.2 = 0 then σ x else false
private def bcp (σ : Cf) : Cf := fun x => if x.2 = 0 then σ x else true
private def rm (b : ℝ) (K : ℤ) (σ : Cf) : ℝ := A b (Lr K) (bcm σ) (dn b)
private def rp (b : ℝ) (K : ℤ) (σ : Cf) : ℝ := A b (Lr K) (bcp σ) (dn b)
private def rpU (b : ℝ) (K : ℤ) (σ : Cf) : ℝ := A b (Ur K) (bcp σ) (upf b)

private lemma sp_mono {c d : Bool} (h : c ≤ d) : sp c ≤ sp d := by
  cases c <;> cases d
  · exact le_rfl
  · norm_num [sp]
  · exact absurd h (by decide)
  · exact le_rfl

private lemma ex_bd {b : ℝ} (hb : 0 ≤ b) (c : Bool) :
    Real.exp (-(4*b)) ≤ Real.exp (-(4 * b) * sp c) ∧ Real.exp (-(4 * b) * sp c) ≤ Real.exp (4*b) := by
  have := abs_le.1 (sp_abs c)
  constructor <;> rw [Real.exp_le_exp] <;> nlinarith

private lemma dn_anti {b : ℝ} (hb : 0 ≤ b) : Antitone (dn b) := fun σ τ h => by
  unfold dn; rw [Real.exp_le_exp]; nlinarith [sp_mono (h (0,-1))]
private lemma upf_anti {b : ℝ} (hb : 0 ≤ b) : Antitone (upf b) := fun σ τ h => by
  unfold upf; rw [Real.exp_le_exp]; nlinarith [sp_mono (h (0,1))]

private lemma ph_split (b : ℝ) (v : Site) (σ : Cf) :
    ph b v σ = sd b (tr v σ) * upf b (tr v σ) * dn b (tr v σ) - (1 - one v σ) := by
  have e : (0, 0) + v = v := by ext <;> simp
  unfold ph sd upf dn one
  simp only [tr_ap, e]
  split_ifs with h
  · unfold g
    rw [← Real.exp_add, ← Real.exp_add]
    simp only [dirs]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_comm v, add_comm v, add_comm v, add_comm v]
    rw [sub_self, sub_zero]; congr 1; ring
  · ring

private lemma ph_bd {b : ℝ} (hb : 0 ≤ b) (v : Site) (σ : Cf) : |ph b v σ| ≤ Real.exp (16 * b) := by
  have h1 : 1 ≤ Real.exp (16 * b) := Real.one_le_exp (by linarith)
  unfold ph; split_ifs
  · unfold g; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have : -4 ≤ ∑ d ∈ dirs, sp (σ (v + d)) := by
      calc (-4 : ℝ) = ∑ d ∈ dirs, (-1 : ℝ) := by
            rw [Finset.sum_const, show dirs.card = 4 by decide]; norm_num
        _ ≤ _ := Finset.sum_le_sum fun d _ => (abs_le.1 (sp_abs _)).1
    nlinarith
  · simpa using h1

private lemma sd_congr {b : ℝ} {σ τ : Cf} (h0 : σ (0,0) = τ (0,0)) (h1 : σ (1,0) = τ (1,0))
    (h2 : σ (-1,0) = τ (-1,0)) : sd b σ = sd b τ := by unfold sd; rw [h0, h1, h2]

private lemma sd_nonneg (b σ) : 0 ≤ sd b σ := by unfold sd; split_ifs <;> positivity
private lemma upf_pos (b σ) : 0 < upf b σ := Real.exp_pos _

/-- resampled lower region vs minus phase -/
private lemma Y_low {b : ℝ} (hb : 0 ≤ b) {n : ℤ} {t : ℤ} {i K : ℤ} (hi1 : -n ≤ i ∧ i ≤ n) (ht : 0 < t)
    (hK : 4 * n + 2 + t ≤ K) (σ : Cf) :
    sd b (tr (2*i,t) σ) * upf b (tr (2*i,t) σ) * rm b K (tr (2*i,t) σ) - (1 - one (2*i,t) σ) ≤
      A b (R (2*n+1) 0 t) (lo (QQ (2*n+1) t) σ) (ph b (2*i,t)) := by
  set v : Site := (2*i,t) with hv
  set D := R (2*n+1) 0 t with hD
  set Q := QQ (2*n+1) t with hQ
  have hrow : ∀ x : Site, t ≤ x.2 → ∀ τ ∈ cfg D (lo Q σ), τ x = σ x := by
    intro x hx τ hτ
    rw [mem_cfg.1 hτ x (by rw [hD, mem_R]; omega)]
    unfold lo; rw [if_neg (by rw [hQ, mem_QQ]; omega)]
  have e1 : A b D (lo Q σ) (ph b v) = A b D (lo Q σ)
      (fun τ => (sd b (tr v σ) * upf b (tr v σ)) * dn b (tr v τ) - (1 - one v σ)) := by
    refine av_congr fun τ hτ => ?_
    rw [ph_split]
    have h1 : τ v = σ v := hrow v (by simp [hv]) τ hτ
    have h2 : one v τ = one v σ := by unfold one; rw [h1]
    have h3 : upf b (tr v τ) = upf b (tr v σ) := by
      unfold upf; rw [tr_ap, tr_ap, hrow _ (by simp [hv]) τ hτ]
    have h4 : sd b (tr v τ) = sd b (tr v σ) := by
      exact sd_congr (by rw [tr_ap, tr_ap]; exact hrow _ (by simp [hv]) τ hτ)
        (by rw [tr_ap, tr_ap]; exact hrow _ (by simp [hv]) τ hτ)
        (by rw [tr_ap, tr_ap]; exact hrow _ (by simp [hv]) τ hτ)
    rw [h2, h3, h4]
  rw [e1]; unfold A; rw [av_sub, av_mul, av_const]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sd_nonneg _ _) (upf_pos _ _).le)) _
  -- compare
  set χ : Cf := fun x => if x.2 = t then σ x else false with hχ
  have e2 : bcm (tr v σ) = tr v χ := by
    funext x; rw [tr_ap]; unfold bcm; simp only [hχ, tr_ap, hv, Prod.snd_add]
    by_cases h : x.2 = 0
    · simp [h]
    · simp [h]
  have hsub : D ⊆ sh v (Lr K) := by
    intro x hx; rw [mem_sh, Lr, mem_R]; rw [hD, mem_R] at hx
    simp only [hv, Prod.fst_sub, Prod.snd_sub]; omega
  have hanti : Antitone fun τ : Cf => dn b (tr v τ) := fun τ τ' h => dn_anti hb fun x => h _
  have e3 : A b D (lo Q σ) (fun τ => dn b (tr v τ)) = A b D χ (fun τ => dn b (tr v τ)) := by
    refine A_loc' (fun x h1 h2 => ?_) fun τ τ' h => ?_
    · have h3 : x ∈ Q ∨ x.2 = t := by
        rw [hD, mem_R] at h2; rw [hQ, mem_QQ]
        rcases mem_cl.1 h1 with h | ⟨y, hy, d, hd, rfl⟩
        · rw [hD, mem_R] at h; exact absurd h h2
        · rw [hD, mem_R] at hy
          rcases mem_dirs.1 hd with hd | hd | hd | hd <;> subst hd <;>
            simp only [Prod.fst_add, Prod.snd_add] at h2 ⊢ <;> omega
      unfold lo; simp only [hχ]
      by_cases h4 : x ∈ Q
      · have : x.2 ≠ t := by rw [hQ, mem_QQ] at h4; omega
        simp [h4, this]
      · rcases h3 with h3 | h3
        · exact absurd h3 h4
        · simp [h4, h3]
    · unfold dn; rw [tr_ap, tr_ap, h _ (by
        rw [hD, mem_R]; simp only [hv, Prod.mk_add_mk]; omega)]
  change rm b K (tr v σ) ≤ A b D (lo Q σ) (fun τ => dn b (tr v τ))
  rw [e3]; unfold rm
  rw [e2, ← A_sh b v (Lr K) χ (dn b), ← A_tower hsub χ]
  calc _ ≤ A b (sh v (Lr K)) χ (fun _ => A b D χ fun τ => dn b (tr v τ)) := by
        refine av_mono fun τ hτ => av_bc_anti hb _ _ ?_ hanti (Real.exp (4*b))
          fun τ => (ex_bd hb _).2
        intro x; simp only [hχ]; split_ifs with h
        · rw [mem_cfg.1 hτ x (by rw [mem_sh, Lr, mem_R]; simp only [hv, Prod.snd_sub]; omega)]
          simp [hχ, h]
        · simp
    _ = _ := av_const _ _ _ _ _

/-- one line height -/
private lemma line_bd {b h : ℝ} (hb : 0 ≤ b) (hh0 : 0 < h) (hh : h * Real.exp (16*b) ≤ 1/2)
    {n k t : ℕ} (hk : 1 ≤ k) (ht : 0 < t) {Λ B : Finset Site}
    (hB : cl (R (2*n+1) 0 (t+k)) ⊆ B) (hΛ : R (2*n+1) 0 (t+k) ⊆ Λ) :
    h * ∑ v ∈ TT n t, A b Λ ⊤ (fun σ => A b (R (2*n+1) 0 t) (lo (QQ (2*n+1) t) σ) (ph b v))
      ≤ 2 * h^2 * Real.exp (16*b)^2 * (2*n+1) + 64 * b * t
        + (G b B (Q0 (2*n+1)) (R (2*n+1) 0 (t+k)) - G b B (Q0 (2*n+1)) (R (2*n+1) 0 t))
        + 64 * b * ∑ x ∈ SS (2*n+1) t, (A b (R (2*n+1) 0 (t+k)) ⊤ (one x) - A b Λ ⊤ (one x)) := by
  have hk' : (1:ℤ) ≤ k := by exact_mod_cast hk
  have ht' : (0:ℤ) < t := by exact_mod_cast ht
  set D := R (2*(n:ℤ)+1) 0 t with hD
  set T := TT (n:ℤ) t with hT
  set Q := QQ (2*(n:ℤ)+1) t with hQ
  set V := R (2*(n:ℤ)+1) 0 (t+k) with hV
  have hDT : Disjoint D T := g_DT
  have hs : D ∪ T ⊆ V := g_sub hk' ht'.le
  have hQV : Disjoint Q V := g_Q (by omega)
  have hc := stepC hb hB hDT hs hQV
  have hb1 := stepB hb (Q := Q) hDT (g_S ht') hΛ
  have s1 := abs_le.1 (G_side hb B V (2*(n:ℤ)+1) t)
  have s2 := abs_le.1 (G_side hb B D (2*(n:ℤ)+1) t)
  have hbnd : ∀ j σ, |h * ph b j σ| ≤ 1/2 := fun j σ => by
    rw [abs_mul, abs_of_pos hh0]
    exact (mul_le_mul_of_nonneg_left (ph_bd hb j σ) hh0.le).trans hh
  have hpos : ∀ j σ, 0 < 1 + h * ph b j σ := fun j σ => by
    have := (abs_le.1 (hbnd j σ)).1; linarith
  have hkey : ∀ σ, A b (D ∪ T) σ (fun τ => A b D (lo Q τ)
      (fun ω => ∑ j ∈ T, Real.log (1 + h * ph b j ω))) ≤ ell b D T Q σ := by
    intro σ
    have h1 := key_log (h := h) hb (B := cl (D ∪ T)) subset_rfl hDT (hQV.mono_right hs) g_adj hpos σ
    simp only [A_eq (cl_mono (Finset.subset_union_left : D ⊆ D ∪ T))] at h1
    refine h1.trans (sub_le_sub_right (Real.log_le_log (ind_pos hDT _) ?_) _)
    exact av_bc hb _ _ (le_hi Q σ) (ind_mono T) 0 (ind_nonneg T)
  have hint : A b Λ ⊤ (fun τ => A b D (lo Q τ)
      (fun ω => ∑ j ∈ T, Real.log (1 + h * ph b j ω))) ≤ A b Λ ⊤ (ell b D T Q) := by
    rw [← A_tower (hs.trans hΛ)]; exact av_mono fun σ _ => hkey σ
  have hlow : h * ∑ v ∈ T, A b Λ ⊤ (fun σ => A b D (lo Q σ) (ph b v))
      - 2 * h^2 * Real.exp (16*b)^2 * (2*n+1) ≤ A b Λ ⊤ (fun τ => A b D (lo Q τ)
      (fun ω => ∑ j ∈ T, Real.log (1 + h * ph b j ω))) := by
    have e : h * ∑ v ∈ T, A b Λ ⊤ (fun σ => A b D (lo Q σ) (ph b v))
      - 2 * h^2 * Real.exp (16*b)^2 * (2*n+1) = A b Λ ⊤ (fun τ => A b D (lo Q τ)
      (fun ω => ∑ j ∈ T, (h * ph b j ω + - (2 * h^2 * Real.exp (16*b)^2)))) := by
      unfold A
      simp only [av_sum, av_add, av_mul, av_const]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hT, card_TT]
      simp; ring
    rw [e]
    refine av_mono fun σ _ => av_mono fun ω _ => Finset.sum_le_sum fun j _ => ?_
    set x := h * ph b j ω with hx
    have hx1 := (abs_le.1 (hbnd j ω)).1
    have hx2 : x^2 ≤ h^2 * Real.exp (16*b)^2 := by
      rw [← mul_pow]; refine sq_le_sq' ?_ ?_
      · have := (abs_le.1 (ph_bd hb j ω)).1; nlinarith
      · have := (abs_le.1 (ph_bd hb j ω)).2; nlinarith
    have hl := Real.one_sub_inv_le_log_of_pos (hpos j ω)
    have : x - 2 * x^2 ≤ 1 - (1 + x)⁻¹ := by
      have hp : 0 < 1 + x := hpos j ω
      have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
      rw [this, le_div_iff₀ hp]; nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2*x by linarith)]
    linarith
  linarith

/-! large boxes -/
private lemma mem_box {n : ℕ} {x : Site} :
    x ∈ box n ↔ (-(n:ℤ) ≤ x.1 ∧ x.1 ≤ n) ∧ -(n:ℤ) ≤ x.2 ∧ x.2 ≤ n := by
  unfold box
  exact Finset.mem_product.trans (by rw [Finset.mem_Icc, Finset.mem_Icc])

private lemma box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n := by
  intro x; rw [mem_box, mem_box]; omega

private lemma cl_box (n : ℕ) : cl (box n) ⊆ box (n+1) := by
  intro x hx; rw [mem_box]; push_cast
  rcases mem_cl.1 hx with h | ⟨y, hy, d, hd, rfl⟩
  · rw [mem_box] at h; omega
  · rw [mem_box] at hy
    rcases mem_dirs.1 hd with hd | hd | hd | hd <;> subst hd <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> omega

private def mr (b : ℝ) (r : ℕ) : ℝ := A b (box r) ⊤ (one 0)
private def sz (v : Site) : ℕ := v.1.natAbs + v.2.natAbs

private lemma one_nonneg (x σ) : 0 ≤ one x σ := by unfold one; split_ifs <;> simp
private lemma one_le (x σ) : one x σ ≤ 1 := by unfold one; split_ifs <;> simp

private lemma one_sh (b : ℝ) (v : Site) (r : ℕ) : A b (sh v (box r)) ⊤ (one v) = mr b r := by
  have := A_sh b v (box r) ⊤ (one 0)
  have e : (fun σ => one 0 (tr v σ)) = one v := by
    funext σ; unfold one; rw [tr_ap, zero_add]
  rw [e] at this; exact this

private lemma sub_sh (v : Site) (M : ℕ) : box M ⊆ sh v (box (M + sz v)) := by
  intro x; rw [mem_sh, mem_box, mem_box]; unfold sz
  simp only [Prod.fst_sub, Prod.snd_sub]; omega

private lemma sh_sub (v : Site) (M : ℕ) : sh v (box M) ⊆ box (M + sz v) := by
  intro x; rw [mem_sh, mem_box, mem_box]; unfold sz
  simp only [Prod.fst_sub, Prod.snd_sub]; omega

private lemma mr_bdd (b : ℝ) : BddBelow (Set.range (mr b)) :=
  ⟨0, by rintro _ ⟨r, rfl⟩; exact (av_const b _ _ _ 0).symm.le.trans (av_mono fun σ _ => one_nonneg 0 σ)⟩

private lemma one_box_ge {b : ℝ} (hb : 0 ≤ b) (x : Site) (M : ℕ) :
    ⨅ r, mr b r ≤ A b (box M) ⊤ (one x) :=
  (ciInf_le (mr_bdd b) (M + sz x)).trans (by
    rw [← one_sh b x]; exact A_vol hb (sub_sh x M) (one_mono x) 0 (one_nonneg x))

private lemma SS_sum {b : ℝ} (hb : 0 ≤ b) {n t k r M : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hr : mr b r ≤ (⨅ r, mr b r) + δ)
    (hrk : r + 2 ≤ k) (hrt : r ≤ t) :
    ∑ x ∈ SS (2*n+1) t, (A b (R (2*n+1) 0 (t+k)) ⊤ (one x) - A b (box M) ⊤ (one x))
      ≤ (8 * n + 6) * δ + 4 * r := by
  have h1 : ∀ x ∈ SS (2*(n:ℤ)+1) t,
      A b (R (2*n+1) 0 (t+k)) ⊤ (one x) - A b (box M) ⊤ (one x) ≤
        δ + (if x.1 < -(2*n+1) + r ∨ (2*(n:ℤ)+1) - r < x.1 then 1 else 0) := by
    intro x hx
    have h2 := one_box_ge hb x M
    split_ifs with h
    · have h3 : A b (R (2*n+1) 0 (t+k)) ⊤ (one x) ≤ 1 :=
        (av_mono fun σ _ => one_le x σ).trans (av_const _ _ _ _ _).le
      have h4 : 0 ≤ A b (box M) ⊤ (one x) :=
        (av_const b _ _ _ 0).symm.le.trans (av_mono fun σ _ => one_nonneg x σ)
      linarith
    · have : sh x (box r) ⊆ R (2*(n:ℤ)+1) 0 (t+k) := by
        intro y hy; rw [mem_sh, mem_box] at hy; rw [mem_SS] at hx; rw [mem_R]
        simp only [Prod.fst_sub, Prod.snd_sub] at hy; omega
      have h3 := A_vol hb this (one_mono x) 0 (one_nonneg x)
      rw [one_sh] at h3; linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole]
  have hc : (SS (2*(n:ℤ)+1) t).card = 8 * n + 6 := by
    unfold SS; rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have e1 : (2*(n:ℤ)+1 + 1 - -(2*n+1)).toNat = 4*n+3 := by omega
    have e2 : ((t:ℤ) + 1 + 1 - t).toNat = 2 := by omega
    rw [e1, e2]; ring
  have hf : ((SS (2*(n:ℤ)+1) t).filter fun x : Site => x.1 < -(2*n+1) + r ∨ (2*(n:ℤ)+1) - r < x.1).card
      ≤ 4 * r := by
    have hsub : ((SS (2*(n:ℤ)+1) t).filter fun x : Site => x.1 < -(2*n+1) + r ∨ (2*(n:ℤ)+1) - r < x.1) ⊆
        (Finset.Ico (-(2*(n:ℤ)+1)) (-(2*n+1) + r) ∪ Finset.Ioc ((2*(n:ℤ)+1) - r) (2*n+1)) ×ˢ
          Finset.Icc (t:ℤ) (t+1) := by
      intro x hx
      rw [Finset.mem_filter, mem_SS] at hx
      rw [Finset.mem_product, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_Icc]
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Int.card_Icc]
    have e2 : ((t:ℤ) + 1 + 1 - t).toNat = 2 := by omega
    rw [e2]
    have h3 := Finset.card_union_le (Finset.Ico (-(2*(n:ℤ)+1)) (-(2*n+1) + r))
      (Finset.Ioc ((2*(n:ℤ)+1) - r) (2*n+1))
    rw [Int.card_Ico, Int.card_Ioc] at h3
    have e3 : (-(2*(n:ℤ)+1) + r - -(2*n+1)).toNat = r := by omega
    have e4 : (2*(n:ℤ)+1 - (2*n+1 - r)).toNat = r := by omega
    rw [e3, e4] at h3; omega
  have hf' : (((SS (2*(n:ℤ)+1) t).filter fun x : Site => x.1 < -(2*n+1) + r ∨ (2*(n:ℤ)+1) - r < x.1).card : ℝ)
      ≤ 4 * r := by exact_mod_cast hf
  rw [hc]; simp only [nsmul_eq_mul]; push_cast; linarith

private lemma main_fin {b : ℝ} (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ n k I : ℕ, 1 ≤ k ∧ ∀ M : ℕ, 2 * n + 1 + (I + 1) * k ≤ M → ∃ i < I, ∃ v ∈ TT n ((i+1)*k : ℕ),
      A b (box M) ⊤ (fun σ => A b (R (2*n+1) 0 ((i+1)*k : ℕ)) (lo (QQ (2*n+1) ((i+1)*k : ℕ)) σ) (ph b v))
        ≤ ε := by
  set E := Real.exp (16*b) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set h := min (1/(2*E)) (ε/(8*E^2)) with hh
  have h0 : 0 < h := lt_min (by positivity) (by positivity)
  have hh1 : h * E ≤ 1/2 := by
    calc h * E ≤ 1/(2*E) * E := mul_le_mul_of_nonneg_right (min_le_left _ _) hE0.le
      _ = 1/2 := by field_simp
  have hh2 : 2 * h * E^2 ≤ ε/4 := by
    calc 2 * h * E^2 ≤ 2 * (ε/(8*E^2)) * E^2 := by gcongr; exact min_le_right _ _
      _ = ε/4 := by field_simp; ring
  obtain ⟨I, hI⟩ := exists_nat_gt (384 * b / (h * ε))
  have hI0 : (0:ℝ) < I := lt_of_le_of_lt (by positivity) hI
  have hI' : 96 * b ≤ h * ε * I / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hI; linarith
  set δ := h * ε / (1536 * b + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ' : 384 * b * δ ≤ h * ε / 4 := by
    have : δ * (1536 * b + 1) = h * ε := by rw [hδ]; field_simp
    nlinarith
  obtain ⟨r, hr⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ r, mr b r) hδ0)
  set k := r + 2 with hk
  obtain ⟨n, hn⟩ := exists_nat_gt (256 * b * (I * k + 4 * r) / (h * ε))
  have hn' : 64 * b * (I * k + 4 * r) ≤ h * ε * (2*n+1) / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hn
    have : (0:ℝ) ≤ h * ε * (n + 1) := by positivity
    nlinarith
  refine ⟨n, k, I, by omega, fun M hM => ?_⟩
  by_contra hcon
  push Not at hcon
  set B := box (M+1) with hB
  set f : ℕ → ℝ := fun i => G b B (Q0 (2*n+1)) (R (2*n+1) 0 ((i+1)*k : ℕ)) with hf
  have hline : ∀ i ∈ Finset.range I, h * (ε * (2*n+1)) ≤ 2 * h^2 * E^2 * (2*n+1) + 64 * b * (I * k)
      + (f (i+1) - f i) + 64 * b * ((8*n+6)*δ + 4*r) := by
    intro i hi
    have hi' : i < I := Finset.mem_range.1 hi
    set t := (i+1)*k with ht
    have ht0 : 0 < t := Nat.mul_pos (by omega) (by omega)
    have htk : t + k = (i+1+1)*k := by rw [ht]; ring
    have htM : t + k ≤ (I+1)*k := by rw [htk]; exact Nat.mul_le_mul_right _ (by omega)
    have hV : R (2*(n:ℤ)+1) 0 ((t:ℤ)+k) ⊆ box M := by
      intro x hx; rw [mem_R] at hx; rw [mem_box]
      have h1 : ((t + k : ℕ):ℤ) ≤ ((I+1)*k : ℕ) := by exact_mod_cast htM
      have h2 : ((2 * n + 1 + (I + 1) * k : ℕ):ℤ) ≤ M := by exact_mod_cast hM
      push_cast at h1 h2; omega
    have hl := line_bd (n := n) (k := k) (t := t) hb h0 hh1 (by omega) ht0
      (B := B) ((cl_mono hV).trans (cl_box M)) hV
    have hS := SS_sum hb (n := n) (t := t) (k := k) (r := r) (M := M) hδ0.le hr.le le_rfl
      (le_trans (by omega : r ≤ k) (Nat.le_mul_of_pos_left k (by omega)))
    have hS' := mul_le_mul_of_nonneg_left hS (show 0 ≤ 64 * b by linarith)
    have hsum : ε * (2*n+1) ≤ ∑ v ∈ TT n t, A b (box M) ⊤ (fun σ =>
        A b (R (2*n+1) 0 t) (lo (QQ (2*n+1) t) σ) (ph b v)) := by
      calc ε * (2*n+1) = ∑ v ∈ TT n t, ε := by
            rw [Finset.sum_const, card_TT]; simp; ring
        _ ≤ _ := Finset.sum_le_sum fun v hv => (hcon i hi' v hv).le
    have hs2 := mul_le_mul_of_nonneg_left hsum h0.le
    have ht2 : (t:ℝ) ≤ I * k := by
      have : t ≤ I * k := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast this
    have ht3 := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 64 * b by linarith)
    have hf1 : f (i+1) = G b B (Q0 (2*n+1)) (R (2*n+1) 0 ((t:ℤ)+k)) := by
      simp only [hf]; rw [← htk]; push_cast; rfl
    have hf0 : f i = G b B (Q0 (2*n+1)) (R (2*n+1) 0 (t:ℤ)) := rfl
    rw [hf1, hf0]; linarith
  have htot := Finset.sum_le_sum hline
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub f] at htot
  have a1 := (abs_le.1 (G_abs hb B (R (2*n+1) 0 ((I+1)*k : ℕ)) n)).2
  have a0 := (abs_le.1 (G_abs hb B (R (2*n+1) 0 ((0+1)*k : ℕ)) n)).1
  have hff : f I - f 0 ≤ 32 * b * (4*n+3) := by simp only [hf]; linarith
  have hL : (0:ℝ) < 2*n+1 := by positivity
  have b1 : (I:ℝ) * (2 * h^2 * E^2 * (2*n+1)) ≤ I * (h * ε / 4 * (2*n+1)) := by
    have : 2 * h^2 * E^2 ≤ h * ε / 4 := by nlinarith
    gcongr
  have b2 : 32 * b * (4*n+3) ≤ I * (h * ε / 4 * (2*n+1)) := by nlinarith
  have b3 : (I:ℝ) * (64 * b * ((8*n+6)*δ)) ≤ I * (h * ε / 4 * (2*n+1)) := by
    have : 64 * b * ((8*n+6)*δ) ≤ h * ε / 4 * (2*n+1) := by nlinarith [mul_nonneg hb hδ0.le]
    gcongr
  have b4 : (I:ℝ) * (64 * b * (I * k + 4 * r)) ≤ I * (h * ε * (2*n+1) / 4) := by gcongr
  -- strictness
  have hIe : (0:ℝ) < h * ε * I / 4 * (2*n+1) := by positivity
  have b2' : 32 * b * (4*n+3) < I * (h * ε / 4 * (2*n+1)) := by
    have hx : 96 * b < h * ε * I / 4 := by
      rw [div_lt_iff₀ (by positivity)] at hI; linarith
    nlinarith
  linarith

/-- step to the upper region -/
private lemma low_congr {b : ℝ} {K : ℤ} {σ τ : Cf} (h : ∀ x : Site, x.2 = 0 → σ x = τ x) :
    rm b K σ = rm b K τ ∧ rp b K σ = rp b K τ ∧ sd b σ = sd b τ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rm; congr 1; funext x; unfold bcm; split_ifs with h1
    · exact h x h1
    · rfl
  · unfold rp; congr 1; funext x; unfold bcp; split_ifs with h1
    · exact h x h1
    · rfl
  · unfold sd; simp only [h (0,0) rfl, h (1,0) rfl, h (-1,0) rfl]

private lemma rpU_eq (b : ℝ) (K : ℤ) (σ : Cf) : rpU b K σ = rp b K σ := by
  unfold rpU rp
  have := A_aut b aut_refl (Lr K) (bcp σ) (dn b)
  have e1 : (Lr K).map refl2.toEmbedding = Ur K := by
    ext x; rw [Finset.mem_map_equiv, Lr, Ur, mem_R, mem_R]
    have h1 : (refl2.symm x).1 = x.1 := rfl
    have h2 : (refl2.symm x).2 = -x.2 := rfl
    rw [h1, h2]; omega
  have e2 : (fun σ : Cf => dn b (σ ∘ refl2)) = upf b := by
    funext σ; unfold dn upf; simp [refl2]
  have e3 : bcp σ ∘ refl2 = bcp σ := by
    funext x; obtain ⟨x, y⟩ := x
    simp only [bcp, Function.comp, refl2, Equiv.prodCongr_apply, Prod.map, Equiv.neg_apply,
      Equiv.refl_apply, neg_eq_zero]
    split_ifs with h
    · rw [h]; rfl
    · rfl
  rw [e1, e2, e3] at this; exact this

private lemma rm_pos (b K σ) : 0 < rm b K σ :=
  div_pos (Finset.sum_pos (fun ω _ => mul_pos (W_pos _ _ _) (Real.exp_pos _)) ⟨_, self_mem _ _⟩)
    (Z_pos _ _ _ _)
private lemma rp_pos (b K σ) : 0 < rp b K σ :=
  div_pos (Finset.sum_pos (fun ω _ => mul_pos (W_pos _ _ _) (Real.exp_pos _)) ⟨_, self_mem _ _⟩)
    (Z_pos _ _ _ _)

private lemma up_step {b : ℝ} (hb : 0 ≤ b) (K' : ℕ) (K : ℤ) (v : Site) {M : ℕ} (hM : K' + 1 + sz v ≤ M) :
    A b (box M) ⊤ (fun σ => sd b (tr v σ) * rp b K' (tr v σ) * rm b K (tr v σ)) ≤
      A b (box M) ⊤ (fun σ => sd b (tr v σ) * upf b (tr v σ) * rm b K (tr v σ)) := by
  have hs : sh v (Ur K') ⊆ box M := by
    intro x hx; rw [mem_sh, Ur, mem_R] at hx; rw [mem_box]
    simp only [Prod.fst_sub, Prod.snd_sub] at hx; unfold sz at hM; omega
  rw [← A_tower hs ⊤ (fun σ => sd b (tr v σ) * upf b (tr v σ) * rm b K (tr v σ))]
  refine av_mono fun σ _ => ?_
  have e : A b (sh v (Ur K')) σ (fun τ => sd b (tr v τ) * upf b (tr v τ) * rm b K (tr v τ))
      = A b (sh v (Ur K')) σ (fun τ => (sd b (tr v σ) * rm b K (tr v σ)) * upf b (tr v τ)) := by
    refine av_congr fun τ hτ => ?_
    have := low_congr (b := b) (K := K) (σ := tr v τ) (τ := tr v σ) fun x hx => by
      rw [tr_ap, tr_ap]; refine mem_cfg.1 hτ _ ?_
      rw [mem_sh, Ur, mem_R]; simp [hx]
    rw [this.1, this.2.2]; ring
  rw [e]; unfold A; rw [av_mul]
  have h1 : rp b K' (tr v σ) ≤ A b (sh v (Ur K')) σ (fun τ => upf b (tr v τ)) := by
    rw [A_sh, ← rpU_eq]; unfold rpU
    refine av_bc_anti hb _ _ ?_ (upf_anti hb) (Real.exp (4*b)) fun τ => (ex_bd hb _).2
    intro x; unfold bcp; split_ifs <;> simp
  calc _ = (sd b (tr v σ) * rm b K (tr v σ)) * rp b K' (tr v σ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sd_nonneg _ _) (rm_pos _ _ _).le)

private lemma main2 {b : ℝ} (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ Vs : Finset Site, ∃ K0 : ℕ, ∀ K' : ℕ, ∀ᶠ M : ℕ in atTop, ∃ v ∈ Vs,
      A b (box M) ⊤ (fun σ => sd b (tr v σ) * rp b K' (tr v σ) * rm b K0 (tr v σ)) ≤
        A b (box M) ⊤ (fun σ => 1 - one v σ) + ε := by
  obtain ⟨n, k, I, hk, H⟩ := main_fin hb hε
  refine ⟨(Finset.range I).biUnion fun i => TT n ((i+1)*k : ℕ), 4*n+2+I*k, fun K' => ?_⟩
  filter_upwards [eventually_ge_atTop (2 * n + 1 + (I + 1) * k),
    eventually_ge_atTop (K' + 1 + (2*n + I*k))] with M h1 h2
  obtain ⟨i, hi, v, hv, h3⟩ := H M h1
  refine ⟨v, Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hv⟩, ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_TT.1 hv
  have hik : (i+1)*k ≤ I*k := Nat.mul_le_mul_right _ (by omega)
  have hpos : 0 < (i+1)*k := Nat.mul_pos (by omega) (by omega)
  set t := (i+1)*k with ht
  set q := I*k with hq
  have h4 := up_step hb K' ((4*n+2+q : ℕ):ℤ) (2*a, (t:ℤ)) (M := M) (by unfold sz; dsimp only; omega)
  refine h4.trans ?_
  have h5 : A b (box M) ⊤ (fun σ => sd b (tr (2*a,(t:ℤ)) σ) * upf b (tr (2*a,(t:ℤ)) σ) *
      rm b ((4*n+2+q : ℕ):ℤ) (tr (2*a,(t:ℤ)) σ) - (1 - one (2*a,(t:ℤ)) σ)) ≤ ε :=
    (av_mono fun σ _ => Y_low hb ha (by exact_mod_cast hpos) (by push_cast; omega) σ).trans h3
  unfold A at h5 ⊢; rw [av_sub] at h5; linarith

/-! link with the statement -/
private def HH (n : ℕ) (σ : Cf) : ℝ := ∑ x ∈ box (n + 1), ∑ e ∈ positiveSteps,
    if x ∈ box n ∨ x + e ∈ box n then sp (σ x) * sp (σ (x + e)) else 0

private lemma sum_dirs (F : Site → ℝ) : ∑ d ∈ dirs, F d = ∑ e ∈ positiveSteps, (F e + F (-e)) := by
  simp [dirs, positiveSteps, Finset.sum_insert]; ring

private lemma pos_dirs {e : Site} (h : e ∈ positiveSteps) : e ∈ dirs ∧ -e ∈ dirs := by
  have : e ∈ dirs := by
    simp only [positiveSteps, Finset.mem_insert, Finset.mem_singleton] at h
    rw [mem_dirs]; tauto
  exact ⟨this, neg_dirs this⟩

private lemma en_link (n : ℕ) {σ : Cf} (hσ : σ ∈ cfg (box n) ⊤) :
    En (box (n+1)) σ - En (box (n+1)) ⊤ = 2 * (HH n σ - HH n ⊤) := by
  set f : Site → Site → ℝ := fun x d => sp (σ x) * sp (σ (x + d)) - 1 with hf
  have hT : ∀ x : Site, sp ((⊤ : Cf) x) = 1 := fun x => by simp [sp]
  have hσ1 : ∀ x ∉ box n, sp (σ x) = 1 := fun x hx => by rw [mem_cfg.1 hσ x hx, hT]
  have h0 : ∀ x d, ¬ (x ∈ box n ∨ x + d ∈ box n) → f x d = 0 := fun x d h => by
    rw [not_or] at h; simp only [hf]; rw [hσ1 _ h.1, hσ1 _ h.2]; norm_num
  have e1 : En (box (n+1)) σ - En (box (n+1)) ⊤ = ∑ x ∈ box (n+1), ∑ d ∈ dirs, f x d := by
    unfold En; simp only [hT, hf, Finset.sum_sub_distrib, mul_one]
  have e2 : HH n σ - HH n ⊤ = ∑ x ∈ box (n+1), ∑ e ∈ positiveSteps, f x e := by
    unfold HH; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : x ∈ box n ∨ x + e ∈ box n
    · rw [if_pos h, if_pos h, hT, hT, mul_one]
    · rw [if_neg h, if_neg h, h0 x e h, sub_self]
  have e3 : ∀ e ∈ positiveSteps, ∑ x ∈ box (n+1), f x (-e) = ∑ x ∈ box (n+1), f x e := by
    intro e he
    have hcl : ∀ x d, d ∈ dirs → f x d ≠ 0 → x ∈ box (n+1) ∧ x + d ∈ box (n+1) := by
      intro x d hd h
      by_cases h1 : x ∈ box n ∨ x + d ∈ box n
      · rcases h1 with h1 | h1
        · exact ⟨box_mono (by omega) h1, cl_box n (add_mem_cl h1 hd)⟩
        · exact ⟨cl_box n (mem_cl_of_add h1 hd), box_mono (by omega) h1⟩
      · exact absurd (h0 x d h1) h
    have hsym : ∀ x, f x (-e) = f (x + -e) e := fun x => by
      simp only [hf]; rw [neg_add_cancel_right]; ring
    refine Finset.sum_bij_ne_zero (fun x _ _ => x + -e) ?_ ?_ ?_ ?_
    · intro x _ h; exact (hcl x (-e) (pos_dirs he).2 h).2
    · intro x _ _ y _ _ h; exact add_right_cancel h
    · intro y _ h
      refine ⟨y + e, (hcl y e (pos_dirs he).1 h).2, ?_, by simp⟩
      rw [hsym]; simpa using h
    · intro x _ _; exact hsym x
  rw [e1, e2]; simp only [sum_dirs, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x e => f x (-e)), Finset.sum_congr rfl e3, Finset.sum_comm]
  ring

private def row (σ : Cf) : LineConfiguration := fun j => σ (j, 0)
private def iL (P : Finset ℤ) (η : LineConfiguration) : ℝ := if ∀ j ∈ P, η j = true then 1 else 0

private lemma sum_box (n : ℕ) (F : Cf → ℝ) :
    ∑ σ : BoxConfiguration n, F (withPlusBoundary σ) = ∑ τ ∈ cfg (box n) ⊤, F τ := by
  refine Finset.sum_bij' (fun σ _ => withPlusBoundary σ) (fun τ _ => fun x => τ x.1) ?_ ?_ ?_ ?_ ?_
  · intro σ _; refine mem_cfg.2 fun x hx => ?_
    unfold withPlusBoundary; rw [dif_neg hx]; rfl
  · intro τ _; exact Finset.mem_univ _
  · intro σ _; funext x; unfold withPlusBoundary; rw [dif_pos x.2]
  · intro τ hτ; funext x; unfold withPlusBoundary
    split_ifs with h
    · rfl
    · exact (mem_cfg.1 hτ x h).symm
  · intro σ _; rfl

private lemma link (β : ℝ) (n : ℕ) (P : Finset ℤ) :
    boxCylinderProbability β n P (fun _ => true) = A (β/2) (box n) ⊤ (fun σ => iL P (row σ)) := by
  set c := Real.exp (β * HH n ⊤ - β/2 * En (box (n+1)) ⊤) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hw : ∀ σ : BoxConfiguration n,
      boltzmannWeight β σ = c * W (β/2) (box (n+1)) (withPlusBoundary σ) := by
    intro σ
    have hm : withPlusBoundary σ ∈ cfg (box n) ⊤ := mem_cfg.2 fun x hx => by
      unfold withPlusBoundary; rw [dif_neg hx]; rfl
    have := en_link n hm
    have e : boltzmannWeight β σ = Real.exp (β * HH n (withPlusBoundary σ)) := rfl
    rw [e, hc]; unfold W; rw [← Real.exp_add]; congr 1
    linear_combination (-β/2) * this
  rw [← A_eq (cl_box n)]
  unfold boxCylinderProbability av Z
  have h1 : ∀ F : Cf → ℝ, ∑ σ : BoxConfiguration n, boltzmannWeight β σ * F (withPlusBoundary σ)
      = c * ∑ τ ∈ cfg (box n) ⊤, W (β/2) (box (n+1)) τ * F τ := by
    intro F
    rw [← sum_box n fun τ => W (β/2) (box (n+1)) τ * F τ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [hw]; ring
  have h2 := h1 (fun σ => iL P (row σ))
  have h3 := h1 (fun _ => 1)
  simp only [mul_one] at h3
  refine (congrArg₂ (· / ·) ((Finset.sum_congr rfl fun σ _ => ?_).trans h2) h3).trans
    (mul_div_mul_left _ _ hc0.ne')
  have : ((fun j => withPlusBoundary σ (j, 0)) ∈ lineCylinder P fun _ => true) ↔
      ∀ j ∈ P, row (withPlusBoundary σ) j = true := Iff.rfl
  unfold iL
  by_cases h : ∀ j ∈ P, row (withPlusBoundary σ) j = true
  · rw [if_pos h, if_pos (this.2 h), mul_one]
  · rw [if_neg h, if_neg (fun h' => h (this.1 h')), mul_zero]

/-! the infinite volume limit -/
section limit
variable {β : ℝ} (hβ : 0 ≤ β) (ν : Measure LineConfiguration) [IsProbabilityMeasure ν]
  (hν : ∀ (P : Finset ℤ) (η : LineConfiguration), Tendsto (fun n => boxCylinderProbability β n P η)
    atTop (𝓝 (ν (lineCylinder P η)).toReal))

private def Dep (S : Finset ℤ) (F : LineConfiguration → ℝ) : Prop :=
  ∀ η η', (∀ j ∈ S, η j = η' j) → F η = F η'

private lemma meas_cyl (P : Finset ℤ) : MeasurableSet {η : LineConfiguration | ∀ j ∈ P, η j = true} := by
  have : {η : LineConfiguration | ∀ j ∈ P, η j = true} = ⋂ j ∈ P, (fun η => η j) ⁻¹' {true} := by
    ext η; simp
  rw [this]
  exact Finset.measurableSet_biInter P fun j _ => measurable_pi_apply j (MeasurableSet.singleton _)

private lemma iL_eq (P : Finset ℤ) :
    iL P = Set.indicator {η : LineConfiguration | ∀ j ∈ P, η j = true} (fun _ => (1:ℝ)) := by
  funext η; unfold iL
  by_cases h : ∀ j ∈ P, η j = true
  · rw [if_pos h, Set.indicator_of_mem (show η ∈ {η : LineConfiguration | ∀ j ∈ P, η j = true} from h)]
  · rw [if_neg h,
      Set.indicator_of_notMem (show η ∉ {η : LineConfiguration | ∀ j ∈ P, η j = true} from h)]

private lemma iL_int (P : Finset ℤ) : Integrable (iL P) ν := by
  rw [iL_eq]; exact (integrable_const 1).indicator (meas_cyl P)

private lemma iL_mono (P : Finset ℤ) : Monotone (iL P) := by
  intro σ τ h; unfold iL
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun j hj => bt (h j) (h1 j hj)) h2
  · simp
  · exact le_rfl

private lemma iL_nonneg (P η) : 0 ≤ iL P η := by unfold iL; split_ifs <;> simp

include hβ hν in
private lemma conv0 (P : Finset ℤ) (v : Site) :
    Tendsto (fun M => A (β/2) (box M) ⊤ (fun σ => iL P (row (tr v σ)))) atTop (𝓝 (∫ η, iL P η ∂ν)) := by
  have hb : 0 ≤ β/2 := by linarith
  have h1 : ∫ η, iL P η ∂ν = (ν (lineCylinder P fun _ => true)).toReal := by
    rw [iL_eq, integral_indicator (meas_cyl P)]; simp [Measure.real]; rfl
  have h2 := hν P fun _ => true
  simp only [link] at h2
  rw [← h1] at h2
  have hm : Monotone fun σ : Cf => iL P (row σ) := fun σ τ h => iL_mono P fun j => h _
  have hm' : Monotone fun σ : Cf => iL P (row (tr v σ)) := fun σ τ h => iL_mono P fun j => h _
  have e : ∀ M, A (β/2) (sh v (box M)) ⊤ (fun σ => iL P (row (tr v σ)))
      = A (β/2) (box M) ⊤ (fun σ => iL P (row σ)) := fun M =>
    A_sh (β/2) v (box M) ⊤ (fun σ => iL P (row σ))
  have lower : ∀ M, A (β/2) (box (M + sz v)) ⊤ (fun σ => iL P (row σ))
      ≤ A (β/2) (box M) ⊤ (fun σ => iL P (row (tr v σ))) := fun M => by
    rw [← e]; exact A_vol hb (sub_sh v M) hm' 0 fun σ => iL_nonneg _ _
  have upper : ∀ M, A (β/2) (box (M + sz v)) ⊤ (fun σ => iL P (row (tr v σ)))
      ≤ A (β/2) (box M) ⊤ (fun σ => iL P (row σ)) := fun M => by
    rw [← e]; exact A_vol hb (sh_sub v M) hm' 0 fun σ => iL_nonneg _ _
  have h3 : Tendsto (fun M => A (β/2) (box (M - sz v)) ⊤ (fun σ => iL P (row σ))) atTop
      (𝓝 (∫ η, iL P η ∂ν)) := h2.comp (tendsto_sub_atTop_nat (sz v))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_add_atTop_iff_nat (sz v)).2 h2) h3
    (Eventually.of_forall lower) ?_
  filter_upwards [eventually_ge_atTop (sz v)] with M hM
  have := upper (M - sz v); rwa [Nat.sub_add_cancel hM] at this

include hβ hν in
private lemma conv_aux (S : Finset ℤ) : ∀ F : LineConfiguration → ℝ, Dep S F → ∀ P : Finset ℤ,
    Integrable (fun η => iL P η * F η) ν ∧ ∀ v : Site,
    Tendsto (fun M => A (β/2) (box M) ⊤ (fun σ => iL P (row (tr v σ)) * F (row (tr v σ)))) atTop
      (𝓝 (∫ η, iL P η * F η ∂ν)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro F hF P
    have hc : ∀ η, F η = F (fun _ => true) := fun η => hF _ _ (by simp)
    simp only [hc, mul_comm (iL _ _) (F fun _ => true)]
    refine ⟨(iL_int ν P).const_mul _, fun v => ?_⟩
    rw [integral_const_mul]
    have := (conv0 hβ ν hν P v).const_mul (F fun _ => true)
    refine this.congr fun M => ?_
    unfold A; rw [av_mul]
  | insert a S ha ih =>
    intro F hF P
    have d1 : ∀ c : Bool, Dep S fun η => F (Function.update η a c) := by
      intro c η η' h; refine hF _ _ fun j hj => ?_
      by_cases hja : j = a
      · subst hja; simp
      · rw [Function.update_of_ne hja, Function.update_of_ne hja]
        exact h j ((Finset.mem_insert.1 hj).resolve_left hja)
    have key : ∀ η, iL P η * F η = iL (insert a P) η * F (Function.update η a true)
        + iL P η * F (Function.update η a false) - iL (insert a P) η * F (Function.update η a false) := by
      intro η
      have hu : ∀ c, η a = c → Function.update η a c = η := fun c h => by
        rw [← h]; exact Function.update_eq_self a η
      by_cases h : η a = true
      · have : iL (insert a P) η = iL P η := by unfold iL; simp [h]
        rw [this, hu _ h]; ring
      · have : iL (insert a P) η = 0 := by unfold iL; simp [h]
        rw [this, hu false (by simpa using h)]; ring
    have i1 := ih _ (d1 true) (insert a P)
    have i2 := ih _ (d1 false) P
    have i3 := ih _ (d1 false) (insert a P)
    simp only [key]
    refine ⟨(i1.1.add i2.1).sub i3.1, fun v => ?_⟩
    have h12 : Integrable (fun η => iL (insert a P) η * F (Function.update η a true)
        + iL P η * F (Function.update η a false)) ν := i1.1.add i2.1
    rw [integral_sub h12 i3.1, integral_add i1.1 i2.1]
    refine (((i1.2 v).add (i2.2 v)).sub (i3.2 v)).congr fun M => ?_
    unfold A; rw [av_sub, av_add]

include hβ hν in
private lemma conv {S : Finset ℤ} {F : LineConfiguration → ℝ} (hF : Dep S F) :
    Integrable F ν ∧ ∀ v : Site,
    Tendsto (fun M => A (β/2) (box M) ⊤ (fun σ => F (row (tr v σ)))) atTop (𝓝 (∫ η, F η ∂ν)) := by
  have := conv_aux hβ ν hν S F hF ∅
  have e : ∀ η, iL ∅ η = 1 := fun η => by unfold iL; simp
  simpa only [e, one_mul] using this
end limit

/-! line functions -/
private def emb (η : LineConfiguration) : Cf := fun x => if x.2 = 0 then η x.1 else true
private def rmL (b : ℝ) (K : ℕ) (η : LineConfiguration) : ℝ := rm b K (emb η)
private def rpL (b : ℝ) (K : ℕ) (η : LineConfiguration) : ℝ := rp b K (emb η)
private def sdL (b : ℝ) (η : LineConfiguration) : ℝ := sd b (emb η)
private def oL (η : LineConfiguration) : ℝ := if η 0 = true then 1 else 0

private lemma emb_row (b : ℝ) (K : ℕ) (σ : Cf) :
    rm b K σ = rmL b K (row σ) ∧ rp b K σ = rpL b K (row σ) ∧ sd b σ = sdL b (row σ) := by
  refine low_congr fun x hx => ?_
  obtain ⟨x, y⟩ := x; simp only at hx; subst hx; simp [emb, row]

private lemma dep_r (b : ℝ) (K : ℕ) : Dep (Finset.Icc (-(K:ℤ)) K) (rmL b K) ∧
    Dep (Finset.Icc (-(K:ℤ)) K) (rpL b K) := by
  have hrow : ∀ x ∈ cl (Lr K), x ∉ Lr K → x.2 = 0 → x.1 ∈ Finset.Icc (-(K:ℤ)) K := by
    intro x h1 h2 h3
    rw [Lr, mem_R] at h2; rw [Finset.mem_Icc]
    rcases mem_cl.1 h1 with h | ⟨y, hy, d, hd, rfl⟩
    · rw [Lr, mem_R] at h; exact absurd h h2
    · rw [Lr, mem_R] at hy
      rcases mem_dirs.1 hd with hd | hd | hd | hd <;> subst hd <;>
        simp only [Prod.fst_add, Prod.snd_add] at h2 h3 ⊢ <;> omega
  have hdn : 0 < K → ∀ σ τ : Cf, (∀ x ∈ Lr K, σ x = τ x) → dn b σ = dn b τ := fun hK σ τ h => by
    unfold dn; rw [h (0,-1) (by rw [Lr, mem_R]; simp; omega)]
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · subst h0
    have he : Lr ((0:ℕ):ℤ) = ∅ := by
      ext x; rw [Lr, mem_R]; simp <;> omega
    have : ∀ ξ F, A b (Lr ((0:ℕ):ℤ)) ξ F = F ξ := fun ξ F => by
      rw [he]
      have hc : cfg ∅ ξ = {ξ} := by
        ext σ; rw [mem_cfg, Finset.mem_singleton]; simp [funext_iff]
      unfold A av Z; rw [hc, Finset.sum_singleton, Finset.sum_singleton]
      field_simp [(W_pos b (cl ∅) ξ).ne']
    constructor <;> intro η η' _ <;> simp only [rmL, rpL, rm, rp, this, dn, bcm, bcp] <;> simp
  · constructor
    · intro η η' h
      refine A_loc' (fun x h1 h2 => ?_) (hdn hK)
      unfold bcm emb; split_ifs with h3
      · exact h _ (hrow x h1 h2 h3)
      · rfl
    · intro η η' h
      refine A_loc' (fun x h1 h2 => ?_) (hdn hK)
      unfold bcp emb; split_ifs with h3
      · exact h _ (hrow x h1 h2 h3)
      · rfl

private lemma dep_sd (b : ℝ) : Dep {-1, 0, 1} (sdL b) := by
  intro η η' h
  have e : ∀ (ζ : LineConfiguration) (a : ℤ), emb ζ (a, 0) = ζ a := fun ζ a => by simp [emb]
  refine sd_congr ?_ ?_ ?_ <;> rw [e, e] <;> exact h _ (by simp)

private lemma dep_o : Dep {0} oL := by
  intro η η' h; unfold oL; rw [h 0 (by simp)]

private lemma dep_mul {S S' F F'} (h : Dep S F) (h' : Dep S' F') : Dep (S ∪ S') fun η => F η * F' η :=
  fun η η' he => by
    change F η * F' η = F η' * F' η'
    rw [h η η' fun j hj => he j (Finset.mem_union_left _ hj),
      h' η η' fun j hj => he j (Finset.mem_union_right _ hj)]

private lemma dep_sub1 {S F} (h : Dep S F) : Dep S fun η => 1 - F η := fun η η' he => by
  change 1 - F η = 1 - F η'; rw [h η η' he]

section rmono
variable {b : ℝ} (hb : 0 ≤ b)

private lemma Lr_sub {K K' : ℕ} (h : K ≤ K') : Lr K ⊆ Lr K' := by
  intro x; rw [Lr, Lr, mem_R, mem_R]; omega

include hb in
private lemma rm_anti' {K K' : ℕ} (h : K ≤ K') (σ : Cf) : rm b K' σ ≤ rm b K σ := by
  unfold rm; rw [← A_tower (Lr_sub h)]
  refine (av_mono fun τ hτ => av_bc_anti hb _ _ ?_ (dn_anti hb) (Real.exp (4*b))
    fun τ => (ex_bd hb _).2).trans (av_const _ _ _ _ _).le
  intro x; by_cases hx : x.2 = 0
  · rw [mem_cfg.1 hτ x (by rw [Lr, mem_R]; omega)]
  · unfold bcm; rw [if_neg hx]; exact Bool.false_le _

include hb in
private lemma rp_mono' {K K' : ℕ} (h : K ≤ K') (σ : Cf) : rp b K σ ≤ rp b K' σ := by
  unfold rp; rw [← A_tower (Lr_sub h) _ (dn b)]
  refine (av_const _ _ _ _ _).symm.le.trans (av_mono fun τ hτ => av_bc_anti hb _ _ ?_ (dn_anti hb)
    (Real.exp (4*b)) fun τ => (ex_bd hb _).2)
  intro x; by_cases hx : x.2 = 0
  · rw [mem_cfg.1 hτ x (by rw [Lr, mem_R]; omega)]
  · unfold bcp; rw [if_neg hx]; exact Bool.le_true _

include hb in
private lemma rp_le_rm (K K' : ℕ) (σ : Cf) : rp b K σ ≤ rm b K' σ := by
  refine (rp_mono' hb (le_max_left K K') σ).trans (le_trans ?_ (rm_anti' hb (le_max_right K K') σ))
  refine av_bc_anti hb _ _ ?_ (dn_anti hb) (Real.exp (4*b)) fun τ => (ex_bd hb _).2
  intro x; unfold bcm bcp; split_ifs <;> simp

include hb in
private lemma rm_le (K : ℕ) (σ : Cf) : rm b K σ ≤ Real.exp (4*b) :=
  (av_mono fun τ _ => (ex_bd hb _).2).trans (av_const _ _ _ _ _).le

include hb in
private lemma le_rp (K : ℕ) (σ : Cf) : Real.exp (-(4*b)) ≤ rp b K σ :=
  (av_const _ _ _ _ _).symm.le.trans (av_mono fun τ _ => (ex_bd hb _).1)
end rmono

/-- exact conditional identity in finite volume -/
private lemma row_id {b : ℝ} (M : ℕ) (hM : 1 ≤ M) {f : LineConfiguration → ℝ}
    (hf : ∀ η η', (∀ j ≠ 0, η j = η' j) → f η = f η') :
    A b (box M) ⊤ (fun σ => (1 - oL (row σ)) * f (row σ)) =
      A b (box M) ⊤ (fun σ => sdL b (row σ) * rpL b M (row σ) * rpL b M (row σ) * f (row σ)) := by
  have h0 : ({0} : Finset Site) ⊆ box M := by
    intro x hx; rw [Finset.mem_singleton.1 hx, mem_box]; simp
  have hz : A b (box M) ⊤ (fun σ => f (row σ) * ph b 0 σ) = 0 := by
    rw [← A_tower h0]
    refine (av_congr fun σ _ => ?_).trans (av_const _ _ _ _ 0)
    have : ∀ τ ∈ cfg {0} σ, f (row τ) * ph b 0 τ = f (row σ) * ph b 0 τ := fun τ hτ => by
      rw [hf (row τ) (row σ) fun j hj => mem_cfg.1 hτ _ (by simpa [Prod.ext_iff] using hj)]
    unfold A; rw [av_congr this, av_mul, ph_zero subset_rfl, mul_zero]
  have tr0 : ∀ σ : Cf, tr 0 σ = σ := fun σ => by funext x; rw [tr_ap, add_zero]
  have e1 : ∀ σ, f (row σ) * ph b 0 σ = (sd b σ * upf b σ * dn b σ) * f (row σ)
      - (1 - oL (row σ)) * f (row σ) := fun σ => by
    rw [ph_split, tr0]; have : one 0 σ = oL (row σ) := rfl
    rw [this]; ring
  simp only [e1] at hz
  unfold A at hz; rw [av_sub] at hz
  have hL : Lr M ⊆ box M := by intro x; rw [Lr, mem_R, mem_box]; omega
  have hU : Ur M ⊆ box M := by intro x; rw [Ur, mem_R, mem_box]; omega
  have hr0 : ∀ {Λ : Finset Site} {σ τ : Cf}, (∀ x ∈ Λ, x.2 ≠ 0) → τ ∈ cfg Λ σ → row τ = row σ :=
    fun h hτ => by funext j; exact mem_cfg.1 hτ _ fun h' => h _ h' rfl
  have s1 : A b (box M) ⊤ (fun σ => (sd b σ * upf b σ * dn b σ) * f (row σ)) =
      A b (box M) ⊤ (fun σ => (sdL b (row σ) * rpL b M (row σ) * f (row σ)) * upf b σ) := by
    rw [← A_tower hL]
    refine av_congr fun σ hσ => ?_
    have hrow : ∀ τ ∈ cfg (Lr M) σ, row τ = row σ := fun τ hτ =>
      hr0 (fun x hx => by rw [Lr, mem_R] at hx; omega) hτ
    have h1 : ∀ τ ∈ cfg (Lr M) σ, (sd b τ * upf b τ * dn b τ) * f (row τ)
        = (sdL b (row σ) * upf b σ * f (row σ)) * dn b τ := fun τ hτ => by
      have h2 : upf b τ = upf b σ := by
        unfold upf; rw [mem_cfg.1 hτ (0,1) (by rw [Lr, mem_R]; simp)]
      rw [(emb_row b M τ).2.2, hrow τ hτ, h2]; ring
    have h3 : A b (Lr M) σ (dn b) = rpL b M (row σ) := by
      rw [← (emb_row b M σ).2.1]
      refine A_loc' (fun x h4 h5 => ?_) fun α γ h => by
        unfold dn; rw [h (0,-1) (by rw [Lr, mem_R]; simp; omega)]
      unfold bcp; split_ifs with h6
      · rfl
      · refine mem_cfg.1 hσ x ?_
        rw [Lr, mem_R] at h5; rw [mem_box]
        rcases mem_cl.1 h4 with h | ⟨y, hy, d, hd, rfl⟩
        · rw [Lr, mem_R] at h; exact absurd h h5
        · rw [Lr, mem_R] at hy
          rcases mem_dirs.1 hd with hd | hd | hd | hd <;> subst hd <;>
            simp only [Prod.fst_add, Prod.snd_add] at h5 h6 ⊢ <;> omega
    unfold A at h3 ⊢; rw [av_congr h1, av_mul, h3]; ring
  have s2 : A b (box M) ⊤ (fun σ => (sdL b (row σ) * rpL b M (row σ) * f (row σ)) * upf b σ) =
      A b (box M) ⊤ (fun σ => sdL b (row σ) * rpL b M (row σ) * rpL b M (row σ) * f (row σ)) := by
    rw [← A_tower hU]
    refine av_congr fun σ hσ => ?_
    have hrow : ∀ τ ∈ cfg (Ur M) σ, row τ = row σ := fun τ hτ =>
      hr0 (fun x hx => by rw [Ur, mem_R] at hx; omega) hτ
    have h1 : ∀ τ ∈ cfg (Ur M) σ, (sdL b (row τ) * rpL b M (row τ) * f (row τ)) * upf b τ
        = (sdL b (row σ) * rpL b M (row σ) * f (row σ)) * upf b τ := fun τ hτ => by
      rw [hrow τ hτ]
    have h3 : A b (Ur M) σ (upf b) = rpL b M (row σ) := by
      rw [← (emb_row b M σ).2.1, ← rpU_eq]
      refine A_loc' (fun x h4 h5 => ?_) fun α γ h => by
        unfold upf; rw [h (0,1) (by rw [Ur, mem_R]; simp; omega)]
      unfold bcp; split_ifs with h6
      · rfl
      · refine mem_cfg.1 hσ x ?_
        rw [Ur, mem_R] at h5; rw [mem_box]
        rcases mem_cl.1 h4 with h | ⟨y, hy, d, hd, rfl⟩
        · rw [Ur, mem_R] at h; exact absurd h h5
        · rw [Ur, mem_R] at hy
          rcases mem_dirs.1 hd with hd | hd | hd | hd <;> subst hd <;>
            simp only [Prod.fst_add, Prod.snd_add] at h5 h6 ⊢ <;> omega
    unfold A at h3 ⊢; rw [av_congr h1, av_mul, h3]; ring
  rw [← s2, ← s1]; unfold A; linarith

/-! conclusion -/
private def rpI (b : ℝ) (η : LineConfiguration) : ℝ := ⨆ K, rpL b K η
private def rmI (b : ℝ) (η : LineConfiguration) : ℝ := ⨅ K, rmL b K η

private lemma dep_meas {S : Finset ℤ} {F : LineConfiguration → ℝ} (hF : Dep S F) : Measurable F := by
  have e : F = (fun a : S → Bool => F fun j => if h : j ∈ S then a ⟨j, h⟩ else true) ∘
      (fun η : LineConfiguration => fun j : S => η j.1) := by
    funext η; refine hF _ _ fun j hj => ?_
    simp [hj]
  rw [e]
  exact (measurable_of_finite _).comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)

section bounds
variable {b : ℝ} (hb : 0 ≤ b)
include hb

private lemma rpL_bd (K : ℕ) (η) : 0 < rpL b K η ∧ rpL b K η ≤ Real.exp (4*b) :=
  ⟨rp_pos _ _ _, (rp_le_rm hb K 0 _).trans (rm_le hb 0 _)⟩
private lemma rmL_bd (K : ℕ) (η) : 0 < rmL b K η ∧ rmL b K η ≤ Real.exp (4*b) :=
  ⟨rm_pos _ _ _, rm_le hb K _⟩
private lemma bdd_p (η) : BddAbove (Set.range fun K => rpL b K η) :=
  ⟨Real.exp (4*b), by rintro _ ⟨K, rfl⟩; exact (rpL_bd hb K η).2⟩
private lemma bdd_m (η) : BddBelow (Set.range fun K => rmL b K η) :=
  ⟨0, by rintro _ ⟨K, rfl⟩; exact (rmL_bd hb K η).1.le⟩
private lemma rpL_le (K : ℕ) (η) : rpL b K η ≤ rpI b η := le_ciSup (bdd_p hb η) K
private lemma le_rmL (K : ℕ) (η) : rmI b η ≤ rmL b K η := ciInf_le (bdd_m hb η) K
private lemma rpI_le_rmI (η) : rpI b η ≤ rmI b η :=
  ciSup_le fun K => le_ciInf fun K' => rp_le_rm hb K K' _
private lemma tend_p (η) : Tendsto (fun K => rpL b K η) atTop (𝓝 (rpI b η)) :=
  tendsto_atTop_ciSup (fun K K' h => rp_mono' hb h _) (bdd_p hb η)
private lemma tend_m (η) : Tendsto (fun K => rmL b K η) atTop (𝓝 (rmI b η)) :=
  tendsto_atTop_ciInf (fun K K' h => rm_anti' hb h _) (bdd_m hb η)
private lemma rpI_pos (η) : 0 < rpI b η := (rpL_bd hb 0 η).1.trans_le (rpL_le hb 0 η)
private lemma rmI_pos (η) : 0 < rmI b η := (rpI_pos hb η).trans_le (rpI_le_rmI hb η)
private lemma rmI_le (η) : rmI b η ≤ Real.exp (4*b) := (le_rmL hb 0 η).trans (rmL_bd hb 0 η).2
private lemma rpI_le (η) : rpI b η ≤ Real.exp (4*b) := (rpI_le_rmI hb η).trans (rmI_le hb η)
private lemma meas_p : Measurable (rpI b) :=
  measurable_of_tendsto_metrizable (fun K => dep_meas (dep_r b K).2)
    (tendsto_pi_nhds.2 fun η => tend_p hb η)
private lemma meas_m : Measurable (rmI b) :=
  measurable_of_tendsto_metrizable (fun K => dep_meas (dep_r b K).1)
    (tendsto_pi_nhds.2 fun η => tend_m hb η)

private lemma sdL_bd (η) : 0 ≤ sdL b η ∧ sdL b η ≤ Real.exp (8*b) * oL η := by
  refine ⟨sd_nonneg _ _, ?_⟩
  have e : ∀ a : ℤ, emb η (a, 0) = η a := fun a => by simp [emb]
  unfold sdL sd oL; simp only [e]
  split_ifs
  · rw [mul_one, Real.exp_le_exp]
    have h1 := abs_le.1 (sp_abs (η 1)); have h2 := abs_le.1 (sp_abs (η (-1)))
    nlinarith
  · simp
end bounds

private lemma oL_bd (η) : 0 ≤ oL η ∧ oL η ≤ 1 := by unfold oL; split_ifs <;> simp

private lemma A_vol_anti {b : ℝ} (hb : 0 ≤ b) {Λ Λ' : Finset Site} (hs : Λ ⊆ Λ') {F : Cf → ℝ}
    (hF : Antitone F) (c : ℝ) (h0 : ∀ σ, F σ ≤ c) : A b Λ ⊤ F ≤ A b Λ' ⊤ F := by
  rw [← A_tower hs]
  exact (av_const _ _ _ _ _).symm.le.trans (av_mono fun σ _ => av_bc_anti hb _ _ le_top hF c h0)

private lemma domin {b : ℝ} (hb : 0 ≤ b) {F : Cf → ℝ} (hF : Antitone F) (c : ℝ) (h0 : ∀ σ, F σ ≤ c)
    {M M' : ℕ} (h : M ≤ M') :
    A b (box M) ⊤ (fun σ => one 0 σ * F σ) * A b (box M') ⊤ (one 0) ≤
      A b (box M) ⊤ (one 0) * A b (box M') ⊤ (fun σ => one 0 σ * F σ) := by
  have key : ∀ M : ℕ, A b (box M) ⊤ (fun σ => one 0 σ * F σ)
      = A b (box M) ⊤ (one 0) * A b ((box M).erase 0) ⊤ F := by
    intro M
    rw [← A_tower (Finset.erase_subset 0 (box M)), mul_comm]
    unfold A; rw [← av_mul]
    refine av_congr fun σ hσ => ?_
    have h1 : ∀ τ ∈ cfg ((box M).erase 0) σ, one 0 τ * F τ = one 0 σ * F τ := fun τ hτ => by
      have : τ 0 = σ 0 := mem_cfg.1 hτ 0 (by simp)
      unfold one; rw [this]
    rw [av_congr h1, av_mul]
    by_cases h2 : σ 0 = true
    · have : σ ∈ cfg ((box M).erase 0) ⊤ := mem_cfg.2 fun x hx => by
        by_cases h3 : x = 0
        · rw [h3, h2]; rfl
        · exact mem_cfg.1 hσ x fun h4 => hx (Finset.mem_erase.2 ⟨h3, h4⟩)
      rw [av_eq_of_mem this]; ring
    · unfold one; rw [if_neg h2]; ring
  rw [key M, key M']
  have h1 := A_vol_anti hb (Finset.erase_subset_erase 0 (box_mono h)) hF c h0
  have h2 : ∀ M, 0 ≤ A b (box M) ⊤ (one 0) := fun M =>
    (av_const b _ _ _ 0).symm.le.trans (av_mono fun σ _ => one_nonneg 0 σ)
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (h2 M) (h2 M'))
  linarith

private lemma rp_anti {b : ℝ} (hb : 0 ≤ b) (K : ℤ) : Antitone (rp b K) := fun σ τ h =>
  av_bc_anti hb _ _ (fun x => by unfold bcp; split_ifs; exacts [h x, le_rfl]) (dn_anti hb)
    (Real.exp (4*b)) fun τ => (ex_bd hb _).2

private def ins (ξ : ExteriorConfiguration) : LineConfiguration := fun i => if h : i ≠ 0 then ξ ⟨i, h⟩ else true

private lemma ins_ext {η : LineConfiguration} (h : η 0 = true) : ins (exterior η) = η := by
  funext i; unfold ins exterior; split_ifs with h1
  · rfl
  · rw [not_not] at h1; rw [h1, h]

private lemma meas_ins : Measurable ins := measurable_pi_lambda _ fun i => by
  unfold ins; split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

private lemma meas_ext : Measurable exterior := measurable_pi_lambda _ fun _ => measurable_pi_apply _

private lemma loc_ev {S F} (hF : Dep S F) (ξ0 : ExteriorConfiguration) : ∀ᶠ ξ in 𝓝 ξ0, F (ins ξ) = F (ins ξ0) := by
  have : ∀ᶠ ξ in 𝓝 ξ0, ∀ j ∈ S, ins ξ j = ins ξ0 j := by
    rw [Finset.eventually_all]; intro j _
    unfold ins; by_cases h : j ≠ 0
    · simp only [dif_pos h]
      exact (continuous_apply (⟨j, h⟩ : {i : ℤ // i ≠ 0})).continuousAt.eventually
        ((isOpen_discrete {ξ0 ⟨j, h⟩}).mem_nhds rfl)
    · simp only [dif_neg h]; exact Eventually.of_forall fun _ => trivial
  exact this.mono fun ξ h => hF _ _ h

section final
variable {β : ℝ} (hβ : 0 ≤ β) (ν : Measure LineConfiguration) [IsProbabilityMeasure ν]
  (hν : ∀ (P : Finset ℤ) (η : LineConfiguration), Tendsto (fun n => boxCylinderProbability β n P η)
    atTop (𝓝 (ν (lineCylinder P η)).toReal))

private lemma bint {F : LineConfiguration → ℝ} (hF : Measurable F) (C : ℝ) (h : ∀ η, 0 ≤ F η ∧ F η ≤ C) :
    Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun η => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h η).1]; exact (h η).2)

private lemma dct {F : ℕ → LineConfiguration → ℝ} {G : LineConfiguration → ℝ} (C : ℝ)
    (hF : ∀ n, Measurable (F n)) (h : ∀ n η, 0 ≤ F n η ∧ F n η ≤ C)
    (hl : ∀ η, Tendsto (fun n => F n η) atTop (𝓝 (G η))) :
    Tendsto (fun n => ∫ η, F n η ∂ν) atTop (𝓝 (∫ η, G η ∂ν)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hF n).aestronglyMeasurable)
    (integrable_const C) (fun n => ae_of_all _ fun η => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h n η).1]; exact (h n η).2) (ae_of_all _ hl)

private lemma prod_bd {b : ℝ} (hb : 0 ≤ b) {x y : ℝ} (hx : 0 < x ∧ x ≤ Real.exp (4*b))
    (hy : 0 < y ∧ y ≤ Real.exp (4*b)) (η) : 0 ≤ sdL b η * x * y ∧
      sdL b η * x * y ≤ Real.exp (8*b) * Real.exp (4*b) * Real.exp (4*b) := by
  have h1 := sdL_bd hb η
  have h2 : sdL b η ≤ Real.exp (8*b) := h1.2.trans
    (mul_le_of_le_one_right (Real.exp_pos _).le (oL_bd η).2)
  exact ⟨mul_nonneg (mul_nonneg h1.1 hx.1.le) hy.1.le,
    mul_le_mul (mul_le_mul h2 hx.2 hx.1.le (Real.exp_pos _).le) hy.2 hy.1.le (by positivity)⟩

private lemma ms (b : ℝ) : Measurable (sdL b) := dep_meas (dep_sd b)
private lemma mo : Measurable oL := dep_meas dep_o

include hβ hν in
private lemma star1 : ∫ η, sdL (β/2) η * rpI (β/2) η * rmI (β/2) η ∂ν ≤ ∫ η, (1 - oL η) ∂ν := by
  have hb : 0 ≤ β/2 := by linarith
  set b := β/2
  have h1 : ∀ K' : ℕ, ∫ η, sdL b η * rpL b K' η * rmI b η ∂ν ≤ ∫ η, (1 - oL η) ∂ν := by
    intro K'
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨Vs, K0, H⟩ := main2 hb (show 0 < ε/3 by linarith)
    have d1 : Dep _ fun η => sdL b η * rpL b K' η * rmL b K0 η :=
      dep_mul (dep_mul (dep_sd b) (dep_r b K').2) (dep_r b K0).1
    have c1 := conv hβ ν hν d1
    have c2 := conv hβ ν hν (dep_sub1 dep_o)
    have ev1 : ∀ᶠ M : ℕ in atTop, ∀ v ∈ Vs, ∫ η, sdL b η * rpL b K' η * rmL b K0 η ∂ν - ε/3 <
        A b (box M) ⊤ (fun σ => sdL b (row (tr v σ)) * rpL b K' (row (tr v σ)) * rmL b K0 (row (tr v σ))) :=
      (Finset.eventually_all Vs).2 fun v _ => (c1.2 v).eventually_const_lt (by linarith)
    have ev2 : ∀ᶠ M : ℕ in atTop, ∀ v ∈ Vs,
        A b (box M) ⊤ (fun σ => 1 - oL (row (tr v σ))) < ∫ η, (1 - oL η) ∂ν + ε/3 :=
      (Finset.eventually_all Vs).2 fun v _ => (c2.2 v).eventually_lt_const (by linarith)
    obtain ⟨M, ⟨v, hv, h3⟩, h4, h5⟩ := ((H K').and (ev1.and ev2)).exists
    have h4 := h4 v hv
    have h5 := h5 v hv
    have e1 : (fun σ => sd b (tr v σ) * rp b K' (tr v σ) * rm b K0 (tr v σ)) =
        (fun σ => sdL b (row (tr v σ)) * rpL b K' (row (tr v σ)) * rmL b K0 (row (tr v σ))) := by
      funext σ; rw [(emb_row b K' (tr v σ)).2.2, (emb_row b K' (tr v σ)).2.1, (emb_row b K0 (tr v σ)).1]
    have e2 : (fun σ => 1 - one v σ) = (fun σ : Cf => 1 - oL (row (tr v σ))) := by
      funext σ; unfold one oL row; rw [tr_ap]
      have : ((0:ℤ),(0:ℤ)) + v = v := by ext <;> simp
      rw [this]
    rw [e1, e2] at h3
    have h6 : ∫ η, sdL b η * rpL b K' η * rmI b η ∂ν ≤ ∫ η, sdL b η * rpL b K' η * rmL b K0 η ∂ν := by
      refine integral_mono (bint ν (((ms b).mul (dep_meas (dep_r b K').2)).mul (meas_m hb)) _ fun η =>
        prod_bd hb (rpL_bd hb K' η) ⟨rmI_pos hb η, rmI_le hb η⟩ η) c1.1 fun η => ?_
      exact mul_le_mul_of_nonneg_left (le_rmL hb K0 η)
        (mul_nonneg (sdL_bd hb η).1 (rpL_bd hb K' η).1.le)
    linarith
  refine le_of_tendsto' (dct ν _ (fun K' => ((ms b).mul (dep_meas (dep_r b K').2)).mul (meas_m hb))
    (fun K' η => prod_bd hb (rpL_bd hb K' η) ⟨rmI_pos hb η, rmI_le hb η⟩ η) fun η => ?_) h1
  exact ((tend_p hb η).const_mul _).mul_const _

include hβ hν in
private lemma star3 {S : Finset ℤ} {f : LineConfiguration → ℝ} (hf : Dep S f)
    (hf0 : ∀ η η', (∀ j ≠ 0, η j = η' j) → f η = f η') (hf1 : ∀ η, 0 ≤ f η ∧ f η ≤ 1) :
    ∫ η, sdL (β/2) η * rpI (β/2) η * rpI (β/2) η * f η ∂ν ≤ ∫ η, (1 - oL η) * f η ∂ν := by
  have hb : 0 ≤ β/2 := by linarith
  set b := β/2
  have h1 : ∀ K : ℕ, ∫ η, sdL b η * rpL b K η * rpL b K η * f η ∂ν ≤ ∫ η, (1 - oL η) * f η ∂ν := by
    intro K
    have c1 := (conv hβ ν hν (dep_mul (dep_mul (dep_mul (dep_sd b) (dep_r b K).2) (dep_r b K).2) hf)).2 0
    have c2 := (conv hβ ν hν (dep_mul (dep_sub1 dep_o) hf)).2 0
    refine le_of_tendsto_of_tendsto c1 c2 ?_
    filter_upwards [eventually_ge_atTop (K+1)] with M hM
    have tr0 : ∀ σ : Cf, tr 0 σ = σ := fun σ => by funext x; rw [tr_ap, add_zero]
    simp only [tr0]
    rw [row_id M (by omega) hf0]
    refine av_mono fun σ _ => ?_
    have h2 := rp_mono' hb (show K ≤ M by omega) (emb (row σ))
    have h3 := (rpL_bd hb K (row σ)).1
    have h4 := (sdL_bd hb (row σ)).1
    refine mul_le_mul_of_nonneg_right ?_ (hf1 _).1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 h4) h2 h3.le
      (mul_nonneg h4 (h3.le.trans h2))
  refine le_of_tendsto' (dct ν (Real.exp (8*b) * Real.exp (4*b) * Real.exp (4*b))
    (fun K => (((ms b).mul (dep_meas (dep_r b K).2)).mul (dep_meas (dep_r b K).2)).mul (dep_meas hf))
    (fun K η => ?_) fun η => ?_) h1
  · have := prod_bd hb (rpL_bd hb K η) (rpL_bd hb K η) η
    exact ⟨mul_nonneg this.1 (hf1 η).1, (mul_le_of_le_one_right this.1 (hf1 η).2).trans this.2⟩
  · exact (((tend_p hb η).const_mul _).mul (tend_p hb η)).mul_const _

include hβ hν in
private lemma star2 : ∫ η, (1 - oL η) ∂ν ≤ ∫ η, sdL (β/2) η * rpI (β/2) η * rpI (β/2) η ∂ν := by
  have hb : 0 ≤ β/2 := by linarith
  set b := β/2 with hbdef
  set J := ∫ η, sdL b η * rpI b η * rpI b η ∂ν with hJ
  set C := Real.exp (8*b) * Real.exp (4*b) * Real.exp (4*b) with hC
  have hC0 : 0 < C := by positivity
  have tr0 : ∀ σ : Cf, tr 0 σ = σ := fun σ => by funext x; rw [tr_ap, add_zero]
  have cp := (conv hβ ν hν dep_o).2 0
  have cq := (conv hβ ν hν (dep_sub1 dep_o)).2 0
  simp only [tr0] at cp cq
  have id1 : ∀ M : ℕ, 1 ≤ M → A b (box M) ⊤ (fun σ => 1 - oL (row σ)) =
      A b (box M) ⊤ (fun σ => sdL b (row σ) * rpL b M (row σ) * rpL b M (row σ)) := fun M hM => by
    have := row_id (b := b) M hM (f := fun _ => 1) (fun _ _ _ => rfl)
    simpa only [mul_one] using this
  -- domination
  have hdom : ∀ M : ℕ, 1 ≤ M → A b (box M) ⊤ (fun σ => 1 - oL (row σ)) * ∫ η, oL η ∂ν ≤
      A b (box M) ⊤ (fun σ => oL (row σ)) * J := by
    intro M hM
    set F : Cf → ℝ := fun σ => Real.exp (-(4 * b) * (sp (σ (1, 0)) + sp (σ (-1, 0)))) *
      (rp b M σ * rp b M σ) with hF
    have hFa : Antitone F := by
      intro σ τ h
      have h1 := rp_anti hb M h
      have h2 := sp_mono (h (1,0)); have h3 := sp_mono (h (-1,0))
      have p1 := (rp_pos b M τ).le
      refine mul_le_mul ?_ (mul_le_mul h1 h1 p1 (p1.trans h1)) (mul_nonneg p1 p1) (Real.exp_pos _).le
      rw [Real.exp_le_exp]; nlinarith
    have hrpb : ∀ σ, rp b M σ ≤ Real.exp (4*b) := fun σ =>
      (rp_le_rm hb M 0 σ).trans (rm_le hb 0 σ)
    have hFb : ∀ σ, F σ ≤ Real.exp (8*b) * (Real.exp (4*b) * Real.exp (4*b)) := by
      intro σ
      have p1 := (rp_pos b M σ).le
      refine mul_le_mul ?_ (mul_le_mul (hrpb σ) (hrpb σ) p1 (Real.exp_pos _).le)
        (mul_nonneg p1 p1) (Real.exp_pos _).le
      rw [Real.exp_le_exp]
      have h1 := abs_le.1 (sp_abs (σ (1,0))); have h2 := abs_le.1 (sp_abs (σ (-1,0)))
      nlinarith
    have eF : (fun σ => one 0 σ * F σ) =
        (fun σ => sdL b (row σ) * rpL b M (row σ) * rpL b M (row σ)) := by
      funext σ; rw [← (emb_row b M σ).2.1, ← (emb_row b M σ).2.2]
      simp only [hF]; unfold one sd
      have : ((0 : Site)) = (0,0) := rfl
      rw [this]; split_ifs <;> ring
    have eo : one 0 = fun σ : Cf => oL (row σ) := rfl
    have c1 := (conv hβ ν hν (dep_mul (dep_mul (dep_sd b) (dep_r b M).2) (dep_r b M).2)).2 0
    simp only [tr0] at c1
    have h1 : A b (box M) ⊤ (fun σ => sdL b (row σ) * rpL b M (row σ) * rpL b M (row σ)) * ∫ η, oL η ∂ν
        ≤ A b (box M) ⊤ (fun σ => oL (row σ)) * ∫ η, sdL b η * rpL b M η * rpL b M η ∂ν := by
      refine le_of_tendsto_of_tendsto (cp.const_mul _) (c1.const_mul _) ?_
      filter_upwards [eventually_ge_atTop M] with M' hM'
      have := domin hb hFa _ hFb hM'
      rw [eF, eo] at this; exact this
    rw [id1 M hM]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_
      ((av_const b _ _ _ 0).symm.le.trans (av_mono fun σ _ => (oL_bd _).1)))
    refine integral_mono (bint ν (((ms b).mul (dep_meas (dep_r b M).2)).mul (dep_meas (dep_r b M).2)) _
      fun η => prod_bd hb (rpL_bd hb M η) (rpL_bd hb M η) η)
      (bint ν (((ms b).mul (meas_p hb)).mul (meas_p hb)) _
      fun η => prod_bd hb ⟨rpI_pos hb η, rpI_le hb η⟩ ⟨rpI_pos hb η, rpI_le hb η⟩ η) fun η => ?_
    have h2 := rpL_le hb M η
    have h3 := (rpL_bd hb M η).1
    have h4 := (sdL_bd hb η).1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 h4) h2 h3.le (mul_nonneg h4 (h3.le.trans h2))
  have hlim : (∫ η, (1 - oL η) ∂ν) * ∫ η, oL η ∂ν ≤ (∫ η, oL η ∂ν) * J := by
    refine le_of_tendsto_of_tendsto (cq.mul_const _) (cp.mul_const _) ?_
    filter_upwards [eventually_ge_atTop 1] with M hM using hdom M hM
  have hio : Integrable oL ν := bint ν mo 1 oL_bd
  have hsum : ∫ η, (1 - oL η) ∂ν = 1 - ∫ η, oL η ∂ν := by
    rw [integral_sub (integrable_const 1) hio]; simp
  have hp0 : 0 ≤ ∫ η, oL η ∂ν := integral_nonneg fun η => (oL_bd η).1
  have hfin : ∫ η, (1 - oL η) ∂ν ≤ C * ∫ η, oL η ∂ν := by
    refine le_of_tendsto_of_tendsto cq (cp.const_mul C) ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [id1 M hM]; unfold A; rw [← av_mul]
    refine av_mono fun σ _ => ?_
    have h1 := sdL_bd hb (row σ)
    have h2 := rpL_bd hb M (row σ)
    calc _ ≤ (Real.exp (8*b) * oL (row σ)) * Real.exp (4*b) * Real.exp (4*b) :=
          mul_le_mul (mul_le_mul h1.2 h2.2 h2.1.le (mul_nonneg (Real.exp_pos _).le (oL_bd _).1)) h2.2 h2.1.le
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (oL_bd _).1) (Real.exp_pos _).le)
      _ = _ := by rw [hC]; ring
  have hp : 0 < ∫ η, oL η ∂ν := by
    rcases hp0.lt_or_eq with h | h
    · exact h
    · rw [hsum, ← h] at hfin; simp at hfin; linarith
  rw [mul_comm] at hlim
  exact le_of_mul_le_mul_left hlim hp
end final

section final2
variable {β : ℝ} (hβ : 0 ≤ β) (ν : Measure LineConfiguration) [IsProbabilityMeasure ν]
  (hν : ∀ (P : Finset ℤ) (η : LineConfiguration), Tendsto (fun n => boxCylinderProbability β n P η)
    atTop (𝓝 (ν (lineCylinder P η)).toReal))

private def dens (b : ℝ) (η : LineConfiguration) : ℝ := sdL b η * rpI b η * rpI b η

private lemma dens_meas {b : ℝ} (hb : 0 ≤ b) : Measurable (dens b) :=
  ((ms b).mul (meas_p hb)).mul (meas_p hb)

private lemma dens_bd {b : ℝ} (hb : 0 ≤ b) (η) : 0 ≤ dens b η ∧
    dens b η ≤ Real.exp (8*b) * Real.exp (4*b) * Real.exp (4*b) :=
  prod_bd hb ⟨rpI_pos hb η, rpI_le hb η⟩ ⟨rpI_pos hb η, rpI_le hb η⟩ η

/-- push forward of a weighted measure to the exterior -/
private def push (q : LineConfiguration → ℝ) : Measure ExteriorConfiguration :=
  (ν.withDensity fun η => ENNReal.ofReal (q η)).map exterior

private lemma push_ap {q : LineConfiguration → ℝ} (hq : Measurable q) (C : ℝ) (h : ∀ η, 0 ≤ q η ∧ q η ≤ C)
    {E : Set ExteriorConfiguration} (hE : MeasurableSet E) :
    push ν q E = ENNReal.ofReal (∫ η, q η * (if exterior η ∈ E then 1 else 0) ∂ν) := by
  unfold push
  rw [Measure.map_apply meas_ext hE, withDensity_apply _ (meas_ext hE),
    ← ofReal_integral_eq_lintegral_ofReal (bint ν hq C h).integrableOn (ae_of_all _ fun η => (h η).1),
    ← integral_indicator (meas_ext hE)]
  congr 2; funext η
  by_cases h1 : exterior η ∈ E
  · rw [Set.indicator_of_mem (show η ∈ exterior ⁻¹' E from h1), if_pos h1, mul_one]
  · rw [Set.indicator_of_notMem (show η ∉ exterior ⁻¹' E from h1), if_neg h1, mul_zero]

private lemma push_int {q : LineConfiguration → ℝ} (hq : Measurable q) (h : ∀ η, 0 ≤ q η)
    {F : ExteriorConfiguration → ℝ} (hF : Measurable F) :
    ∫ ξ, F ξ ∂(push ν q) = ∫ η, q η * F (exterior η) ∂ν := by
  unfold push
  rw [integral_map meas_ext.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [ENNReal.toReal_ofReal (h η), smul_eq_mul]

private lemma m1o : Measurable fun η => 1 - oL η := measurable_const.sub mo
private lemma o1_bd (η) : 0 ≤ 1 - oL η ∧ 1 - oL η ≤ 1 := by
  have := oL_bd η; constructor <;> linarith

include hβ hν in
private lemma push_eq : push ν (fun η => 1 - oL η) = push ν (dens (β/2)) := by
  have hb : 0 ≤ β/2 := by linarith
  set b := β/2
  have s2 : ∫ η, (1 - oL η) ∂ν ≤ ∫ η, dens b η ∂ν := star2 hβ ν hν
  have i1 : Integrable (fun η => 1 - oL η) ν := bint ν m1o 1 o1_bd
  have i2 : Integrable (dens b) ν := bint ν (dens_meas hb) _ (dens_bd hb)
  -- inequality on cylinders
  have hle : ∀ E ∈ measurableCylinders (fun _ : {i : ℤ // i ≠ 0} => Bool),
      ∫ η, dens b η * (if exterior η ∈ E then 1 else 0) ∂ν ≤
        ∫ η, (1 - oL η) * (if exterior η ∈ E then 1 else 0) ∂ν := by
    intro E hE
    obtain ⟨s, S, _, rfl⟩ := (mem_measurableCylinders _).1 hE
    have hd : Dep (s.image Subtype.val) fun η : LineConfiguration =>
        (if exterior η ∈ cylinder s S then (1:ℝ) else 0) := by
      intro η η' h
      have : s.restrict (exterior η) = s.restrict (exterior η') := by
        funext i; exact h _ (Finset.mem_image_of_mem _ i.2)
      simp only [mem_cylinder, this]
    exact star3 hβ ν hν hd (fun η η' h => by
      have : exterior η = exterior η' := funext fun i => h i.1 i.2
      simp only [this]) fun η => by split_ifs <;> simp
  have hmE : ∀ E : Set ExteriorConfiguration, MeasurableSet E →
      Measurable fun η : LineConfiguration => (if exterior η ∈ E then (1:ℝ) else 0) := fun E hE =>
    Measurable.ite (meas_ext hE) measurable_const measurable_const
  have hsplit : ∀ (q : LineConfiguration → ℝ), Measurable q → ∀ C, (∀ η, 0 ≤ q η ∧ q η ≤ C) →
      ∀ E E' : Set ExteriorConfiguration, MeasurableSet E → E' = Eᶜ →
        ∫ η, q η * (if exterior η ∈ E then 1 else 0) ∂ν +
        ∫ η, q η * (if exterior η ∈ E' then 1 else 0) ∂ν = ∫ η, q η ∂ν := by
    intro q hq C hC E E' hE hEE
    have hI : ∀ E, MeasurableSet E → Integrable (fun η => q η * (if exterior η ∈ E then (1:ℝ) else 0)) ν :=
      fun E hE => bint ν (hq.mul (hmE E hE)) C fun η => by
        have := hC η
        split_ifs
        · simpa using this
        · simp only [mul_zero]; exact ⟨le_rfl, this.1.trans this.2⟩
    rw [← integral_add (hI E hE) (hI E' (hEE ▸ hE.compl))]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    by_cases h : exterior η ∈ E
    · have h' : exterior η ∉ E' := by rw [hEE]; exact fun h2 => h2 h
      simp only [if_pos h, if_neg h', mul_one, mul_zero, add_zero]
    · have h' : exterior η ∈ E' := by rw [hEE]; exact h
      simp only [if_neg h, if_pos h', mul_one, mul_zero, zero_add]
  have heq : ∀ E ∈ measurableCylinders (fun _ : {i : ℤ // i ≠ 0} => Bool),
      ∫ η, (1 - oL η) * (if exterior η ∈ E then 1 else 0) ∂ν =
        ∫ η, dens b η * (if exterior η ∈ E then 1 else 0) ∂ν := by
    intro E hE
    have hEm := MeasurableSet.of_mem_measurableCylinders hE
    have a1 := hle E hE
    have a2 := hle _ (compl_mem_measurableCylinders hE)
    have a3 := hsplit _ m1o 1 o1_bd E _ hEm rfl
    have a4 := hsplit _ (dens_meas hb) _ (dens_bd hb) E _ hEm rfl
    linarith
  have hfin : IsFiniteMeasure (push ν fun η => 1 - oL η) := ⟨by
    rw [push_ap ν m1o 1 o1_bd MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun E hE => ?_) ?_
  · have hEm := MeasurableSet.of_mem_measurableCylinders hE
    rw [push_ap ν m1o 1 o1_bd hEm, push_ap ν (dens_meas hb) _ (dens_bd hb) hEm, heq E hE]
  · rw [push_ap ν m1o 1 o1_bd MeasurableSet.univ,
      push_ap ν (dens_meas hb) _ (dens_bd hb) MeasurableSet.univ,
      heq _ (univ_mem_measurableCylinders _)]

/-- odds of a minus spin at the origin given the exterior -/
private def od (b : ℝ) (ξ : ExteriorConfiguration) : ℝ := dens b (ins ξ)
private def gam (b : ℝ) (ξ : ExteriorConfiguration) : ℝ := (1 + od b ξ)⁻¹

private lemma sdL_ins_pos (b : ℝ) (ξ) : 0 < sdL b (ins ξ) := by
  have e : emb (ins ξ) (0, 0) = true := by simp [emb, ins]
  unfold sdL sd; rw [if_pos e]; exact Real.exp_pos _

private lemma od_pos {b : ℝ} (hb : 0 ≤ b) (ξ) : 0 < od b ξ :=
  mul_pos (mul_pos (sdL_ins_pos b ξ) (rpI_pos hb _)) (rpI_pos hb _)

private lemma od_meas {b : ℝ} (hb : 0 ≤ b) : Measurable (od b) := (dens_meas hb).comp meas_ins

private lemma gam_meas {b : ℝ} (hb : 0 ≤ b) : Measurable (gam b) :=
  (measurable_const.add (od_meas hb)).inv

private lemma gam_bd {b : ℝ} (hb : 0 ≤ b) (ξ) : 0 < gam b ξ ∧ gam b ξ < 1 := by
  have := od_pos hb ξ
  exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

private lemma dens_o {b : ℝ} (hb : 0 ≤ b) (η) : dens b η = oL η * od b (exterior η) := by
  by_cases h : η 0 = true
  · unfold od; rw [ins_ext h]; unfold oL; rw [if_pos h, one_mul]
  · have h1 : oL η = 0 := by unfold oL; rw [if_neg h]
    have h2 := sdL_bd hb η
    rw [h1, mul_zero] at h2
    rw [h1, zero_mul]; unfold dens; rw [le_antisymm h2.2 h2.1]; ring

private lemma cont_gam {b : ℝ} (hb : 0 ≤ b) (ξ0 : ExteriorConfiguration)
    (h : rmI b (ins ξ0) = rpI b (ins ξ0)) : ContinuousAt (gam b) ξ0 := by
  have h1 : ContinuousAt (fun ξ => rpI b (ins ξ)) ξ0 := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨K, hK⟩ := ((tend_p hb (ins ξ0)).eventually_const_lt ha).exists
      filter_upwards [loc_ev (dep_r b K).2 ξ0] with ξ hξ
      exact (hξ ▸ hK).trans_le (rpL_le hb K _)
    · change rpI b (ins ξ0) < a at ha
      rw [← h] at ha
      obtain ⟨K, hK⟩ := ((tend_m hb (ins ξ0)).eventually_lt_const ha).exists
      filter_upwards [loc_ev (dep_r b K).1 ξ0] with ξ hξ
      exact ((rpI_le_rmI hb _).trans (le_rmL hb K _)).trans_lt (hξ ▸ hK)
  have h2 : ContinuousAt (fun ξ => sdL b (ins ξ)) ξ0 :=
    tendsto_const_nhds.congr' ((loc_ev (dep_sd b) ξ0).mono fun ξ hξ => hξ.symm)
  have h3 : ContinuousAt (od b) ξ0 := (h2.mul h1).mul h1
  have h4 : (0:ℝ) < 1 + od b ξ0 := by have := od_pos hb ξ0; linarith
  exact (continuousAt_const.add h3).inv₀ h4.ne'

include hβ hν in
private lemma final_thm : ∃ γ : ExteriorConfiguration → ℝ,
    Measurable γ ∧ (∀ η, 0 < γ η ∧ γ η < 1) ∧
    (∀ D : Set ExteriorConfiguration, MeasurableSet D →
      (∫ σ in exterior ⁻¹' D, γ (exterior σ) ∂ν) =
        (ν ((exterior ⁻¹' D) ∩ {σ | σ 0 = true})).toReal) ∧
    (∀ᵐ σ ∂ν, ContinuousAt γ (exterior σ)) := by
  have hb : 0 ≤ β/2 := by linarith
  set b := β/2
  have hpush := push_eq hβ ν hν
  have hdb := dens_bd hb
  have swapI : ∀ F : ExteriorConfiguration → ℝ, Measurable F →
      ∫ η, (1 - oL η) * F (exterior η) ∂ν = ∫ η, dens b η * F (exterior η) ∂ν := fun F hF => by
    rw [← push_int ν m1o (fun η => (o1_bd η).1) hF, hpush,
      push_int ν (dens_meas hb) (fun η => (hdb η).1) hF]
  have hio : Integrable oL ν := bint ν mo 1 oL_bd
  refine ⟨gam b, gam_meas hb, gam_bd hb, ?_, ?_⟩
  · intro D hD
    set F : ExteriorConfiguration → ℝ := fun ξ => if ξ ∈ D then gam b ξ else 0 with hF
    have hFm : Measurable F := Measurable.ite hD (gam_meas hb) measurable_const
    have hFb : ∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1 := fun ξ => by
      simp only [hF]; split_ifs
      · exact ⟨(gam_bd hb ξ).1.le, (gam_bd hb ξ).2.le⟩
      · simp
    have hFe : Measurable fun η => F (exterior η) := hFm.comp meas_ext
    have j1 : Integrable (fun η => oL η * F (exterior η)) ν := bint ν (mo.mul hFe) 1 fun η =>
      ⟨mul_nonneg (oL_bd η).1 (hFb _).1, mul_le_one₀ (oL_bd η).2 (hFb _).1 (hFb _).2⟩
    have j2 : Integrable (fun η => (1 - oL η) * F (exterior η)) ν := bint ν (m1o.mul hFe) 1 fun η =>
      ⟨mul_nonneg (o1_bd η).1 (hFb _).1, mul_le_one₀ (o1_bd η).2 (hFb _).1 (hFb _).2⟩
    have j3 : Integrable (fun η => dens b η * F (exterior η)) ν :=
      bint ν ((dens_meas hb).mul hFe) _ fun η =>
        ⟨mul_nonneg (hdb η).1 (hFb _).1, (mul_le_of_le_one_right (hdb η).1 (hFb _).2).trans (hdb η).2⟩
    have hS : MeasurableSet ((exterior ⁻¹' D) ∩ {σ : LineConfiguration | σ 0 = true}) :=
      (meas_ext hD).inter ((measurable_pi_apply (0:ℤ) :
        Measurable fun σ : LineConfiguration => σ 0) (MeasurableSet.singleton true))
    calc ∫ σ in exterior ⁻¹' D, gam b (exterior σ) ∂ν = ∫ η, F (exterior η) ∂ν := by
          rw [← integral_indicator (meas_ext hD)]; congr 1
      _ = ∫ η, (oL η * F (exterior η) + (1 - oL η) * F (exterior η)) ∂ν := by
          congr 1; funext η; ring
      _ = ∫ η, oL η * F (exterior η) ∂ν + ∫ η, dens b η * F (exterior η) ∂ν := by
          rw [integral_add j1 j2, swapI F hFm]
      _ = ∫ η, (oL η * F (exterior η) + dens b η * F (exterior η)) ∂ν := (integral_add j1 j3).symm
      _ = ∫ η, ((exterior ⁻¹' D) ∩ {σ : LineConfiguration | σ 0 = true}).indicator (fun _ => (1:ℝ)) η ∂ν := by
          congr 1; funext η
          rw [dens_o hb]
          have hg : gam b (exterior η) * (1 + od b (exterior η)) = 1 :=
            inv_mul_cancel₀ (by have := od_pos hb (exterior η); positivity)
          by_cases h1 : exterior η ∈ D
          · by_cases h2 : η 0 = true
            · have hm : η ∈ (exterior ⁻¹' D) ∩ {σ : LineConfiguration | σ 0 = true} := ⟨h1, h2⟩
              rw [Set.indicator_of_mem hm]
              simp only [hF, if_pos h1]; unfold oL; rw [if_pos h2]; linarith
            · have hm : η ∉ (exterior ⁻¹' D) ∩ {σ : LineConfiguration | σ 0 = true} := fun h => h2 h.2
              rw [Set.indicator_of_notMem hm]
              unfold oL; rw [if_neg h2]; ring
          · have hm : η ∉ (exterior ⁻¹' D) ∩ {σ : LineConfiguration | σ 0 = true} := fun h => h1 h.1
            rw [Set.indicator_of_notMem hm]
            simp only [hF, if_neg h1]; ring
      _ = _ := by rw [integral_indicator hS]; simp [Measure.real]
  · -- a.e. continuity
    set H : LineConfiguration → ℝ := fun η => sdL b η * rpI b η * rmI b η with hH
    have hHb : ∀ η, 0 ≤ H η ∧ H η ≤ Real.exp (8*b) * Real.exp (4*b) * Real.exp (4*b) := fun η =>
      prod_bd hb ⟨rpI_pos hb η, rpI_le hb η⟩ ⟨rmI_pos hb η, rmI_le hb η⟩ η
    have iH : Integrable H ν := bint ν (((ms b).mul (meas_p hb)).mul (meas_m hb)) _ hHb
    have iD : Integrable (dens b) ν := bint ν (dens_meas hb) _ hdb
    have hge : ∀ η, 0 ≤ H η - dens b η := fun η => by
      have h1 : H η - dens b η = (sdL b η * rpI b η) * (rmI b η - rpI b η) := by
        simp only [hH, dens]; ring
      rw [h1]
      exact mul_nonneg (mul_nonneg (sdL_bd hb η).1 (rpI_pos hb η).le)
        (sub_nonneg.2 (rpI_le_rmI hb η))
    have s1 : ∫ η, H η ∂ν ≤ ∫ η, (1 - oL η) ∂ν := star1 hβ ν hν
    have s2 : ∫ η, (1 - oL η) ∂ν ≤ ∫ η, dens b η ∂ν := star2 hβ ν hν
    have hz : ∫ η, (H η - dens b η) ∂ν = 0 := by
      refine le_antisymm ?_ (integral_nonneg hge)
      rw [integral_sub iH iD]; linarith
    have hae : ∀ᵐ η ∂ν, H η - dens b η = 0 :=
      (integral_eq_zero_iff_of_nonneg hge (iH.sub iD)).1 hz
    set Bd : Set ExteriorConfiguration := {ξ | rmI b (ins ξ) = rpI b (ins ξ)}ᶜ with hBd
    have hBm : MeasurableSet Bd :=
      (measurableSet_eq_fun ((meas_m hb).comp meas_ins) ((meas_p hb).comp meas_ins)).compl
    set F : ExteriorConfiguration → ℝ := fun ξ => if ξ ∈ Bd then 1 else 0 with hF
    have hFm : Measurable F := Measurable.ite hBm measurable_const measurable_const
    have hFb : ∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1 := fun ξ => by simp only [hF]; split_ifs <;> simp
    have hoF : ∀ᵐ η ∂ν, oL η * F (exterior η) = 0 := by
      filter_upwards [hae] with η h1
      by_cases h2 : η 0 = true
      · have h3 : (sdL b η * rpI b η) * (rmI b η - rpI b η) = 0 := by
          rw [← h1]; simp only [hH, dens]; ring
        have h4 : 0 < sdL b η * rpI b η := by
          have := sdL_ins_pos b (exterior η); rw [ins_ext h2] at this
          exact mul_pos this (rpI_pos hb η)
        have h5 : rmI b η = rpI b η := by
          rcases mul_eq_zero.1 h3 with h | h
          · exact absurd h h4.ne'
          · linarith
        have h6 : exterior η ∉ Bd := by
          simp only [hBd, Set.mem_compl_iff, Set.mem_setOf_eq, not_not]; rw [ins_ext h2]; exact h5
        simp only [hF, if_neg h6, mul_zero]
      · unfold oL; rw [if_neg h2, zero_mul]
    have hdF : ∫ η, (1 - oL η) * F (exterior η) ∂ν = 0 := by
      rw [swapI F hFm]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hoF] with η h1
      rw [dens_o hb]; linear_combination od b (exterior η) * h1
    have hFe : Measurable fun η => F (exterior η) := hFm.comp meas_ext
    have j2 : Integrable (fun η => (1 - oL η) * F (exterior η)) ν := bint ν (m1o.mul hFe) 1 fun η =>
      ⟨mul_nonneg (o1_bd η).1 (hFb _).1, mul_le_one₀ (o1_bd η).2 (hFb _).1 (hFb _).2⟩
    have h1F : ∀ᵐ η ∂ν, (1 - oL η) * F (exterior η) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun η => mul_nonneg (o1_bd η).1 (hFb _).1) j2).1 hdF
    filter_upwards [hoF, h1F] with η h1 h2
    have h3 : F (exterior η) = 0 := by linarith
    have h4 : exterior η ∉ Bd := fun h => by simp only [hF, if_pos h] at h3; exact one_ne_zero h3
    refine cont_gam hb _ ?_
    simpa only [hBd, Set.mem_compl_iff, Set.mem_setOf_eq, not_not] using h4
end final2

end Sch
end

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_02059.main := by
  intro β hβ ν _ hν
  have h0 : 0 ≤ β := by
    have h1 : 0 ≤ Real.log (1 + Real.sqrt 2) :=
      Real.log_nonneg (by have := Real.sqrt_nonneg 2; linarith)
    linarith
  exact Sch.final_thm h0 ν hν
