import FormalConjectures.GreensOpenProblems.«68»
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The two-line case of Green's blocking-set problem

Credit: @bigdegenenergy
-/

namespace OMA.R_Green68_green_68_variants_blocking_set_R2

/-- If two lines cover a blocking set, one of those lines is contained in it. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (B : Set (Projectivization (ZMod p) (Fin 3 → ZMod p)))
    (U V : Submodule (ZMod p) (Fin 3 → ZMod p)),
    Module.finrank (ZMod p) U = 2 → Module.finrank (ZMod p) V = 2 →
    (∀ x ∈ B, x.submodule ≤ U ∨ x.submodule ≤ V) →
    (∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
      ∃ x ∈ B, x.submodule ≤ W) →
    (∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p), x.submodule ≤ U → x ∈ B) ∨
    (∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p), x.submodule ≤ V → x ∈ B)

/-- The open remainder: for large primes a set escaping every pair of lines,
with at most 1000 points on each line, must miss a line. -/
def H2 : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ B : Set (Projectivization (ZMod p) (Fin 3 → ZMod p)),
      (∀ U V : Submodule (ZMod p) (Fin 3 → ZMod p),
        Module.finrank (ZMod p) U = 2 → Module.finrank (ZMod p) V = 2 →
        ∃ x ∈ B, ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) →
      (∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
        Set.ncard {x ∈ B | x.submodule ≤ W} ≤ 1000) →
      ∃ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 ∧
        ∀ x ∈ B, ¬ x.submodule ≤ W

section Geometry

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E]

/-- Distinct lines have at most one point in common. -/
private lemma eq_of_common_points {U W : Submodule K E}
    (hU : Module.finrank K U = 2) (hW : Module.finrank K W = 2) (hne : U ≠ W)
    {x y : Projectivization K E} (hxU : x.submodule ≤ U) (hxW : x.submodule ≤ W)
    (hyU : y.submodule ≤ U) (hyW : y.submodule ≤ W) : x = y := by
  have hlt : U ⊓ W < U := lt_of_le_of_ne inf_le_left (fun h =>
    hne (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (hU.trans hW.symm)))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hx : x.submodule = U ⊓ W :=
    Submodule.eq_of_le_of_finrank_le (le_inf hxU hxW) (by rw [x.finrank_submodule]; omega)
  have hy : y.submodule = U ⊓ W :=
    Submodule.eq_of_le_of_finrank_le (le_inf hyU hyW) (by rw [y.finrank_submodule]; omega)
  exact Projectivization.submodule_injective (hx.trans hy.symm)

omit [Module.Finite K E] in
private lemma exists_vector_off_two {U V : Submodule K E} (hU : U ≠ ⊤) (hV : V ≠ ⊤) :
    ∃ z : E, z ∉ U ∧ z ∉ V := by
  obtain ⟨u, -, hu⟩ := SetLike.not_le_iff_exists.mp (mt top_le_iff.mp hU)
  obtain ⟨v, -, hv⟩ := SetLike.not_le_iff_exists.mp (mt top_le_iff.mp hV)
  by_cases huV : u ∈ V
  · by_cases hvU : v ∈ U
    · refine ⟨u + v, ?_, ?_⟩
      · intro hz
        exact hu (by simpa using U.sub_mem hz hvU)
      · intro hz
        exact hv (by simpa using V.sub_mem hz huV)
    · exact ⟨v, hvU, hv⟩
  · exact ⟨u, hu, huV⟩

/-- In dimension three, if neither supporting line is full, a line misses the set. -/
private lemma two_line_geometry (hdim : Module.finrank K E = 3)
    {B : Set (Projectivization K E)} {U V : Submodule K E}
    (hU : Module.finrank K U = 2) (hV : Module.finrank K V = 2)
    (hcover : ∀ x ∈ B, x.submodule ≤ U ∨ x.submodule ≤ V)
    (hblock : ∀ W : Submodule K E, Module.finrank K W = 2 → ∃ x ∈ B, x.submodule ≤ W) :
    (∀ x : Projectivization K E, x.submodule ≤ U → x ∈ B) ∨
    (∀ x : Projectivization K E, x.submodule ≤ V → x ∈ B) := by
  classical
  by_contra h
  push Not at h
  have obstruct (W : Submodule K E) (hW : Module.finrank K W = 2)
      (hUW : U ≠ W) (hVW : V ≠ W) {x y : Projectivization K E}
      (hxU : x.submodule ≤ U) (hxW : x.submodule ≤ W) (hxB : x ∉ B)
      (hyV : y.submodule ≤ V) (hyW : y.submodule ≤ W) (hyB : y ∉ B) : False := by
    obtain ⟨a, haB, haW⟩ := hblock W hW
    rcases hcover a haB with haU | haV
    · exact hxB ((eq_of_common_points hU hW hUW hxU hxW haU haW) ▸ haB)
    · exact hyB ((eq_of_common_points hV hW hVW hyV hyW haV haW) ▸ haB)
  by_cases hc : ∃ x : Projectivization K E, x.submodule ≤ U ∧ x.submodule ≤ V ∧ x ∉ B
  · -- A missing common point: join it to a vector outside both lines.
    obtain ⟨x, hxU, hxV, hxB⟩ := hc
    have proper {S : Submodule K E} (hS : Module.finrank K S = 2) : S ≠ ⊤ := by
      intro he
      rw [he, finrank_top, hdim] at hS
      omega
    obtain ⟨z, hzU, hzV⟩ := exists_vector_off_two (proper hU) (proper hV)
    let W := x.submodule ⊔ Submodule.span K {z}
    have hzle : Submodule.span K {z} ≤ W := le_sup_right
    have hzW : z ∈ W := hzle (Submodule.subset_span (Set.mem_singleton z))
    have hxW : x.submodule ≤ W := le_sup_left
    have hW : Module.finrank K W = 2 := by
      exact (Submodule.finrank_sup_span_singleton (fun hz => hzU (hxU hz))).trans
        (by rw [x.finrank_submodule])
    exact obstruct W hW (fun e => hzU (e ▸ hzW)) (fun e => hzV (e ▸ hzW))
      hxU hxW hxB hxV hxW hxB
  · -- Otherwise the missing points of each line are off the other line.
    obtain ⟨⟨x, hxU, hxB⟩, ⟨y, hyV, hyB⟩⟩ := h
    have hxV : ¬ x.submodule ≤ V := fun hx => hc ⟨x, hxU, hx, hxB⟩
    have hyU : ¬ y.submodule ≤ U := fun hy => hc ⟨y, hy, hyV, hyB⟩
    let W := x.submodule ⊔ Submodule.span K {y.rep}
    have hxW : x.submodule ≤ W := le_sup_left
    have hyW : y.submodule ≤ W := by rw [y.submodule_eq]; exact le_sup_right
    have hyr : y.rep ∉ x.submodule := by
      intro hr
      apply hyU
      rw [y.submodule_eq]
      exact (Submodule.span_singleton_le_iff_mem y.rep U).mpr (hxU hr)
    have hW : Module.finrank K W = 2 :=
      (Submodule.finrank_sup_span_singleton hyr).trans (by rw [x.finrank_submodule])
    exact obstruct W hW (fun e => hyU (e ▸ hyW)) (fun e => hxV (e ▸ hxW))
      hxU hxW hxB hyV hyW hyB

end Geometry

/-- The two-line case is unconditional. -/
theorem two_line_case : H1 := by
  intro p _ B U V hU hV hcover hblock
  exact two_line_geometry (by simp [Module.finrank_fintype_fun_eq_card]) hU hV hcover hblock

private lemma line_ncard {p : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin 3 → ZMod p)) (hW : Module.finrank (ZMod p) W = 2) :
    Set.ncard {x : Projectivization (ZMod p) (Fin 3 → ZMod p) | x.submodule ≤ W} = p + 1 := by
  classical
  let f := Projectivization.map W.subtype W.subtype_injective
  have hinj : Function.Injective f := Projectivization.map_injective W.subtype W.subtype_injective
  have hle (x : Projectivization (ZMod p) W) : (f x).submodule ≤ W := by
    rw [← x.mk_rep]
    dsimp [f]
    rw [Projectivization.map_mk, Projectivization.submodule_mk]
    exact (Submodule.span_singleton_le_iff_mem _ W).mpr x.rep.property
  let g : Projectivization (ZMod p) W →
      {x : Projectivization (ZMod p) (Fin 3 → ZMod p) // x.submodule ≤ W} :=
    fun x => ⟨f x, hle x⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨x, hx⟩
    have hm : x.rep ∈ W := hx (by rw [x.submodule_eq]; exact Submodule.subset_span (Set.mem_singleton _))
    let v : W := ⟨x.rep, hm⟩
    have hv : v ≠ 0 := fun e => x.rep_nonzero (congrArg Subtype.val e)
    refine ⟨Projectivization.mk (ZMod p) v hv, Subtype.ext ?_⟩
    change f (Projectivization.mk (ZMod p) v hv) = x
    dsimp [f]
    rw [Projectivization.map_mk]
    exact x.mk_rep
  have e := Equiv.ofBijective g ⟨fun _ _ h => hinj (congrArg Subtype.val h), hsurj⟩
  rw [← Nat.card_coe_set_eq]
  calc
    _ = Nat.card (Projectivization (ZMod p) W) := (Nat.card_congr e).symm
    _ = p + 1 := by
      rw [Projectivization.card_of_finrank (k := ZMod p) (V := ↥W) hW]
      simp [Finset.sum_range_succ, Nat.card_eq_fintype_card, ZMod.card, Nat.add_comm]

/-- Split on two-line support, using the line cardinality only in the supported case. -/
theorem main : H1 → H2 → type_of% @Green68.green_68.variants.blocking_set := by
  classical
  intro hTwo hOpen
  obtain ⟨p₀, hOpen⟩ := hOpen
  refine ⟨max p₀ 1000, ?_⟩
  intro p _ hp hB
  obtain ⟨B, hB⟩ := hB
  have hblock (W : Submodule (ZMod p) (Fin 3 → ZMod p)) (hW : Module.finrank (ZMod p) W = 2) :
      ∃ x ∈ B, x.submodule ≤ W := by
    have hn : {x ∈ B | x.submodule ≤ W}.Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (hB W hW).1
    exact hn
  have noFull (W : Submodule (ZMod p) (Fin 3 → ZMod p)) (hW : Module.finrank (ZMod p) W = 2)
      (hfull : ∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p), x.submodule ≤ W → x ∈ B) :
      False := by
    have hle : Set.ncard {x : Projectivization (ZMod p) (Fin 3 → ZMod p) | x.submodule ≤ W} ≤
        Set.ncard {x ∈ B | x.submodule ≤ W} := Set.ncard_le_ncard (fun x hx => ⟨hfull x hx, hx⟩)
    rw [line_ncard W hW] at hle
    have hup := (hB W hW).2
    have hp' := (le_max_right p₀ 1000).trans hp
    omega
  by_cases hcover : ∃ U V : Submodule (ZMod p) (Fin 3 → ZMod p),
      Module.finrank (ZMod p) U = 2 ∧ Module.finrank (ZMod p) V = 2 ∧
        ∀ x ∈ B, x.submodule ≤ U ∨ x.submodule ≤ V
  · obtain ⟨U, V, hU, hV, hcover⟩ := hcover
    exact (hTwo p B U V hU hV hcover hblock).elim (noFull U hU) (noFull V hV)
  · have hescape (U V : Submodule (ZMod p) (Fin 3 → ZMod p))
        (hU : Module.finrank (ZMod p) U = 2) (hV : Module.finrank (ZMod p) V = 2) :
        ∃ x ∈ B, ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
      by_contra h
      exact hcover ⟨U, V, hU, hV, fun x hx => by
        by_contra hn
        exact h ⟨x, hx, fun hu => hn (Or.inl hu), fun hv => hn (Or.inr hv)⟩⟩
    obtain ⟨W, hW, hmiss⟩ := hOpen p ((le_max_left p₀ 1000).trans hp) B hescape
      (fun W hW => (hB W hW).2)
    obtain ⟨x, hxB, hxW⟩ := hblock W hW
    exact hmiss x hxB hxW

end OMA.R_Green68_green_68_variants_blocking_set_R2
