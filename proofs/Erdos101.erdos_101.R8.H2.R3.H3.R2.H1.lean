import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3_H3_R2
import Mathlib

/-! We formalize the random four-coloring argument described in @zazesty's
reduction. Of all colorings, exactly 4! / 4^4 are rainbow on a fixed four-point
set. Counting pairs of a coloring and a rainbow incidence proves the bound. -/

namespace FourColorIncidences
open scoped Classical Finset
open EuclideanGeometry

private def Rainbow {α : Type*} (q : α → Prop) (c : α → Fin 4) : Prop :=
  Function.Bijective (fun x : Subtype q => c x.val)

private noncomputable def joinColor {α : Type*} (q : α → Prop)
    (e : Subtype q ≃ Fin 4) (f : {x // ¬ q x} → Fin 4) (x : α) : Fin 4 :=
  if h : q x then e ⟨x, h⟩ else f ⟨x, h⟩

private noncomputable def rainbowEquiv {α : Type*} (q : α → Prop) :
    {c : α → Fin 4 // Rainbow q c} ≃ ((Subtype q ≃ Fin 4) × ({x // ¬ q x} → Fin 4)) where
  toFun c := (Equiv.ofBijective _ c.property, fun x => c.val x.val)
  invFun v := ⟨joinColor q v.1 v.2, by
    change Function.Bijective (fun x : Subtype q => joinColor q v.1 v.2 x.val)
    have he : (fun x : Subtype q => joinColor q v.1 v.2 x.val) = v.1 := by
      funext x
      simp [joinColor, x.property]
    rw [he]
    exact v.1.bijective⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    by_cases h : q x <;> simp [joinColor, h] <;> rfl
  right_inv v := by
    apply Prod.ext
    · apply Equiv.ext
      intro x
      simp [joinColor, x.property, Equiv.ofBijective_apply]
    · funext x
      simp [joinColor, x.property]

private theorem rainbowCount {α : Type*} [Fintype α] (q : α → Prop)
    (hq : Fintype.card (Subtype q) = 4) :
    32 * (Finset.univ.filter (Rainbow q)).card = 3 * Fintype.card (α → Fin 4) := by
  classical
  have le4 : 4 ≤ Fintype.card α := hq ▸ Fintype.card_subtype_le q
  have hp : (4 : ℕ) ^ Fintype.card α = 4 ^ (Fintype.card α - 4) * 4 ^ 4 := by
    rw [← pow_add, Nat.sub_add_cancel le4]
  let e : Subtype q ≃ Fin 4 := Fintype.equivFinOfCardEq hq
  rw [← Fintype.card_subtype, Fintype.card_congr (rainbowEquiv q), Fintype.card_prod,
    Fintype.card_equiv e, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_subtype_compl, hq, Fintype.card_fin, hp]
  norm_num [Nat.factorial]
  ring

private theorem averageColor {α β : Type*} [Fintype α] (U : Finset β)
    (q : β → α → Prop) (h4 : ∀ u ∈ U, Fintype.card (Subtype (q u)) = 4) :
    ∃ c : α → Fin 4, 3 * U.card ≤ 32 * (U.filter (fun u => Rainbow (q u) c)).card := by
  classical
  let total (c : α → Fin 4) := (U.filter (fun u => Rainbow (q u) c)).card
  let freq (u : β) := (Finset.univ.filter (Rainbow (q u))).card
  have swap : (∑ c, total c) = ∑ u ∈ U, freq u := by
    simp only [total, freq, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have identity : (∑ c, 32 * total c) = ∑ _c : α → Fin 4, 3 * U.card := by
    calc
      (∑ c, 32 * total c) = 32 * ∑ c, total c := by rw [Finset.mul_sum]
      _ = 32 * ∑ u ∈ U, freq u := by rw [swap]
      _ = ∑ u ∈ U, 32 * freq u := by rw [Finset.mul_sum]
      _ = ∑ _u ∈ U, 3 * Fintype.card (α → Fin 4) :=
        Finset.sum_congr rfl fun u hu => rainbowCount (q u) (h4 u hu)
      _ = ∑ _c : α → Fin 4, 3 * U.card := by simp [Nat.mul_comm, Nat.mul_assoc]
  by_contra! h
  have strict : (∑ c, 32 * total c) < ∑ _c : α → Fin 4, 3 * U.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => h c
  rw [identity] at strict
  exact (lt_irrefl _ strict)

theorem extraction : OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R2.H1 := by
  classical
  intro P U hU
  let inc (u p : ℝ²) : Prop := p 0 * u 0 + p 1 * u 1 = 1
  let q (u : ℝ²) (x : P) := inc u x.val
  have h4 (u : ℝ²) (hu : u ∈ U) : Fintype.card (Subtype (q u)) = 4 := by
    let e : Subtype (q u) ≃ ↥(P.filter (inc u)) := {
      toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
        (Finset.mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans ((Fintype.card_coe _).trans (hU u hu))
  obtain ⟨c, hc⟩ := averageColor U q h4
  let paint (p : ℝ²) : Fin 4 := if h : p ∈ P then c ⟨p,h⟩ else 0
  let part (j : Fin 4) := P.filter (fun p => paint p = j)
  let good := U.filter (fun u => Rainbow (q u) c)
  have sub (j : Fin 4) : part j ⊆ P := Finset.filter_subset _ _
  have dj {a b : Fin 4} (hab : a ≠ b) : Disjoint (part a) (part b) := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
  have one (u : ℝ²) (hu : u ∈ good) (j : Fin 4) : ((part j).filter (inc u)).card = 1 := by
    have hb : Rainbow (q u) c := (Finset.mem_filter.mp hu).2
    obtain ⟨x, hx⟩ := hb.2 j
    apply Finset.card_eq_one.mpr
    refine ⟨x.val.val, ?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨hpart, hq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpP, hpcol⟩ := Finset.mem_filter.mp hpart
      let y : Subtype (q u) := ⟨⟨p, hpP⟩, hq⟩
      have hy : c y.val = j := by simpa [paint, y, hpP] using hpcol
      exact Finset.mem_singleton.mpr (congrArg (fun z : Subtype (q u) => z.val.val)
        (hb.1 (show c y.val = c x.val from hy.trans hx.symm)))
    · intro hp
      have he := Finset.mem_singleton.mp hp
      subst p
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨x.val.property,
        by simpa [paint, x.val.property] using hx⟩, x.property⟩
  have hr : (3 : ℝ) * U.card ≤ 32 * good.card := by exact_mod_cast hc
  refine ⟨part 0, part 1, part 2, part 3, good, sub _, sub _, sub _, sub _,
    Finset.filter_subset _ _, dj (by decide), dj (by decide), dj (by decide), dj (by decide),
    dj (by decide), dj (by decide), by linarith, ?_⟩
  exact fun u hu => ⟨one u hu 0, one u hu 1, one u hu 2, one u hu 3⟩

end FourColorIncidences

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R2.H1 :=
  FourColorIncidences.extraction
