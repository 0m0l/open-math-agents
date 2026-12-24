import OMAStatements.S_mo_65381
import Mathlib

open OMA.S_mo_65381
open Cardinal Set

namespace OMA.P_mo_65381

theorem big_impossible (k : Cardinal.{0}) (hk : ℵ₀ ≤ k) :
    ¬ HasAlmostDisjointFamily (Order.succ (Order.succ k)) k := by
  classical
  intro ⟨f, hf⟩
  let c := Order.succ k
  let d := Order.succ c
  obtain ⟨e⟩ := Cardinal.out_embedding.mp (show c ≤ d from (Order.lt_succ c).le)
  let A (p : c.out × c.out) : Set d.out :=
    if p.1 = p.2 then ∅ else {x | f (e p.1) x = f (e p.2) x}
  have hA (p) : (A p).Finite := by
    dsimp only [A]
    split_ifs with h
    · exact finite_empty
    · exact hf _ _ (fun eq => h (e.injective eq))
  have hcover : (⋃ p, A p) = (univ : Set d.out) := by
    apply eq_univ_of_forall
    intro x
    have hn : ¬ Function.Injective (fun i : c.out => f (e i) x) := by
      intro hi
      have h := Cardinal.mk_le_of_injective hi
      simp only [Cardinal.mk_out] at h
      exact (Order.lt_succ k).not_ge h
    unfold Function.Injective at hn
    push_neg at hn
    obtain ⟨i,j,he,hne⟩ := hn
    exact mem_iUnion.mpr ⟨(i,j), by simp [A, hne, he]⟩
  have hc : ℵ₀ ≤ c := hk.trans (Order.lt_succ k).le
  have hh : #(⋃ p, A p) ≤ c := calc
    _ ≤ Cardinal.sum (fun p => #(A p)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : c.out × c.out => ℵ₀) :=
      Cardinal.sum_le_sum _ _ (fun p => (Cardinal.lt_aleph0_iff_subtype_finite.mpr (hA p)).le)
    _ = c * c * ℵ₀ := by simp [Cardinal.sum_const', Cardinal.mk_prod]
    _ = c := by rw [Cardinal.mul_eq_self hc, Cardinal.mul_aleph0_eq hc]
  rw [hcover, Cardinal.mk_univ, Cardinal.mk_out] at hh
  exact (Order.lt_succ c).not_ge hh

theorem power_impossible (k l : Cardinal.{0}) (hk : ℵ₀ ≤ k) (hl : k ^ ℵ₀ < l) :
    ¬ HasAlmostDisjointFamily l k := by
  classical
  intro ⟨f, hf⟩
  have h : ℵ₀ ≤ l := hk.trans ((Cardinal.self_le_power k Cardinal.one_le_aleph0).trans hl.le)
  obtain ⟨e : ℕ ↪ l.out⟩ := (Cardinal.le_def ℕ l.out).mp (by simpa using h)
  have hi : Function.Injective (fun a : l.out => fun n : ℕ => f a (e n)) := by
    intro a b hab
    by_contra hne
    have hfin := (hf a b hne).preimage_embedding e
    apply Set.infinite_univ (α := ℕ)
    apply hfin.subset
    intro n _
    exact congrFun hab n
  have hh := Cardinal.mk_le_of_injective hi
  simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat, Cardinal.mk_out] at hh
  exact hl.not_ge hh

theorem countable_order_family {T : Type} [LinearOrder T] [WellFoundedLT T]
    (e : ∀ a : T, Iic a ↪ ℕ) :
    ∃ F : T → T → ℕ, ∀ a b, a ≠ b → {x | F a x = F b x}.Finite := by
  classical
  let inc (a : T) : Iio a ↪ Iic a :=
    ⟨fun b => ⟨b.1, b.2.le⟩, fun b c h => Subtype.ext (congrArg (fun z : Iic a => z.val) h)⟩
  let S (a : T) (n : ℕ) : Finset (Iio a) :=
    ((Set.finite_Iic n).preimage_embedding ((inc a).trans (e a))).toFinset
  let step (a : T) (p : ∀ b : T, b < a → T → ℕ) (x : T) : ℕ :=
    if h : x < a then
      (S a (e a ⟨x, h.le⟩)).sup (fun b => p b.1 b.2 x) + 1
    else e x ⟨a, le_of_not_gt h⟩
  let F : T → T → ℕ := WellFoundedLT.fix step
  have eqF (a x : T) : F a x = step a (fun b _ => F b) x := by
    exact congrFun (WellFoundedLT.fix_eq step a) x
  have H (a b : T) (hab : a < b) : {x | F a x = F b x}.Finite := by
    let B : Set (Iic b) := (e b) ⁻¹' Iio (e b ⟨a, hab.le⟩)
    have hB : B.Finite := (Set.finite_Iio _).preimage_embedding (e b)
    apply (hB.image Subtype.val).subset
    intro x hx
    change F a x = F b x at hx
    by_cases hxb : x < b
    · refine ⟨⟨x, hxb.le⟩, ?_, rfl⟩
      change e b ⟨x, hxb.le⟩ < e b ⟨a, hab.le⟩
      by_contra! hn
      have hm : (⟨a, hab⟩ : Iio b) ∈ S b (e b ⟨x, hxb.le⟩) := by
        simp only [S, Set.Finite.mem_toFinset]
        change e b ⟨a, hab.le⟩ ≤ e b ⟨x, hxb.le⟩
        exact hn
      have hle : F a x ≤ (S b (e b ⟨x, hxb.le⟩)).sup (fun i => F i.1 x) :=
        Finset.le_sup (f := fun i : Iio b => F i.1 x) hm
      rw [eqF b x] at hx
      simp only [step, dif_pos hxb] at hx
      omega
    · have hxa : ¬ x < a := fun h => hxb (h.trans hab)
      rw [eqF a x, eqF b x] at hx
      simp only [step, dif_neg hxb, dif_neg hxa] at hx
      exact (hab.ne (congrArg Subtype.val ((e x).injective hx))).elim
  refine ⟨F, fun a b hn => ?_⟩
  rcases lt_or_gt_of_ne hn with h | h
  · exact H a b h
  · simpa only [eq_comm] using H b a h

theorem last_case : HasAlmostDisjointFamily (Order.succ ℵ₀) ℵ₀ := by
  classical
  let c : Cardinal.{0} := Order.succ ℵ₀
  let T := c.ord.ToType
  have hT : #T = c := Cardinal.mk_ord_toType c
  have h (a : T) : #(Iic a) ≤ ℵ₀ := by
    apply Order.lt_succ_iff.mp
    have hh := Cardinal.mk_Iic_lt a (by rw [hT]; exact (Ordinal.type_toType _).symm)
      (by rw [hT]; exact (Order.lt_succ ℵ₀).le)
    rwa [hT] at hh
  let e (a : T) : Iic a ↪ ℕ := Classical.choice ((Cardinal.le_def _ _).mp (by simpa using h a))
  obtain ⟨F, hF⟩ := countable_order_family e
  obtain ⟨u : c.out ≃ T⟩ := Cardinal.eq.mp (show #c.out = #T by rw [Cardinal.mk_out, hT])
  obtain ⟨v : ℕ ≃ (ℵ₀ : Cardinal.{0}).out⟩ := Cardinal.eq.mp (show #ℕ = #(ℵ₀ : Cardinal.{0}).out by simp)
  refine ⟨fun a x => v (F (u a) (u x)), fun a b hab => ?_⟩
  have hf := (hF (u a) (u b) (fun h => hab (u.injective h))).preimage_embedding u.toEmbedding
  exact hf.subset (fun x hx => v.injective hx)

end OMA.P_mo_65381

open OMA.P_mo_65381

theorem OMA.solution : type_of% @OMA.S_mo_65381.main := by
  classical
  refine ⟨fun k => ⟨fun a _ => a, fun a b h => ?_⟩, ?_, big_impossible, power_impossible, last_case⟩
  · simp [h]
  · intro m l k h ⟨f, hf⟩
    obtain ⟨e⟩ := Cardinal.out_embedding.mp h
    exact ⟨fun a x => f (e a) (e x), fun a b h => (hf _ _ (fun eq => h (e.injective eq))).preimage_embedding e⟩
