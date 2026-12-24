import OMAStatements.S_mo_216170
import Mathlib

open Set
open scoped unitInterval Topology

namespace OMA.P216170
open OMA.S_mo_216170

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem cof_closed [T2Space X] {S : Set X} (h : IsCofibration S) : IsClosed S := by
  obtain ⟨r, h1, h2⟩ := h
  have e : S = {x | r ((1 : I), x) = ((1 : I), x)} := by
    ext x
    constructor
    · intro hx; exact h1 _ (Or.inr hx)
    · intro hx
      rcases h2 ((1 : I), x) with h | h
      · rw [hx] at h
        have := congrArg Subtype.val h
        simp at this
      · rw [hx] at h; exact h
  rw [e]
  exact isClosed_eq (r.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    (Continuous.prodMk continuous_const continuous_id)

theorem part_open {J : Type} (S : J → Set X) (hS : LocallyFinite S) (hu : ∀ x, ∃! j, x ∈ S j)
    (hc : ∀ j, IsClosed (S j)) (j : J) : IsOpen (S j) := by
  classical
  let T : J → Set X := fun k => if k = j then ∅ else S k
  have hT : LocallyFinite T := hS.subset (fun k => by by_cases h : k = j <;> simp [T, h])
  have hcl : IsClosed (⋃ k, T k) :=
    hT.isClosed_iUnion (fun k => by by_cases h : k = j <;> simp [T, h, hc k])
  have e : (S j)ᶜ = ⋃ k, T k := by
    ext x
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨k, hk, -⟩ := hu x
      have hkj : k ≠ j := fun e => hx (e ▸ hk)
      exact ⟨k, by simp [T, hkj, hk]⟩
    · rintro ⟨k, hk⟩ hx
      by_cases h : k = j
      · simp [T, h] at hk
      · simp only [T, h, if_false] at hk
        exact h ((hu x).unique hk hx)
  rw [← isClosed_compl_iff, e]
  exact hcl

theorem fib_glue {J : Type} (f : C(X, Y)) (S : J → Set X) (hu : ∀ x, ∃! j, x ∈ S j)
    (ho : ∀ j, IsOpen (S j)) (hf : ∀ j, IsFibration (restrictTo f (S j))) : IsFibration f := by
  intro Z _ u H hH
  choose idx hidx using fun x => (hu x).exists
  have key : ∀ j, ∃ L : C(I × {z : Z // u z ∈ S j}, S j),
      (∀ z, L (0, z) = ⟨u z.1, z.2⟩) ∧ ∀ p, f (L p) = H (p.1, p.2.1) := by
    intro j
    obtain ⟨L, h1, h2⟩ := hf j {z : Z // u z ∈ S j}
      ⟨fun z => ⟨u z.1, z.2⟩, (u.continuous.comp continuous_subtype_val).subtype_mk _⟩
      ⟨fun p => H (p.1, p.2.1), H.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
      (fun z => hH z.1)
    exact ⟨L, h1, h2⟩
  choose Lj hL0 hLH using key
  let Lf : I × Z → X := fun p => (Lj (idx (u p.2)) (p.1, ⟨p.2, hidx _⟩)).1
  have eqL : ∀ j p (h : u p.2 ∈ S j), Lf p = (Lj j (p.1, ⟨p.2, h⟩)).1 := by
    intro j p h
    have e : idx (u p.2) = j := (hu _).unique (hidx _) h
    have : ∀ k (hk : u p.2 ∈ S k), k = j →
        (Lj k (p.1, ⟨p.2, hk⟩)).1 = (Lj j (p.1, ⟨p.2, h⟩)).1 := by
      rintro k hk rfl; rfl
    exact this _ _ e
  have hcont : Continuous Lf := by
    rw [continuous_iff_continuousAt]
    intro p
    have hN : IsOpen {q : I × Z | u q.2 ∈ S (idx (u p.2))} :=
      (ho _).preimage (u.continuous.comp continuous_snd)
    have hpN : p ∈ {q : I × Z | u q.2 ∈ S (idx (u p.2))} := hidx _
    have hon : ContinuousOn Lf {q : I × Z | u q.2 ∈ S (idx (u p.2))} := by
      rw [continuousOn_iff_continuous_restrict]
      show Continuous (fun q : ↥{q : I × Z | u q.2 ∈ S (idx (u p.2))} => Lf q.1)
      have e : ∀ q : ↥{q : I × Z | u q.2 ∈ S (idx (u p.2))},
          Lf q.1 = (Lj (idx (u p.2)) (q.1.1, ⟨q.1.2, q.2⟩)).1 := fun q => eqL _ q.1 q.2
      refine (continuous_congr e).mpr ?_
      exact continuous_subtype_val.comp ((Lj _).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
    exact hon.continuousAt (hN.mem_nhds hpN)
  refine ⟨⟨Lf, hcont⟩, fun z => ?_, fun p => ?_⟩
  · show Lf (0, z) = u z
    rw [eqL _ (0, z) (hidx _), hL0]
  · show f (Lf p) = H p
    rw [eqL _ p (hidx _)]
    exact hLH _ _

/-- `τ a t = a + t - a t`, a path from `a` to `1`. -/
def tau (a t : I) : I :=
  ⟨a + t - a * t, by
    constructor
    · nlinarith [a.2.1, a.2.2, t.2.1, t.2.2]
    · nlinarith [a.2.1, a.2.2, t.2.1, t.2.2]⟩

theorem tau_cont : Continuous (fun p : I × I => tau p.1 p.2) := by
  unfold tau
  fun_prop

theorem tau_zero (a : I) : tau a 0 = a := by ext; simp [tau]
theorem tau_one (a : I) : tau a 1 = 1 := by ext; simp [tau]
theorem tau_one_left (t : I) : tau 1 t = 1 := by ext; simp [tau]
theorem tau_zero_left (t : I) : tau 0 t = t := by ext; simp [tau]

end OMA.P216170

open OMA.S_mo_216170 OMA.P216170 in
theorem OMA.solution : type_of% @OMA.S_mo_216170.main := by
  intro X Y J _ _ _ f S hS hu hcof hfib y
  have hopen := part_open S hS hu (fun j => cof_closed (hcof j))
  have hF : IsFibration f := fib_glue f S hu hopen hfib
  obtain ⟨L, hL0, hLH⟩ := hF (HomotopyFiber f y)
    ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
    ⟨fun p => p.2.1.2 p.1, continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)⟩
    (fun z => z.2.1)
  have hLH' : ∀ s z, f (L (s, z)) = z.1.2 s := fun s z => hLH (s, z)
  have hL0' : ∀ z, L (0, z) = z.1.1 := fun z => hL0 z
  have hr : ∀ z : HomotopyFiber f y, f (L (1, z)) = y := fun z => by rw [hLH']; exact z.2.2
  let r : C(HomotopyFiber f y, Fiber f y) :=
    ⟨fun z => ⟨L (1, z), hr z⟩,
      (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hr⟩
  refine ⟨r, ?_, ?_⟩
  · -- fiber side
    let c := comparison f y
    refine ⟨⟨⟨fun p => ⟨L (σ p.1, c p.2), by rw [hLH']; rfl⟩, ?_⟩, ?_, ?_⟩⟩
    · exact (L.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (c.continuous.comp continuous_snd))).subtype_mk _
    · intro x
      apply Subtype.ext
      show L (σ 0, c x) = L (1, c x)
      rw [unitInterval.symm_zero]
    · intro x
      apply Subtype.ext
      simp only [ContinuousMap.coe_mk, unitInterval.symm_one, ContinuousMap.id_apply]
      exact hL0' _
  · -- homotopy fiber side
    let Φ : C((I × HomotopyFiber f y) × I, Y) :=
      ⟨fun q => q.1.2.1.2 (tau (σ q.1.1) q.2), continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          (tau_cont.comp ((unitInterval.continuous_symm.comp
            (continuous_fst.comp continuous_fst)).prodMk continuous_snd)))⟩
    refine ⟨⟨⟨fun p => ⟨(L (σ p.1, p.2), Φ.curry p), ?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · show p.2.1.2 (tau (σ p.1) 0) = f (L (σ p.1, p.2))
      rw [tau_zero, hLH']
    · show p.2.1.2 (tau (σ p.1) 1) = y
      rw [tau_one]; exact p.2.2.2
    · exact ((L.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)).prodMk Φ.curry.continuous).subtype_mk _
    · intro z
      apply Subtype.ext
      apply Prod.ext
      · simp [r, comparison]
      · ext t
        show z.1.2 (tau (σ 0) t) = y
        rw [unitInterval.symm_zero, tau_one_left]; exact z.2.2
    · intro z
      apply Subtype.ext
      apply Prod.ext
      · show L (σ 1, z) = z.1.1
        rw [unitInterval.symm_one]; exact hL0' z
      · ext t
        show z.1.2 (tau (σ 1) t) = z.1.2 t
        rw [unitInterval.symm_one, tau_zero_left]
