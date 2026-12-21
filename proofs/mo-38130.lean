import OMAStatements.S_mo_38130
import Mathlib

-- Problem: mo-38130
-- Upstream: https://mathoverflow.net/questions/38130
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_38130
open OMA.S_mo_38130
variable {R : Type*} [CommRing R] {n : ℕ}

lemma grow (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) :
    ∃ f : Space R k →ₗ[R] M, LinearMap.range f = ⊤ ∨ k ≤ Order.height (LinearMap.range f) := by
  induction k with
  | zero => exact ⟨0, Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ : ∃ x : M, LinearMap.range f = ⊤ ∨ x ∉ LinearMap.range f := by
      by_cases h : LinearMap.range f = ⊤
      · exact ⟨0, .inl h⟩
      · rw [Submodule.eq_top_iff'] at h
        push Not at h
        exact h.imp fun _ a => .inr a
    let g : Space R (k+1) →ₗ[R] M :=
      { toFun := fun v => v 0 • x + f (fun i => v i.succ)
        map_add' := by
          intro v w
          simp only [Pi.add_apply, add_smul]
          rw [show (fun i : Fin k => v i.succ + w i.succ) =
            (fun i : Fin k => v i.succ) + (fun i : Fin k => w i.succ) from rfl, map_add]
          abel
        map_smul' := by
          intro c v
          change (c * v 0) • x + f (c • (fun i : Fin k => v i.succ)) = c • _
          rw [mul_smul, map_smul, smul_add] }
    have hle : LinearMap.range f ≤ LinearMap.range g := by
      rintro _ ⟨v, rfl⟩
      exact ⟨Fin.cons (0 : R) v, by simp [g]⟩
    refine ⟨g, ?_⟩
    by_cases h : LinearMap.range f = ⊤
    · exact .inl (top_unique (h ▸ hle : ⊤ ≤ LinearMap.range g))
    have hlt : LinearMap.range f < LinearMap.range g := by
      refine lt_of_le_not_ge hle fun a => hx.resolve_left h (a ?_)
      exact ⟨Fin.cons (1 : R) (0 : Space R k), by simp [g]; exact f.map_zero⟩
    right
    rw [Nat.cast_succ]
    exact (add_le_add_left (hf.resolve_left h) _).trans (Order.height_add_one_le hlt)

noncomputable def drop (P : Submodule R (Space R n)) :
    ((Space R n × Space R n) ⧸ stable P) ≃ₗ[R] (Space R n ⧸ P) := by
  let f := P.mkQ.comp (LinearMap.fst R (Space R n) (Space R n))
  have hk : stable P = LinearMap.ker f := by
    ext z
    simp [stable, f, Submodule.Quotient.mk_eq_zero]
  refine (Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective ?_)
  intro y
  obtain ⟨x, rfl⟩ := P.mkQ_surjective y
  exact ⟨(x,0), rfl⟩

lemma liftIso (P Q : Submodule R (Space R n)) (e : (Space R n ⧸ P) ≃ₗ[R] (Space R n ⧸ Q)) :
    ∃ (A B : Space R n →ₗ[R] Space R n)
      (g : (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n)),
      (stable P).map g.toLinearMap = stable Q ∧
      ∀ x y, g (x,y) = (A (x - B y) + y, x - B y) ∧
        Q.mkQ (g (x,y)).1 = e (P.mkQ x) := by
  obtain ⟨A, ha⟩ := Module.projective_lifting_property Q.mkQ
    (e.toLinearMap.comp P.mkQ) Q.mkQ_surjective
  obtain ⟨B, hb⟩ := Module.projective_lifting_property P.mkQ
    (e.symm.toLinearMap.comp Q.mkQ) P.mkQ_surjective
  have a (x) : Q.mkQ (A x) = e (P.mkQ x) := DFunLike.congr_fun ha x
  have b (x) : P.mkQ (B x) = e.symm (Q.mkQ x) := DFunLike.congr_fun hb x
  let s := LinearMap.snd R (Space R n) (Space R n)
  let t := LinearMap.fst R (Space R n) (Space R n) - B.comp s
  let g : (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n) :=
    { (A.comp t + s).prod t with
      invFun := fun z => (z.2 + B (z.1 - A z.2), z.1 - A z.2)
      left_inv := by
        rintro ⟨x,y⟩
        simp [s,t]
      right_inv := by
        rintro ⟨x,y⟩
        simp [s,t] }
  have eq (z : Space R n × Space R n) : Q.mkQ (g z).1 = e (P.mkQ z.1) := by
    change Q.mkQ (A (z.1 - B z.2) + z.2) = _
    rw [map_add, a, map_sub, b, map_sub, e.apply_symm_apply, sub_add_cancel]
  refine ⟨A, B, g, ?_, fun x y => ⟨rfl, eq (x,y)⟩⟩
  have mem (z) : g z ∈ stable Q ↔ z ∈ stable P := by
    change ((g z).1 ∈ Q ∧ (g z).2 ∈ (⊤ : Submodule R _)) ↔
      (z.1 ∈ P ∧ z.2 ∈ (⊤ : Submodule R _))
    simp only [Submodule.mem_top, and_true]
    simp only [← Submodule.Quotient.mk_eq_zero]
    change Q.mkQ (g z).1 = 0 ↔ P.mkQ z.1 = 0
    rw [eq, map_eq_zero_iff e e.injective]
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (mem z).mpr hz
  · intro hw
    obtain ⟨z,rfl⟩ := g.surjective w
    exact ⟨z, (mem z).mp hw, rfl⟩

end OMA.Aux_mo_38130

open OMA.Aux_mo_38130 OMA.S_mo_38130

theorem OMA.solution : type_of% @OMA.S_mo_38130.main := by
  intro R _ n
  refine ⟨?_, ?_, liftIso⟩
  · intro M _ _
    constructor
    · intro h
      obtain ⟨f, hf⟩ := grow R M n
      have ht : LinearMap.range f = ⊤ := by
        by_contra hn
        rw [Module.length_eq_height] at h
        have lt := Order.height_strictMono (lt_top_iff_ne_top.mpr hn)
          ((Order.height_mono le_top).trans_lt (lt_of_eq_of_lt h (ENat.natCast_lt_top n)))
        exact (lt_irrefl (n : ℕ∞)) ((hf.resolve_left hn).trans_lt (lt.trans_eq h))
      let e := f.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp ht)
      exact ⟨LinearMap.ker f, e.length_eq.trans h, ⟨e⟩⟩
    · rintro ⟨P,h,⟨e⟩⟩
      exact e.length_eq.symm.trans h
  · intro P Q
    constructor
    · rintro ⟨e⟩
      obtain ⟨_,_,g,h,_⟩ := liftIso P Q e
      exact ⟨g,h⟩
    · rintro ⟨g,h⟩
      exact ⟨(drop P).symm.trans ((Submodule.Quotient.equiv _ _ g h).trans (drop Q))⟩
