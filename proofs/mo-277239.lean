import OMAStatements.S_mo_277239

open OMA.S_mo_277239
open Set ContinuousMap unitInterval

namespace OMA.P_mo_277239

lemma rel_refl (x : P) : P.le x x := Or.inl rfl

lemma rel_trans {x y z : P} (h : P.le x y) (k : P.le y z) : P.le x z := by
  rcases h with rfl | h | h
  · exact k
  · rcases k with rfl | k | k
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl ⟨h.1, k.2⟩)
    · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
  · rcases k with rfl | k | k
    · exact Or.inr (Or.inr h)
    · exact False.elim (by omega)
    · exact Or.inr (Or.inr ⟨h.1, k.2⟩)

lemma spec_iff (x y : P) : Specializes y x ↔ P.le x y := by
  rw [specializes_iff_forall_open]
  constructor
  · intro h
    have ho : IsOpen {z : P | P.le x z} := by
      change ∀ a ∈ {z : P | P.le x z}, ∀ b, P.le a b → b ∈ {z : P | P.le x z}
      intro a ha b hb
      exact rel_trans ha hb
    exact h _ ho (rel_refl x)
  · intro h U ho hx
    exact ho x hx y h

def clamp : P → P
  | .p0 => .p2
  | .p1 => .p2
  | x => x

lemma clamp_rel (x y : P) (h : P.le x y) : P.le (clamp x) (clamp y) := by
  cases x <;> cases y <;> simp_all [clamp, P.le, P.rank]

lemma clamp_cont : Continuous clamp := by
  apply continuous_def.mpr
  intro U ho
  change ∀ x ∈ clamp ⁻¹' U, ∀ y, P.le x y → y ∈ clamp ⁻¹' U
  intro x hx y h
  exact ho (clamp x) hx (clamp y) (clamp_rel x y h)

lemma homotopic_up {f g : C(P, P)} (hg : ∀ x, P.le (f x) (g x)) :
    Homotopic f g := by
  classical
  refine ⟨{ toFun := fun p => if p.1 = 0 then f p.2 else g p.2
            continuous_toFun := ?_
            map_zero_left := by intro x; simp
            map_one_left := by
              intro x
              have hn : (1 : I) ≠ 0 := by
                intro h
                have k := congrArg Subtype.val h
                norm_num at k
              simp [hn] }⟩
  apply continuous_def.mpr
  intro U ho
  have hE : (fun p : I × P => if p.1 = 0 then f p.2 else g p.2) ⁻¹' U =
      (fun p : I × P => f p.2) ⁻¹' U ∪
        ({p : I × P | p.1 ≠ 0} ∩ (fun p : I × P => g p.2) ⁻¹' U) := by
    ext p
    change (if p.1 = 0 then f p.2 else g p.2) ∈ U ↔
      f p.2 ∈ U ∨ (p.1 ≠ 0 ∧ g p.2 ∈ U)
    by_cases h : p.1 = 0
    · simp [h]
    · rw [if_neg h]
      exact ⟨fun k => Or.inr ⟨h, k⟩,
        fun k => k.elim (fun hf => ho (f p.2) hf (g p.2) (hg p.2)) And.right⟩
  rw [hE]
  exact (ho.preimage (f.continuous.comp continuous_snd)).union
    ((isOpen_ne.preimage continuous_fst).inter (ho.preimage (g.continuous.comp continuous_snd)))

lemma contract : ContractibleSpace P := by
  apply (contractible_iff_id_nullhomotopic P).mpr
  let c : C(P, P) := ⟨clamp, clamp_cont⟩
  have h₁ : Homotopic (ContinuousMap.id P) c := by
    apply homotopic_up
    intro x
    change P.le x (clamp x)
    cases x <;> simp [clamp, P.le, P.rank]
  have h₂ : Homotopic (ContinuousMap.const P P.p2) c := by
    apply homotopic_up
    intro x
    change P.le P.p2 (clamp x)
    cases x <;> simp [clamp, P.le, P.rank]
  exact ⟨P.p2, h₁.trans h₂.symm⟩

lemma no_unit (m : P → P → P) (hm : Continuous (fun p : P × P => m p.1 p.2))
    (e : P) (he : ∀ x : P, m e x = x ∧ m x e = x) : False := by
  have mono : ∀ {a b c d : P}, P.le a b → P.le c d → P.le (m a c) (m b d) := by
    intro a b c d h k
    exact (spec_iff _ _).mp (((spec_iff _ _).mpr h).prod ((spec_iff _ _).mpr k) |>.map hm)
  have low (h0 : P.le P.p0 e) (h1 : P.le P.p1 e) : False := by
    have h := mono (rel_refl P.p0) h1
    have k := mono h0 (rel_refl P.p1)
    rw [(he P.p0).2] at h
    rw [(he P.p1).1] at k
    generalize m P.p0 P.p1 = w at h k
    cases w <;> simp [P.le, P.rank] at h k
  have high (h3 : P.le e P.p3) (h4 : P.le e P.p4) : False := by
    have h := mono (rel_refl P.p3) h4
    have k := mono h3 (rel_refl P.p4)
    rw [(he P.p3).2] at h
    rw [(he P.p4).1] at k
    generalize m P.p3 P.p4 = w at h k
    cases w <;> simp [P.le, P.rank] at h k
  cases e
  · exact high (by simp [P.le, P.rank]) (by simp [P.le, P.rank])
  · exact high (by simp [P.le, P.rank]) (by simp [P.le, P.rank])
  · exact low (by simp [P.le, P.rank]) (by simp [P.le, P.rank])
  · exact low (by simp [P.le, P.rank]) (by simp [P.le, P.rank])
  · exact low (by simp [P.le, P.rank]) (by simp [P.le, P.rank])

end OMA.P_mo_277239

theorem OMA.solution : type_of% @OMA.S_mo_277239.main := by
  exact ⟨OMA.P_mo_277239.contract, OMA.P_mo_277239.no_unit⟩
