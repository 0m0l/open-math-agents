import OMAStatements.S_mo_109386
import Mathlib

-- Credit: @xor2k (first proof using clopen indicator decompositions)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/344143
-- Credit: @a458312 (successive elimination by scalar multiples of the relations)

theorem OMA.solution : type_of% @OMA.S_mo_109386.main := by
  classical
  intro V W X Y Z L _ _ _ _ _ _ _ z ψ a m P ρ σ b hB hm sep ker im act fix equiv N
  let E := (LinearMap.proj (R := ℂ) (φ := fun _ : X => W) (0 : X)).comp P
  have ev (v) : E v = P v 0 := rfl
  have eq : N = LinearMap.ker E := by
    refine le_antisymm (sup_le ?_ (Submodule.span_le.mpr ?_)) ?_
    · rw [← ker]
      exact LinearMap.ker_le_ker_comp _ _
    · rintro _ ⟨y,v,rfl⟩
      simp [LinearMap.mem_ker, ev, act, (hm y).2]
    -- Remove a compact set of values without reintroducing any earlier ones.
    intro v hv
    have kill (K : Set X) (hc : IsCompact K) (hn : (0 : X) ∉ K) :
        ∀ u, ∃ w, u-w ∈ N ∧ ∀ t, t ∈ K ∨ P u t = 0 → P w t = 0 := by
      refine hc.induction_on (p := fun S => ∀ u, ∃ w, u-w ∈ N ∧
        ∀ t, t ∈ S ∨ P u t = 0 → P w t = 0) ?_ ?_ ?_ ?_
      · exact fun u => ⟨u, by simp, fun t h => h.resolve_left (by simp)⟩
      · intro S T h a u
        obtain ⟨w, hw, hw'⟩ := a u
        exact ⟨w, hw, fun t ht => hw' t (ht.imp_left (fun e => h e))⟩
      · intro S T p q u
        obtain ⟨w,hw,g⟩ := p u
        obtain ⟨s,hs,f⟩ := q w
        exact ⟨s, by simpa using N.add_mem hw hs, fun t h => f t (by
          change (t ∈ S ∨ t ∈ T) ∨ _ at h
          specialize g t
          tauto)⟩
      · intro x hx
        obtain ⟨y,hy⟩ := sep x (fun e => hn (e ▸ hx))
        have o := (hm y).1.isClopen_fiber (m y x)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (o.isOpen.mem_nhds (x := x) rfl), fun u =>
          ⟨u - (m y x - 1)⁻¹ • (a y u - u), ?_, fun t ht => ?_⟩⟩
        · rw [sub_sub_cancel]
          exact N.smul_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨y,u,by simp⟩))
        · rw [map_sub, map_smul, map_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, act]
          rcases ht with h|h
          · change m y t = m y x at h
            have hs : m y x • P u t - P u t = (m y x - 1) • P u t := by simp [sub_smul]
            rw [h, hs, inv_smul_smul₀ (sub_ne_zero.mpr hy), sub_self]
          · simp [h]
    have hc := ((im (P v)).mp ⟨v,rfl⟩).2
    obtain ⟨w,h,g⟩ := kill _ hc (by simpa [Function.mem_support] using
      (show P v 0 = 0 from hv)) v
    have hw : w ∈ N := by
      apply Submodule.mem_sup_left
      rw [← ker, LinearMap.mem_ker]
      exact funext fun t => g t (em' _)
    simpa using N.add_mem h hw
  have onto : Function.Surjective E := by
    obtain ⟨B,hc,ho,h⟩ := hB
    intro w
    obtain ⟨v,hv⟩ := (im (B.indicator fun _ => w)).mpr
      ⟨(LocallyConstant.indicator (LocallyConstant.const X w) ho).isLocallyConstant, by
        rw [Set.support_indicator]
        by_cases e : w = 0
        · simp [e]
        · simpa [Function.support_const e] using hc⟩
    exact ⟨v, by rw [ev, hv, Set.indicator_of_mem h]⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ eq).trans (E.quotKerEquivOfSurjective onto),
    fun _ => rfl, fun g v => ?_⟩
  change P (ρ g v) 0 = σ g (P v 0)
  rw [equiv, fix]
