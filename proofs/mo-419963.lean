import OMAStatements.S_mo_419963
import Mathlib

/-!
`U` is the set of `x` with `x.fst = 0` and `x.snd.2 = 0`, and `V` the set of `x` with
`x.fst = 0` and `x.snd.1 = 0`. A nonzero element of an ideal inside `U` is `inr (c, 0)` with
`c ≠ 0`, and `inl c⁻¹` times it is `u`, so `U` is an atom; likewise for `V`; the two meet in `0`.
If `e` is idempotent with `(· * e) '' (U ⊔ V) = U`, then `v * e ∈ U` forces `e.fst = 0`, then
idempotence forces `e.snd = 0`, so `e = 0`, and `u` is not of the form `y * e`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  have memU : ∀ x : OMA.S_mo_419963.A k,
      x ∈ OMA.S_mo_419963.U k ↔ x.fst = 0 ∧ x.snd.2 = 0 := by
    intro x
    rw [OMA.S_mo_419963.U, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      simp [OMA.S_mo_419963.u]
    · rintro ⟨h1, h2⟩
      refine ⟨TrivSqZeroExt.inl x.snd.1, ?_⟩
      ext
      · simp [OMA.S_mo_419963.u, h1]
      · simp [OMA.S_mo_419963.u]
      · simp [OMA.S_mo_419963.u, h2]
  have memV : ∀ x : OMA.S_mo_419963.A k,
      x ∈ OMA.S_mo_419963.V k ↔ x.fst = 0 ∧ x.snd.1 = 0 := by
    intro x
    rw [OMA.S_mo_419963.V, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      simp [OMA.S_mo_419963.v]
    · rintro ⟨h1, h2⟩
      refine ⟨TrivSqZeroExt.inl x.snd.2, ?_⟩
      ext
      · simp [OMA.S_mo_419963.v, h1]
      · simp [OMA.S_mo_419963.v, h2]
      · simp [OMA.S_mo_419963.v]
  have huU : OMA.S_mo_419963.u k ∈ OMA.S_mo_419963.U k := by
    rw [memU]
    simp [OMA.S_mo_419963.u]
  have hvV : OMA.S_mo_419963.v k ∈ OMA.S_mo_419963.V k := by
    rw [memV]
    simp [OMA.S_mo_419963.v]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    rw [h, Ideal.mem_bot] at huU
    have h2 := congrArg (fun z : OMA.S_mo_419963.A k => z.snd.1) huU
    simp [OMA.S_mo_419963.u] at h2
  · intro I hI
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).1 hne
    have hxU := (memU x).1 (hI.le hx)
    have hc : x.snd.1 ≠ 0 := by
      intro h
      exact hx0 (TrivSqZeroExt.ext hxU.1 (Prod.ext h hxU.2))
    have hu : TrivSqZeroExt.inl (x.snd.1)⁻¹ * x = OMA.S_mo_419963.u k := by
      ext
      · simp [OMA.S_mo_419963.u, hxU.1]
      · simp [OMA.S_mo_419963.u, hc]
      · simp [OMA.S_mo_419963.u, hxU.2]
    have huI : OMA.S_mo_419963.u k ∈ I := hu ▸ I.mul_mem_left _ hx
    have hle : OMA.S_mo_419963.U k ≤ I := by
      rw [OMA.S_mo_419963.U, Ideal.span_singleton_le_iff_mem]
      exact huI
    exact lt_irrefl _ (hI.trans_le hle)
  · intro h
    rw [h, Ideal.mem_bot] at hvV
    have h2 := congrArg (fun z : OMA.S_mo_419963.A k => z.snd.2) hvV
    simp [OMA.S_mo_419963.v] at h2
  · intro I hI
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).1 hne
    have hxV := (memV x).1 (hI.le hx)
    have hc : x.snd.2 ≠ 0 := by
      intro h
      exact hx0 (TrivSqZeroExt.ext hxV.1 (Prod.ext hxV.2 h))
    have hv : TrivSqZeroExt.inl (x.snd.2)⁻¹ * x = OMA.S_mo_419963.v k := by
      ext
      · simp [OMA.S_mo_419963.v, hxV.1]
      · simp [OMA.S_mo_419963.v, hxV.2]
      · simp [OMA.S_mo_419963.v, hc]
    have hvI : OMA.S_mo_419963.v k ∈ I := hv ▸ I.mul_mem_left _ hx
    have hle : OMA.S_mo_419963.V k ≤ I := by
      rw [OMA.S_mo_419963.V, Ideal.span_singleton_le_iff_mem]
      exact hvI
    exact lt_irrefl _ (hI.trans_le hle)
  · rw [Submodule.disjoint_def]
    intro x hxU hxV
    rw [memU] at hxU
    rw [memV] at hxV
    exact TrivSqZeroExt.ext hxU.1 (Prod.ext hxV.2 hxU.2)
  · rintro ⟨e, he, h⟩
    have hv' : OMA.S_mo_419963.v k * e ∈ (OMA.S_mo_419963.U k : Set (OMA.S_mo_419963.A k)) := by
      rw [← h]
      exact ⟨OMA.S_mo_419963.v k, (le_sup_right : OMA.S_mo_419963.V k ≤ _) hvV, rfl⟩
    have ha : e.fst = 0 := by
      have h2 := ((memU _).1 hv').2
      simpa [OMA.S_mo_419963.v] using h2
    have hm : e.snd = 0 := by
      rw [← he.eq, TrivSqZeroExt.snd_mul, ha]
      simp
    have hu' : OMA.S_mo_419963.u k ∈ (fun x : OMA.S_mo_419963.A k => x * e) ''
        ((OMA.S_mo_419963.U k ⊔ OMA.S_mo_419963.V k : Ideal (OMA.S_mo_419963.A k)) :
          Set (OMA.S_mo_419963.A k)) := by
      rw [h]
      exact huU
    obtain ⟨y, _, hy⟩ := hu'
    have h3 := congrArg (fun z : OMA.S_mo_419963.A k => z.snd.1) hy
    simp [OMA.S_mo_419963.u, hm, ha] at h3
