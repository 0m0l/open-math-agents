import OMAStatements.S_mo_338103

open OMA.S_mo_338103

namespace OMA.P_mo_338103

lemma pathProjective_proof : PathProjective := by
  refine ⟨by simp [A, a], by simp [B, b], by simp [A, B, a, b], by simp [A, b], ?_⟩
  intro V W _ _ _ _ f g u v fu gv fv
  let h1 : ℂ × ℂ →ₗ[ℂ] V :=
    { toFun := fun x => x.1 • u + x.2 • v
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul] }
  let h2 : ℂ →ₗ[ℂ] W :=
    { toFun := fun c => c • f v
      map_add' := fun x y => add_smul x y (f v)
      map_smul' := fun c x => by simp [smul_smul] }
  refine ⟨(h1, h2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [h1, a]
  · simp [h1, b]
  · intro x
    simp [h1, h2, A, fu]
  · intro x
    simp [h1, h2, B, gv, fv]
  · intro ⟨k1, k2⟩ ⟨ha, hb, hf, hg⟩
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      have hx : x = x.1 • a + x.2 • b := by ext <;> simp [a, b]
      calc k1 x = k1 (x.1 • a + x.2 • b) := by rw [← hx]
        _ = x.1 • k1 a + x.2 • k1 b := by simp [map_add, map_smul]
        _ = h1 x := by simp [h1, ha, hb]
    · apply LinearMap.ext
      intro c
      have := hf (0, c)
      have hc : (0, c) = c • b := by ext <;> simp [b]
      have hk : k1 (0, c) = c • v := by rw [hc, map_smul, hb]
      simp only [A, LinearMap.coe_snd] at this
      simp only [h2, LinearMap.coe_mk, AddHom.coe_mk, ← this, hk, map_smul]

lemma cover_proof (t : ℂ) : Cover t := by
  refine ⟨by simp [row, A, B, a], by simp [row, A, B, b], ?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨(y, 0), by simp [row, A, B]⟩
  · intro x y hxy
    have h2 := congrArg Prod.snd hxy
    simpa [col] using h2
  · intro x
    constructor
    · intro hx
      refine ⟨x.2, ?_⟩
      ext
      · simp [col]
        simp [row, A, B] at hx
        exact (eq_neg_of_add_eq_zero_left hx).symm
      · simp [col]
    · rintro ⟨z, rfl⟩
      simp [row, col, A, B]
  · intro z
    simp [A, B, col]

lemma thinHom_proof (s t : ℂ) (h j : ℂ →ₗ[ℂ] ℂ) (ht : ThinHom s t h j) :
    (h = 0 ∧ j = 0) ∨ (s = t ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, h x = x * c ∧ j x = x * c) := by
  rcases ht with ⟨h1, h2⟩
  have hx : ∀ x : ℂ, h x = x * h 1 := fun x => by
    have := h.map_smul x 1
    simpa [smul_eq_mul] using this
  by_cases hc : h 1 = 0
  · left
    constructor
    · apply LinearMap.ext
      intro x
      simp [hx x, hc]
    · apply LinearMap.ext
      intro x
      simp [h1 x, hx x, hc]
  · right
    refine ⟨?_, h 1, hc, fun x => ⟨hx x, by rw [h1 x, hx x]⟩⟩
    have := h2 1
    rw [mul_one, h1 s, hx s] at this
    exact mul_right_cancel₀ hc this

lemma step_starts {X Y : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    (s : Step X Y) {n : ℕ} (hX : Starts X n) : Starts Y (n + 1) := by
  letI := s.addP
  have hP : ∀ k, k < n → Subsingleton (s.P k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      haveI := hX 0 hk
      refine ⟨fun p q => ?_⟩
      have hp : p = 0 := s.first p (Subsingleton.elim _ _)
      have hq : q = 0 := s.first q (Subsingleton.elim _ _)
      rw [hp, hq]
    | succ k ih =>
      intro hk
      haveI := ih (Nat.lt_of_succ_lt hk)
      haveI := hX (k + 1) hk
      refine ⟨fun p q => ?_⟩
      have hzero : ∀ r : s.P (k + 1), r = 0 := by
        intro r
        obtain ⟨u, v, hr⟩ := s.radical k r (Subsingleton.elim _ _)
        rw [hr, Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]
      rw [hzero p, hzero q]
  intro i hi
  cases i with
  | zero =>
    refine ⟨fun x y => s.inj 0 ?_⟩
    have hx : s.inc 0 x = 0 := s.first _ (s.zero 0 x)
    have hy : s.inc 0 y = 0 := s.first _ (s.zero 0 y)
    rw [hx, hy]
  | succ k =>
    haveI := hP k (Nat.lt_of_succ_lt_succ hi)
    refine ⟨fun x y => s.inj (k + 1) ?_⟩
    have hzero : ∀ r : Y (k + 1), s.inc (k + 1) r = 0 := by
      intro r
      obtain ⟨u, v, hr⟩ := s.radical k (s.inc (k + 1) r) (s.zero (k + 1) r)
      rw [hr, Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]
    rw [hzero x, hzero y]

end OMA.P_mo_338103

theorem OMA.solution : type_of% @OMA.S_mo_338103.main := by
  refine ⟨OMA.P_mo_338103.pathProjective_proof, ?_, OMA.P_mo_338103.thinHom_proof, ?_⟩
  · intro t
    exact ⟨OMA.P_mo_338103.cover_proof t, OMA.P_mo_338103.cover_proof (-t), neg_neg t⟩
  · intro X Y Z W _ _ _ _ _ _ s1 s2 s3
    have h0 : Starts X 0 := fun i hi => (Nat.not_lt_zero i hi).elim
    have h1 : Starts Y 1 := OMA.P_mo_338103.step_starts s1 h0
    have h2 : Starts Z 2 := OMA.P_mo_338103.step_starts s2 h1
    have h3 : Starts W 3 := OMA.P_mo_338103.step_starts s3 h2
    exact ⟨h3, ⟨(Module.finBasis ℂ (W 3)).equivFun⟩⟩
